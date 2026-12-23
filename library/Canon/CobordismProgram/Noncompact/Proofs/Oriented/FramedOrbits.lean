import Canon.CobordismProgram.Noncompact.Proofs.Oriented.ReversedPairs

/-!
# Orbits paired with frames

A bundle space `Q` of the rotations times the space of frames, with the diagonal action, is again
free, and forgetting the frame is a levelwise weak equivalence of the orbits paired with any
diagram with an action: its frames are contractible.  So the orbits of minima
are the same for `Q` and for `Q` with frames, on which the frame is an equivariant map.

## Main definitions

* `CobordismProgram.Oriented.pairFst`: forgetting the second space, on the orbit diagrams.
* `CobordismProgram.Oriented.framedSpace Q`: the simplices of `Q` with frames.
* `CobordismProgram.Oriented.forgetFrameMinimum`: forgetting the frames, on the orbits of minima.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_pairFst_app`
* `CobordismProgram.Oriented.kanComplex_orbitSSet_framedSpace`
* `CobordismProgram.Oriented.isWeakEquivalence_forgetFrameMinimum_app`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Canon
  Canon.Bordism HigherCat
open HigherBord CobordismLow CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Generation (noCriticalSub noCriticalSub_le minimumSub)
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.Oriented

section General

variable {D : Type} [SmallCategory D] {G : SSet.{0}} [GrpObj G] (F : D ⥤ SSet.{0})
  [∀ d, ModObj G (F.obj d)] [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]
  (P Y : SSet.{0}) [ModObj G P] [ModObj G Y]

/-- Forgetting the second space, on the orbits of pairs with a product. -/
def pairFst :
    letI := tensorModObj G P Y
    PairOrbit.diagram G F (P ⊗ Y) ⟶ PairOrbit.diagram G F P :=
  letI := tensorModObj G P Y
  haveI := isModHom_fst_tensorModObj (G := G) P Y
  haveI : ∀ d, IsModHom G ((𝟙 F : F ⟶ F).app d) := fun _ ↦ isModHom_id
  PairOrbit.map (G := G) (𝟙 F) (fst P Y)

omit [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)] in
/-- The orbits of pairs are the orbits of the product. -/
theorem exists_iso_space (d : D) :
    letI := tensorModObj G (F.obj d) P
    ∃ e : orbitSSet G (F.obj d ⊗ P) ≅ PairOrbit.space G F P d,
      ∀ c (z : (F.obj d ⊗ P).obj c), e.hom.app c (Quot.mk _ z) = Quot.mk _ z := by
  let _ := tensorModObj G (F.obj d) P
  exact ⟨NatIso.ofComponents
    (fun c ↦ Equiv.toIso
      { toFun := Quot.lift (fun z : (F.obj d ⊗ P).obj c ↦ Quot.mk (PairOrbit.Rel G F P d c) z)
          fun z w ⟨g, hg⟩ ↦ Quot.sound ⟨g, hg.symm⟩
        invFun := Quot.lift (fun z : (F.obj d ⊗ P).obj c ↦ Quot.mk (orbitRel G (F.obj d ⊗ P) c) z)
          fun z w ⟨g, hg⟩ ↦ Quot.sound ⟨g, hg.symm⟩
        left_inv := by rintro ⟨z⟩; rfl
        right_inv := by rintro ⟨z⟩; rfl })
    fun θ ↦ by ext ⟨z⟩; rfl, fun _ _ ↦ rfl⟩

variable (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
    Function.Injective fun g : G.obj c ↦ smulApp G P g p)
  (hY : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{0}) ⟶ Y), ∃ g : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ g = f)

include hfree hY in
/-- **Forgetting a space with fillers is a levelwise weak equivalence** of orbits of pairs with a
free space. -/
theorem isWeakEquivalence_pairFst_app (d : D) :
    letI := tensorModObj G P Y
    HigherCat.IsWeakEquivalence ((pairFst (G := G) F P Y).app d) := by
  let _ := tensorModObj G P Y
  let _ := tensorModObj G (F.obj d) P
  let _ := tensorModObj G (F.obj d ⊗ P) Y
  have hfree' : ∀ (c : SimplexCategoryᵒᵖ) (z : (F.obj d ⊗ P).obj c),
      Function.Injective fun g : G.obj c ↦ smulApp G (F.obj d ⊗ P) g z :=
    fun c z g g' h ↦ hfree c z.2 (congrArg Prod.snd h :)
  obtain ⟨e₁, he₁⟩ := exists_iso_space (G := G) F P d
  let e₀ : orbitProd G (F.obj d ⊗ P) Y ≅ PairOrbit.space G F (P ⊗ Y) d :=
    NatIso.ofComponents
      (fun c ↦ Equiv.toIso
        { toFun := Quot.lift (fun z : ((F.obj d ⊗ P) ⊗ Y).obj c ↦
            Quot.mk (PairOrbit.Rel G F (P ⊗ Y) d c) (z.1.1, (z.1.2, z.2)))
            fun z w ⟨g, hg⟩ ↦ Quot.sound ⟨g, by subst hg; rfl⟩
          invFun := Quot.lift (fun z : (F.obj d).obj c × (P ⊗ Y).obj c ↦
            orbitPair G (F.obj d ⊗ P) Y (z.1, z.2.1) z.2.2)
            fun z w ⟨g, hg⟩ ↦ by
              subst hg
              exact (orbitPair_smul G (F.obj d ⊗ P) Y g (z.1, z.2.1) z.2.2).symm
          left_inv := by rintro ⟨z⟩; rfl
          right_inv := by rintro ⟨z⟩; rfl })
      fun θ ↦ by ext ⟨z⟩; rfl
  have hsq : e₀.hom ≫ (pairFst (G := G) F P Y).app d = orbitFst G (F.obj d ⊗ P) Y ≫ e₁.hom := by
    ext c ⟨z⟩
    exact (he₁ c z.1).symm
  have hfst : HigherCat.IsWeakEquivalence (orbitFst G (F.obj d ⊗ P) Y) :=
    isWeakEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_orbitFst hfree' hY)
  refine (isWeakEquivalence_of_isIso e₀.hom).of_comp_left ?_
  rw [hsq]
  exact hfst.comp (@isWeakEquivalence_of_isIso _ _ e₁.hom (Iso.isIso_hom e₁))

end General

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom minimumModObj minimumIsModHom rotNoCriticalModObj
  rotNoCriticalIsModHom rotMinimumModObj rotMinimumIsModHom rotFrameModObj
  isModHom_noCriticalToMinimum

variable (Q : Type) [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q]

/-- The simplices of a bundle space with frames. -/
abbrev framedSpace : SSet.{0} := extComplex Q ⊗ frameParams 2

/-- The rotations act on both coordinates. -/
@[instance_reducible]
def framedModObj : ModObj (extComplex SO₂) (framedSpace Q) :=
  tensorModObj (extComplex SO₂) (extComplex Q) (frameParams 2)

attribute [local instance] framedModObj

/-- The identity commutes with the rotations. -/
theorem isModHom_id_framedSpace : IsModHom (extComplex SO₂) (𝟙 (framedSpace Q)) :=
  isModHom_id

/-- The point of a framed point commutes with the rotations. -/
theorem isModHom_framedFst :
    IsModHom (extComplex SO₂) (fst (extComplex Q) (frameParams 2) : framedSpace Q ⟶ _) :=
  isModHom_fst_tensorModObj (G := extComplex SO₂) (extComplex Q) (frameParams 2)

/-- The frame of a framed point commutes with the rotations. -/
theorem isModHom_framedSnd :
    IsModHom (extComplex SO₂) (snd (extComplex Q) (frameParams 2) : framedSpace Q ⟶ _) :=
  isModHom_snd_tensorModObj (G := extComplex SO₂) (extComplex Q) (frameParams 2)

attribute [local instance] isModHom_id_framedSpace isModHom_framedFst isModHom_framedSnd

variable {Q} {X : Type} [TopologicalSpace X] {pr : Q → X}

/-- Rotations act freely on framed points. -/
theorem smulApp_framedSpace_injective (hpr : IsPrincipalBundle SO₂ pr) (c : SimplexCategoryᵒᵖ)
    (p : (framedSpace Q).obj c) :
    Function.Injective fun g : (extComplex SO₂).obj c ↦
      smulApp (extComplex SO₂) (framedSpace Q) g p :=
  fun _ _ h ↦ smulApp_extSing_injective hpr c p.1 (congrArg Prod.fst h :)

/-- The orbits of framed points form a Kan complex. -/
theorem kanComplex_orbitSSet_framedSpace (hpr : IsPrincipalBundle SO₂ pr) :
    SSet.KanComplex (orbitSSet (extComplex SO₂) (framedSpace Q)) := by
  have := kanComplex_orbitSSet hpr
  let f : orbitSSet (extComplex SO₂) (framedSpace Q) ⟶
      orbitSSet (extComplex SO₂) (extComplex Q) :=
    orbitFst (extComplex SO₂) (extComplex Q) (frameParams 2)
  have : Fibration f := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro A B j hj
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    exact rlp_monomorphisms_orbitFst (smulApp_extSing_injective hpr) exists_frameParams_filler _
      (MorphismProperty.monomorphisms.infer_property _)
  exact isFibrant_of_fibration f

variable (Q) in
/-- Forgetting the frames, on the orbits of minima. -/
def forgetFrameMinimum :
    PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram (framedSpace Q) ⟶
      PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram (extComplex Q) :=
  pairFst (G := extComplex SO₂) minimumSub.toDiagram (extComplex Q) (frameParams 2)

/-- Forgetting the frames is a levelwise weak equivalence on minima. -/
theorem isWeakEquivalence_forgetFrameMinimum_app (hpr : IsPrincipalBundle SO₂ pr)
    (d : Local.Index 2) : HigherCat.IsWeakEquivalence ((forgetFrameMinimum Q).app d) :=
  isWeakEquivalence_pairFst_app (G := extComplex SO₂) _ _ _ (smulApp_extSing_injective hpr)
    exists_frameParams_filler d

end CobordismProgram.Oriented
