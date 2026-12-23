import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CapVertex
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.MinimumToUpper
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.Reduction
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.ForgetUpper

/-!
# Theories with structure are theories on minima with one universal cap

For frames reduced to the rotations by a weakly contractible bundle, restriction from the
surfaces with classes meeting their upper cuts to the orbits of the surfaces with minima only and
that bundle is a weak equivalence onto the theories whose restriction at one vertex has a
universal cap.  At a vertex the restriction is along the pairs with that vertex.

## Main definitions

* `CobordismProgram.Oriented.vertexPairs`: the pairs with one vertex, in the orbits.
* `CobordismProgram.Oriented.minimumOrbitsToClasses P`: minima and points, as surfaces with
  classes.
* `CobordismProgram.Oriented.rotMinimumToClasses`: the same from the orbits of the rotations.

## Main results

* `CobordismProgram.Oriented.liftsTo_precomp_minimumOrbitsToClasses`
* `CobordismProgram.Oriented.liftsTo_precomp_rotMinimumToClasses`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open HigherBord CobordismLow CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Slices (directionSimplices)
open CobordismProgram.Noncompact (upperSub LiftsTo liftsTo_comp_iff)
open CobordismGeneral.StructureGroup (exists_smulApp_map_eq)

noncomputable section

namespace CobordismProgram.Oriented

section Vertex

variable {D : Type} [SmallCategory D] (G : SSet.{0}) [GrpObj G] (F : D ⥤ SSet.{0}) {S : SSet.{0}}
  [∀ d, ModObj G (F.obj d)] [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)] [ModObj G S]

/-- The pairs with a vertex, in the orbits. -/
def vertexPairs (p₀ : S _⦋0⦌) : F ⟶ PairOrbit.diagram G F S where
  app d :=
    { app := fun c ↦ ↾fun x ↦
        (PairOrbit.pairing G F S d).app c (x, S.map (c.unop.const ⦋0⦌ 0).op p₀)
      naturality := fun c c' θ ↦ by
        ext x
        have hk : (c'.unop.const ⦋0⦌ 0).op = (c.unop.const ⦋0⦌ 0).op ≫ θ :=
          congrArg Quiver.Hom.op (Subsingleton.elim _ _)
        exact congrArg (fun v ↦ Quot.mk (PairOrbit.Rel G F S d c') ((F.obj d).map θ x, v))
          ((congrArg (fun f ↦ S.map f p₀) hk).trans (Functor.map_comp_apply S _ _ p₀)) }
  naturality _ _ _ := rfl

/-- Restriction to the pairs with a vertex is the value at the vertex. -/
theorem precomp_vertexPairs (p₀ : S _⦋0⦌) (C : D ⥤ SSet.{0}) :
    letI := coherentNat.modObj G F C
    coherentNat.precomp (vertexPairs G F p₀) C =
      PairOrbit.toEquivariant G F S C ≫ valueAt p₀ := by
  let _ := coherentNat.modObj G F C
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext ?_
  funext m σ
  refine SSet.hom_ext fun c ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  show _ = (((coherentNat.pair (PairOrbit.pairing G F S) (PairOrbit.pairing_natural G F S)
    C).app n ((coherentNat (PairOrbit.diagram G F S) C).map (𝟙 n) w,
      S.map (n.unop.const ⦋0⦌ 0).op p₀)).1 m σ).app c x
  rw [Functor.map_id_apply]
  refine Eq.symm ?_
  refine congrArg ((w.1 m σ).app c) (Prod.ext ?_ rfl)
  refine congrArg (fun s ↦ (PairOrbit.pairing G F S σ.left).app c (x.1, s)) ?_
  refine ((Functor.map_comp_apply S _ _ p₀).symm.trans ?_)
  exact congrArg (fun f ↦ S.map f p₀) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

end Vertex

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  minimumModObj minimumIsModHom upperModObj upperIsModHom

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (hC : IsSymmetricMonoidalComplete C) (s : directionSimplices _⦋0⦌)
  {P X : Type} [TopologicalSpace P] [MulAction O₂ P] [ContinuousSMul O₂ P]
  [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {π : C(P, X)}

variable (P) in
/-- The orbits of minima and points, among the surfaces with classes meeting their upper cuts. -/
def minimumOrbitsToClasses :
    PairOrbit.diagram (extComplex O₂) minimumSub.toDiagram (extComplex P) ⟶
      (upperSub (structureClassType 2 P)).toDiagram :=
  minimumOrbitsToUpper P ≫ forgetUpper P

include hC in
/-- **Theories with structure are theories on orbits of minima with one universal cap**, when
every point is joined to a translate of one. -/
theorem liftsTo_precomp_minimumOrbitsToClasses (h : IsPrincipalBundle O₂ π)
    (p₀ : (extComplex P) _⦋0⦌) (hP : ∀ p : (extComplex P) _⦋0⦌, ∃ g,
      SSet.π₀.mk (smulApp (extComplex O₂) (extComplex P) g p₀) = SSet.π₀.mk p) :
    LiftsTo (SSet.mapπ₀ (coherentNat.precomp
        (vertexPairs (extComplex O₂) minimumSub.toDiagram p₀) (Functor.uncurry.obj C)) ⁻¹'
          universalCapClasses hC s)
      (coherentNat.precomp (minimumOrbitsToClasses P) (Functor.uncurry.obj C)) := by
  let _ := coherentNat.modObj (extComplex O₂) minimumSub.toDiagram (Functor.uncurry.obj C)
  let _ := coherentNat.modObj (extComplex O₂)
    (upperSub (CobordismGeneral.labelType 2 (ℝ × ℝ))).toDiagram (Functor.uncurry.obj C)
  have : ∀ d, IsModHom (extComplex O₂) (minimumToLabelledUpper.app d) :=
    isModHom_minimumToLabelledUpper
  have := PairOrbit.isModHom_precomp (G := extComplex O₂) minimumToLabelledUpper
    (Functor.uncurry.obj C)
  have hW := valueClasses_eq_preimage (G := extComplex O₂) (P := extComplex P)
    (smulApp_mem_of_liftsTo (liftsTo_precomp_minimumToLabelledUpper hC s)) p₀ hP
  have hf : Canon.IsWeakEquivalence
      (coherentNat.precomp (forgetUpper P) (Functor.uncurry.obj C)) :=
    (Bridge.isWeakEquivalence_iff _).2 (Local.isLocal_of_levelwise
      (isWeakEquivalence_forgetUpper_app P) C
        (Local.isTarget_of_isSymmetricMonoidalComplete hC))
  have key := (liftsTo_comp_iff hf _).2 (liftsTo_precomp_minimumOrbitsToUpper h hC s)
  rw [← coherentNat.precomp_comp] at key
  refine Eq.subst (motive := fun A ↦ LiftsTo A _) ?_ key
  rw [hW, precomp_vertexPairs]
  ext q
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective q
  simp only [mem_preimage, SSet.mapπ₀_mk, NatTrans.comp_app_apply]

section Rotations

/-- The rotations act on the surfaces with minima only by turning the frames. -/
abbrev rotMinimumModObj (d : Local.Index 2) :
    ModObj (extComplex SO₂) (minimumSub.toDiagram.obj d) :=
  extSing.compHom (Matrix.rotationGroup.inclusion 2) _

attribute [local instance] rotMinimumModObj

/-- The maps of the surfaces with minima only commute with rotations. -/
theorem rotMinimumIsModHom (d d' : Local.Index 2) (f : d ⟶ d') :
    IsModHom (extComplex SO₂) (minimumSub.toDiagram.map f) :=
  haveI := minimumIsModHom d d' f
  isModHom_compHom_rotations _

attribute [local instance] rotMinimumIsModHom

variable {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q] {pr : Q → X}
  (φ : C(Q, P)) (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)

/-- The orbits of minima under the rotations, among the surfaces with classes meeting their upper
cuts. -/
def rotMinimumToClasses :
    PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram (extComplex Q) ⟶
      (upperSub (structureClassType 2 P)).toDiagram :=
  inducedOrbits (F := minimumSub.toDiagram)
      (extSing.map ((Matrix.rotationGroup.inclusion 2 : _ →ₜ* _) : C(SO₂, O₂))) (extSing.map φ)
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ ContinuousMap.ext fun _ ↦ hφ _ _) ≫
    minimumOrbitsToClasses P

include hC in
/-- **Theories with an oriented structure are theories on minima and the reduced bundle with one
universal cap.** -/
theorem liftsTo_precomp_rotMinimumToClasses (h : IsPrincipalBundle O₂ π)
    (hpr : IsPrincipalBundle SO₂ pr) (hproj : ∀ q, π (φ q) = pr q) (hne : Nonempty Q)
    (hQ : ∀ (k : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi k Q q))
    (q₀ : (extComplex Q) _⦋0⦌) :
    LiftsTo (SSet.mapπ₀ (coherentNat.precomp
        (vertexPairs (extComplex SO₂) minimumSub.toDiagram q₀) (Functor.uncurry.obj C)) ⁻¹'
          universalCapClasses hC s)
      (coherentNat.precomp (rotMinimumToClasses φ hφ) (Functor.uncurry.obj C)) := by
  let p₀ : (extComplex P) _⦋0⦌ := (extSing.map φ).app _ q₀
  have hP : ∀ p : (extComplex P) _⦋0⦌, ∃ g,
      SSet.π₀.mk (smulApp (extComplex O₂) (extComplex P) g p₀) = SSet.π₀.mk p := fun p ↦ by
    obtain ⟨g, q, hgq⟩ := exists_smulApp_map_eq φ hpr h hproj p
    refine ⟨g, ?_⟩
    let z₀ : ExtSimplex 0 := ⟨fun _ ↦ 1, by simp⟩
    have hz : ∀ z : ExtSimplex 0, z₀ = z := fun z ↦ Subtype.ext <| funext fun i ↦ by
      rw [Fin.fin_one_eq_zero i]
      simpa using z.2.symm
    let g₀ : O₂ := (show C(ExtSimplex 0, O₂) from g) z₀
    let ψ : extComplex Q ⟶ extComplex P :=
      extSing.map ⟨fun y ↦ g₀ • φ y, φ.continuous.const_smul g₀⟩
    have hψ : ∀ y, ψ.app _ y = smulApp (extComplex O₂) (extComplex P) g
        ((extSing.map φ).app _ y) := fun y ↦ ContinuousMap.ext fun z ↦
      congrArg (fun w ↦ (show C(ExtSimplex 0, O₂) from g) w •
          φ ((show C(ExtSimplex 0, Q) from y) z))
        (hz z)
    obtain ⟨a, ha⟩ :=
      ((Bridge.isWeakEquivalence_iff _).2
        (isWeakEquivalence_const_extSing hne hQ q₀)).bijective_mapπ₀.2 (SSet.π₀.mk q)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    rw [SSet.mapπ₀_mk] at ha
    have := congrArg (SSet.mapπ₀ ψ) ha
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hψ, hψ, hgq] at this
    refine Eq.trans ?_ this
    refine congrArg (fun v ↦ SSet.π₀.mk (smulApp (extComplex O₂) (extComplex P) g
      ((extSing.map φ).app _ v))) ?_
    have hk : ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.const ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
      congrArg Quiver.Hom.op (Subsingleton.elim _ _)
    rw [SSet.const_app]
    show q₀ = (extComplex Q).map _ q₀
    rw [hk]
    exact (Functor.map_id_apply (extComplex Q) (op ⦋0⦌) q₀).symm
  let e := inducedOrbits (F := minimumSub.toDiagram)
      (extSing.map ((Matrix.rotationGroup.inclusion 2 : _ →ₜ* _) : C(SO₂, O₂))) (extSing.map φ)
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ ContinuousMap.ext fun _ ↦ hφ _ _)
  have : IsIso e := isIso_inducedOrbits_map (Matrix.rotationGroup.inclusion 2) φ hφ hpr h hproj _
  have he : HigherCat.IsWeakEquivalence (coherentNat.precomp e (Functor.uncurry.obj C)) :=
    Bridge.isWeakEquivalence_precomp (fun d ↦ isWeakEquivalence_of_isIso (e.app d))
      (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have := Bridge.kanComplex_coherentNat
    (PairOrbit.diagram (extComplex O₂) minimumSub.toDiagram (extComplex P)) hT.kan
  have := Bridge.kanComplex_coherentNat
    (PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram (extComplex Q)) hT.kan
  have key := (liftsTo_precomp_minimumOrbitsToClasses hC s h p₀ hP).postcomp
    ((Bridge.isWeakEquivalence_iff _).2 he)
  rw [← coherentNat.precomp_comp] at key
  refine Eq.subst (motive := fun A ↦ LiftsTo A _) ?_ key
  have hv : vertexPairs (extComplex SO₂) minimumSub.toDiagram q₀ ≫ e =
      vertexPairs (extComplex O₂) minimumSub.toDiagram p₀ := by
    ext d c x
    exact congrArg (fun v ↦ (PairOrbit.pairing (extComplex O₂) minimumSub.toDiagram
      (extComplex P) d).app c (x, v)) (NatTrans.naturality_apply (extSing.map φ) _ q₀)
  rw [← hv, coherentNat.precomp_comp]
  ext q
  obtain ⟨b, rfl⟩ := ((Bridge.isWeakEquivalence_iff _).2 he).bijective_mapπ₀.2 q
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  rw [(((Bridge.isWeakEquivalence_iff _).2 he).bijective_mapπ₀.1).mem_set_image]
  simp only [mem_preimage, SSet.mapπ₀_mk, NatTrans.comp_app_apply]

end Rotations

end CobordismProgram.Oriented
