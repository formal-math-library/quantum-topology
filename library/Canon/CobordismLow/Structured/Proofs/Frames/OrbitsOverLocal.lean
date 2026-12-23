import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsOver
import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitFunctoriality
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.Exhaustion
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits

/-!
# Locality of orbits of frames over a part of the base

For a principal bundle `π : P → X` of the orthogonal group the simplices of `P` over a subcomplex
of the simplices of `X` have that subcomplex as their orbits.  So an inclusion of subcomplexes
which is a weak homotopy equivalence into a Kan complex gives a local inclusion of the orbits of
frames over them.

## Main results

* `CobordismLow.isIso_toOrbitsOver`: the orbits of frames over a subcomplex as orbits of a
  simplicial set.
* `CobordismLow.isLocal_pointOrbitsOver`: locality of inclusions.
* `CobordismLow.isLocal_pointOrbitsOver_cover`: small simplices of two open sets.
* `CobordismLow.isLocal_pointOrbitsOver_exhaust`: exhaustion by sets absorbing the compact sets.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

open scoped SSet.modelCategoryQuillen

namespace CobordismLow

attribute [local instance] framedBordModObj framedBordIsModHom

namespace PairOrbit

variable {D : Type} [SmallCategory D] {G : SSet.{0}} [GrpObj G] {F : D ⥤ SSet.{0}} {S : SSet.{0}}
  [∀ d, ModObj G (F.obj d)] [ModObj G S]

/-- Lying in one orbit of pairs is an equivalence relation. -/
theorem rel_equivalence (d : D) (c : SimplexCategoryᵒᵖ) : Equivalence (Rel G F S d c) where
  refl z := ⟨oneApp G c, by rw [oneApp_smulApp, oneApp_smulApp]⟩
  symm := by
    rintro ⟨x, s⟩ _ ⟨g, rfl⟩
    refine ⟨invApp G g, ?_⟩
    rw [← mulApp_smulApp, ← mulApp_smulApp, invApp_mulApp, oneApp_smulApp, oneApp_smulApp]
  trans := by
    rintro ⟨x, s⟩ _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
    exact ⟨mulApp G g' g, by rw [mulApp_smulApp, mulApp_smulApp]⟩

/-- Pairs with one orbit are translates of each other. -/
theorem rel_of_mk_eq {d : D} {c : SimplexCategoryᵒᵖ} {z w : (F.obj d).obj c × S.obj c}
    (h : Quot.mk (Rel G F S d c) z = Quot.mk (Rel G F S d c) w) : Rel G F S d c z w :=
  ((rel_equivalence d c).eqvGen_iff).1 (Quot.eqvGen_exact h)

end PairOrbit

variable {n : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]

section Iso

variable {π : C(P, X)} (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)
  (R : (extComplex X).Subcomplex)

/-- The orbits of pairs of a framed bordism and a simplex over `R`, inside all orbits. -/
noncomputable def toOrbitsOver :
    letI := (isStable_simplicesOver hπ R).modObj
    PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
        (Functor.uncurry.obj (PBordFrGamma n n)) (simplicesOver π R).toSSet ⟶
      (pointOrbitsOver π R).toDiagram :=
  letI := (isStable_simplicesOver hπ R).modObj
  haveI := (isStable_simplicesOver hπ R).isModHom_ι
  haveI : ∀ d, IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      ((𝟙 (Functor.uncurry.obj (PBordFrGamma n n)) : _ ⟶ _).app d) := fun _ => isModHom_id
  Local.Sub.lift
    (PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      (𝟙 (Functor.uncurry.obj (PBordFrGamma n n))) (simplicesOver π R).ι)
    (pointOrbitsOver π R)
    fun {d l} z => by
      induction z using Quot.ind with
      | _ w => exact ⟨w.1, w.2.1, rfl, w.2.2⟩

/-- The orbits of pairs over `R` are the orbits of the simplices over `R`. -/
theorem isIso_toOrbitsOver :
    letI := (isStable_simplicesOver hπ R).modObj
    IsIso (toOrbitsOver hπ R) := by
  let _ := (isStable_simplicesOver hπ R).modObj
  have : ∀ d, IsIso ((toOrbitsOver hπ R).app d) := fun d => by
    have : ∀ c, IsIso (((toOrbitsOver hπ R).app d).app c) := fun c => by
      refine (isIso_iff_bijective _).2 ⟨fun a b h => ?_, fun ⟨z, hz⟩ => ?_⟩
      · induction a using Quot.ind with
        | _ w =>
          induction b using Quot.ind with
          | _ w' =>
            obtain ⟨g, hg⟩ := PairOrbit.rel_of_mk_eq (congrArg Subtype.val h :
              Quot.mk _ (w.1, w.2.1) = Quot.mk _ (w'.1, w'.2.1))
            exact Quot.sound ⟨g, Prod.ext (congrArg (fun y => y.1) hg :)
              (Subtype.ext (congrArg (fun y => y.2) hg :))⟩
      · obtain ⟨x, u, rfl, hu⟩ := hz
        exact ⟨Quot.mk _ (x, ⟨u, hu⟩), rfl⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end Iso

section Principal

variable {π : C(P, X)} (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
  (R : (extComplex X).Subcomplex)

/-- The projection of the orbits of the simplices over `R` to `R`. -/
noncomputable def overOrbitMap :
    letI := (isStable_simplicesOver h.map_smul R).modObj
    orbitSSet (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (simplicesOver π R).toSSet ⟶
      R.toSSet where
  app c := ↾Quot.lift (fun p => (⟨(extSing.map π).app c p.1, p.2⟩ : R.toSSet.obj c))
    (by
      rintro p _ ⟨g, rfl⟩
      exact Subtype.ext (ContinuousMap.ext fun s => (h.map_smul _ _).symm))
  naturality c d θ := by
    ext x
    induction x using Quot.ind with
    | _ p => exact Subtype.ext rfl

/-- The orbits of the simplices over `R` are `R`. -/
theorem isIso_overOrbitMap :
    letI := (isStable_simplicesOver h.map_smul R).modObj
    IsIso (overOrbitMap h R) := by
  let _ := (isStable_simplicesOver h.map_smul R).modObj
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun c => (isIso_iff_bijective _).2 ⟨fun x y e => ?_, fun s => ?_⟩
  · induction x using Quot.ind with
    | _ p =>
      induction y using Quot.ind with
      | _ q =>
        obtain ⟨g, hg⟩ := exists_continuous_smul_eq h
          (show C(ExtSimplex c.unop.len, P) from p.1) (show C(ExtSimplex c.unop.len, P) from q.1)
          fun z => congrArg (fun f : R.toSSet.obj c =>
            (show C(ExtSimplex c.unop.len, X) from f.1) z) e
        exact Quot.sound ⟨g, Subtype.ext (ContinuousMap.ext hg)⟩
  · have : ∀ b, ∃ e : Bundle.Trivialization (Matrix.orthogonalGroup (Fin n) ℝ) π,
        b ∈ e.baseSet := fun b =>
      let ⟨e, he, _⟩ := h b
      ⟨e, he⟩
    obtain ⟨p, hp⟩ := exists_extSimplex_lift this (show C(ExtSimplex c.unop.len, X) from s.1)
    have hp' : π.comp p = (show C(ExtSimplex c.unop.len, X) from s.1) := ContinuousMap.ext hp
    exact ⟨Quot.mk _ ⟨p, mem_simplicesOver.2 (Eq.mpr (congrArg (· ∈ R.obj c) hp') s.2)⟩,
      Subtype.ext hp'⟩

variable {R} {R' : (extComplex X).Subcomplex} (hle : R ≤ R')

include h in
/-- Precomposition with the inclusion of the orbits over `R` into those over `R'` is a weak
equivalence into every diagram of Kan complexes, when the inclusion of `R` is one and `R'` is a
Kan complex. -/
theorem isWeakEquivalence_precomp_pointOrbitsOver [SSet.KanComplex R'.toSSet]
    (hw : IsWeakEquivalence (SSet.Subcomplex.homOfLE hle)) (C : Local.Diagram n)
    (hC : ∀ d, SSet.KanComplex (C.obj d)) :
    IsWeakEquivalence (coherentNat.precomp
      (Local.Sub.homOfLE (pointOrbitsOver_mono (n := n) π hle)) C) := by
  let _ := (isStable_simplicesOver h.map_smul R).modObj
  let _ := (isStable_simplicesOver h.map_smul R').modObj
  have hle' : simplicesOver π R ≤ simplicesOver π R' := fun c _ hu => hle c hu
  let v := SSet.Subcomplex.homOfLE hle'
  have : IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) v :=
    (isStable_simplicesOver h.map_smul R).isModHom_homOfLE (isStable_simplicesOver h.map_smul R') _
  have : ∀ d, IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      ((𝟙 (Functor.uncurry.obj (PBordFrGamma n n)) : _ ⟶ _).app d) := fun _ => isModHom_id
  have := isIso_toOrbitsOver h.map_smul R
  have := isIso_toOrbitsOver h.map_smul R'
  have := isIso_overOrbitMap h R
  have := isIso_overOrbitMap h R'
  have hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : (simplicesOver π R').toSSet.obj c),
      Function.Injective fun g : (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)).obj c =>
        smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (simplicesOver π R').toSSet g p :=
    fun c p g g' e => smulApp_extSing_injective h c p.1 (congrArg Subtype.val e)
  have : SSet.KanComplex (orbitSSet (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      (simplicesOver π R').toSSet) :=
    HomotopicalAlgebra.isFibrant_of_fibration (overOrbitMap h R')
  have hv : IsWeakEquivalence
      (orbitMap (G := extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) v) := by
    refine (isWeakEquivalence_of_isIso (overOrbitMap h R')).of_comp_right ?_
    have e : orbitMap (G := extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) v ≫ overOrbitMap h R' =
        overOrbitMap h R ≫ SSet.Subcomplex.homOfLE hle := by
      ext c x
      induction x using Quot.ind with
      | _ p => rfl
    rw [e]
    exact (isWeakEquivalence_of_isIso _).comp hw
  have ht : IsWeakEquivalence
      (coherentNat.precomp (𝟙 (Functor.uncurry.obj (PBordFrGamma n n))) C) := by
    rw [coherentNat.precomp_id]
    exact isWeakEquivalence_of_isIso _
  have hmap := PairOrbit.isWeakEquivalence_precomp_map
    (𝟙 (Functor.uncurry.obj (PBordFrGamma n n))) v C hfree hC ht hv
  have := isIso_precomp (toOrbitsOver h.map_smul R) C
  have := isIso_precomp (toOrbitsOver h.map_smul R') C
  have e : toOrbitsOver h.map_smul R ≫ Local.Sub.homOfLE (pointOrbitsOver_mono (n := n) π hle) =
      PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
          (𝟙 (Functor.uncurry.obj (PBordFrGamma n n))) v ≫ toOrbitsOver h.map_smul R' := by
    refine NatTrans.ext (funext fun d => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind
    rfl
  refine (isWeakEquivalence_of_isIso (coherentNat.precomp (toOrbitsOver h.map_smul R) C)
    ).of_comp_right ?_
  rw [← coherentNat.precomp_comp, e, coherentNat.precomp_comp]
  exact (isWeakEquivalence_of_isIso _).comp hmap

include h in
/-- **The orbits over `R` include locally into those over `R'`** when the inclusion of `R` is a
weak equivalence and `R'` is a Kan complex. -/
theorem isLocal_pointOrbitsOver [SSet.KanComplex R'.toSSet]
    (hw : IsWeakEquivalence (SSet.Subcomplex.homOfLE hle)) :
    Local.IsLocal (Local.Sub.homOfLE (pointOrbitsOver_mono (n := n) π hle)) := fun _ hC =>
  isWeakEquivalence_precomp_pointOrbitsOver h hle hw _ hC.kan

end Principal

section Instances

variable {π : C(P, X)} (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)

include h

/-- **Small simplices for orbits of frames.** For two open sets covering `T`, the orbits over
`U ∩ T` and over `V ∩ T` together include locally into the orbits over `T`. -/
theorem isLocal_pointOrbitsOver_cover {U V T : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hT : T ⊆ U ∪ V)
    (hle : Local.Sub.union (pointOrbitsOver (n := n) π (extSub (U ∩ T)))
      (pointOrbitsOver π (extSub (V ∩ T))) ≤ pointOrbitsOver π (extSub T)) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  have := kanComplex_extSub T
  revert hle
  rw [← pointOrbitsOver_sup]
  exact fun _ => isLocal_pointOrbitsOver h (extSub_cover_le U V T)
    (isWeakEquivalence_extSub_cover hU hV hT)

/-- **Exhaustion for orbits of frames.** For a directed family of sets absorbing the compact
sets, the orbits over its members together include locally into all orbits. -/
theorem isLocal_pointOrbitsOver_exhaust {ι : Type} [Nonempty ι] (W : ι → Set X)
    (hdir : Directed (· ⊆ ·) W) (hcompact : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ W i) :
    Local.IsLocal (Local.Sub.iUnion fun i => pointOrbitsOver (n := n) π (extSub (W i))).ι := by
  rw [← pointOrbitsOver_iSup]
  have htop : SSet.KanComplex (⊤ : (extComplex X).Subcomplex).toSSet := by
    have := extSing.kanComplex (X := X)
    exact HomotopicalAlgebra.isFibrant_of_fibration (SSet.Subcomplex.topIso (extComplex X)).hom
  have hw : IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (le_top : (⨆ i, extSub (W i)) ≤ ⊤)) := by
    refine (isWeakEquivalence_of_isIso (SSet.Subcomplex.topIso (extComplex X)).hom).of_comp_right ?_
    exact isWeakEquivalence_iSup_extSub_ι W hdir hcompact
  refine Local.Sub.isLocal_ι_of_le _ (isLocal_pointOrbitsOver h le_top hw) ?_
  rw [pointOrbitsOver_top]
  have := Local.Sub.isIso_ι_full (pointOrbits (n := n) P)
  exact Local.isLocal_of_isIso _

end Instances

end CobordismLow
