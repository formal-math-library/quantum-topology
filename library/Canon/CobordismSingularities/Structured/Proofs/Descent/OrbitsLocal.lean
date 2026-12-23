import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsOverLocal
import Canon.CobordismSingularities.Structured.Proofs.Descent.Orbits

/-!
# Locality of orbits over a part of the base

For a principal bundle `π : P → X` of the orthogonal group and a diagram `F` with an action, the
orbits over a subcomplex of the simplices of `X` are the orbits of `F` and the simplices of `P`
over it, whose own orbits are that subcomplex.  So an inclusion of subcomplexes which is a weak
homotopy equivalence into a Kan complex gives a local inclusion of the orbits over them.

## Main results

* `CobordismSingularities.Descent.isIso_toOrbitsOver`: the orbits over a subcomplex as orbits.
* `CobordismSingularities.Descent.isLocal_orbitsOver`: locality of inclusions.
* `CobordismSingularities.Descent.isLocal_orbitsOver_cover`: small simplices of two open sets.
* `CobordismSingularities.Descent.isLocal_orbitsOver_exhaust`: exhaustion by sets absorbing the
  compact sets.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow

open scoped SSet.modelCategoryQuillen

namespace CobordismSingularities.Descent

variable {N d : ℕ} (F : Local.Diagram N)
  [∀ i, ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.obj i)]
  [∀ (i j : Local.Index N) (f : i ⟶ j),
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.map f)]
  {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin d) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin d) ℝ) P]

section Iso

variable {π : C(P, X)} (hπ : ∀ (g : Matrix.orthogonalGroup (Fin d) ℝ) p, π (g • p) = π p)
  (R : (extComplex X).Subcomplex)

/-- The orbits of pairs of a simplex of `F` and a simplex over `R`, inside all orbits. -/
noncomputable def toOrbitsOver :
    letI := (isStable_simplicesOver hπ R).modObj
    PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) F
        (simplicesOver π R).toSSet ⟶ (orbitsOver (d := d) F π R).toDiagram :=
  letI := (isStable_simplicesOver hπ R).modObj
  haveI := (isStable_simplicesOver hπ R).isModHom_ι
  haveI : ∀ i, IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ))
      ((𝟙 F : F ⟶ F).app i) := fun _ => isModHom_id
  Local.Sub.lift
    (PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (𝟙 F)
      (simplicesOver π R).ι)
    (orbitsOver F π R)
    fun {i l} z => by
      induction z using Quot.ind with
      | _ w => exact ⟨w.1, w.2.1, rfl, w.2.2⟩

/-- The orbits over `R` are the orbits of the simplices over `R`. -/
theorem isIso_toOrbitsOver :
    letI := (isStable_simplicesOver hπ R).modObj
    IsIso (toOrbitsOver F hπ R) := by
  let _ := (isStable_simplicesOver hπ R).modObj
  have : ∀ i, IsIso ((toOrbitsOver F hπ R).app i) := fun i => by
    have : ∀ c, IsIso (((toOrbitsOver F hπ R).app i).app c) := fun c => by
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

variable {π : C(P, X)} (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ) π)
  {R R' : (extComplex X).Subcomplex} (hle : R ≤ R')

include h in
/-- **The orbits over `R` include locally into those over `R'`** when the inclusion of `R` is a
weak equivalence and `R'` is a Kan complex. -/
theorem isLocal_orbitsOver [SSet.KanComplex R'.toSSet]
    (hw : IsWeakEquivalence (SSet.Subcomplex.homOfLE hle)) :
    Local.IsLocal (Local.Sub.homOfLE (orbitsOver_mono (d := d) F π hle)) := by
  suffices hmain : ∀ C : Local.Diagram N, (∀ i, SSet.KanComplex (C.obj i)) →
      IsWeakEquivalence (coherentNat.precomp
        (Local.Sub.homOfLE (orbitsOver_mono (d := d) F π hle)) C) from
    fun _ hC => hmain _ hC.kan
  intro C hC
  let _ := (isStable_simplicesOver h.map_smul R).modObj
  let _ := (isStable_simplicesOver h.map_smul R').modObj
  have hle' : simplicesOver π R ≤ simplicesOver π R' := fun c _ hu => hle c hu
  let v := SSet.Subcomplex.homOfLE hle'
  have : IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) v :=
    (isStable_simplicesOver h.map_smul R).isModHom_homOfLE (isStable_simplicesOver h.map_smul R') _
  have : ∀ i, IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ))
      ((𝟙 F : F ⟶ F).app i) := fun _ => isModHom_id
  have := isIso_toOrbitsOver F h.map_smul R
  have := isIso_toOrbitsOver F h.map_smul R'
  have := isIso_overOrbitMap h R
  have := isIso_overOrbitMap h R'
  have hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : (simplicesOver π R').toSSet.obj c),
      Function.Injective fun g : (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)).obj c =>
        smulApp (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (simplicesOver π R').toSSet g p :=
    fun c p g g' e => smulApp_extSing_injective h c p.1 (congrArg Subtype.val e)
  have : SSet.KanComplex (orbitSSet (extComplex (Matrix.orthogonalGroup (Fin d) ℝ))
      (simplicesOver π R').toSSet) :=
    HomotopicalAlgebra.isFibrant_of_fibration (overOrbitMap h R')
  have hv : IsWeakEquivalence
      (orbitMap (G := extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) v) := by
    refine (isWeakEquivalence_of_isIso (overOrbitMap h R')).of_comp_right ?_
    have e : orbitMap (G := extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) v ≫ overOrbitMap h R' =
        overOrbitMap h R ≫ SSet.Subcomplex.homOfLE hle := by
      ext c x
      induction x using Quot.ind with
      | _ p => rfl
    rw [e]
    exact (isWeakEquivalence_of_isIso _).comp hw
  have ht : IsWeakEquivalence (coherentNat.precomp (𝟙 F) C) := by
    rw [coherentNat.precomp_id]
    exact isWeakEquivalence_of_isIso _
  have hmap := PairOrbit.isWeakEquivalence_precomp_map (𝟙 F) v C hfree hC ht hv
  have := isIso_precomp (toOrbitsOver F h.map_smul R) C
  have := isIso_precomp (toOrbitsOver F h.map_smul R') C
  have e : toOrbitsOver F h.map_smul R ≫
      Local.Sub.homOfLE (orbitsOver_mono (d := d) F π hle) =
        PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (𝟙 F) v ≫
          toOrbitsOver F h.map_smul R' := by
    refine NatTrans.ext (funext fun i => NatTrans.ext (funext fun c => ?_))
    ext z
    induction z using Quot.ind
    rfl
  refine (isWeakEquivalence_of_isIso (coherentNat.precomp (toOrbitsOver F h.map_smul R) C)
    ).of_comp_right ?_
  rw [← coherentNat.precomp_comp, e, coherentNat.precomp_comp]
  exact (isWeakEquivalence_of_isIso _).comp hmap

end Principal

section Instances

variable {π : C(P, X)} (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ) π)

include h

/-- **Small simplices for orbits.** For two open sets covering `T`, the orbits over `U ∩ T` and
over `V ∩ T` together include locally into the orbits over `T`. -/
theorem isLocal_orbitsOver_cover {U V T : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hT : T ⊆ U ∪ V)
    (hle : Local.Sub.union (orbitsOver (d := d) F π (extSub (U ∩ T)))
      (orbitsOver F π (extSub (V ∩ T))) ≤ orbitsOver F π (extSub T)) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  have := kanComplex_extSub T
  revert hle
  rw [← orbitsOver_sup]
  exact fun _ => isLocal_orbitsOver F h (extSub_cover_le U V T)
    (isWeakEquivalence_extSub_cover hU hV hT)

/-- **Exhaustion for orbits.** For a directed family of sets absorbing the compact sets, the
orbits over its members together include locally into all orbits. -/
theorem isLocal_orbitsOver_exhaust {ι : Type} [Nonempty ι] (W : ι → Set X)
    (hdir : Directed (· ⊆ ·) W) (hcompact : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ W i) :
    Local.IsLocal (Local.Sub.iUnion fun i => orbitsOver (d := d) F π (extSub (W i))).ι := by
  rw [← orbitsOver_iSup]
  have htop : SSet.KanComplex (⊤ : (extComplex X).Subcomplex).toSSet := by
    have := extSing.kanComplex (X := X)
    exact HomotopicalAlgebra.isFibrant_of_fibration (SSet.Subcomplex.topIso (extComplex X)).hom
  have hw : IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (le_top : (⨆ i, extSub (W i)) ≤ ⊤)) := by
    refine (isWeakEquivalence_of_isIso (SSet.Subcomplex.topIso (extComplex X)).hom).of_comp_right ?_
    exact isWeakEquivalence_iSup_extSub_ι W hdir hcompact
  refine Local.Sub.isLocal_ι_of_le _ (isLocal_orbitsOver F h le_top hw) ?_
  rw [orbitsOver_top]
  have := Local.Sub.isIso_ι_full (orbits (d := d) F P)
  exact Local.isLocal_of_isIso _

end Instances

end CobordismSingularities.Descent
