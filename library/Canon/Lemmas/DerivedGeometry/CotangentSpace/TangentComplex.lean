import Canon.DerivedGeometry.TangentCohomology
import Canon.Lemmas.DerivedGeometry.CotangentSpace.DualComplex
import Canon.Lemmas.DerivedGeometry.CotangentSpace.HomotopyInvariance
import Canon.Lemmas.DerivedGeometry.CotangentSpace.Unique

/-!
# The tangent complex as a dual

A perfect complex of projective modules that is a cotangent space of a prestack at a point has the
tangent complex there for its dual, and any two such complexes have quasi-isomorphic duals.
Conversely, a bounded complex of finite projective modules is the tangent complex of a prestack at a
point exactly when its dual is the cotangent space there.

## Main results

* `DerivedGeometry.Prestack.isTangentComplex_iff`
* `DerivedGeometry.Prestack.isTangentComplex_iff_isCotangentSpace_dual`
-/

universe u

open CategoryTheory Limits HomologicalComplex Simplicial ChainComplex MainEquivalence

namespace DerivedGeometry.Prestack

/-- **The tangent complex is the dual of the cotangent space**, whichever perfect complex `L` is
taken for the latter: the tangent complexes are the complexes quasi-isomorphic to `Hom (L, K)`. -/
theorem isTangentComplex_iff {k : Type u} [CommRing k] {Y : Prestack k}
    {σ : Y.points _⦋0⦌} {K : CommAlgCat.{u} k} {L : ChainComplex (ModuleCat.{u} K) ℤ}
    (hL : IsCotangentSpace K Y σ L)
    (hp : ∀ i, Module.Finite K (L.X i) ∧ Module.Projective K (L.X i))
    (hb : {i | Nontrivial (L.X i)}.Finite) (T : CochainComplex (ModuleCat.{u} K) ℤ) :
    IsTangentComplex Y σ K T ↔ ∃ f : dualComplex L ⟶ T, QuasiIso f := by
  refine ⟨fun ⟨L', hL', _, _, f, hf⟩ => ?_, fun h => ⟨L, hL, hp, hb, h⟩⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_isCotangentSpace hL' hL
  let d := (((linearYoneda K (ModuleCat.{u} K)).obj (ModuleCat.of K K)).rightOp).mapHomotopyEquiv e
  let g : dualComplex L ⟶ dualComplex L' := (unopFunctor _ _).map d.hom.op
  have : QuasiIso g := inferInstanceAs (QuasiIso ((unopFunctor _ _).map d.hom.op))
  exact ⟨g ≫ f, inferInstance⟩

/-- **The tangent complex and the cotangent space are dual.**  A perfect complex is the tangent
complex at a point exactly when its dual is the cotangent space there. -/
theorem isTangentComplex_iff_isCotangentSpace_dual {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
    {Y : Prestack k} {σ : Y.points _⦋0⦌} {T : CochainComplex (ModuleCat.{u} K) ℤ}
    (hp : ∀ i, Module.Finite K (T.X i) ∧ Module.Projective K (T.X i))
    (hb : {i | Nontrivial (T.X i)}.Finite) :
    IsTangentComplex Y σ K T ↔ IsCotangentSpace K Y σ (dualChain T) := by
  have hdual (i : ℤ) : Module.Finite K ((dualChain T).X i) ∧
      Module.Projective K ((dualChain T).X i) := by
    have := (hp i).1
    have := (hp i).2
    let e : Module.Dual K (T.X i) ≃ₗ[K] (dualChain T).X i :=
      (ModuleCat.homLinearEquiv (M := T.X i) (N := ModuleCat.of K K) (S := K)).symm
    exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
  have hzero {i : ℤ} (hi : i ∉ {i | Nontrivial (T.X i)}) : IsZero ((dualChain T).X i) := by
    have := not_nontrivial_iff_subsingleton.1 hi
    have : Subsingleton (T.X i ⟶ ModuleCat.of K K) :=
      ⟨fun f g => (ModuleCat.isZero_of_subsingleton (T.X i)).eq_of_src f g⟩
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of K (T.X i ⟶ ModuleCat.of K K))
  constructor
  · rintro ⟨L, hL, hLp, hLb, f, hf⟩
    have : T.IsKProjective := by
      obtain ⟨n, hn⟩ := hb.bddAbove
      have (i : ℤ) : Projective (T.X i) := (IsProjective.iff_projective _).1 (hp i).2
      have : T.IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
        @ModuleCat.isZero_of_subsingleton _ _ _
          (not_nontrivial_iff_subsingleton.1 fun h => absurd (hn h) (by omega))
      exact CochainComplex.isKProjective_of_projective _ n
    have := isKProjective_dual hLp hLb
    obtain ⟨e, -⟩ := (CochainComplex.IsKProjective.quasiIso_iff f).1 hf
    let d := ((linearYoneda K (ModuleCat.{u} K)).obj (ModuleCat.of K K)).rightOp.mapHomotopyEquiv e
    let H : HomotopyEquiv (dualChain T) (dualChain (dualComplex L)) :=
      { hom := (unopFunctor _ _).map d.hom.op
        inv := (unopFunctor _ _).map d.inv.op
        homotopyHomInvId := d.homotopyInvHomId.unop
        homotopyInvHomId := d.homotopyHomInvId.unop }
    obtain ⟨n, hn⟩ := hb.bddBelow
    exact (isCotangentSpace_iff_nonempty_homotopyEquiv hL).2
      ⟨fun i => (IsProjective.iff_projective _).1 (hdual i).2,
        ⟨n, fun i hi => hzero fun h => absurd (hn h) (by omega)⟩,
        ⟨(HomotopyEquiv.ofIso (doubleDual hLp)).trans H.symm⟩⟩
  · refine fun h => ⟨dualChain T, h, hdual, hb.subset fun i hi => ?_, (doubleDualCochain hp).inv,
      inferInstance⟩
    by_contra hT
    exact not_nontrivial_iff_subsingleton.2 (ModuleCat.subsingleton_of_isZero (hzero hT)) hi

end DerivedGeometry.Prestack
