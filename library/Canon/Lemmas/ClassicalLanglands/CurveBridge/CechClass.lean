import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.LanglandsStatement.Whittaker.CechDuality

/-!
# The first cohomology of a curve through two affine opens

On a smooth projective curve covered by two affine opens each class in the first cohomology of a
vector bundle is that of a section on the overlap, and the differences of sections on the two opens
are the sections without class.

## Main results

* `ClassicalLanglands.CurveBridge.adeleClass_cechAdele_eq_zero_iff`.
* `ClassicalLanglands.CurveBridge.finite_cohomologyModule`.
* `ClassicalLanglands.CurveBridge.surjective_adeleClass_cechAdele`.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace AlgebraicSet
open AlgebraicGeometry.Scheme.Modules (sectionRes cohomologyModule)

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] {M : X.Modules} {U V : X.Opens}
  [Nonempty (U ⊓ V : X.Opens)] [NoetherianSpace X] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] (hM : HasFrames M)

open Classical in
/-- The sections without class on the overlap of two opens that cover the curve are the differences
of sections on them. -/
theorem adeleClass_cechAdele_eq_zero_iff (hcov : U ⊔ V = ⊤) {c : Γ(M, U ⊓ V)} :
    adeleClass f hM (cechAdele f M U V c) = 0 ↔
      ∃ p q, sectionRes M inf_le_left p - sectionRes M inf_le_right q = c := by
  refine ⟨exists_sub_eq_of_adeleClass_eq_zero f hM, ?_⟩
  rintro ⟨p, q, rfl⟩
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  have : Nonempty U := ‹Nonempty (U ⊓ V : X.Opens)›.map fun x ↦ ⟨x.1, x.2.1⟩
  have : Nonempty V := ‹Nonempty (U ⊓ V : X.Opens)›.map fun x ↦ ⟨x.1, x.2.2⟩
  refine (ker_adeleClass f hM).ge (Submodule.mem_comap.mpr (Submodule.mem_sup.mpr
    ⟨fun P ↦ if ((placeEquiv f).symm P).1 ∈ U then -toFibre M U p else -toFibre M V q,
      CurveField.mem_boundedAdeles.mpr fun P ↦ ?_, _, ⟨toFibre M U p, rfl⟩, ?_⟩))
  · obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
    refine (mem_lattice_toPlace f).mpr ?_
    rw [Equiv.symm_apply_apply]
    split_ifs with h
    · exact neg_mem (toFibre_mem_stalkSubgroup p h)
    · exact neg_mem (toFibre_mem_stalkSubgroup q ((hcov.ge (Set.mem_univ x.1)).resolve_left h))
  · funext P
    change (if ((placeEquiv f).symm P).1 ∈ U then -toFibre M U p else -toFibre M V q) +
      toFibre M U p = if ((placeEquiv f).symm P).1 ∈ U then 0 else
        toFibre M (U ⊓ V) (sectionRes M inf_le_left p - sectionRes M inf_le_right q)
    split_ifs
    · exact neg_add_cancel _
    · rw [map_sub]
      refine (neg_add_eq_sub _ _).trans (congrArg₂ (· - ·) ?_ ?_)
      exacts [(toFibre_res _ p).symm, (toFibre_res _ q).symm]

omit [Nonempty (U ⊓ V : X.Opens)] in
include f hM in
/-- The cohomology of a vector bundle on a curve is finite dimensional. -/
theorem finite_cohomologyModule : Module.Finite k (cohomologyModule f M 0) ∧
    Module.Finite k (cohomologyModule f M 1) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  have := isCurveField f
  have := fibreModule_isScalarTower f M
  obtain ⟨h₀, h₁⟩ := (isLatticeFamily_lattice f hM).isFiniteFamily
  exact ⟨.equiv ((sectionsEquiv f hM).symm.trans (Scheme.Modules.cohomologyZeroEquiv f M)),
    .equiv (cohomologyOneEquiv f hM)⟩

/-- On a curve covered by two affine opens each class is that of a section on the overlap. -/
theorem surjective_adeleClass_cechAdele [M.IsQuasicoherent] (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hcov : U ⊔ V = ⊤) :
    Function.Surjective fun c ↦ adeleClass f hM (cechAdele f M U V c) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  let _ := Scheme.Modules.sectionsModuleOver f M
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  let φ : Γ(M, U ⊓ V) →ₗ[k] cohomologyModule f M 1 := adeleClass f hM ∘ₗ cechAdele f M U V
  have hker : LinearMap.ker φ = LinearMap.range (Scheme.Modules.twoCechDiff f M U V) :=
    SetLike.ext fun c ↦ (adeleClass_cechAdele_eq_zero_iff f hM hcov).trans
      (Prod.exists (p := fun pq ↦ Scheme.Modules.twoCechDiff f M U V pq = c)).symm
  have := (finite_cohomologyModule f hM).2
  refine (LinearMap.range_eq_top (f := φ)).mp (Submodule.eq_top_of_finrank_eq ?_)
  exact (φ.quotKerEquivRange.finrank_eq.symm.trans
    (Submodule.quotEquivOfEq _ _ hker).finrank_eq).trans
      (Scheme.Modules.cohomologyOneEquivTwoCech f M hU hV hcov).finrank_eq

end ClassicalLanglands.CurveBridge

end
