/-
Classes with given periods on closed surfaces of every genus.
-/
import Canon.CGP.DecoratedSurface
import Canon.Lemmas.CGP.TorusBase
import Canon.Lemmas.SingularCohomology.IntegralExtension

/-!
# Classes with given periods on closed surfaces

Every homomorphism from the first integral homology of a closed oriented surface to `ℂ / 2ℤ` is
the period homomorphism of a class of the surface without marked points.  For complex periods on a
basis of the homology, its values on the non-zero homology classes avoid the rational numbers
exactly when no non-trivial integral combination of the periods is rational, and such periods are
dense.

## Main statements

* `Checks.CGPState.periodHom_surfaceOfPeriods`
* `Checks.CGPState.forall_periodHom_surfaceOfPeriods_ne_iff`
* `Checks.CGPState.dense_setOf_forall_sum_ne`
-/

open AlgebraicTopology BordismB CGP

noncomputable section

namespace Checks.CGPState

/-- The first integral homology of a space. -/
abbrev FirstHomology (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of X)

/-- Every homomorphism from the first integral homology to an abelian group is the pairing with a
class of the first cohomology. -/
theorem exists_kronecker_eq {X A : Type} [TopologicalSpace X] [AddCommGroup A]
    (ψ : FirstHomology X →ₗ[ℤ] A) :
    ∃ a : singularCohomologyB ℤ X A 1, singularCohomologyB.kronecker ℤ X A 1 a = ψ := by
  have hd : ∀ z : relativeCycles X (∅ : Set X) 1, singularChainBoundary X 1 z.1 = 0 := fun z =>
    eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set X))) z.2 z.2
  let cls : relativeCycles X (∅ : Set X) 1 → A := fun z => ψ (cycleClass ℤ
    (singularChainComplexB ℤ X) 1 ((singularChainLinearEquivFinsupp ℤ X 1).symm z.1))
  have hadd : ∀ z z', cls (z + z') = cls z + cls z' := fun z z' => by
    simp only [cls]
    rw [show (singularChainLinearEquivFinsupp ℤ X 1).symm (z + z').1 =
        (singularChainLinearEquivFinsupp ℤ X 1).symm z.1 +
          (singularChainLinearEquivFinsupp ℤ X 1).symm z'.1 from map_add _ _ _,
      cycleClass_add ℤ 1 _ _ (isCycle_singularChainLinearEquivFinsupp_symm z.1 (hd z))
        (isCycle_singularChainLinearEquivFinsupp_symm z'.1 (hd z'))]
    exact map_add ψ _ _
  have hzero : ∀ z : relativeCycles X (∅ : Set X) 1,
      (∃ w, singularChainBoundary X 2 w = z.1 - (0 : singularChain X 1)) → cls z = 0 :=
    fun z hw => by
      have h := congrArg ψ ((cycleClass_symm_eq_iff z.1 0 (hd z) (map_zero _)).2 hw)
      rw [map_zero (singularChainLinearEquivFinsupp ℤ X 1).symm, cycleClass_zero] at h
      exact h.trans (map_zero ψ)
  obtain ⟨φ, hφ, hev⟩ := exists_mem_relativeCocycles_eq_int
    (AddMonoidHom.mk' cls hadd).toIntLinearMap
    (fun z hz => hzero z ⟨0, by
      rw [map_zero, sub_zero, eq_zero_of_mem_singularChainsIn_of_disjoint
        (disjoint_bot_left (a := (∅ : Set X))) hz hz]⟩)
    (fun w z hz => hzero z ⟨w, by rw [sub_zero, hz]⟩)
  refine ⟨Submodule.Quotient.mk ⟨φ, hφ.2⟩, LinearMap.ext fun y => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ 1 y
  have hz : singularChainLinearEquivFinsupp ℤ X 1 x ∈ relativeCycles X (∅ : Set X) 1 := by
    rw [mem_relativeCycles, singularChainBoundary_eq_zero_of_isCycle x hx]
    exact Submodule.zero_mem _
  have h := hev ⟨_, hz⟩
  rw [← singularChainEval_symm_apply, LinearEquiv.symm_apply_apply] at h
  have hc := iCycles_moduleCatCyclesIso_inv ℤ 1 x hx
  rw [cycleClass_of_isCycle ℤ 1 x hx]
  refine (singularCocycleEval_homologyπ ℤ ⟨φ, hφ.2⟩ _).trans ?_
  refine (congrArg (singularChainEval ℤ 1 φ) hc).trans (h.trans ?_)
  show ψ (cycleClass ℤ _ 1 ((singularChainLinearEquivFinsupp ℤ X 1).symm
    (singularChainLinearEquivFinsupp ℤ X 1 x))) = _
  rw [LinearEquiv.symm_apply_apply, cycleClass_of_isCycle ℤ 1 x hx]

variable (r : ℕ) (F : ExtendedSurface) {n : ℕ} (b : Fin n → F.surface.carrier)
  (hb : ∀ x : F.surface.carrier, ∃! i, b i ∈ connectedComponent x)

/-- The complement of no marked point is the surface. -/
def complHomeomorph (F : ClosedOrientedManifold 2) :
    ↥(MarkedPoint.pt '' (∅ : Set (MarkedPoint r F)))ᶜ ≃ₜ F.carrier where
  toFun := Subtype.val
  invFun x := ⟨x, fun ⟨_, hp, _⟩ => hp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- The first homology of the complement of no marked point is the first homology of the
surface. -/
def complHomology (F : ClosedOrientedManifold 2) :
    FirstHomology ↥(MarkedPoint.pt '' (∅ : Set (MarkedPoint r F)))ᶜ ≃ₗ[ℤ]
      FirstHomology F.carrier :=
  singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (complHomeomorph r F)

include hb in
/-- A homomorphism on the first homology of a surface is the pairing with a class relative to base
points, one in every component. -/
theorem exists_kronecker_forget_eq
    (ψ : FirstHomology F.surface.carrier →ₗ[ℤ] ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ c : relativeCohomology ℤ ↥(MarkedPoint.pt '' (∅ : Set (MarkedPoint r F.surface)))ᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' Set.range b) 1,
      singularCohomologyB.kronecker ℤ _ _ 1
          (relativeCohomology.forget ℤ ↥(MarkedPoint.pt '' (∅ : Set (MarkedPoint r F.surface)))ᶜ
            (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' Set.range b) 1 c) =
        ψ ∘ₗ (complHomology r F.surface).toLinearMap := by
  obtain ⟨a, ha⟩ := exists_kronecker_eq (ψ ∘ₗ (complHomology r F.surface).toLinearMap)
  obtain ⟨c, rfl⟩ := (forget_bijective_of_existsUnique hb _ _).2 a
  exact ⟨c, ha⟩

/-- The extended surface `F` with the base points `b`, without marked points, and with the class
whose period homomorphism is `ψ`. -/
def surfaceOfPeriods
    (ψ : FirstHomology F.surface.carrier →ₗ[ℤ] ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    DecoratedSurface r where
  toExtendedSurface := F
  numComponentsB := n
  base := b
  existsUnique_base := hb
  marks := ∅
  finite_marks := Set.finite_empty
  injOn_pt := Set.injOn_empty _
  base_notMem _ := fun ⟨_, hp, _⟩ => hp
  cohomologyClass := (exists_kronecker_forget_eq r F b hb ψ).choose
  exists_loop p hp := (Set.notMem_empty p hp).elim

/-- The period homomorphism of the surface with the periods `ψ` is `ψ`. -/
theorem periodHom_surfaceOfPeriods
    (ψ : FirstHomology F.surface.carrier →ₗ[ℤ] ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (surfaceOfPeriods r F b hb ψ).periodHom = ψ ∘ₗ (complHomology r F.surface).toLinearMap :=
  (exists_kronecker_forget_eq r F b hb ψ).choose_spec

/-- The values of the class of the surface with the periods `ψ` on the non-zero homology classes are
not rational exactly when those of `ψ` are not. -/
theorem forall_periodHom_ne_iff
    (ψ : FirstHomology F.surface.carrier →ₗ[ℤ] ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (∀ x, x ≠ 0 → ∀ q : ℚ, (surfaceOfPeriods r F b hb ψ).periodHom x ≠
        ((q : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ↔ ∀ x, x ≠ 0 → ∀ q : ℚ,
      ψ x ≠ ((q : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  have h : ∀ x, (surfaceOfPeriods r F b hb ψ).periodHom x = ψ (complHomology r F.surface x) :=
    fun x => LinearMap.congr_fun (periodHom_surfaceOfPeriods r F b hb ψ) x
  constructor
  · intro hS x hx q hq
    refine hS ((complHomology r F.surface).symm x)
      ((complHomology r F.surface).symm.map_ne_zero_iff.2 hx) q ((h _).trans ?_)
    exact (congrArg ψ ((complHomology r F.surface).apply_symm_apply x)).trans hq
  · intro hψ x hx q hq
    exact hψ _ ((complHomology r F.surface).map_ne_zero_iff.2 hx) q ((h x).symm.trans hq)

variable {ι : Type*} [Fintype ι] (e : Module.Basis ι ℤ (FirstHomology F.surface.carrier))

/-- The homomorphism to `ℂ / 2ℤ` with the complex periods `α` on a basis. -/
def periods (α : ι → ℂ) :
    FirstHomology F.surface.carrier →ₗ[ℤ] ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  e.constr ℤ fun i => (α i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- For complex periods `α` on a basis of the homology, no value on a non-zero homology class is
rational exactly when no non-trivial integral combination of the periods is rational. -/
theorem forall_periodHom_surfaceOfPeriods_ne_iff (α : ι → ℂ) :
    (∀ x, x ≠ 0 → ∀ q : ℚ, (surfaceOfPeriods r F b hb (periods F e α)).periodHom x ≠
        ((q : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ↔
      ∀ c : ι → ℤ, c ≠ 0 → ∀ q : ℚ, ∑ i, (c i : ℂ) * α i ≠ q := by
  have hval : ∀ c : ι → ℤ, periods F e α (e.equivFun.symm c) =
      ((∑ i, (c i : ℂ) * α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := fun c => by
    rw [periods, Module.Basis.constr_apply_fintype, LinearEquiv.apply_symm_apply,
      ← QuotientAddGroup.mk'_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QuotientAddGroup.mk'_apply, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul]
  rw [forall_periodHom_ne_iff]
  constructor
  · intro h c hc q hq
    exact h (e.equivFun.symm c) (e.equivFun.symm.map_ne_zero_iff.2 hc) q (by rw [hval, hq])
  · intro h x hx q hq
    obtain ⟨c, rfl⟩ := e.equivFun.symm.surjective x
    rw [hval, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
    obtain ⟨k, hk⟩ := hq
    refine h c (e.equivFun.symm.map_ne_zero_iff.1 hx) (q - 2 * k) ?_
    rw [zsmul_eq_mul] at hk
    push_cast
    linear_combination hk

/-- The families of complex numbers without a rational non-trivial integral combination are
dense. -/
theorem dense_setOf_forall_sum_ne :
    Dense {α : ι → ℂ | ∀ c : ι → ℤ, c ≠ 0 → ∀ q : ℚ, ∑ i, (c i : ℂ) * α i ≠ q} := by
  have hset : {α : ι → ℂ | ∀ c : ι → ℤ, c ≠ 0 → ∀ q : ℚ, ∑ i, (c i : ℂ) * α i ≠ q} =
      ⋂ i : {c : ι → ℤ // c ≠ 0} × ℚ, {α : ι → ℂ | ∑ j, (i.1.1 j : ℂ) * α j ≠ i.2} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Prod.forall, Subtype.forall]
  rw [hset]
  refine dense_iInter_of_isOpen (fun i => isOpen_ne_fun (by fun_prop) continuous_const) ?_
  rintro ⟨⟨c, hc⟩, q⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  let f : (ι → ℂ) →L[ℂ] ℂ := ∑ j, (c j : ℂ) • ContinuousLinearMap.proj j
  have hf : ∀ α, f α = ∑ j, (c j : ℂ) * α j := fun α => by simp [f]
  have hsurj : Function.Surjective f := by
    classical
    refine fun z => ⟨Pi.single i ((c i : ℂ)⁻¹ * z), ?_⟩
    rw [hf, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
      (fun h => (h (Finset.mem_univ i)).elim), Pi.single_eq_same,
      mul_inv_cancel_left₀ (by exact_mod_cast hi)]
  have := (dense_compl_singleton (q : ℂ)).preimage (f.isOpenMap hsurj)
  refine this.mono fun α hα => ?_
  rw [Set.mem_ofPred_eq, ← hf]
  exact hα

end Checks.CGPState
