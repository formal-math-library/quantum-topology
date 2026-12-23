import Canon.Lemmas.CliffordAlgebra.OrderedProducts
import Canon.Lemmas.CliffordAlgebra.Supercentre
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Graded ideals of a Clifford algebra

## Main results

* `CliffordAlgebra.span_orderedProd`: a Clifford algebra is spanned by the products of different
  elements of a basis in increasing order.
* `CliffordAlgebra.eq_bot_or_eq_top`: the Clifford algebra of a nondegenerate quadratic form over a
  field has no graded ideals except zero and the whole algebra.
-/

namespace CliffordAlgebra

/-- The Clifford algebra is spanned by the products of different elements of a basis in increasing
order. -/
theorem span_orderedProd {R V κ : Type*} [CommRing R] [AddCommGroup V] [Module R V] [LinearOrder κ]
    (Q : QuadraticForm R V) (b : Module.Basis κ R V) :
    Submodule.span R (Set.range fun s : Finset κ =>
      orderedProd (fun i => LinearMap.mulLeft R (ι Q (b i))) s 1) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨∅, by simp⟩)
  | add x y hx hy => exact add_mem hx hy
  | ι_mul x v hx =>
    rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    refine Submodule.smul_mem _ _ ((Submodule.map_span_le (LinearMap.mulLeft R (ι Q (b i))) _ _).2
      ?_ (Submodule.mem_map_of_mem hx))
    rintro _ ⟨s, rfl⟩
    refine Submodule.span_mono (Set.image_subset_range _ _) (map_mem_span_orderedProd
      (fun i j => ⟨QuadraticMap.polar Q (b i) (b j), LinearMap.ext fun y => ?_⟩)
      (fun i => ⟨Q (b i), LinearMap.ext fun y => ?_⟩) _ s i)
    · simp [← mul_assoc, ← add_mul, ι_mul_ι_add_swap, Algebra.smul_def]
    · simp [← mul_assoc, ι_sq_scalar, Algebra.smul_def]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Finitely many linearly independent vectors have dual vectors for a nondegenerate bilinear
form. -/
theorem exists_dual_vectors {B : LinearMap.BilinForm K V} (hB : B.SeparatingRight) {κ : Type*}
    [DecidableEq κ] {b : κ → V} (hb : LinearIndependent K b) (J : Finset κ) :
    ∃ f : κ → V, ∀ i, ∀ j ∈ J, B (f i) (b j) = if i = j then 1 else 0 := by
  have h : Function.Surjective (LinearMap.pi fun j : J => B.flip (b j)) := by
    refine LinearMap.dualMap_injective_iff.1 ((injective_iff_map_eq_zero _).2 fun g hg => ?_)
    have hs : ∑ j : J, g (Pi.single j 1) • b j = 0 := hB _ fun y => by
      refine Eq.trans ?_ (LinearMap.congr_fun hg y)
      rw [map_sum, LinearMap.dualMap_apply, ← Finset.univ_sum_single (LinearMap.pi _ y), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul,
        mul_one]
      rfl
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    exact Fintype.linearIndependent_iff.1 (hb.comp _ Subtype.val_injective) _ hs j
  choose f hf using fun i : κ => h fun j : J => if i = j then 1 else 0
  exact ⟨f, fun i j hj => congrFun (hf i) ⟨j, hj⟩⟩

/-- The Clifford algebra of a nondegenerate quadratic form over a field has no graded ideals except
zero and the whole algebra. -/
theorem eq_bot_or_eq_top {Q : QuadraticForm K V} (hQ : Q.polarBilin.SeparatingRight)
    {I : TwoSidedIdeal (CliffordAlgebra Q)} (hI : ∀ x ∈ I, involute x ∈ I) : I = ⊥ ∨ I = ⊤ := by
  classical
  refine or_iff_not_imp_right.2 fun h1 => eq_bot_iff.2 fun x hx => ?_
  rw [← I.one_mem_iff] at h1
  let b := Module.Basis.ofVectorSpace K V
  let := linearOrderOfSTO (WellOrderingRel (α := Module.Basis.ofVectorSpaceIndex K V))
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    ((span_orderedProd Q b).ge (Submodule.mem_top (x := x)))
  obtain ⟨f, hf⟩ := exists_dual_vectors hQ b.linearIndependent (c.support.sup id)
  have hc {s} (hs : s ∈ c.support) : s ⊆ c.support.sup id := Finset.le_sup (f := id) hs
  have h0 {s} (hs : s ∈ c.support) : c s = 0 := by
    refine eq_zero_of_sum_orderedProd_mem (p := I.asIdeal.restrictScalars K) (c := c) (x := 1)
      (E := fun i => LinearMap.mulLeft K (ι Q (b i)))
      (D := fun i => contractLeft (Q.polarBilin (f i))) (fun i _ j hj => LinearMap.ext fun y => ?_)
      (fun i _ y hy => ?_) (fun i _ => contractLeft_one Q (Q.polarBilin (f i))) (fun r hr => ?_) ?_
      (hc hs)
    · rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
        LinearMap.mulLeft_apply, contractLeft_ι_mul, sub_add_cancel, hf i j hj]
      split_ifs <;> simp
    · rw [← ι_mul_sub_involute_mul_ι]
      exact I.sub_mem (I.mul_mem_left _ _ hy) (I.mul_mem_right _ _ (hI y hy))
    · by_contra h0
      refine h1 ?_
      have := I.mul_mem_left (r⁻¹ • 1) _ hr
      rwa [smul_mul_smul_comm, inv_mul_cancel₀ h0, one_smul, mul_one] at this
    · rwa [Finsupp.sum, Finset.sum_subset (fun s hs => Finset.mem_powerset.2 (hc hs)) fun s _ hs =>
        by rw [Finsupp.notMem_support_iff.1 hs, zero_smul]] at hx
  refine (TwoSidedIdeal.mem_bot _).2 (Finset.sum_eq_zero fun s hs => ?_)
  dsimp only
  rw [h0 hs, zero_smul]

end CliffordAlgebra
