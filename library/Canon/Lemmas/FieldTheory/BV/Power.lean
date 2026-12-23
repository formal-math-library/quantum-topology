/-
Smooth maps into and out of the powers of a manifold.
-/
import Canon.FieldTheory.BV.Fields
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Smooth maps of powers of a manifold

A map into `M^k` is smooth exactly when its components are.  So the projections, the permutations
of the factors and the maps that append points are smooth, and finite sets inside an open set of
`M` give symmetric cut-off functions on `M^k`.

## Main results

* `BVTheory.contMDiffAt_pow_iff`, `BVTheory.contMDiff_pow_apply`
* `BVTheory.exists_bump_eq_one`: a cut-off function equal to one near a finite set.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {r : WithTop ℕ∞}

/-- A map into the power `M^k` is smooth at a point exactly when every component is. -/
theorem contMDiffAt_pow_iff {k : ℕ} {f : X → Fin k → M} {x : X} :
    ContMDiffAt IX (powModel n k) r f x ↔
      ∀ i, ContMDiffAt IX (𝓡 n) r (fun y => f y i) x := by
  have e : (extChartAt (powModel n k) (f x) ∘ f) =
      fun y i => extChartAt (𝓡 n) (f x i) (f y i) := rfl
  rw [contMDiffAt_iff_target, e, contMDiffAt_pi_space, continuousAt_pi]
  constructor
  · rintro ⟨hc, hd⟩ i
    exact contMDiffAt_iff_target.2 ⟨hc i, hd i⟩
  · intro h
    exact ⟨fun i => (h i).continuousAt, fun i => (contMDiffAt_iff_target.1 (h i)).2⟩

/-- A map into the power `M^k` is smooth exactly when every component is. -/
theorem contMDiff_pow_iff {k : ℕ} {f : X → Fin k → M} :
    ContMDiff IX (powModel n k) r f ↔ ∀ i, ContMDiff IX (𝓡 n) r fun y => f y i :=
  ⟨fun h i x => contMDiffAt_pow_iff.1 (h x) i, fun h x => contMDiffAt_pow_iff.2 fun i => h i x⟩

/-- The projections of the power `M^k` are smooth. -/
theorem contMDiff_pow_apply {k : ℕ} (i : Fin k) :
    ContMDiff (powModel n k) (𝓡 n) r fun x : Fin k → M => x i :=
  contMDiff_pow_iff.1 contMDiff_id i

/-- Reordering, repeating or dropping factors is smooth. -/
theorem contMDiff_pow_comp {k l : ℕ} (g : Fin l → Fin k) :
    ContMDiff (powModel n k) (powModel n l) r fun x : Fin k → M => x ∘ g :=
  contMDiff_pow_iff.2 fun i => contMDiff_pow_apply (g i)

/-- Functions that are each equal to one near a point of a finite family are turned into
functions with sum one near all the points, each supported where the given one is and with every
symmetry that all the given ones share. -/
theorem exists_telescope {ι : Type*} (t : Finset ι) (χ : ι → X → ℝ)
    (hχ : ∀ i ∈ t, ContMDiff IX 𝓘(ℝ, ℝ) ∞ (χ i)) :
    ∃ ψ : ι → X → ℝ, (∀ i ∈ t, ContMDiff IX 𝓘(ℝ, ℝ) ∞ (ψ i) ∧ tsupport (ψ i) ⊆ tsupport (χ i)) ∧
      (∀ x, ∑ i ∈ t, ψ i x = 1 - ∏ i ∈ t, (1 - χ i x)) ∧
      ∀ τ : X → X, (∀ i ∈ t, ∀ x, χ i (τ x) = χ i x) → ∀ i ∈ t, ∀ x, ψ i (τ x) = ψ i x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨χ, by simp, by simp, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨ψ, h1, h2, h3⟩ := ih fun i hi => hχ i (Finset.mem_insert_of_mem hi)
    refine ⟨Function.update ψ a fun x => χ a x * ∏ i ∈ t, (1 - χ i x), ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · rw [Function.update_self]
        exact ⟨(hχ i hi).mul (contMDiff_finsetProd fun j hj =>
          (contMDiff_const (c := (1 : ℝ))).sub (hχ j (Finset.mem_insert_of_mem hj))),
          tsupport_mul_subset_left⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' ha)]
        exact h1 i hi'
    · intro x
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Function.update_self,
        Finset.sum_congr rfl fun i hi => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)], h2]
      ring
    · intro τ hτ i hi x
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · simp only [Function.update_self, hτ i hi]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [hτ j (Finset.mem_insert_of_mem hj)]
      · simp only [Function.update_of_ne (ne_of_mem_of_not_mem hi' ha)]
        exact h3 τ (fun j hj => hτ j (Finset.mem_insert_of_mem hj)) i hi' x

/-- Functions equal to one near each point of a compact set give finitely many functions with sum
one near the set, each supported where one of the given ones is and with their common symmetries. -/
theorem exists_cutoffs {K : Set X} (hK : IsCompact K) (χ : X → X → ℝ)
    (hχ : ∀ p ∈ K, ContMDiff IX 𝓘(ℝ, ℝ) ∞ (χ p)) (h1 : ∀ p ∈ K, χ p =ᶠ[𝓝 p] 1) :
    ∃ (t : Finset X) (ψ : X → X → ℝ), ↑t ⊆ K ∧
      (∀ p ∈ t, ContMDiff IX 𝓘(ℝ, ℝ) ∞ (ψ p) ∧ tsupport (ψ p) ⊆ tsupport (χ p) ∧
        ∀ τ : X → X, (∀ q ∈ K, ∀ x, χ q (τ x) = χ q x) → ∀ x, ψ p (τ x) = ψ p x) ∧
      ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, ∑ p ∈ t, ψ p x = 1 := by
  classical
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun p => interior {x | χ p x = 1})
    fun p hp => interior_mem_nhds.2 (h1 p hp)
  obtain ⟨ψ, hψ, hsum, hsymm⟩ := exists_telescope t χ fun p hp => hχ p (htK p hp)
  refine ⟨t, ψ, htK, fun p hp => ⟨(hψ p hp).1, (hψ p hp).2,
    fun τ hτ => hsymm τ (fun q hq => hτ q (htK q hq)) p hp⟩,
    ⋃ p ∈ t, interior {x | χ p x = 1}, isOpen_biUnion fun _ _ => isOpen_interior, hcov,
    fun x hx => ?_⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
  rw [hsum, Finset.prod_eq_zero hp (sub_eq_zero.2 (interior_subset hxp).symm), sub_zero]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- For a finite subset of an open set there is a smooth function with values in `[0, 1]`, with
compact support inside the open set, equal to one near the finite set. -/
theorem exists_bump_eq_one {W : Set M} (hW : IsOpen W) {s : Set M} (hs : s.Finite)
    (hsW : s ⊆ W) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ W ∧
      ∀ x ∈ s, χ =ᶠ[𝓝 x] 1 := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ => 0, contMDiff_const, by simp, by simp, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨χ, hχ, hc, hsub, h1⟩ := ih ((subset_insert a s).trans hsW)
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) a).mem_iff.1
      (hW.mem_nhds (hsW (mem_insert a s)))
    -- `1 - (1 - χ) (1 - f)`
    refine ⟨fun x => χ x + f x * (1 - χ x),
      hχ.add (f.contMDiff.mul (contMDiff_const.sub hχ)), ?_, ?_, ?_⟩
    all_goals
      have hts : tsupport (fun x => χ x + f x * (1 - χ x)) ⊆ tsupport χ ∪ tsupport f := by
        refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
        by_contra h
        rw [mem_union, not_or] at h
        simp [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2] at hx
    · exact (hc.union f.hasCompactSupport).of_isClosed_subset (isClosed_tsupport _) hts
    · exact hts.trans (union_subset hsub hf)
    · intro x hx
      rcases hx with rfl | hx
      · filter_upwards [f.eventuallyEq_one] with y hy
        simp [hy]
      · filter_upwards [h1 x hx] with y hy
        simp [hy]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A product of functions of the single points, each equal to one near the point of a tuple, is
a cut-off function on the power; its support is the product of the supports. -/
theorem prod_bump {k : ℕ} {x : Fin k → M} (χ : Fin k → M → ℝ)
    (hχ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (χ i)) (h1 : ∀ i, χ i =ᶠ[𝓝 (x i)] 1) :
    ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ (fun y : Fin k → M => ∏ i, χ i (y i)) ∧
      (fun y : Fin k → M => ∏ i, χ i (y i)) =ᶠ[𝓝 x] 1 ∧
      tsupport (fun y : Fin k → M => ∏ i, χ i (y i)) ⊆ univ.pi fun i => tsupport (χ i) := by
  refine ⟨contMDiff_finsetProd fun i _ => (hχ i).comp (contMDiff_pow_apply i), ?_, ?_⟩
  · filter_upwards [Filter.eventually_all.2 fun i =>
      (continuous_apply i).continuousAt.eventually (h1 i)] with y hy
    exact Finset.prod_eq_one fun i _ => hy i
  · refine closure_minimal (fun y hy i _ => ?_)
      (isClosed_set_pi fun i _ => isClosed_tsupport (χ i))
    exact subset_closure fun h => hy (Finset.prod_eq_zero (Finset.mem_univ i) h)

/-- Near every point of an open set of `M^k` there is a smooth cut-off function equal to one near
the point, with compact support inside the open set. -/
theorem exists_pow_bump {k : ℕ} {W : Set (Fin k → M)} (hW : IsOpen W) {x : Fin k → M}
    (hx : x ∈ W) :
    ∃ χ : (Fin k → M) → ℝ, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ ∧ IsCompact (tsupport χ) ∧
      tsupport χ ⊆ W ∧ χ =ᶠ[𝓝 x] 1 := by
  obtain ⟨V, hV, hVW⟩ := isOpen_pi_iff'.1 hW x hx
  choose χ hχ hc hsub h1 using fun i => exists_bump_eq_one (n := n) (hV i).1 (finite_singleton (x i))
    (singleton_subset_iff.2 (hV i).2)
  obtain ⟨hs, he, ht⟩ := prod_bump χ hχ fun i => h1 i _ rfl
  exact ⟨_, hs, (isCompact_univ_pi hc).of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans ((pi_mono fun i _ => hsub i).trans hVW), he⟩

/-- A compact subset of an open set of `M^k` has a smooth cut-off function equal to one near it,
with compact support inside the open set. -/
theorem exists_pow_cutoff {k : ℕ} {K W : Set (Fin k → M)} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) :
    ∃ χ : (Fin k → M) → ℝ, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ ∧ IsCompact (tsupport χ) ∧
      tsupport χ ⊆ W ∧ ∀ x ∈ K, χ =ᶠ[𝓝 x] 1 := by
  choose! χ hχ hc hsub h1 using fun x (hx : x ∈ K) => exists_pow_bump (n := n) hW (hKW hx)
  obtain ⟨t, ψ, ht, hψ, O, hO, hKO, hsum⟩ := exists_cutoffs hK χ hχ h1
  have hts : tsupport (fun x => ∑ p ∈ t, ψ p x) ⊆ ⋃ p ∈ t, tsupport (χ p) :=
    closure_minimal (fun y hy => by
      obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      exact mem_biUnion hp ((hψ p hp).2.1 (subset_tsupport _ hne)))
      (isClosed_biUnion_finset fun p _ => isClosed_tsupport _)
  exact ⟨fun x => ∑ p ∈ t, ψ p x, contMDiff_finsetSum fun p hp => (hψ p hp).1,
    (t.isCompact_biUnion fun p hp => hc p (ht hp)).of_isClosed_subset (isClosed_tsupport _) hts,
    hts.trans (iUnion₂_subset fun p hp => hsub p (ht hp)),
    fun x hx => Filter.eventually_of_mem (hO.mem_nhds (hKO hx)) hsum⟩

end BVTheory
