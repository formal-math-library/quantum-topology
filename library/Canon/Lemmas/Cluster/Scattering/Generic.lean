import Canon.Cluster.Scattering.Consistent
import Canon.Lemmas.Cluster.PolyhedralCone
import Canon.Lemmas.Cluster.PathOrdered
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.LinearCombination

/-!
# Generic points and generic paths for scattering diagrams

A point is generic on an integer covector `n` when it lies on the hyperplane of `n` and every
integer covector that vanishes at it is a rational multiple of `n`; for `n = 0` it lies on no
rational hyperplane. Such points avoid the singular locus of every scattering diagram, lines of
integer direction through them meet rational hyperplanes transversally in generic points, and
they are dense in their hyperplane. Two points generic on the same hyperplane are joined by two
quadratic paths with the same end points, each of which crosses this hyperplane once, at its
point, and meets every rational hyperplane transversally in a generic point.

## Main statements

* `Cluster.IsGenericOn.notMem_singularLocus`;
* `Cluster.IsGenericOn.add_smul`;
* `Cluster.exists_isGenericOn_nhds`;
* `Cluster.exists_isGenericPath_pair`;
* `Cluster.IsGenericPath.isAdmissiblePath`.
-/

open scoped ContDiff

namespace Cluster

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The value of an integer covector is additive in the point. -/
theorem intPairing_add_right (c : ι → ℤ) (x y : ι → ℝ) :
    intPairing c (x + y) = intPairing c x + intPairing c y :=
  dotProduct_add _ _ _

/-- The value of an integer covector is homogeneous in the point. -/
theorem intPairing_smul_right (c : ι → ℤ) (t : ℝ) (x : ι → ℝ) :
    intPairing c (t • x) = t * intPairing c x :=
  dotProduct_smul _ _ _

/-- The value of an integer covector at an integer point. -/
theorem intPairing_intCast (c a : ι → ℤ) : intPairing c (fun i => (a i : ℝ)) = (c ⬝ᵥ a : ℤ) := by
  simp [intPairing, dotProduct]

/-- The zero covector vanishes everywhere. -/
theorem intPairing_zero_left (x : ι → ℝ) : intPairing (0 : ι → ℤ) x = 0 := by
  simp [intPairing, dotProduct]

/-- The value of a multiple of an integer covector. -/
theorem intPairing_zsmul_left (a : ℤ) (c : ι → ℤ) (x : ι → ℝ) :
    intPairing (a • c) x = a * intPairing c x := by
  simp [intPairing, dotProduct, Finset.mul_sum, mul_assoc]

/-- The value of an integer covector depends continuously on the point. -/
theorem continuous_intPairing (c : ι → ℤ) : Continuous (intPairing c) := by
  unfold intPairing dotProduct
  fun_prop

omit [Fintype ι] in
/-- A non-zero degree is a positive multiple of a primitive degree below it. -/
theorem exists_eq_nsmul_primitive {ex : Finset ι} {k : ex →₀ ℕ} (hk : k ≠ 0) :
    ∃ (g : ℕ) (n : ex →₀ ℕ), 0 < g ∧ Finset.univ.gcd n = 1 ∧ k = g • n ∧ n ≤ k := by
  classical
  have hne : (Finset.univ : Finset ex).Nonempty := by
    by_contra h
    refine hk (Finsupp.ext fun j => absurd ⟨j, Finset.mem_univ j⟩ h)
  obtain ⟨g, hg, hgcd⟩ := Finset.extract_gcd (fun j => k j) hne
  have hn : Finset.univ.gcd (Finsupp.equivFunOnFinite.symm g) = 1 := by
    simpa using hgcd
  refine ⟨Finset.univ.gcd fun j => k j, Finsupp.equivFunOnFinite.symm g, ?_, hn, ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun h => hk (Finsupp.ext fun j => ?_)
    exact Finset.gcd_eq_zero_iff.1 h j (Finset.mem_univ j)
  · exact Finsupp.ext fun j => by simpa using hg j (Finset.mem_univ j)
  · refine Finsupp.le_def.2 fun j => ?_
    rw [hg j (Finset.mem_univ j)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rcases Nat.eq_zero_or_pos (Finset.univ.gcd fun j => k j) with h | h
    · exact absurd (Finsupp.ext fun j => Finset.gcd_eq_zero_iff.1 h j (Finset.mem_univ j)) hk
    · exact Nat.le_mul_of_pos_left _ h

/-- The point `y` is generic on the covector `n`: it lies on its hyperplane, and every integer
covector that vanishes at `y` is a rational multiple of `n`. For `n = 0` the point lies on no
rational hyperplane. -/
def IsGenericOn (n : ι → ℤ) (y : ι → ℝ) : Prop :=
  intPairing n y = 0 ∧ ∀ c : ι → ℤ, intPairing c y = 0 → ∃ a b : ℤ, a ≠ 0 ∧ a • c = b • n

/-- Only the zero covector vanishes at a point on no rational hyperplane. -/
theorem IsGenericOn.eq_zero {y : ι → ℝ} (h : IsGenericOn 0 y) {c : ι → ℤ}
    (hc : intPairing c y = 0) : c = 0 := by
  obtain ⟨a, b, ha, hab⟩ := h.2 c hc
  rw [smul_zero] at hab
  exact (smul_eq_zero.1 hab).resolve_left ha

/-- A point at which only the zero covector vanishes is generic on the zero covector. -/
theorem isGenericOn_zero {y : ι → ℝ} (h : ∀ c : ι → ℤ, c ≠ 0 → intPairing c y ≠ 0) :
    IsGenericOn 0 y := by
  refine ⟨intPairing_zero_left y, fun c hc => ⟨1, 0, one_ne_zero, ?_⟩⟩
  rw [zero_smul, one_smul]
  by_contra hne
  exact h c hne hc

/-- A non-zero covector that vanishes at a generic point can replace the covector of the
point. -/
theorem IsGenericOn.of_intPairing_eq_zero {n : ι → ℤ} {y : ι → ℝ} (h : IsGenericOn n y)
    {c : ι → ℤ} (hc0 : c ≠ 0) (hc : intPairing c y = 0) : IsGenericOn c y := by
  obtain ⟨a, b, ha, hab⟩ := h.2 c hc
  have hb : b ≠ 0 := fun hb => hc0 <| by
    rw [hb, zero_smul] at hab
    exact (smul_eq_zero.1 hab).resolve_left ha
  refine ⟨hc, fun c' hc' => ?_⟩
  obtain ⟨a', b', ha', hab'⟩ := h.2 c' hc'
  refine ⟨a' * b, b' * a, mul_ne_zero ha' hb, ?_⟩
  rw [mul_comm a' b, mul_smul, hab', smul_comm, ← hab, ← mul_smul]

/-- A covector vanishing at a generic point and at a direction transversal to it is zero. -/
theorem IsGenericOn.dotProduct_ne_zero {n : ι → ℤ} {y : ι → ℝ} (h : IsGenericOn n y)
    {a : ι → ℤ} (hna : n = 0 ∨ n ⬝ᵥ a ≠ 0) {c : ι → ℤ} (hc0 : c ≠ 0) {t : ℝ}
    (hc : intPairing c (y + t • fun i => (a i : ℝ)) = 0) : c ⬝ᵥ a ≠ 0 := by
  intro hca
  have hcy : intPairing c y = 0 := by
    rwa [intPairing_add_right, intPairing_smul_right, intPairing_intCast, hca, Int.cast_zero,
      mul_zero, add_zero] at hc
  obtain ⟨p, q, hp, hpq⟩ := h.2 c hcy
  rcases hna with rfl | hna
  · rw [smul_zero] at hpq
    exact hc0 ((smul_eq_zero.1 hpq).resolve_left hp)
  · have hdot := congrArg (fun v => v ⬝ᵥ a) hpq
    simp only [smul_dotProduct, hca, smul_zero] at hdot
    have hq : q = 0 := (smul_eq_zero.1 hdot.symm).resolve_right hna
    rw [hq, zero_smul] at hpq
    exact hc0 ((smul_eq_zero.1 hpq).resolve_left hp)

/-- A line of integer direction through a generic point, transversal to it, meets a rational
hyperplane in a point that is generic on this hyperplane. -/
theorem IsGenericOn.add_smul {n : ι → ℤ} {y : ι → ℝ} (h : IsGenericOn n y)
    {a : ι → ℤ} (hna : n = 0 ∨ n ⬝ᵥ a ≠ 0) {c : ι → ℤ} (hc0 : c ≠ 0) {t : ℝ}
    (hc : intPairing c (y + t • fun i => (a i : ℝ)) = 0) :
    IsGenericOn c (y + t • fun i => (a i : ℝ)) := by
  have hca := h.dotProduct_ne_zero hna hc0 hc
  refine ⟨hc, fun d hd => ⟨c ⬝ᵥ a, d ⬝ᵥ a, hca, ?_⟩⟩
  by_contra hne
  set e : ι → ℤ := (c ⬝ᵥ a) • d - (d ⬝ᵥ a) • c with he
  have he0 : e ≠ 0 := sub_ne_zero.2 hne
  have hea : e ⬝ᵥ a = 0 := by
    simp only [he, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  refine h.dotProduct_ne_zero hna he0 (t := t) ?_ hea
  have hsub : ∀ u v : ι → ℤ, ∀ x, intPairing (u - v) x = intPairing u x - intPairing v x :=
    fun u v x => by simp [intPairing, dotProduct, sub_mul, Finset.sum_sub_distrib]
  rw [he, hsub, intPairing_zsmul_left, intPairing_zsmul_left, hc, hd]
  simp

/-- An affine function of one variable with non-zero slope has at most one zero. -/
theorem countable_setOf_add_mul_eq_zero {A : ℝ} {D : ℝ} (hD : D ≠ 0) :
    {t : ℝ | A + t * D = 0}.Countable := by
  refine Set.Countable.mono (fun t (ht : A + t * D = 0) => ?_) (Set.countable_singleton (-A / D))
  rw [Set.mem_singleton_iff, eq_div_iff hD]
  linarith

/-- A square takes each value at most twice. -/
theorem countable_setOf_sq_eq (K : ℝ) : {s : ℝ | s ^ 2 = K}.Countable := by
  refine Set.Countable.mono (fun s hs => ?_)
    ((Set.countable_singleton (Real.sqrt K)).insert (-Real.sqrt K))
  change s ^ 2 = K at hs
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, ← hs, Real.sqrt_sq_eq_abs]
  rcases abs_cases s with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inr h.symm
  · exact Or.inl (by rw [h, neg_neg])

/-- A countable set of real numbers misses a point of every non-empty open interval. -/
theorem exists_mem_Ioo_notMem {l r : ℝ} (hlr : l < r) {s : Set ℝ} (hs : s.Countable) :
    ∃ t, l < t ∧ t < r ∧ t ∉ s := by
  by_contra! hcon
  exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hlr)
    (hs.mono fun t ht => hcon t ht.1 ht.2)

/-- A point of `ι → ℝ` at which none of countably many non-zero covectors vanishes. -/
theorem exists_forall_dotProduct_ne_zero {C : Set (ι → ℝ)} (hC : C.Countable) :
    ∃ w : ι → ℝ, ∀ c ∈ C, c ≠ 0 → c ⬝ᵥ w ≠ 0 := by
  classical
  let e := Fintype.equivFin ι
  let P : (ι → ℝ) → Polynomial ℝ := fun c => ∑ i, Polynomial.C (c i) * Polynomial.X ^ (e i : ℕ)
  have hP : ∀ c, c ≠ 0 → P c ≠ 0 := by
    intro c hc h0
    refine hc (funext fun i => ?_)
    have h := congrArg (fun p => Polynomial.coeff p (e i : ℕ)) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hj
      rw [if_neg fun he => hj (e.injective (Fin.ext he.symm)), mul_zero]
    · simp
  have hbad : (⋃ c ∈ {c ∈ C | c ≠ 0}, {t : ℝ | (P c).IsRoot t}).Countable :=
    (hC.mono fun c hc => hc.1).biUnion fun c hc =>
      (Polynomial.finite_setOfPred_isRoot (hP c hc.2)).countable
  obtain ⟨t, -, -, ht⟩ := exists_mem_Ioo_notMem zero_lt_one hbad
  refine ⟨fun i => t ^ (e i : ℕ), fun c hc hc0 h0 => ht ?_⟩
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨c, ⟨hc, hc0⟩, ?_⟩
  show Polynomial.eval t (P c) = 0
  rw [← h0]
  simp [P, Polynomial.eval_finsetSum, dotProduct]

omit [Fintype ι] in
/-- Two integer covectors whose real multiples cancel are rational multiples of each other. -/
theorem zsmul_eq_zsmul_of_real {c d : ι → ℤ} {i : ι} {p q : ℝ} (hp : p ≠ 0)
    (h : p • (Int.cast ∘ d : ι → ℝ) = q • (Int.cast ∘ c : ι → ℝ)) : c i • d = d i • c := by
  funext j
  have hj := congrFun h j
  have hi := congrFun h i
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hi hj ⊢
  have key : ((c i * d j : ℤ) : ℝ) = ((d i * c j : ℤ) : ℝ) := by
    push_cast
    refine mul_left_cancel₀ hp ?_
    linear_combination (c i : ℝ) * hj - (c j : ℝ) * hi
  exact_mod_cast key

/-- Generic points are dense in their hyperplane. -/
theorem exists_isGenericOn_nhds (n : ι → ℤ) {y : ι → ℝ} (hy : intPairing n y = 0)
    {U : Set (ι → ℝ)} (hU : U ∈ nhds y) : ∃ z ∈ U, IsGenericOn n z := by
  classical
  set N : ι → ℝ := Int.cast ∘ n with hN
  let p : (ι → ℤ) → ι → ℝ := fun c =>
    (Int.cast ∘ c : ι → ℝ) - ((Int.cast ∘ c : ι → ℝ) ⬝ᵥ N / N ⬝ᵥ N) • N
  obtain ⟨w, hw⟩ := exists_forall_dotProduct_ne_zero (Set.countable_range p)
  set u : ι → ℝ := w - (N ⬝ᵥ w / N ⬝ᵥ N) • N with hu
  have hnu : intPairing n u = 0 := by
    change N ⬝ᵥ u = 0
    rw [hu, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    by_cases h0 : N ⬝ᵥ N = 0
    · rw [dotProduct_self_eq_zero.1 h0]
      simp
    · field_simp
      ring
  have hcu : ∀ c : ι → ℤ, (¬ ∃ a b : ℤ, a ≠ 0 ∧ a • c = b • n) → intPairing c u ≠ 0 := by
    intro c hc h0
    refine hw (p c) ⟨c, rfl⟩ (fun hp => hc ?_) ?_
    · by_cases hn : n = 0
      · refine ⟨1, 0, one_ne_zero, funext fun i => ?_⟩
        have := congrFun hp i
        simpa [p, hN, hn] using this
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      refine ⟨n i, c i, hi, zsmul_eq_zsmul_of_real (p := 1)
        (q := (Int.cast ∘ c : ι → ℝ) ⬝ᵥ N / N ⬝ᵥ N) one_ne_zero ?_⟩
      rw [one_smul]
      exact sub_eq_zero.1 hp
    · rw [← h0]
      change _ = (Int.cast ∘ c : ι → ℝ) ⬝ᵥ u
      simp only [p, hu, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring
  have hbad : (⋃ c ∈ {c : ι → ℤ | ¬ ∃ a b : ℤ, a ≠ 0 ∧ a • c = b • n},
      {ε : ℝ | intPairing c y + ε * intPairing c u = 0}).Countable :=
    (Set.to_countable _).biUnion fun c hc => countable_setOf_add_mul_eq_zero (hcu c hc)
  have hlim : Filter.Tendsto (fun ε : ℝ => y + ε • u) (nhds 0) (nhds y) := by
    have hcont : Continuous fun ε : ℝ => y + ε • u := by fun_prop
    simpa using hcont.tendsto 0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hlim hU)
  obtain ⟨ε, hε1, hε2, hε⟩ := exists_mem_Ioo_notMem hδ hbad
  refine ⟨y + ε • u, hball ?_, ?_, fun c hc => ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε1]
    exact hε2
  · rw [intPairing_add_right, intPairing_smul_right, hy, hnu, mul_zero, add_zero]
  · by_contra hcon
    refine hε (Set.mem_iUnion₂.2 ⟨c, hcon, ?_⟩)
    rwa [Set.mem_ofPred_eq, ← intPairing_smul_right, ← intPairing_add_right]

/-- Far along a line in its hyperplane there are points that are as generic as the first. -/
theorem IsGenericOn.exists_add_smul_ge {n : ι → ℤ} {y : ι → ℝ} (h : IsGenericOn n y)
    {u : ι → ℝ} (hu : intPairing n u = 0) (T₀ : ℝ) :
    ∃ T, T₀ ≤ T ∧ IsGenericOn n (y + T • u) := by
  have hbad : (⋃ c ∈ {c : ι → ℤ | intPairing c u ≠ 0},
      {T : ℝ | intPairing c y + T * intPairing c u = 0}).Countable :=
    (Set.to_countable _).biUnion fun c hc => countable_setOf_add_mul_eq_zero hc
  obtain ⟨T, hT1, -, hT⟩ := exists_mem_Ioo_notMem (lt_add_one T₀) hbad
  refine ⟨T, hT1.le, ?_, fun c hc => ?_⟩
  · rw [intPairing_add_right, intPairing_smul_right, h.1, hu, mul_zero, add_zero]
  · rw [intPairing_add_right, intPairing_smul_right] at hc
    by_cases hcu : intPairing c u = 0
    · rw [hcu, mul_zero, add_zero] at hc
      exact h.2 c hc
    · exact absurd (Set.mem_iUnion₂.2 ⟨c, hcu, hc⟩) hT

/-! ### Walls at generic points -/

variable {ex : Finset ι}

omit [Fintype ι] in
/-- The covector of a multiple. -/
theorem wallNormal_nsmul (j : ℕ) (n : ex →₀ ℕ) : wallNormal (j • n) = (j : ℤ) • wallNormal n := by
  funext i
  by_cases hi : i ∈ ex
  · have h1 := wallNormal_coe (j • n) ⟨i, hi⟩
    have h2 := wallNormal_coe n ⟨i, hi⟩
    simp only at h1 h2
    simp [h1, h2]
  · simp [wallNormal_of_notMem _ hi]

omit [Fintype ι] in
/-- A vector of `N` is determined by its covector. -/
theorem wallNormal_injective : Function.Injective (wallNormal : (ex →₀ ℕ) → ι → ℤ) :=
  fun n n' h => Finsupp.ext fun j => by
    have := congrFun h j
    rwa [wallNormal_coe, wallNormal_coe, Nat.cast_inj] at this

omit [Fintype ι] in
/-- The covector of a non-zero vector is not zero. -/
theorem wallNormal_ne_zero {n : ex →₀ ℕ} (hn : n ≠ 0) : wallNormal n ≠ 0 := fun h => hn <|
  wallNormal_injective <| h.trans <| funext fun i => by
    by_cases hi : i ∈ ex
    · have h1 := wallNormal_coe (0 : ex →₀ ℕ) ⟨i, hi⟩
      simp only at h1
      simp [h1]
    · simp [wallNormal_of_notMem _ hi]

omit [Fintype ι] in
/-- A unit vector is primitive. -/
theorem gcd_single_one (i : ex) : Finset.univ.gcd (Finsupp.single i 1 : ex →₀ ℕ) = 1 :=
  Nat.eq_one_of_dvd_one (by
    have h := Finset.gcd_dvd (f := ((Finsupp.single i 1 : ex →₀ ℕ) : ex → ℕ)) (Finset.mem_univ i)
    rwa [Finsupp.single_eq_same] at h)

omit [Fintype ι] in
/-- Primitive vectors of `N⁺` with proportional covectors are equal. -/
theorem eq_of_zsmul_wallNormal {n n' : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    (hn' : Finset.univ.gcd n' = 1) {a b : ℤ} (ha : a ≠ 0)
    (h : a • wallNormal n' = b • wallNormal n) : n' = n := by
  have key : ∀ j : ex, a.natAbs * n' j = b.natAbs * n j := fun j => by
    have := congrArg Int.natAbs (congrFun h j)
    simpa [Pi.smul_apply, wallNormal_coe, Int.natAbs_mul] using this
  have hg : (Finset.univ.gcd fun j => a.natAbs * n' j) =
      Finset.univ.gcd fun j => b.natAbs * n j := congrArg _ (funext key)
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left, hn, hn', normalize_eq, normalize_eq, mul_one,
    mul_one] at hg
  refine Finsupp.ext fun j => mul_left_cancel₀ (Int.natAbs_ne_zero.2 ha) ?_
  rw [key j, hg]

/-- A generic point lies on the hyperplane of one primitive vector of `N⁺` at most. -/
theorem IsGenericOn.normal_eq {n n' : ex →₀ ℕ} {y : ι → ℝ}
    (h : IsGenericOn (wallNormal n) y) (hn : Finset.univ.gcd n = 1)
    (hn' : Finset.univ.gcd n' = 1) (hy : intPairing (wallNormal n') y = 0) : n' = n := by
  obtain ⟨a, b, ha, hab⟩ := h.2 _ hy
  exact eq_of_zsmul_wallNormal hn hn' ha hab

variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- A wall lies in the hyperplane of its normal. -/
theorem Wall.intPairing_eq_zero (W : Wall B k) {x : ι → ℝ} (hx : x ∈ W.support) :
    intPairing (wallNormal W.normal) x = 0 := by
  obtain ⟨S, hS⟩ := W.support_polyhedral
  rw [hS] at hx
  exact hx.1

/-- A wall is closed. -/
theorem Wall.isClosed_support' (W : Wall B k) : IsClosed W.support := by
  obtain ⟨S, hS⟩ := W.support_polyhedral
  rw [hS]
  exact (isClosed_eq (continuous_intPairing _) continuous_const).inter
    (isClosed_biInter fun a _ => isClosed_Ici.preimage (continuous_intPairing a))

/-- A wall contains the origin. -/
theorem Wall.zero_mem_support' (W : Wall B k) : (0 : ι → ℝ) ∈ W.support := by
  obtain ⟨S, hS⟩ := W.support_polyhedral
  rw [hS]
  simp [wallHyperplane, intPairing]

/-- The real covector of the normal of a wall is not zero. -/
theorem Wall.cast_wallNormal_ne_zero (W : Wall B k) :
    (Int.cast ∘ wallNormal W.normal : ι → ℝ) ≠ 0 := fun h =>
  wallNormal_ne_zero W.normal_ne_zero' (funext fun i => by simpa using congrFun h i)

/-- A wall spans the hyperplane of its normal. -/
theorem Wall.span_support' (W : Wall B k) :
    Submodule.span ℝ W.support =
      LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W.normal : ι → ℝ)) := by
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 fun y hy => W.intPairing_eq_zero hy) ?_
  have h1 := W.support_dim
  have h2 := finrank_ker_dotProduct W.cast_wallNormal_ne_zero
  omega

/-- A wall is a neighbourhood, in its hyperplane, of each of its points off its relative
boundary. -/
theorem Wall.exists_nhds_of_notMem_intrinsicFrontier (W : Wall B k) {y : ι → ℝ}
    (hy : y ∈ W.support) (hfr : y ∉ intrinsicFrontier ℝ W.support) :
    ∃ U ∈ nhds y, ∀ z ∈ U, intPairing (wallNormal W.normal) z = 0 → z ∈ W.support := by
  rw [mem_intrinsicFrontier_iff_of_zero_mem W.zero_mem_support' W.isClosed_support'] at hfr
  push Not at hfr
  obtain ⟨U, hU, hUs⟩ := hfr hy
  exact ⟨U, hU, fun z hz hz0 => hUs z (W.span_support' ▸ hz0) hz⟩

/-- A wall is a neighbourhood, in its hyperplane, of each of its generic points. -/
theorem Wall.exists_nhds_of_isGenericOn (W : Wall B k) {y : ι → ℝ}
    (h : IsGenericOn (wallNormal W.normal) y) (hy : y ∈ W.support) :
    ∃ U ∈ nhds y, ∀ z ∈ U, intPairing (wallNormal W.normal) z = 0 → z ∈ W.support := by
  classical
  obtain ⟨S, hS⟩ := W.support_polyhedral
  rw [hS] at hy ⊢
  refine ⟨⋂ a ∈ S.filter (fun a => 0 < intPairing a y), {z | 0 < intPairing a z}, ?_, ?_⟩
  · rw [Filter.biInter_finset_mem]
    intro a ha
    exact (isOpen_lt continuous_const (continuous_intPairing a)).mem_nhds (Finset.mem_filter.1 ha).2
  intro z hz hz0
  refine ⟨hz0, Set.mem_iInter₂.2 fun a ha => ?_⟩
  have hya : 0 ≤ intPairing a y := Set.mem_iInter₂.1 hy.2 a ha
  rcases hya.lt_or_eq with hlt | heq
  · exact le_of_lt (a := (0 : ℝ)) (Set.mem_iInter₂.1 hz a (Finset.mem_filter.2 ⟨ha, hlt⟩))
  · obtain ⟨p, q, hp, hpq⟩ := h.2 a heq.symm
    have h1 := congrArg (fun c => intPairing c z) hpq
    simp only [intPairing_zsmul_left, hz0, mul_zero] at h1
    exact ((mul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 hp)).ge

/-- A generic point is not on the relative boundary of a wall. -/
theorem IsGenericOn.notMem_intrinsicFrontier {n : ι → ℤ} {y : ι → ℝ} (h : IsGenericOn n y)
    (W : Wall B k) : y ∉ intrinsicFrontier ℝ W.support := by
  intro hfr
  rw [mem_intrinsicFrontier_iff_of_zero_mem W.zero_mem_support' W.isClosed_support'] at hfr
  obtain ⟨hy, hfr⟩ := hfr
  obtain ⟨U, hU, hUs⟩ := W.exists_nhds_of_isGenericOn
    (h.of_intPairing_eq_zero (wallNormal_ne_zero W.normal_ne_zero') (W.intPairing_eq_zero hy)) hy
  obtain ⟨z, hz, hzU, hzs⟩ := hfr U hU
  rw [W.span_support'] at hz
  exact hzs (hUs z hzU hz)

/-- The walls through a generic point have the same normal. -/
theorem IsGenericOn.wall_normal_eq {n : ι → ℤ} {y : ι → ℝ} (h : IsGenericOn n y)
    {W W' : Wall B k} (hW : y ∈ W.support) (hW' : y ∈ W'.support) : W'.normal = W.normal :=
  (h.of_intPairing_eq_zero (wallNormal_ne_zero W.normal_ne_zero')
    (W.intPairing_eq_zero hW)).normal_eq W.normal_primitive W'.normal_primitive
    (W'.intPairing_eq_zero hW')

omit [Fintype ι] in
/-- A vector in the span of the points, near an inner point `y`, of the part of a subspace in a
set. -/
theorem mem_span_of_nhds {s : Set (ι → ℝ)} {U : Set (ι → ℝ)} {y : ι → ℝ} (hU : U ∈ nhds y)
    (hys : y ∈ s) {z : ι → ℝ} (h : ∀ ε : ℝ, y + ε • z ∈ U → y + ε • z ∈ s) :
    z ∈ Submodule.span ℝ s := by
  have hlim : Filter.Tendsto (fun ε : ℝ => y + ε • z) (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
    have hcont : Continuous fun ε : ℝ => y + ε • z := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hεpos⟩ :=
    ((hlim.eventually hU).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  have h2 := Submodule.sub_mem _ (Submodule.subset_span (R := ℝ) (h ε hε))
    (Submodule.subset_span (R := ℝ) hys)
  rw [add_sub_cancel_left] at h2
  have h3 := Submodule.smul_mem _ ε⁻¹ h2
  rwa [inv_smul_smul₀ (ne_of_gt (Set.mem_Ioi.1 hεpos))] at h3

/-- Generic points avoid the singular locus of every scattering diagram. -/
theorem IsGenericOn.notMem_singularLocus {n : ι → ℤ} {y : ι → ℝ} (h : IsGenericOn n y)
    (𝔇 : ScatteringDiagram B k) : y ∉ 𝔇.singularLocus := by
  rintro (hy | hy)
  · simp only [Set.mem_iUnion] at hy
    obtain ⟨W, -, hy⟩ := hy
    exact h.notMem_intrinsicFrontier W hy
  · simp only [Set.mem_iUnion] at hy
    obtain ⟨W, -, W', -, ⟨hW, hW'⟩, hdim⟩ := hy
    obtain ⟨U, hU, hUs⟩ := W.exists_nhds_of_notMem_intrinsicFrontier hW
      (h.notMem_intrinsicFrontier W)
    obtain ⟨U', hU', hUs'⟩ := W'.exists_nhds_of_notMem_intrinsicFrontier hW'
      (h.notMem_intrinsicFrontier W')
    have hspan : Submodule.span ℝ (W.support ∩ W'.support) = Submodule.span ℝ W.support := by
      refine le_antisymm (Submodule.span_mono Set.inter_subset_left) fun z hz => ?_
      rw [W.span_support'] at hz
      refine mem_span_of_nhds (Filter.inter_mem hU hU') (show y ∈ _ ∩ _ from ⟨hW, hW'⟩)
        fun ε hε => ?_
      have h0 : intPairing (wallNormal W.normal) (y + ε • z) = 0 := by
        rw [intPairing_add_right, intPairing_smul_right, W.intPairing_eq_zero hW,
          show intPairing (wallNormal W.normal) z = 0 from hz, mul_zero, add_zero]
      exact ⟨hUs _ hε.1 h0, hUs' _ hε.2 (h.wall_normal_eq hW hW' ▸ h0)⟩
    rw [hspan] at hdim
    have := W.support_dim
    omega

/-- A point on no rational hyperplane is on no wall. -/
theorem IsGenericOn.notMem_support {y : ι → ℝ} (h : IsGenericOn 0 y)
    (𝔇 : ScatteringDiagram B k) : y ∉ 𝔇.support := by
  intro hy
  simp only [ScatteringDiagram.support, Set.mem_iUnion] at hy
  obtain ⟨W, -, hW⟩ := hy
  exact wallNormal_ne_zero W.normal_ne_zero' (h.eq_zero (W.intPairing_eq_zero hW))

/-- Off the singular locus the walls through a point have the same normal. -/
theorem ScatteringDiagram.normal_eq_of_notMem {𝔇 : ScatteringDiagram B k} {y : ι → ℝ}
    (h : y ∉ 𝔇.singularLocus) {W W' : Wall B k} (h₁ : W ∈ 𝔇.walls) (h₂ : W' ∈ 𝔇.walls)
    (hW : y ∈ W.support) (hW' : y ∈ W'.support) : W'.normal = W.normal := by
  by_contra hne
  simp only [ScatteringDiagram.singularLocus, Set.mem_union, Set.mem_iUnion, not_or,
    not_exists] at h
  obtain ⟨U, hU, hUs⟩ := W.exists_nhds_of_notMem_intrinsicFrontier hW (h.1 W h₁)
  obtain ⟨U', hU', hUs'⟩ := W'.exists_nhds_of_notMem_intrinsicFrontier hW' (h.1 W' h₂)
  set c : ι → ℝ := Int.cast ∘ wallNormal W.normal
  set c' : ι → ℝ := Int.cast ∘ wallNormal W'.normal
  set H := LinearMap.ker (dotProductBilin ℝ ℝ c)
  set f : H →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ c').comp H.subtype
  have hspan : Submodule.span ℝ (W.support ∩ W'.support) = (LinearMap.ker f).map H.subtype := by
    apply le_antisymm
    · rw [Submodule.span_le]
      exact fun z hz => ⟨⟨z, W.intPairing_eq_zero hz.1⟩, W'.intPairing_eq_zero hz.2, rfl⟩
    · rintro _ ⟨⟨z, hz⟩, hz', rfl⟩
      refine mem_span_of_nhds (Filter.inter_mem hU hU') (show y ∈ _ ∩ _ from ⟨hW, hW'⟩)
        fun ε hε => ⟨hUs _ hε.1 ?_, hUs' _ hε.2 ?_⟩
      · rw [intPairing_add_right, intPairing_smul_right, W.intPairing_eq_zero hW]
        change 0 + ε * intPairing (wallNormal W.normal) z = 0
        rw [show intPairing (wallNormal W.normal) z = 0 from hz, mul_zero, add_zero]
      · rw [intPairing_add_right, intPairing_smul_right, W'.intPairing_eq_zero hW']
        change 0 + ε * intPairing (wallNormal W'.normal) z = 0
        rw [show intPairing (wallNormal W'.normal) z = 0 from hz', mul_zero, add_zero]
  have hf : LinearMap.range f = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective fun h0 => hne ?_)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (wallNormal_ne_zero W.normal_ne_zero')
    have hd : c' = (c' ⬝ᵥ c / c ⬝ᵥ c) • c := by
      set v : ι → ℝ := c' - (c' ⬝ᵥ c / c ⬝ᵥ c) • c with hv
      have hvc : c ⬝ᵥ v = 0 := by
        rw [hv, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm c c',
          div_mul_cancel₀ _ fun hcc => W.cast_wallNormal_ne_zero (dotProduct_self_eq_zero.1 hcc),
          sub_self]
      have hfv : c' ⬝ᵥ v = 0 := LinearMap.congr_fun h0 ⟨v, hvc⟩
      have hvv : v ⬝ᵥ v = 0 := by
        conv_lhs => rw [hv, sub_dotProduct, smul_dotProduct, hfv, hvc, smul_zero, sub_zero]
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 hvv)
    refine eq_of_zsmul_wallNormal W.normal_primitive W'.normal_primitive hi
      (zsmul_eq_zsmul_of_real (p := 1) (q := c' ⬝ᵥ c / c ⬝ᵥ c) one_ne_zero ?_)
    rw [one_smul]
    exact hd
  refine h.2 W h₁ W' h₂ ⟨⟨hW, hW'⟩, ?_⟩
  rw [hspan, Submodule.finrank_map_subtype_eq]
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hf, finrank_top, Module.finrank_self] at h1
  have h2 := finrank_ker_dotProduct W.cast_wallNormal_ne_zero
  change Module.finrank ℝ H + 1 = Fintype.card ι at h2
  omega

/-! ### Generic paths -/

/-- A smooth immersed path whose end points lie on no rational hyperplane and which meets the
rational hyperplanes transversally, in points generic on them. -/
def IsGenericPath (γ : ℝ → ι → ℝ) : Prop :=
  ContDiff ℝ ∞ γ ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ≠ 0) ∧ IsGenericOn 0 (γ 0) ∧
    IsGenericOn 0 (γ 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c : ι → ℤ, c ≠ 0 →
      intPairing c (γ t) = 0 → IsGenericOn c (γ t) ∧ intPairing c (deriv γ t) ≠ 0

/-- A point of a generic path is generic on some covector. -/
theorem IsGenericPath.exists_isGenericOn {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ n : ι → ℤ, IsGenericOn n (γ t) := by
  by_cases h : ∃ c : ι → ℤ, c ≠ 0 ∧ intPairing c (γ t) = 0
  · obtain ⟨c, hc, hct⟩ := h
    exact ⟨c, (hγ.2.2.2.2 t ht c hc hct).1⟩
  · push Not at h
    exact ⟨0, isGenericOn_zero h⟩

/-- A generic path is admissible for every scattering diagram. -/
theorem IsGenericPath.isAdmissiblePath [DecidableEq ι] {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ)
    (𝔇 : ScatteringDiagram B k) : 𝔇.IsAdmissiblePath γ := by
  refine ⟨hγ.1, hγ.2.1, fun t ht => ?_, hγ.2.2.1.notMem_support 𝔇,
    hγ.2.2.2.1.notMem_support 𝔇, fun t ht W _ hW => ?_⟩
  · obtain ⟨n, hn⟩ := hγ.exists_isGenericOn ht
    exact hn.notMem_singularLocus 𝔇
  · exact (hγ.2.2.2.2 t ht _ (wallNormal_ne_zero W.normal_ne_zero') (W.intPairing_eq_zero hW)).2

/-- The quadratic path through `y + u` at the middle time with end points `y ∓ v`. -/
def quadraticPath (y v u : ι → ℝ) (t : ℝ) : ι → ℝ :=
  y + (2 * t - 1) • v + (1 - (2 * t - 1) ^ 2) • u

/-- The velocity of a quadratic path. -/
theorem hasDerivAt_quadraticPath (y v u : ι → ℝ) (t : ℝ) :
    HasDerivAt (quadraticPath y v u) ((2 : ℝ) • v + (-4 * (2 * t - 1)) • u) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) (2 : ℝ) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ => 1 - (2 * s - 1) ^ 2) (-4 * (2 * t - 1)) t := by
    refine ((h1.pow 2).const_sub 1).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  exact ((h1.smul_const v).const_add y).add (h2.smul_const u)

/-- The values of a covector along a quadratic path. -/
theorem intPairing_quadraticPath (c : ι → ℤ) (y v u : ι → ℝ) (t : ℝ) :
    intPairing c (quadraticPath y v u t) = intPairing c y + (2 * t - 1) * intPairing c v +
      (1 - (2 * t - 1) ^ 2) * intPairing c u := by
  rw [quadraticPath, intPairing_add_right, intPairing_add_right, intPairing_smul_right,
    intPairing_smul_right]

/-- Two covectors that both vanish somewhere on a quadratic path, one of which does not vanish
on its bend, leave only countably many scales of its velocity. -/
theorem countable_bad_scales {c a : ι → ℤ} {y w u : ι → ℝ} (hcu : intPairing c u ≠ 0)
    (he : intPairing a u * intPairing c w - intPairing c u * intPairing a w ≠ 0) :
    {s : ℝ | ∃ t, 2 * t - 1 ≠ 0 ∧ intPairing c (quadraticPath y (s • w) u t) = 0 ∧
      intPairing a (quadraticPath y (s • w) u t) = 0}.Countable := by
  set D := intPairing a u * intPairing c w - intPairing c u * intPairing a w with hD
  set r := -(intPairing a u * intPairing c y - intPairing c u * intPairing a y) / D with hr
  refine Set.Countable.mono (fun s hs => ?_) (countable_setOf_sq_eq
    (r ^ 2 / ((intPairing c y + intPairing c u + r * intPairing c w) / intPairing c u)))
  obtain ⟨t, ht, hc, ha⟩ := hs
  simp only [intPairing_quadraticPath, intPairing_smul_right] at hc ha
  set τ := 2 * t - 1
  have hrs : τ * s = r := by
    rw [hr, eq_div_iff he, hD]
    linear_combination intPairing a u * hc - intPairing c u * ha
  have hτ : (intPairing c y + intPairing c u + r * intPairing c w) / intPairing c u = τ ^ 2 := by
    rw [div_eq_iff hcu, ← hrs]
    linear_combination hc
  rw [Set.mem_ofPred_eq, hτ, ← hrs]
  field_simp

/-- Two points generic on the same hyperplane are the middle points of two generic paths with
the same end points, which cross the hyperplane only there, towards its negative side. The paths
can be taken so close to the segment of the points that they meet no given hyperplane that the
segment does not meet. -/
theorem exists_isGenericPath_pair_near {n : ι → ℤ} (hn : n ≠ 0) {y₁ y₂ : ι → ℝ}
    (h₁ : IsGenericOn n y₁) (h₂ : IsGenericOn n y₂) (C : Finset (ι → ℤ)) :
    ∃ γ₁ γ₂ : ℝ → ι → ℝ, IsGenericPath γ₁ ∧ IsGenericPath γ₂ ∧ γ₁ 0 = γ₂ 0 ∧ γ₁ 1 = γ₂ 1 ∧
      γ₁ (1 / 2) = y₁ ∧ γ₂ (1 / 2) = y₂ ∧
      (∀ t, intPairing n (γ₁ t) = 0 ↔ t = 1 / 2) ∧ (∀ t, intPairing n (γ₂ t) = 0 ↔ t = 1 / 2) ∧
      (∀ t, intPairing n (deriv γ₁ t) < 0) ∧ (∀ t, intPairing n (deriv γ₂ t) < 0) ∧
      ∀ c ∈ C, 0 < intPairing c y₁ * intPairing c y₂ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        intPairing c (γ₁ t) ≠ 0 ∧ intPairing c (γ₂ t) ≠ 0 := by
  classical
  set u := y₂ - y₁ with hu
  let R : (ι → ℤ) → ι → ℝ := fun c => Int.cast ∘ c
  let e₁ : (ι → ℤ) × (ι → ℤ) → ι → ℝ := fun p =>
    intPairing p.2 u • R p.1 - intPairing p.1 u • R p.2
  let e₂ : (ι → ℤ) × (ι → ℤ) → ι → ℝ := fun p =>
    intPairing p.1 y₁ • R p.2 - intPairing p.2 y₁ • R p.1
  obtain ⟨w₀, hw₀⟩ := exists_forall_dotProduct_ne_zero
    (((Set.countable_range R).union (Set.countable_range e₁)).union (Set.countable_range e₂))
  have hR : ∀ c : ι → ℤ, c ≠ 0 → R c ≠ 0 := fun c hc h =>
    hc (funext fun i => by simpa [R] using congrFun h i)
  obtain ⟨w, hw, hnw⟩ : ∃ w : ι → ℝ, (∀ c ∈ (Set.range R ∪ Set.range e₁) ∪ Set.range e₂,
      c ≠ 0 → c ⬝ᵥ w ≠ 0) ∧ intPairing n w < 0 := by
    rcases lt_or_gt_of_ne (hw₀ (R n) (Or.inl (Or.inl ⟨n, rfl⟩)) (hR n hn)) with h | h
    · exact ⟨w₀, hw₀, h⟩
    · refine ⟨-w₀, fun c hc hc0 => ?_, ?_⟩
      · rw [dotProduct_neg, neg_ne_zero]
        exact hw₀ c hc hc0
      · change R n ⬝ᵥ -w₀ < 0
        rw [dotProduct_neg]
        exact neg_neg_of_pos h
  have hcw : ∀ c : ι → ℤ, c ≠ 0 → intPairing c w ≠ 0 := fun c hc =>
    hw (R c) (Or.inl (Or.inl ⟨c, rfl⟩)) (hR c hc)
  have hnu : intPairing n u = 0 := by
    have h := intPairing_add_right n y₁ u
    rw [hu, add_sub_cancel, h₂.1, h₁.1] at h
    rw [hu]
    linarith
  -- the bad scales for a bend `x`
  let bad : (ι → ℝ) → Set ℝ := fun x =>
    ((⋃ c ∈ {c : ι → ℤ | c ≠ 0}, {s : ℝ | intPairing c y₁ + s * intPairing c w = 0}) ∪
      (⋃ c ∈ {c : ι → ℤ | c ≠ 0}, {s : ℝ | intPairing c y₁ + s * -intPairing c w = 0}) ∪
      (⋃ c ∈ {c : ι → ℤ | c ≠ 0}, {s : ℝ | s ^ 2 = -4 * intPairing c x *
        (intPairing c y₁ + intPairing c x) / intPairing c w ^ 2})) ∪
    ⋃ p ∈ {p : (ι → ℤ) × (ι → ℤ) | intPairing p.1 x ≠ 0 ∧
        intPairing p.2 x * intPairing p.1 w - intPairing p.1 x * intPairing p.2 w ≠ 0},
      {s : ℝ | ∃ t, 2 * t - 1 ≠ 0 ∧ intPairing p.1 (quadraticPath y₁ (s • w) x t) = 0 ∧
        intPairing p.2 (quadraticPath y₁ (s • w) x t) = 0}
  have hbad : ∀ x, (bad x).Countable := fun x =>
    ((((Set.to_countable _).biUnion fun c hc => countable_setOf_add_mul_eq_zero (hcw c hc)).union
      ((Set.to_countable _).biUnion fun c hc =>
        countable_setOf_add_mul_eq_zero (neg_ne_zero.2 (hcw c hc)))).union
      ((Set.to_countable _).biUnion fun c _ => countable_setOf_sq_eq _)).union
      ((Set.to_countable _).biUnion fun p hp => countable_bad_scales hp.1 hp.2)
  -- the scales small enough for the given hyperplanes
  have hsmall : ∀ᶠ s : ℝ in nhds 0, ∀ c ∈ C, 0 < intPairing c y₁ * intPairing c y₂ →
      |s * intPairing c w| < min |intPairing c y₁| |intPairing c y₂| := by
    refine (Finset.eventually_all C).2 fun c _ => ?_
    by_cases hc : 0 < intPairing c y₁ * intPairing c y₂
    · have hpos : (0 : ℝ) < min |intPairing c y₁| |intPairing c y₂| := lt_min
        (abs_pos.2 (left_ne_zero_of_mul hc.ne')) (abs_pos.2 (right_ne_zero_of_mul hc.ne'))
      have hcont : Continuous fun s : ℝ => |s * intPairing c w| :=
        (continuous_id.mul continuous_const).abs
      exact ((hcont.tendsto' 0 0 (by simp)).eventually_lt_const hpos).mono fun s hs _ => hs
    · exact Filter.Eventually.of_forall fun s h => absurd h hc
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨s, hs0, hsδ, hs⟩ := exists_mem_Ioo_notMem hδ ((hbad 0).union (hbad u))
  -- a path with the bend `x`, either `0` or `u`
  have key : ∀ x : ι → ℝ, x = 0 ∨ x = u → IsGenericPath (quadraticPath y₁ (s • w) x) ∧
      (∀ t, intPairing n (quadraticPath y₁ (s • w) x t) = 0 ↔ t = 1 / 2) ∧
      ∀ t, intPairing n (deriv (quadraticPath y₁ (s • w) x) t) < 0 := by
    intro x hx
    have hsx : s ∉ bad x := fun h => hs (by rcases hx with rfl | rfl; exacts [Or.inl h, Or.inr h])
    simp only [bad, Set.mem_union, Set.mem_iUnion, not_or, Set.mem_ofPred_eq, exists_prop,
      not_exists, not_and] at hsx
    obtain ⟨⟨⟨hsx1, hsx2⟩, hsx3⟩, hsx4⟩ := hsx
    have hnx : intPairing n x = 0 := by
      rcases hx with rfl | rfl
      · simp [intPairing]
      · exact hnu
    have hmid : IsGenericOn n (y₁ + x) := by
      rcases hx with rfl | rfl
      · simpa using h₁
      · simpa [hu] using h₂
    have hd : ∀ t, deriv (quadraticPath y₁ (s • w) x) t =
        (2 : ℝ) • (s • w) + (-4 * (2 * t - 1)) • x :=
      fun t => (hasDerivAt_quadraticPath _ _ _ t).deriv
    have hdn : ∀ t, intPairing n (deriv (quadraticPath y₁ (s • w) x) t) < 0 := fun t => by
      rw [hd, intPairing_add_right, intPairing_smul_right, intPairing_smul_right,
        intPairing_smul_right, hnx, mul_zero, add_zero]
      nlinarith
    have hval : ∀ c t, intPairing c (quadraticPath y₁ (s • w) x t) = intPairing c y₁ +
        (2 * t - 1) * (s * intPairing c w) + (1 - (2 * t - 1) ^ 2) * intPairing c x := fun c t => by
      rw [intPairing_quadraticPath, intPairing_smul_right]
    have hiff : ∀ t, intPairing n (quadraticPath y₁ (s • w) x t) = 0 ↔ t = 1 / 2 := fun t => by
      rw [hval, h₁.1, hnx]
      constructor
      · intro h
        have h' : (2 * t - 1) * (s * intPairing n w) = 0 := by linarith
        have := (mul_eq_zero.1 h').resolve_right (mul_ne_zero hs0.ne' hnw.ne)
        linarith
      · rintro rfl
        norm_num
    refine ⟨⟨?_, fun t _ h => (hdn t).ne (by rw [h]; simp [intPairing]), ?_, ?_,
      fun t _ c hc hct => ⟨?_, ?_⟩⟩, hiff, hdn⟩
    · exact (contDiff_const.add (((contDiff_const.mul contDiff_id).sub contDiff_const).smul
        contDiff_const)).add ((contDiff_const.sub (((contDiff_const.mul contDiff_id).sub
        contDiff_const).pow 2)).smul contDiff_const)
    · refine isGenericOn_zero fun c hc h0 => hsx2 c hc ?_
      rw [hval] at h0
      linarith
    · refine isGenericOn_zero fun c hc h0 => hsx1 c hc ?_
      rw [hval] at h0
      linarith
    · by_cases ht : 2 * t - 1 = 0
      · have hpt : quadraticPath y₁ (s • w) x t = y₁ + x := by simp [quadraticPath, ht]
        rw [hpt] at hct ⊢
        exact hmid.of_intPairing_eq_zero hc hct
      refine ⟨hct, fun a ha => ?_⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      refine ⟨c i, a i, hi, ?_⟩
      by_contra hne
      have hne' : a i • c ≠ c i • a := fun h => hne h.symm
      have hE : ∀ p q : ι → ℤ, intPairing q x * intPairing p w - intPairing p x * intPairing q w =
          (intPairing q x • R p - intPairing p x • R q) ⬝ᵥ w := fun p q => by
        simp [R, intPairing, sub_dotProduct, smul_dotProduct]
      by_cases hcx : intPairing c x = 0
      · by_cases hax : intPairing a x = 0
        · rw [hval, hcx] at hct
          rw [hval, hax] at ha
          have hcy : intPairing c y₁ ≠ 0 := fun h => by
            rw [h] at hct
            exact mul_ne_zero ht (mul_ne_zero hs0.ne' (hcw c hc)) (by linarith)
          refine hw (e₂ (c, a)) (Or.inr ⟨_, rfl⟩) (fun h0 => hne ?_) ?_
          · exact zsmul_eq_zsmul_of_real hcy (sub_eq_zero.1 h0)
          · change (intPairing c y₁ • R a - intPairing a y₁ • R c) ⬝ᵥ w = 0
            rw [sub_dotProduct, smul_dotProduct, smul_dotProduct]
            change intPairing c y₁ * intPairing a w - intPairing a y₁ * intPairing c w = 0
            refine (mul_eq_zero.1 (show (2 * t - 1) * s * _ = 0 from ?_)).resolve_left
              (mul_ne_zero ht hs0.ne')
            linear_combination intPairing c y₁ * ha - intPairing a y₁ * hct
        · have hxu : x = u := hx.resolve_left fun h => hax (by simp [h, intPairing])
          have hne0 : intPairing c x * intPairing a w - intPairing a x * intPairing c w ≠ 0 := by
            rw [hcx, zero_mul, zero_sub, neg_ne_zero]
            exact mul_ne_zero hax (hcw c hc)
          exact hsx4 (a, c) ⟨hax, hne0⟩ t ht ha hct
      · have hxu : x = u := hx.resolve_left fun h => hcx (by simp [h, intPairing])
        by_cases he : intPairing a x * intPairing c w - intPairing c x * intPairing a w = 0
        · refine hne (zsmul_eq_zsmul_of_real hcx (sub_eq_zero.1 (?_ :
            intPairing a x • R c - intPairing c x • R a = 0)).symm)
          rw [hE] at he
          by_contra h0
          refine hw (e₁ (c, a)) (Or.inl (Or.inr ⟨_, rfl⟩)) ?_ ?_
          · rw [hxu] at h0
            exact h0
          · rw [hxu] at he
            exact he
        · exact hsx4 (c, a) ⟨hcx, he⟩ t ht hct ha
    · intro hder
      rw [hd, intPairing_add_right, intPairing_smul_right, intPairing_smul_right,
        intPairing_smul_right] at hder
      rw [hval] at hct
      refine hsx3 c hc ?_
      rw [eq_div_iff (pow_ne_zero 2 (hcw c hc))]
      linear_combination ((s * intPairing c w - 2 * (2 * t - 1) * intPairing c x) / 2) * hder +
        (4 * intPairing c x) * hct
  have hp0 : ∀ x, quadraticPath y₁ (s • w) x 0 = y₁ + -1 • (s • w) := fun x => by
    simp [quadraticPath]
  have hp1 : ∀ x, quadraticPath y₁ (s • w) x 1 = y₁ + s • w := fun x => by
    norm_num [quadraticPath]
  obtain ⟨hg1, hi1, hd1⟩ := key 0 (Or.inl rfl)
  obtain ⟨hg2, hi2, hd2⟩ := key u (Or.inr rfl)
  refine ⟨_, _, hg1, hg2, by rw [hp0, hp0], by rw [hp1, hp1], by simp [quadraticPath],
    by simp [quadraticPath, hu], hi1, hi2, hd1, hd2, fun c hc hpos t ht => ?_⟩
  have hlt := hδs (by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hsδ) c hc hpos
  have hτ : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hτs : |(2 * t - 1) * (s * intPairing c w)| < min |intPairing c y₁| |intPairing c y₂| :=
    lt_of_le_of_lt (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hτ) hlt
  have hl : 0 ≤ (2 * t - 1) ^ 2 ∧ (2 * t - 1) ^ 2 ≤ 1 :=
    ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).2 hτ⟩
  have hcu : intPairing c u = intPairing c y₂ - intPairing c y₁ := by
    have h := intPairing_add_right c y₁ u
    rw [hu, add_sub_cancel] at h
    rw [hu]
    linarith
  obtain ⟨hτ1, hτ2⟩ := abs_lt.1 hτs
  have hboth : ∀ x : ι → ℝ, x = 0 ∨ x = u → intPairing c (quadraticPath y₁ (s • w) x t) ≠ 0 := by
    intro x hx
    rw [intPairing_quadraticPath, intPairing_smul_right]
    rcases hx with rfl | rfl
    · have h0 : intPairing c (0 : ι → ℝ) = 0 := by simp [intPairing]
      rw [h0, mul_zero, add_zero]
      intro h
      rcases abs_choice (intPairing c y₁) with ha | ha <;>
        nlinarith [min_le_left |intPairing c y₁| |intPairing c y₂|]
    · rw [hcu]
      intro h
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [abs_of_pos ha, abs_of_pos hb] at hτ1 hτ2
        nlinarith [min_le_left (intPairing c y₁) (intPairing c y₂),
          min_le_right (intPairing c y₁) (intPairing c y₂),
          mul_nonneg hl.1 (sub_nonneg.2 (min_le_left (intPairing c y₁) (intPairing c y₂))),
          mul_nonneg (sub_nonneg.2 hl.2)
            (sub_nonneg.2 (min_le_right (intPairing c y₁) (intPairing c y₂)))]
      · rw [abs_of_neg ha, abs_of_neg hb] at hτ1 hτ2
        nlinarith [min_le_left (-intPairing c y₁) (-intPairing c y₂),
          min_le_right (-intPairing c y₁) (-intPairing c y₂),
          mul_nonneg hl.1 (sub_nonneg.2 (min_le_left (-intPairing c y₁) (-intPairing c y₂))),
          mul_nonneg (sub_nonneg.2 hl.2)
            (sub_nonneg.2 (min_le_right (-intPairing c y₁) (-intPairing c y₂)))]
  exact ⟨hboth 0 (Or.inl rfl), hboth u (Or.inr rfl)⟩

/-- Two points generic on the same hyperplane are the middle points of two generic paths with
the same end points, which cross the hyperplane only there, towards its negative side. -/
theorem exists_isGenericPath_pair {n : ι → ℤ} (hn : n ≠ 0) {y₁ y₂ : ι → ℝ}
    (h₁ : IsGenericOn n y₁) (h₂ : IsGenericOn n y₂) :
    ∃ γ₁ γ₂ : ℝ → ι → ℝ, IsGenericPath γ₁ ∧ IsGenericPath γ₂ ∧ γ₁ 0 = γ₂ 0 ∧ γ₁ 1 = γ₂ 1 ∧
      γ₁ (1 / 2) = y₁ ∧ γ₂ (1 / 2) = y₂ ∧
      (∀ t, intPairing n (γ₁ t) = 0 ↔ t = 1 / 2) ∧ (∀ t, intPairing n (γ₂ t) = 0 ↔ t = 1 / 2) ∧
      (∀ t, intPairing n (deriv γ₁ t) < 0) ∧ ∀ t, intPairing n (deriv γ₂ t) < 0 := by
  obtain ⟨γ₁, γ₂, hg₁, hg₂, he₀, he₁, hm₁, hm₂, hi₁, hi₂, hd₁, hd₂, -⟩ :=
    exists_isGenericPath_pair_near hn h₁ h₂ ∅
  exact ⟨γ₁, γ₂, hg₁, hg₂, he₀, he₁, hm₁, hm₂, hi₁, hi₂, hd₁, hd₂⟩

end Cluster
