import Canon.Homfly.FramedAnnulus.SkeinCount.Completion
import Canon.Lemmas.FurtherProofs.SkeinCount.CompletedSeries
import Canon.Lemmas.FurtherProofs.SkeinCount.CompletedUniform
import Canon.Lemmas.FurtherProofs.SkeinCount.CoreSeries
import Canon.Lemmas.FurtherProofs.SkeinCount.EmptyOrder
import Canon.Lemmas.FurtherProofs.SkeinCount.Separation

/-!
# Tests for the completed skein

The completed skein consists of the sums of the series of links whose terms have higher and higher
order in `z`.  In the solid torus and in the plane some of them are no elements of the skein,
although its coefficients are series.  The combinations of closed braids in the solid torus are
determined by their image.
-/

noncomputable section

open Function Homfly Homfly.Annulus Set Topology

namespace SkeinCount.CompletionSanity

variable {F : Set ℂ}

/-- A series whose terms have higher and higher order has exactly one sum. -/
theorem existsUnique_sum (M : ℤ) {y : ℕ → CountSkein F}
    (hy : ∀ n : ℕ, y n ∈ orderSubgroup F (M + n)) :
    ∃! x : CompletedSkein F, ∀ N : ℕ,
      x.1 (M + N) = (∑ n ∈ Finset.range N, y n : CountSkein F) := by
  obtain ⟨x, hx⟩ := exists_eq_sum M hy
  exact ⟨x, hx, fun x' hx' => completedSkein_ext M fun N => (hx' N).trans (hx N).symm⟩

/-- All elements are series `∑ zⁿ xₙ`, bounded below, of combinations `xₙ` of links over
`ℚ[a^±]`. -/
theorem exists_series (x : CompletedSkein F) :
    ∃ (M : ℤ) (c : ℕ → ClosedLink F →₀ LaurentPolynomial ℚ), ∀ N : ℕ,
      x.1 (M + N) = (∑ n ∈ Finset.range N, (c n).sum fun L p =>
        (HahnSeries.single (M + n) p : Scalars) • linkClass L : CountSkein F) :=
  exists_eq_series x

/-- A series with finitely many terms is the sum of its terms in the skein. -/
theorem of_sum {M : ℤ} {y : ℕ → CountSkein F} {K : ℕ} (hy : ∀ n, K ≤ n → y n = 0)
    {x : CompletedSkein F}
    (hx : ∀ N : ℕ, x.1 (M + N) = (∑ n ∈ Finset.range N, y n : CountSkein F)) :
    x = CompletedSkein.of (∑ n ∈ Finset.range K, y n) := by
  refine completedSkein_ext (M + K) fun N => ?_
  rw [add_assoc, ← Nat.cast_add, hx, Finset.sum_subset (Finset.range_mono (Nat.le_add_right K N))
    fun n _ hn => hy n (by simpa using hn)]
  rfl

/-- The product of a coefficient of order `M` and a series that begins with order `N` begins with
order `M + N`. -/
theorem smul_apply_eq_zero {r : Scalars} {x : CompletedSkein F} {M N : ℤ}
    (hr : ∀ n < M, r.coeff n = 0) (hx : x.1 N = 0) : (r • x).1 (M + N) = 0 := by
  refine (smul_apply_eq hr (y := 0) hx le_rfl).trans ?_
  rw [smul_zero]
  rfl

/-- Multiplication by a coefficient is the only continuous additive map that extends its
multiplication in the skein. -/
theorem eq_smul {r : Scalars} {f : CompletedSkein F →+ CompletedSkein F}
    (hf : ∀ y, f (CompletedSkein.of y) = CompletedSkein.of (r • y))
    (hc : ∀ N, ∃ K, ∀ x, x.1 K = 0 → (f x).1 N = 0)
    (x : CompletedSkein F) : f x = r • x := by
  refine Subtype.ext <| funext fun N => ?_
  obtain ⟨K, hK⟩ := hc N
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 (max K (N - r.order)))
  have h1 := x.2 K _ (le_max_left _ _) y hy.symm
  have h2 := hK (x - CompletedSkein.of y) (sub_eq_zero.2 h1)
  rw [map_sub, hf] at h2
  exact (sub_eq_zero.1 h2).trans (smul_apply_eq (coeff_eq_zero_of_lt r)
    (x.2 _ _ (le_max_right _ _) y hy.symm) (by omega)).symm

/-- The completed skein is the completion of the skein as a topological group, in which the elements
of order at least `N` form a basis of the neighbourhoods of zero. -/
theorem exists_equiv_completion (F : Set ℂ) :
    ∃ (_ : UniformSpace (CountSkein F)) (_ : IsUniformAddGroup (CountSkein F))
      (e : UniformSpace.Completion (CountSkein F) ≃ₜ+ CompletedSkein F),
      (𝓝 (0 : CountSkein F)).HasBasis (fun _ => True)
        (fun N : ℤ => (orderSubgroup F N : Set (CountSkein F))) ∧
      ∀ y : CountSkein F, e y = CompletedSkein.of y := by
  obtain ⟨u, hu, h⟩ := exists_hasBasis_orderSubgroup F
  obtain ⟨e, he⟩ := exists_completion_equiv h
  exact ⟨u, hu, e, h, he⟩

/-- The map to the completion is linear. -/
theorem of_smul_add (r : Scalars) (y y' : CountSkein F) :
    CompletedSkein.of (r • y + y') = r • CompletedSkein.of y + CompletedSkein.of y' := by
  rw [map_add, map_smul]

/-- The elements of the skein that vanish in the completion have every order. -/
theorem of_eq_zero_iff {y : CountSkein F} :
    CompletedSkein.of y = 0 ↔ ∀ N, y ∈ orderSubgroup F N := by
  rw [Subtype.ext_iff, funext_iff]
  exact forall_congr' fun N => QuotientAddGroup.eq_zero_iff y

/-- In the solid torus the combinations of closed braids are determined by their image. -/
theorem injOn_of : InjOn (CompletedSkein.of (F := region))
    ↑(⨆ n, closureSpan (1 : Scalarsˣ) framingVar⁻¹
      ((rootVar : Scalars) - ((rootVar⁻¹ : Scalarsˣ) : Scalars)) n) := fun y hy y' hy' h =>
  sub_eq_zero.1 (eq_zero_of_forall_mem_orderSubgroup (Submodule.sub_mem _ hy hy')
    (of_eq_zero_iff.1 (by rw [map_sub, h, sub_self])))

/-- In the plane all elements of the skein are determined by their image. -/
theorem of_injective_univ : Injective (CompletedSkein.of (F := univ)) :=
  (injective_iff_map_eq_zero CompletedSkein.of).2 fun y hy => by
    obtain ⟨r, rfl⟩ := exists_smul_empty_eq y
    rw [eq_zero_of_forall_mem_weightGroup fun N =>
      smul_empty_mem_closure_iff.1 (of_eq_zero_iff.1 hy N), zero_smul]

/-- In the solid torus `z ^ k` times `n` parallel cores has the order `k`. -/
theorem order_cores {k N : ℤ} {n : ℕ} : (HahnSeries.single k 1 : Scalars) •
    braidClosure 1 framingVar⁻¹ _ (1 : Braid.BraidGroup n) ∈ orderSubgroup region N ↔ N ≤ k :=
  single_smul_cores_mem_iff

/-- The sum of `zⁿ` times `n` parallel cores is in the completed skein, but not in the skein. -/
theorem exists_notMem_range : ∃ x : CompletedSkein region, (∀ N : ℕ, x.1 N =
    (∑ n ∈ Finset.range N, (HahnSeries.single (n : ℤ) 1 : Scalars) •
      braidClosure 1 framingVar⁻¹ _ (1 : Braid.BraidGroup n) : CountSkein region)) ∧
      x ∉ range (CompletedSkein.of (F := region)) :=
  exists_notMem_range_of

/-- The skein of the solid torus is not complete. -/
theorem not_surjective_of : ¬ Surjective (CompletedSkein.of (F := region)) := fun h =>
  let ⟨x, _, hx⟩ := exists_notMem_range
  hx (h x)

/-- In the plane `z ^ k (a - a⁻¹) ^ n` times the empty link has the order `k + n`, as a circle is
`(a - a⁻¹) / z` times the empty link. -/
theorem order_empty {k N : ℤ} {n : ℕ} :
    (HahnSeries.single k ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ n) : Scalars) •
      linkClass (ClosedLink.empty univ) ∈ orderSubgroup univ N ↔ N ≤ k + n :=
  smul_empty_mem_closure_iff.trans single_mem_weightGroup_iff

/-- The skein of the plane consists of the multiples of the empty link by Laurent series.  It is not
complete either: the sum of `z⁻ⁿ (a - a⁻¹) ^ (2 n)` times the empty link is no such multiple. -/
theorem exists_notMem_range_univ : ∃ x : CompletedSkein univ, (∀ N : ℕ, x.1 N =
    (∑ n ∈ Finset.range N, (HahnSeries.single (-n : ℤ)
      ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ (2 * n)) : Scalars) •
        linkClass (ClosedLink.empty univ) : CountSkein univ)) ∧
      x ∉ range (CompletedSkein.of (F := univ)) := by
  refine (exists_eq_sum 0 (y := fun n => (HahnSeries.single (-n : ℤ) (circleNumerator ^ (2 * n)) :
    Scalars) • linkClass (ClosedLink.empty univ)) fun n => smul_empty_mem_closure_iff.2
      (single_mem_weightGroup_iff.2 (by push_cast; omega))).imp fun x hx₀ => ?_
  have hx : ∀ N : ℕ, x.1 N = _ := fun N => zero_add (N : ℤ) ▸ hx₀ N
  refine ⟨hx, ?_⟩
  rintro ⟨y, rfl⟩
  obtain ⟨r, rfl⟩ := exists_smul_empty_eq y
  let m := (1 - r.order).toNat
  have h1 := QuotientAddGroup.eq.1 (hx (m + 1)).symm
  rw [← Finset.sum_smul, ← neg_smul, ← add_smul] at h1
  have h2 := smul_empty_mem_closure_iff.1 h1 (2 * m + 1)
  rw [show ((m + 1 : ℕ) : ℤ) - ((2 * m + 1 : ℕ) : ℤ) = -m by omega, HahnSeries.coeff_add,
    coeff_eq_zero_of_lt r _ (by omega), add_zero, HahnSeries.coeff_neg, HahnSeries.coeff_sum,
    Finset.sum_eq_single_of_mem m (Finset.self_mem_range_succ m) fun n _ hn =>
      HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_single_same, dvd_neg,
    pow_dvd_pow_iff (fun h0 => ?_) not_isUnit_circleNumerator] at h2
  · omega
  · have h3 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 two_ne_zero)) h0
    norm_num [circleNumerator] at h3

end SkeinCount.CompletionSanity

end
