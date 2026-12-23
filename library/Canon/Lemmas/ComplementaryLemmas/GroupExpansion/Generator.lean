import Canon.Lemmas.GroupRing.Expansion

/-!
# Expansions and the choice of the generator modulo torsion

Let `t` be an element of infinite order of a commutative group `H` which generates `H` modulo
torsion.  The `t`-expansions depend only on the class of `t` modulo torsion, and, if the torsion
subgroup is finite, the series in which they live are the essentially `t`-positive ones.

## Main results

* `ComplementaryLemmas.GroupExpansion.tExpansion_congr`: the expansion does not change if `t` is
  multiplied by an element of finite order.
* `ComplementaryLemmas.GroupExpansion.isPWO_image_of_iff`: a subset of `H` supports a Hahn series if and
  only if it contains only finitely many `t`-negative elements.
* `ComplementaryLemmas.GroupExpansion.tExpansion_of_isOfFinOrder`: all coefficients are zero if `t` has
  finite order and `H` is not a torsion group.
-/

namespace ComplementaryLemmas.GroupExpansion

open GroupRing

variable {H : Type*} [CommGroup H] {t t' : H}

/-- An element is a power of `t` modulo torsion if and only if it is the same power of any other
element of the class of `t`. -/
theorem isOfFinOrder_div_zpow_congr (h : IsOfFinOrder (t' / t)) (g : H) (K : ℤ) :
    IsOfFinOrder (g / t' ^ K) ↔ IsOfFinOrder (g / t ^ K) := by
  have key : g / t ^ K = g / t' ^ K * (t' / t) ^ K := by rw [div_zpow, div_mul_div_cancel]
  refine ⟨fun hg => key ▸ hg.mul h.zpow, fun hg => ?_⟩
  have := hg.mul (h.zpow (i := K)).inv
  rwa [key, mul_inv_cancel_right] at this

/-- Being positive with respect to `t` depends only on `t` modulo torsion. -/
theorem isTPositive_congr (h : IsOfFinOrder (t' / t)) (g : H) :
    IsTPositive t' g ↔ IsTPositive t g :=
  exists_congr fun K => and_congr_right fun _ => isOfFinOrder_div_zpow_congr h g K

/-- An element that agrees with an element of infinite order modulo torsion has infinite order. -/
theorem not_isOfFinOrder_congr (h : IsOfFinOrder (t' / t)) :
    ¬ IsOfFinOrder t' ↔ ¬ IsOfFinOrder t := by
  refine not_congr ⟨fun ht => ?_, fun ht => ?_⟩
  · simpa using ht.mul h.inv
  · simpa using h.mul ht

/-- **The expansion depends only on the class of `t` modulo torsion.** -/
theorem tExpansion_congr (ht : ¬ IsOfFinOrder t)
    (hgen : ∀ g : H, ∃ K : ℤ, IsOfFinOrder (g / t ^ K)) (h : IsOfFinOrder (t' / t))
    (a : expansionSubalgebra H) (g : H) : tExpansion t' a g = tExpansion t a g := by
  let f : TOrdered t →+ TOrdered t' := AddMonoidHom.id (Additive H)
  have hinj : Function.Injective f := fun _ _ hxy => hxy
  have hf (x y : TOrdered t) : f x ≤ f y ↔ x ≤ y :=
    or_congr Iff.rfl (and_congr (not_isOfFinOrder_congr h) (isTPositive_congr h _))
  have hgen' (g : H) : ∃ K : ℤ, IsOfFinOrder (g / t' ^ K) :=
    (hgen g).imp fun K => (isOfFinOrder_div_zpow_congr h g K).2
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isTExpansionHom ht hgen
  rw [tExpansion_eq_coeff_of_ringHom ht hgen ψ hψ.1,
    tExpansion_eq_coeff_of_ringHom ((not_isOfFinOrder_congr h).2 ht) hgen'
      ((HahnSeries.embDomainRingHom f hinj hf).comp ψ) fun g => by
        rw [RingHom.comp_apply, hψ.1 g]
        exact HahnSeries.embDomain_single]
  exact HahnSeries.embDomain_coeff

/-- **The series are the essentially `t`-positive ones**: if the torsion subgroup is finite, a
subset of `H` is the support of a Hahn series if and only if it contains only finitely many
`t`-negative elements. -/
theorem isPWO_image_of_iff [Finite (CommGroup.torsion H)] (ht : ¬ IsOfFinOrder t)
    (hgen : ∀ g : H, ∃ K : ℤ, IsOfFinOrder (g / t ^ K)) (S : Set H) :
    (TOrdered.of t '' S).IsPWO ↔ {h ∈ S | IsTNegative t h}.Finite := by
  classical
  constructor
  · intro hS
    refine (finite_coeff_ne_zero_isTNegative ht
      ⟨fun x => if x ∈ TOrdered.of t '' S then 1 else 0, hS.mono fun x hx => ?_⟩).subset ?_
    · by_contra hx'
      exact hx (if_neg hx')
    · rintro h ⟨hS, hh⟩
      exact ⟨by simp [Set.mem_image_of_mem _ hS], hh⟩
  · intro hS
    have := Fintype.ofFinite (CommGroup.torsion H)
    have hR : (⋃ τ ∈ (Finset.univ : Finset (CommGroup.torsion H)), Set.range fun n : ℕ =>
        TOrdered.of t (t ^ n * (τ : H))).IsPWO := by
      refine (Finset.isPWO_bUnion _).2 fun τ _ => ?_
      rw [← Set.image_univ]
      refine (Set.isPWO_of_wellQuasiOrderedLE _).image_of_monotone
        (monotone_nat_of_le_succ fun n => Or.inr ⟨ht, ?_⟩)
      show IsTPositive t (t ^ (n + 1) * (τ : H) / (t ^ n * (τ : H)))
      rw [mul_div_mul_right_eq_div, pow_succ', mul_div_cancel_right]
      exact isTPositive_self
    refine ((hS.image (TOrdered.of t)).isPWO.union hR).mono ?_
    rintro _ ⟨h, hh, rfl⟩
    by_cases hn : IsTNegative t h
    · exact Or.inl ⟨h, ⟨hh, hn⟩, rfl⟩
    · obtain ⟨K, hK⟩ := hgen h
      have hK0 : 0 ≤ K := by
        by_contra hlt
        exact hn ⟨K, not_le.1 hlt, hK⟩
      lift K to ℕ using hK0
      exact Or.inr (Set.mem_biUnion (Finset.mem_univ ⟨_, hK⟩) ⟨K, by simp⟩)

/-- **The default value**: with respect to an element `t` of finite order there is no expansion of
the inverse of `g - 1` if `g` has infinite order, and all coefficients are zero. -/
theorem tExpansion_of_isOfFinOrder (ht : IsOfFinOrder t) {g : H} (hg : ¬ IsOfFinOrder g)
    (a : expansionSubalgebra H) (h : H) : tExpansion t a h = 0 := by
  suffices hno : ¬ ∃! ψ : expansionSubalgebra H →+* HahnSeries (TOrdered t) ℚ,
      IsTExpansionHom t ψ by
    rw [tExpansion, tExpansionSeries, dif_neg hno, HahnSeries.coeff_zero]
  classical
  rintro ⟨ψ, hψ, -⟩
  obtain ⟨u, hu⟩ : ∃ u : expansionSubalgebra H, u * algebraMap (MonoidAlgebra ℤ H)
      (expansionSubalgebra H) (MonoidAlgebra.of ℤ H g - 1) = 1 := by
    obtain ⟨v, hv⟩ := isUnit_algebraMap_of_sub_one (R := ℤ) hg
    refine ⟨⟨↑v⁻¹, Algebra.subset_adjoin (Or.inr ⟨g, hg, by rw [← hv, Units.inv_mul]⟩)⟩,
      Subtype.ext ?_⟩
    exact (congrArg (_ * ·) hv.symm).trans (Units.inv_mul v)
  have h1 := congrArg ψ hu
  simp only [map_mul, map_sub, map_one, hψ.1] at h1
  have hinj : Function.Injective fun k : ℤ => g ^ k := injective_zpow_iff_not_isOfFinOrder.2 hg
  have hrec (k : ℤ) : (ψ u).coeff (TOrdered.of t (g ^ (k - 1))) -
      (ψ u).coeff (TOrdered.of t (g ^ k)) = if k = 0 then 1 else 0 := by
    have h2 := coeff_sub_sub_coeff_of_mul_eq_one _ h1 (TOrdered.of t (g ^ k))
    rw [HahnSeries.coeff_one] at h2
    rw [zpow_sub_one, TOrdered.of_mul, TOrdered.of_inv, ← sub_eq_add_neg]
    exact h2.trans (if_congr (hinj.eq_iff' (zpow_zero g)) rfl rfl)
  have key (f : ℕ → ℤ) (hf : Function.Injective f) :
      ∃ n, (ψ u).coeff (TOrdered.of t (g ^ f n)) = 0 := by
    by_contra! hne
    obtain ⟨e, he⟩ := (ψ u).isPWO_support.exists_monotone_subseq hne
    rcases he (Nat.zero_le 1) with h | h
    · exact absurd (e.injective (hf (hinj h))) (by simp)
    · exact h.1 ht
  have hpos (n : ℕ) : (ψ u).coeff (TOrdered.of t (g ^ (n : ℤ))) =
      (ψ u).coeff (TOrdered.of t (g ^ (0 : ℤ))) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have := hrec (n + 1)
      rw [add_sub_cancel_right, if_neg (by omega), sub_eq_zero, ih] at this
      exact_mod_cast this.symm
  have hneg (n : ℕ) : (ψ u).coeff (TOrdered.of t (g ^ (-1 - n : ℤ))) =
      (ψ u).coeff (TOrdered.of t (g ^ (-1 : ℤ))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hrec (-1 - n)
      rw [if_neg (by omega), sub_eq_zero, ih] at this
      rw [← this]
      congr 3
      push_cast
      ring
  obtain ⟨m, hm⟩ := key _ Nat.cast_injective
  obtain ⟨n, hn⟩ := key (fun n => -1 - n) fun m n h => by simpa using h
  have h0 := hrec 0
  rw [zero_sub, if_pos rfl, ← hpos m, ← hneg n, hm, hn] at h0
  norm_num at h0

end ComplementaryLemmas.GroupExpansion
