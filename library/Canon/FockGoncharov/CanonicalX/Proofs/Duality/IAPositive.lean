import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.FlipScalars

/-!
# `I_A` in every chart

The value of an `A`-point is the same in all charts, so the canonical function is a Laurent
polynomial with non-negative integer coefficients in each chart of the `X`-space.

## Main results

* `value_flipped`: the value after one flip.
* `canonicalA_mem_goodPositive_xAtlas`: the canonical function is good and positive.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section FlipValue

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ) (k : E) {K : Type*} [Field K]

omit [Fintype E] in
/-- The coordinates after a flip are not zero when the coordinates and `1 + x k` are not
zero. -/
theorem xFlip_ne_zero (x : E → K) (hx : ∀ e, x e ≠ 0) (hx1 : 1 + x k ≠ 0) (e : E) :
    xFlip Γ k x e ≠ 0 := by
  by_cases hk : Γ.IsLoop k
  · rw [xFlip_of_isLoop Γ k hk]
    exact hx e
  · by_cases he : e = k
    · rw [he, xFlip_self Γ k hk]
      exact inv_ne_zero (hx k)
    · have h := xFlip_fst Γ k hk x (e, false) he
      rw [h]
      exact mul_ne_zero (mul_ne_zero (hx e) (flipFactor_ne_zero Γ k x (hx k) hx1 _))
        (flipFactor_ne_zero Γ k x (hx k) hx1 _)

/-- **The monodromy around a curve before and after a flip.** For an edge `k` that is not a
loop and a strand `a` along another edge, the traces of the powers of the monodromy around the
curve of `a` in the flipped chart are those before the flip, multiplied by the powers of the
product of the scalars of the crossings of the curve. -/
theorem trace_loopMatrix_flipped (hk : ¬ Γ.IsLoop k) (x : E → K) (hx : x k ≠ 0)
    (hx1 : 1 + x k ≠ 0) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) (hak : a.1.1 ≠ k) (n : ℕ) :
    Matrix.trace (loopMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x)) (xRightStep (xFlip Γ k x))
        ((flipped l k).route a) ^ n) =
      (orbitProd l (crossWeight k l x) a * orbitProd l (crossWeight k l x) (srev l a)) ^ n *
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route a) ^ n) := by
  have hk' := not_isLoop_flip Γ k hk
  have ha' : a ∈ (flipped l k).strands := (mem_strands_flipped l k a hak).2 ha
  rw [loopMatrix_route_eq_prod (flipped l k) k hk' ha' hak,
    loopMatrix_route_eq_prod l k hk ha hak, minimalPeriod_nextOff_flipped l k hk ha hak,
    ← prod_crossScalar_eq k l hk x ha hak]
  have hlist : ((List.range (Function.minimalPeriod (nextOff l k) a)).map fun i =>
      pathMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x)) (xRightStep (xFlip Γ k x))
        (passDarts (flipped l k) k ((nextOff (flipped l k) k)^[i] a))) =
      (List.range (Function.minimalPeriod (nextOff l k) a)).map fun i =>
        crossScalar Γ k x ((nextOff l k)^[i] a).1 ((nextOff l k)^[i + 1] a).1 •
          (flipGauge Γ k x ((nextOff l k)^[i] a).1 *
            pathMatrix Γ (xLeftStep x) (xRightStep x) (passDarts l k ((nextOff l k)^[i] a)) *
            (flipGauge Γ k x ((nextOff l k)^[i + 1] a).1)⁻¹) := by
    apply List.map_congr_left
    intro i _
    rw [nextOff_flipped_iterate l k hk i ha hak]
    have hb := nextOff_iterate_mem_strands l k i ha
    have hbk := fst_nextOff_iterate_ne l k hk i hak
    rw [pathMatrix_flipPass Γ k hk x hx hx1 (flipPass_passDarts l k hk hb hbk).1,
      flipScalar_passDarts k l hk x hb hbk, Function.iterate_succ_apply']
  rw [hlist]
  refine trace_pow_prod_conj _ (fun i => flipGauge Γ k x ((nextOff l k)^[i] a).1)
    (fun i => pathMatrix Γ (xLeftStep x) (xRightStep x) (passDarts l k ((nextOff l k)^[i] a)))
    _ (fun i => ?_) ?_ n
  · have h := flipFactor_ne_zero Γ k x hx hx1 ((nextOff l k)^[i] a).1
    rw [isUnit_iff_ne_zero]
    simp [flipGauge, Matrix.det_fin_two, h]
  · show flipGauge Γ k x ((nextOff l k)^[Function.minimalPeriod (nextOff l k) a] a).1 = _
    rw [Function.iterate_minimalPeriod]
    rfl

/-- **The canonical function in the chart of the flipped graph.** For an edge `k` that is not a
loop, the value of the canonical function of a tropical point at the coordinates `x` of the
chart of `Γ` is the value of the canonical function of the same point, read in the flipped
chart, at the coordinates of the flipped chart: the canonical function does not depend on the
chart in which it is computed. -/
theorem value_flipped (hk : ¬ Γ.IsLoop k) (x : E → K) (hx : ∀ e, x e ≠ 0)
    (hx1 : 1 + x k ≠ 0) : (flipped l k).value (xFlip Γ k x) = l.value x := by
  classical
  have hk' := not_isLoop_flip Γ k hk
  have hx' : ∀ e, xFlip Γ k x e ≠ 0 := xFlip_ne_zero k x hx hx1
  have hmemO : ∀ s, s ∈ l.strands.filter (fun s => s.1.1 ≠ k) → s ∈ l.strands ∧ s.1.1 ≠ k :=
    fun s hs => Finset.mem_filter.1 hs
  obtain ⟨u, huO, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun s => routeClass (l.route s)) (↑(l.strands.filter fun s => s.1.1 ≠ k))
    ((l.strands.filter fun s => s.1.1 ≠ k).image fun s => routeClass (l.route s))
    (by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact ⟨s, Finset.mem_coe.2 hs, rfl⟩)
  have hu : ∀ s ∈ u, s ∈ l.strands ∧ s.1.1 ≠ k := fun s hs => hmemO s (huO (Finset.mem_coe.2 hs))
  have himgS : u.image (fun s => routeClass (l.route s)) =
      l.strands.image fun s => routeClass (l.route s) := by
    rw [himg]
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (hmemO s hs).1, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨a, ha, hak, h⟩ := exists_routeClass_eq_of_mem l k hk hs
      exact ⟨a, Finset.mem_filter.2 ⟨ha, hak⟩, h⟩
  have hinj' : Set.InjOn (fun s => routeClass ((flipped l k).route s)) u := by
    intro a ha b hb h
    exact hinj ha hb ((routeClass_flipped_eq_iff l k hk (hu a ha).1 (hu a ha).2 (hu b hb).1
      (hu b hb).2).1 h)
  have himgS' : u.image (fun s => routeClass ((flipped l k).route s)) =
      (flipped l k).strands.image fun s => routeClass ((flipped l k).route s) := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (mem_strands_flipped l k s (hu s hs).2).2 (hu s hs).1, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨a, ha, hak, h⟩ := exists_routeClass_eq_of_mem (flipped l k) k hk' hs
      have haS : a ∈ l.strands := (mem_strands_flipped l k a hak).1 ha
      have hmem : routeClass (l.route a) ∈ u.image (fun s => routeClass (l.route s)) := by
        rw [himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨haS, hak⟩)
      obtain ⟨b, hb, hbc⟩ := Finset.mem_image.1 hmem
      exact ⟨b, hb, ((routeClass_flipped_eq_iff l k hk (hu b hb).1 (hu b hb).2 haS hak).2
        hbc).trans h⟩
  have hval : l.value x = (∏ e, x e ^ l.coord e) * ∏ a ∈ u,
      Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route a) ^ l.mult a) := by
    unfold ATropicalPoint.value
    congr 1
    exact prod_image_pair _ (fun s => routeClass (l.route s))
      (fun s => Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s))
      (fun a ha b hb h => by
        obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq l x hx ha hb h
        rw [h1]
        exact h2 _)
      (fun s hs => (hu s hs).1) hinj himgS
  have hval' : (flipped l k).value (xFlip Γ k x) =
      (∏ e, xFlip Γ k x e ^ (flipped l k).coord e) * ∏ a ∈ u,
        Matrix.trace (loopMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x))
          (xRightStep (xFlip Γ k x)) ((flipped l k).route a) ^ (flipped l k).mult a) := by
    unfold ATropicalPoint.value
    congr 1
    exact prod_image_pair _ (fun s => routeClass ((flipped l k).route s))
      (fun s => Matrix.trace (loopMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x))
        (xRightStep (xFlip Γ k x)) ((flipped l k).route s) ^ (flipped l k).mult s))
      (fun a ha b hb h => by
        obtain ⟨h1, h2⟩ := mult_trace_eq_of_routeClass_eq (flipped l k) (xFlip Γ k x) hx' ha hb h
        rw [h1]
        exact h2 _)
      (fun s hs => (mem_strands_flipped l k s (hu s hs).2).2 (hu s hs).1) hinj' himgS'
  have htr : ∀ a ∈ u, Matrix.trace (loopMatrix (Γ.flip k) (xLeftStep (xFlip Γ k x))
      (xRightStep (xFlip Γ k x)) ((flipped l k).route a) ^ (flipped l k).mult a) =
      (orbitProd l (crossWeight k l x) a * orbitProd l (crossWeight k l x) (srev l a)) ^
        l.mult a *
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route a) ^ l.mult a) := by
    intro a ha
    rw [mult_flipped l k hk (hu a ha).1 (hu a ha).2]
    exact trace_loopMatrix_flipped l k hk x (hx k) hx1 (hu a ha).1 (hu a ha).2 _
  have hsc : ∏ a ∈ u, (orbitProd l (crossWeight k l x) a *
      orbitProd l (crossWeight k l x) (srev l a)) ^ l.mult a =
      ∏ t ∈ l.strands, crossWeight k l x t := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun s => routeClass (l.route s))
      (t := l.strands.image fun s => routeClass (l.route s))
      (fun s hs => Finset.mem_image_of_mem _ hs), ← himgS, Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro a ha
    exact (prod_filter_routeClass l (crossWeight k l x)
      (fun s hs t ht h => crossWeight_eq_of_route_eq k l x hs ht h) (hu a ha).1).symm
  rw [hval, hval', Finset.prod_congr rfl htr, Finset.prod_mul_distrib, hsc,
    prod_crossWeight k l hk x, ← mul_assoc]
  congr 1
  exact prod_xFlip_zpow_tropAFlip Γ k hk x hx hx1 l.coord

end FlipValue

section FlipAtlas

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)
  (l : ATropicalPoint Γ)

/-- In every chart of the atlas of the `X`-space the canonical function of a tropical point is
the value, at the coordinates of that chart, of the canonical function of a tropical point of
the ribbon graph of the chart. -/
theorem exists_value_xAtlas_eq (w : List E) :
    ∃ l' : ATropicalPoint (flips Γ w), l'.value (xAtlas Γ w) = canonicalA Γ l := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨l, rfl⟩
  | append_singleton w k ih =>
    obtain ⟨l', h⟩ := ih
    have hfl : flips Γ (w ++ [k]) = (flips Γ w).flip k := by
      simp [flips, List.foldl_append]
    rw [hfl]
    by_cases hk : (flips Γ w).IsLoop k
    · rw [flip_of_isLoop _ _ hk, xAtlas_concat_of_isLoop Γ k w hk]
      exact ⟨l', h⟩
    · refine ⟨flipped l' k, ?_⟩
      rw [xAtlas_concat, value_flipped l' k hk (xAtlas Γ w) (xAtlas_ne_zero Γ w)
        (one_add_xAtlas_ne_zero Γ w k).1]
      exact h

/-- **`I_A` is equivariant under all the transition maps.** In the chart reached by the word
`w`, the canonical function is the canonical function of the point with the tropically flipped
coordinates on the flipped graph, evaluated at the coordinates of that chart. -/
theorem value_ofCoord_xAtlas_eq (w : List E) :
    (ATropicalPoint.ofCoord (tropAChart Γ l.coord w) : ATropicalPoint (flips Γ w)).value
      (xAtlas Γ w) = canonicalA Γ l := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w k ih =>
    have key : ∀ Δ : TrivalentRibbonGraph E, Δ = (flips Γ w).flip k →
        (ATropicalPoint.ofCoord (tropAChart Γ l.coord (w ++ [k])) : ATropicalPoint Δ).value
          (xAtlas Γ (w ++ [k])) = canonicalA Γ l := by
      rintro _ rfl
      rw [tropAChart_concat]
      by_cases hk : (flips Γ w).IsLoop k
      · rw [flip_of_isLoop _ _ hk, xAtlas_concat_of_isLoop Γ k w hk, tropAFlip_of_isLoop _ _ hk]
        exact ih
      · rw [xAtlas_concat]
        exact (value_flipped (ATropicalPoint.ofCoord (tropAChart Γ l.coord w)) k hk (xAtlas Γ w)
          (xAtlas_ne_zero Γ w) (one_add_xAtlas_ne_zero Γ w k).1).trans ih
    exact key _ (flips_concat Γ k w)

/-- **Membership in the semiring of good positive Laurent polynomials.** For every ribbon graph and
every tropical point of the `A`-space, the canonical function is a Laurent polynomial with
natural coefficients in the coordinates of every chart of the atlas of the `X`-space: it is a
good positive Laurent polynomial, an element of `L₊(X)`. -/
theorem canonicalA_mem_goodPositive_xAtlas : canonicalA Γ l ∈ goodPositive (xAtlas Γ) := by
  rw [goodPositive_eq (isPositiveAtlas_xAtlas Γ), Subsemiring.mem_iInf]
  intro w
  obtain ⟨l', h⟩ := exists_value_xAtlas_eq Γ l w
  rw [← h]
  exact value_mem_closure (flips Γ w) l' (xAtlas Γ w)

end FlipAtlas

end ConjectureProofs.FGDuality.IA
