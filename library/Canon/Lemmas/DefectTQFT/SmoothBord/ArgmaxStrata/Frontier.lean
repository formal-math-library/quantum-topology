/-
The frontier and finiteness conditions for the strata of the largest functions.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Basic
import Canon.Lemmas.OrientedStratified.LocalFrontier
import Mathlib.Analysis.Convex.Topology

/-!
# The frontier and finiteness conditions for the strata of the largest functions

On a compact manifold the strata of the largest functions are finitely many, and each one that meets
the closure of another lies in that closure.  The same holds in the interior of a compact manifold
with collars along which the strata are products.

## Main results

* `OrientedStratified.IsTransverseAt.exists_isOpen`: the sets of largest functions near a point.
* `OrientedStratified.exists_mem_nhds_of_collar`: these sets near the end of a collar.
* `OrientedStratified.isFrontierFinite_ofLargest`,
  `OrientedStratified.isFrontierFinite_ofLargest_of_isOpenEmbedding`: the frontier and finiteness
  conditions.
-/

open Set Filter Topology SignedModel

noncomputable section

universe u v

namespace OrientedStratified

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {V : Type v} [Fintype V] [LinearOrder V]
  {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M} {l : M → V → ℝ}

/-- Near a point the sets where given functions are the largest are connected, and those functions
that are largest at the point are so on the closure of each of these sets. -/
theorem IsTransverseAt.exists_isOpen {x : M} (h : IsTransverseAt a l x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, largest (l y) ⊆ largest (l x)) ∧
      (∀ t, IsPreconnected {y ∈ U | largest (l y) = t}) ∧
      ∀ b ∈ U, {y ∈ U | largest (l y) = largest (l x)} ⊆
        closure {y ∈ U | largest (l y) = largest (l b)} := by
  have hV := h.1
  obtain ⟨k, hk, j, rfl, c, -, hx, -, e, μ, he, hce⟩ := h.exists_isAdapted 1
  simp only [Nat.add_sub_cancel, sign_one, one_mul] at he hce
  have hex : ∀ i ≤ k, e i ∈ largest (l x) := fun i hi => by
    have h1 : ((Finset.Iic k).image e).card = k + 1 := by
      rw [Finset.card_image_of_injOn (by simpa using he.injOn), Nat.card_Iic]
    have h2 : largest (l x) ⊆ (Finset.Iic k).image e := fun v hv => by
      simpa using (hce x hx).2.2.1 v hv
    rw [Finset.eq_of_subset_of_card_le h2 (by omega)]
    exact Finset.mem_image_of_mem _ (by simpa using hi)
  -- the differences of the functions in the chart
  let d (z : Fin (k + j) → ℝ) : Fin (k + 1) → ℝ := Fin.cons 0 fun i => z (Fin.castAdd j i)
  have hd {y : M} (hy : y ∈ c.source) (i : Fin (k + 1)) :
      d (c y).2 i = μ y * (l y (e i) - l y (e 0)) := by
    induction i using Fin.cases with
    | zero => simp [d]
    | succ i => simpa [d] using (hce y hy).2.2.2 (Fin.castAdd j i) (by simp)
  have hdl (y : M) (hy : y ∈ c.source) (i : Fin (k + 1)) :
      e i ∈ largest (l y) ↔ ∀ i', d (c y).2 i' ≤ d (c y).2 i := by
    have hμ := (hce y hy).2.1
    simp only [hd hy, mul_le_mul_iff_right₀ hμ, sub_le_sub_iff_right]
    refine ⟨fun h i' => mem_largest.1 h _, fun h => ?_⟩
    obtain ⟨v, hv⟩ := largest_nonempty (l y)
    obtain ⟨i₀, hi₀, rfl⟩ := (hce y hy).2.2.1 v hv
    exact mem_largest.2 fun w => (mem_largest.1 hv w).trans (h ⟨i₀, Nat.lt_succ_of_le hi₀⟩)
  have hdc (z₁ z₂ : Fin (k + j) → ℝ) (r s : ℝ) (i : Fin (k + 1)) :
      d (r • z₁ + s • z₂) i = r * d z₁ i + s * d z₂ i := by
    induction i using Fin.cases <;> simp [d]
  -- a ball in the chart
  let κ (z : Fin (k + j) → ℝ) : M := c.symm ((c x).1, ⟨z, trivial⟩)
  obtain ⟨r, hr, hrc⟩ := Metric.isOpen_iff.1 (c.open_target.preimage
    (f := fun z : Fin (k + j) → ℝ => (((c x).1, ⟨z, trivial⟩) : SignedModel (fullSpace (k + j))))
    (by fun_prop)) (c x).2 (c.map_source hx)
  let B := Metric.ball ((c x).2 : Fin (k + j) → ℝ) r
  have hB : Convex ℝ B := convex_ball _ _
  have hκs {z : Fin (k + j) → ℝ} (hz : z ∈ B) : κ z ∈ c.source := c.map_target (hrc hz)
  have hκc {z : Fin (k + j) → ℝ} (hz : z ∈ B) : c (κ z) = ((c x).1, ⟨z, trivial⟩) :=
    c.right_inv (hrc hz)
  have hκ : ContinuousOn κ B := c.continuousOn_symm.comp (by fun_prop) hrc
  have hcomb {z₁ z₂ : Fin (k + j) → ℝ} (hz₁ : z₁ ∈ B) (hz₂ : z₂ ∈ B) {r s : ℝ} (hr : 0 ≤ r)
      (hs : 0 < s) (hrs : r + s = 1) (h : largest (l (κ z₂)) ⊆ largest (l (κ z₁))) :
      largest (l (κ (r • z₁ + s • z₂))) = largest (l (κ z₂)) := by
    have hz := hB hz₁ hz₂ hr hs.le hrs
    have hl {z} (hz : z ∈ B) (i : Fin (k + 1)) :
        e i ∈ largest (l (κ z)) ↔ ∀ i', d z i' ≤ d z i := by
      rw [hdl _ (hκs hz), hκc hz]
    ext v
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := (hce _ (hκs hz)).2.2.1 v hv
      obtain ⟨v₀, hv₀⟩ := largest_nonempty (l (κ z₂))
      obtain ⟨i₀, hi₀, rfl⟩ := (hce _ (hκs hz₂)).2.2.1 v₀ hv₀
      have h1 := (hl hz ⟨i, Nat.lt_succ_of_le hi⟩).1 hv ⟨i₀, Nat.lt_succ_of_le hi₀⟩
      have h2 := (hl hz₂ ⟨i₀, Nat.lt_succ_of_le hi₀⟩).1 hv₀
      have h3 := (hl hz₁ ⟨i₀, Nat.lt_succ_of_le hi₀⟩).1 (h hv₀) ⟨i, Nat.lt_succ_of_le hi⟩
      rw [hdc, hdc] at h1
      refine (hl hz₂ ⟨i, Nat.lt_succ_of_le hi⟩).2 fun i' => (h2 i').trans ?_
      nlinarith
    · obtain ⟨i, hi, rfl⟩ := (hce _ (hκs hz₂)).2.2.1 v hv
      refine (hl hz ⟨i, Nat.lt_succ_of_le hi⟩).2 fun i' => ?_
      have h2 := (hl hz₂ ⟨i, Nat.lt_succ_of_le hi⟩).1 hv i'
      have h3 := (hl hz₁ ⟨i, Nat.lt_succ_of_le hi⟩).1 (h hv) i'
      rw [hdc, hdc]
      exact add_le_add (mul_le_mul_of_nonneg_left h3 hr) (mul_le_mul_of_nonneg_left h2 hs.le)
  let U := c.source ∩ c ⁻¹' {p | p.1 = (c x).1 ∧ (p.2 : Fin (k + j) → ℝ) ∈ B}
  have hκU {z : Fin (k + j) → ℝ} (hz : z ∈ B) : κ z ∈ U :=
    ⟨hκs hz, by
      rw [mem_preimage, hκc hz]
      exact ⟨rfl, hz⟩⟩
  have hUκ {y : M} (hy : y ∈ U) : ∃ z ∈ B, κ z = y := by
    refine ⟨(c y).2, hy.2.2, ?_⟩
    change c.symm ((c x).1, (c y).2) = y
    rw [← hy.2.1]
    exact c.left_inv hy.1
  refine ⟨U, c.isOpen_inter_preimage ?_, ⟨hx, rfl, Metric.mem_ball_self hr⟩, fun y hy v hv => ?_,
    fun t => ?_, fun b hb y hy => ?_⟩
  · exact (isOpen_discrete {(c x).1}).preimage continuous_fst |>.inter
      (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd))
  · obtain ⟨i, hi, rfl⟩ := (hce y hy.1).2.2.1 v hv
    exact hex i hi
  · have : {y ∈ U | largest (l y) = t} = κ '' {z ∈ B | largest (l (κ z)) = t} := by
      ext y
      constructor
      · rintro ⟨hy, h⟩
        obtain ⟨z, hz, rfl⟩ := hUκ hy
        exact ⟨z, ⟨hz, h⟩, rfl⟩
      · rintro ⟨z, ⟨hz, h⟩, rfl⟩
        exact ⟨hκU hz, h⟩
    rw [this]
    refine Convex.isPreconnected (fun z₁ hz₁ z₂ hz₂ r s hr hs hrs => ?_) |>.image _
      (hκ.mono fun z hz => hz.1)
    refine ⟨hB hz₁.1 hz₂.1 hr hs hrs, ?_⟩
    rcases hs.eq_or_lt with rfl | hs
    · rw [add_zero] at hrs
      rw [hrs, one_smul, zero_smul, add_zero, hz₁.2]
    · rw [hcomb hz₁.1 hz₂.1 hr hs hrs (by rw [hz₁.2, hz₂.2]), hz₂.2]
  · obtain ⟨z₁, hz₁, rfl⟩ := hUκ hy.1
    obtain ⟨z₂, hz₂, rfl⟩ := hUκ hb
    have h1 : largest (l (κ z₂)) ⊆ largest (l (κ z₁)) := fun v hv => by
      obtain ⟨i, hi, rfl⟩ := (hce _ (hκs hz₂)).2.2.1 v hv
      exact hy.2 ▸ hex i hi
    have h2 : Tendsto (fun s : ℝ => κ ((1 - s) • z₁ + s • z₂)) (𝓝[>] 0) (𝓝 (κ z₁)) := by
      refine ((hκ.continuousAt (Metric.isOpen_ball.mem_nhds hz₁)).tendsto.comp
        (Continuous.tendsto' (by fun_prop) 0 _ (by simp))).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    exact ⟨hκU (hB hz₁ hz₂ (sub_nonneg.2 hs.2.le) hs.1.le (sub_add_cancel 1 s)),
      hcomb hz₁ hz₂ (sub_nonneg.2 hs.2.le) hs.1 (sub_add_cancel 1 s) h1⟩

variable {W : Type*} [TopologicalSpace W] {i : M → W}

section Collar

variable {m : ℕ} {N : Type*} [TopologicalSpace N] {V' : Type*} [Fintype V'] [LinearOrder V']
  {a' : MaximalAtlas (smoothGroupoid (fullSpace m)) N} {l' : N → V' → ℝ} {y : N}
  (h : IsTransverseAt a' l' y) {c : N × (Ici 0 : Set ℝ) → W} (hc : IsOpenEmbedding c)
  (hi : IsEmbedding i) (hci : ∀ p, c p ∈ range i ↔ 0 < (p.2 : ℝ)) {e : Finset V' → Finset V}
  (he : Function.Injective e) {δ : ℝ} (hδ : 0 < δ)
  (hl : ∀ x p, i x = c p → (p.2 : ℝ) < δ → largest (l x) = e (largest (l' p.1)))
include h hc hi hci he hδ hl

/-- Near the end of a collar the sets where given functions are the largest are connected, if along
the collar these sets are products. -/
theorem exists_subset_range_of_collar : ∃ O ∈ 𝓝 (c (y, halfLineZero)), O ⊆ range c ∧
    ∀ t, IsPreconnected {x | i x ∈ O ∧ largest (l x) = t} := by
  obtain ⟨U, hUo, hyU, -, hpre, -⟩ := h.exists_isOpen
  have hδo : IsOpen {r : (Ici 0 : Set ℝ) | (r : ℝ) < δ} :=
    isOpen_lt continuous_subtype_val continuous_const
  refine ⟨c '' (U ×ˢ {r : (Ici 0 : Set ℝ) | (r : ℝ) < δ}),
    (hc.isOpenMap _ (hUo.prod hδo)).mem_nhds ⟨(y, halfLineZero), ⟨hyU, hδ⟩, rfl⟩,
    image_subset_range _ _, fun t => ?_⟩
  have h1 : IsPreconnected {z ∈ U | e (largest (l' z)) = t} := by
    by_cases ht : t ∈ range e
    · obtain ⟨t, rfl⟩ := ht
      simpa only [he.eq_iff] using hpre t
    · convert isPreconnected_empty
      exact eq_empty_of_forall_notMem fun z hz => ht ⟨_, hz.2⟩
  have h2 : IsPreconnected {r : (Ici 0 : Set ℝ) | 0 < (r : ℝ) ∧ (r : ℝ) < δ} := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert isPreconnected_Ioo (a := (0 : ℝ)) (b := δ)
    exact Set.ext fun r => ⟨fun ⟨r, hr, hrr⟩ => hrr ▸ hr, fun hr => ⟨⟨r, hr.1.le⟩, hr, rfl⟩⟩
  rw [← hi.isInducing.isPreconnected_image]
  convert (h1.prod h2).image c hc.continuous.continuousOn
  ext w
  constructor
  · rintro ⟨x, ⟨⟨p, hp, hpx⟩, hxt⟩, rfl⟩
    exact ⟨p, ⟨⟨hp.1, (hl x p hpx.symm hp.2).symm.trans hxt⟩, (hci p).1 ⟨x, hpx.symm⟩, hp.2⟩, hpx⟩
  · rintro ⟨p, ⟨⟨hpU, hpt⟩, hp0, hpδ⟩, rfl⟩
    obtain ⟨x, hx⟩ := (hci p).2 hp0
    exact ⟨x, ⟨⟨p, ⟨hpU, hpδ⟩, hx.symm⟩, (hl x p hx hpδ).trans hpt⟩, hx⟩

theorem exists_mem_nhds_of_collar :
    ∃ O ∈ 𝓝 (c (y, halfLineZero)), ∀ t, IsPreconnected {x | i x ∈ O ∧ largest (l x) = t} :=
  let ⟨O, hO, _, hpre⟩ := exists_subset_range_of_collar h hc hi hci he hδ hl
  ⟨O, hO, hpre⟩

end Collar

variable [T2Space M] [SecondCountableTopology M] {s : ℤˣ}

/-- The frontier and finiteness conditions hold for the strata of the largest functions on a
manifold that is open in a compact space, if near each point outside it the sets where given
functions are the largest are connected. -/
theorem isFrontierFinite_ofLargest_of_isOpenEmbedding [CompactSpace W] (hi : IsOpenEmbedding i)
    (hW : ∀ w ∉ range i, ∃ O ∈ 𝓝 w, ∀ t, IsPreconnected {y | i y ∈ O ∧ largest (l y) = t})
    (h : ∀ x, IsTransverseAt a l x) : (Stratification.ofLargest s a l h).IsFrontierFinite univ := by
  have hcard x := (h x).card_largest_le
  have hS {x : M} {j : ℕ} : x ∈ (Stratification.ofLargest s a l h).stratum j ↔
      (largest (l x)).card + j = n + 1 := mem_stratumOf_largestSkeleton (hcard x)
  refine Stratification.isFrontierFinite_of_forall_exists (f := fun x => largest (l x))
    (fun {x y j} hxy hx => hS.2 (hxy ▸ hS.1 hx)) (fun x => ?_) i fun w => ?_
  · obtain ⟨U, hUo, hxU, hsub, hpre, hcl⟩ := (h x).exists_isOpen
    refine ⟨U, hUo, hxU, hpre, fun b hb y hy hxy => hcl b hb ⟨hy, ?_⟩⟩
    have h1 := hS.1 (hxy _ (hS.2 (Nat.add_sub_cancel' (hcard x))))
    have h2 := hcard x
    exact Finset.eq_of_subset_of_card_le (hsub y hy) (by omega)
  · by_cases hw : w ∈ range i
    · obtain ⟨x, rfl⟩ := hw
      obtain ⟨U, hUo, hxU, -, hpre, -⟩ := (h x).exists_isOpen
      refine ⟨i '' U, (hi.isOpenMap U hUo).mem_nhds ⟨x, hxU, rfl⟩, fun t => ?_⟩
      simpa only [hi.injective.mem_set_image] using hpre t
    · exact hW w hw

/-- **The frontier and finiteness conditions** hold for the strata of the largest functions on a
compact manifold. -/
theorem isFrontierFinite_ofLargest [CompactSpace M] (h : ∀ x, IsTransverseAt a l x) :
    (Stratification.ofLargest s a l h).IsFrontierFinite univ :=
  isFrontierFinite_ofLargest_of_isOpenEmbedding .id (fun w hw => (hw ⟨w, rfl⟩).elim) h

end OrientedStratified

end
