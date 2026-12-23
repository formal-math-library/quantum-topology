/-
What figures show in embedded tubes.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Chart
import Canon.Homfly.GraphBasis.Proofs.Spanning.Drawable

/-!
# Figures in tubes

A tube is an embedding of a part of space over the unit square.  What a figure shows in a tube is
not changed by moves elsewhere, and a shown figure in an open set that meets the tube in a square
about its axis is in a smaller square.

## Main definitions

* `SkeinStructure.GraphBasis.overSquare`: the points over the unit square at given heights.
* `SkeinStructure.GraphBasis.tubeMid`: the heights of the middle of a tube and what follows towards
  a face.
* `SkeinStructure.GraphBasis.tubeHeights`: those of the tube.
* `SkeinStructure.GraphBasis.beyond`: the heights from one on.
* `SkeinStructure.GraphBasis.PointsIn`: the ribbons and coupons of a figure lie in a set.
* `SkeinStructure.GraphBasis.AgreeOff`: figures that agree outside a set.
* `SkeinStructure.GraphBasis.IsStraightOver`: at given heights of a tube there is one straight
  strand, or nothing.
* `SkeinStructure.GraphBasis.LeavesBand`: the coupons leave a band of a tube free.

## Main results

* `SkeinStructure.GraphBasis.IsShown.exists_radius`: a shown figure is near the axis.
* `SkeinStructure.GraphBasis.exists_band_radius`: small coupons leave bands free.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- The points over the unit square at the heights `H`. -/
def overSquare (H : Set ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ H}

/-- The heights of the middle of a tube, with all that follows towards a face above or below. -/
def tubeMid : Option Bool → Set ℝ
  | none => Ioo (3 / 8) (5 / 8)
  | some true => Ioo (3 / 8) 3
  | some false => Ioo (-2) (5 / 8)

/-- The heights of a tube. -/
def tubeHeights (e : Option Bool) : Set ℝ :=
  Icc (-1) 2 ∪ tubeMid e

/-- The heights from `z` on, upwards or downwards. -/
def beyond (up : Bool) (z : ℝ) : Set ℝ :=
  if up then Ici z else Iic z

/-- More heights give more points. -/
theorem overSquare_mono {H H' : Set ℝ} (h : H ⊆ H') : overSquare H ⊆ overSquare H' :=
  fun _ hp => ⟨hp.1, h hp.2⟩

/-- Over a compact interval these points are a compact set. -/
theorem isCompact_overSquare (a b : ℝ) : IsCompact (overSquare (Icc a b)) := by
  have e : overSquare (Icc a b) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc a b := by
    ext p
    exact and_assoc
  exact e ▸ isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

variable {C : Type u} [Category.{v} C] {G G' G'' : Figure C} {B B' O : Set (ℝ × ℝ × ℝ)}
  {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {H : Set ℝ} {x : Option C} {g : SpaceDiffeo}

/-- The ribbons and coupons of a figure lie in the set `O`. -/
def PointsIn (G : Figure C) (O : Set (ℝ × ℝ × ℝ)) : Prop :=
  (∀ z ∈ G.1, z.1 ∈ O) ∧ ∀ w ∈ G.2, ∀ q, w.1 q ∈ O

/-- A supported move keeps a figure in the set. -/
theorem PointsIn.map (h : PointsIn G O) (hg : IsSupportedIn g O) : PointsIn (G.map g) O := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hg.apply_mem_iff.2 (h.1 z hz)
  · rintro _ ⟨w, hw, rfl⟩ q
    exact hg.apply_mem_iff.2 (h.2 w hw q)

/-- Outside of `B` the figures have the same ribbons, and the second has no other points of
coupons. -/
def AgreeOff (B : Set (ℝ × ℝ × ℝ)) (G G' : Figure C) : Prop :=
  (∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 ∉ B → (z ∈ G.1 ↔ z ∈ G'.1)) ∧
    ∀ w ∈ G'.2, ∀ q, w.1 q ∉ B → ∃ w₀ ∈ G.2, w₀.1 q = w.1 q

/-- A figure agrees with itself. -/
theorem AgreeOff.refl (B : Set (ℝ × ℝ × ℝ)) (G : Figure C) : AgreeOff B G G :=
  ⟨fun _ _ => Iff.rfl, fun w hw _ _ => ⟨w, hw, rfl⟩⟩

/-- Figures agree outside of a larger set. -/
theorem AgreeOff.mono (h : AgreeOff B G G') (hB : B ⊆ B') : AgreeOff B' G G' :=
  ⟨fun z hz => h.1 z fun h' => hz (hB h'), fun w hw q hq => h.2 w hw q fun h' => hq (hB h')⟩

/-- Agreement in steps. -/
theorem AgreeOff.trans (h : AgreeOff B G G') (h' : AgreeOff B G' G'') : AgreeOff B G G'' :=
  ⟨fun z hz => (h.1 z hz).trans (h'.1 z hz), fun w hw q hq =>
    let ⟨w₁, hw₁, e₁⟩ := h'.2 w hw q hq
    let ⟨w₀, hw₀, e₀⟩ := h.2 w₁ hw₁ q (e₁ ▸ hq)
    ⟨w₀, hw₀, e₀.trans e₁⟩⟩

/-- A supported move changes a figure only in its support. -/
theorem agreeOff_map (G : Figure C) (hg : IsSupportedIn g B) : AgreeOff B G (G.map g) := by
  obtain ⟨Q, hQ, hQB, hfix⟩ := hg.2
  have hid : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 ∉ B →
      (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2) = z := fun z hz => by
    have hz' : z.1 ∉ Q := fun h => hz (hQB h)
    rw [hfix _ hz', Filter.EventuallyEq.fderiv_eq (eventually_of_mem
      (hQ.isClosed.isOpen_compl.mem_nhds hz') fun p hp => hfix p hp :
        ⇑g =ᶠ[𝓝 z.1] id), fderiv_id]
    rfl
  refine ⟨fun z hz => ⟨fun h => ⟨z, h, hid z hz⟩, ?_⟩, ?_⟩
  · rintro ⟨z, h, rfl⟩
    exact (congrArg (· ∈ G.1) (hid z (hg.apply_mem_iff.not.1 hz))).mpr h
  · rintro _ ⟨w, hw, rfl⟩ q hq
    exact ⟨w, hw, (hg.apply_eq (hg.apply_mem_iff.not.1 hq)).symm⟩

/-- Figures with a common part and parts in `B`. -/
theorem agreeOff_sup (rest : Figure C) {Γ Δ : Figure C} (hΓ : ∀ z ∈ Γ.1, z.1 ∈ B)
    (hΔ : PointsIn Δ B) : AgreeOff B (rest ⊔ Γ) (rest ⊔ Δ) :=
  ⟨fun z hz => ⟨fun h => h.elim Or.inl fun h' => absurd (hΓ z h') hz,
    fun h => h.elim Or.inl fun h' => absurd (hΔ.1 z h') hz⟩,
    fun w hw q hq => hw.elim (fun h => ⟨w, Or.inl h, rfl⟩) fun h => absurd (hΔ.2 w h q) hq⟩

/-- At the heights `H` of the tube `K` the figure is one straight upward strand of the colour `x`,
or nothing if there is no colour. -/
def IsStraightOver (K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (H : Set ℝ) (x : Option C) (G : Figure C) : Prop :=
  (∀ z, z.1 ∈ K '' overSquare H → (z ∈ G.1 ↔ ∃ c ∈ x, ∃ t ∈ H, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k,
    z = push K ((1 / 2, 1 / 2, t), (0, 0, a), (b, 0, k), c))) ∧
    ∀ w ∈ G.2, ∀ q, w.1 q ∉ K '' overSquare H

/-- Changes elsewhere keep a straight part. -/
theorem IsStraightOver.of_agreeOff (h : IsStraightOver K H x G) (ha : AgreeOff B G G')
    (hB : Disjoint B (K '' overSquare H)) : IsStraightOver K H x G' := by
  refine ⟨fun z hz => (ha.1 z fun h' => disjoint_left.1 hB h' hz).symm.trans (h.1 z hz),
    fun w hw q hq => ?_⟩
  obtain ⟨w₀, hw₀, e⟩ := ha.2 w hw q fun h' => disjoint_left.1 hB h' hq
  exact h.2 w₀ hw₀ q (e ▸ hq)

/-- The coupons leave a band of the tube `K` free. -/
def LeavesBand (K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (G : Figure C) : Prop :=
  ∃ lo hi : ℝ, -1 < lo ∧ lo < hi ∧ hi < 2 ∧ ∀ w ∈ G.2, ∀ q, w.1 q ∉ K '' overSquare (Icc lo hi)

/-- Changes elsewhere keep a free band. -/
theorem LeavesBand.of_agreeOff (h : LeavesBand K G) (ha : AgreeOff B G G')
    (hB : Disjoint B (K '' column)) : LeavesBand K G' := by
  obtain ⟨lo, hi, h1, h2, h3, h4⟩ := h
  refine ⟨lo, hi, h1, h2, h3, fun w hw q hq => ?_⟩
  obtain ⟨w₀, hw₀, e⟩ := ha.2 w hw q fun h' => disjoint_left.1 hB h' (image_mono
    (overSquare_mono (Icc_subset_Icc h1.le h3.le)) hq)
  exact h4 w₀ hw₀ q (e ▸ hq)

/-- Finitely many coupons of small diameter leave a band of every tube free. -/
theorem exists_band_radius {ι : Type*} [Finite ι] (K : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hc : ∀ i, ContinuousOn (K i) column) (hinj : ∀ i, InjOn (K i) column) (n : ℕ) :
    ∃ ρ > (0 : ℝ), ∀ (G : Figure C) (W : Fin n → (unitSquare → ℝ × ℝ × ℝ) × Arrow C),
      (∀ w ∈ G.2, ∃ i, W i = w) → (∀ w ∈ G.2, ∀ q q', dist (w.1 q) (w.1 q') < ρ) →
      ∀ b, LeavesBand (K b) G := by
  classical
  set h : ℝ := 3 / (2 * n + 4) with hh
  have hpos : 0 < h := by positivity
  let L : Fin (n + 1) → ℝ := fun i => -1 + (2 * i + 1) * h
  have hL : ∀ i, -1 < L i ∧ L i + h < 2 := fun i => by
    have hi : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have e : (2 * (n : ℝ) + 4) * h = 3 := by rw [hh]; field_simp
    constructor <;> simp only [L] <;> nlinarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _)]
  have hsep : ∀ i j : Fin (n + 1), i < j → L i + h < L j := fun i j hij => by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    simp only [L]
    nlinarith
  set band : Fin (n + 1) → Set (ℝ × ℝ × ℝ) := fun i => overSquare (Icc (L i) (L i + h))
  have hband : ∀ i, band i ⊆ column := fun i =>
    overSquare_mono (Icc_subset_Icc (hL i).1.le (hL i).2.le)
  have hKc : ∀ b i, IsCompact (K b '' band i) := fun b i =>
    (isCompact_overSquare _ _).image_of_continuousOn ((hc b).mono (hband i))
  have hKd : ∀ b i j, i ≠ j → Disjoint (K b '' band i) (K b '' band j) := fun b i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
    obtain rfl := hinj b (hband j hp') (hband i hp) e
    rcases lt_or_gt_of_ne hij with hlt | hlt <;>
      linarith [hsep _ _ hlt, hp.2.1, hp.2.2, hp'.2.1, hp'.2.2]
  have hgap : ∀ t : ι × Fin (n + 1) × Fin (n + 1), ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      t.2.1 ≠ t.2.2 → ∀ x ∈ K t.1 '' band t.2.1, ∀ y ∈ K t.1 '' band t.2.2, ρ ≤ dist x y :=
    fun t => by
    by_cases hij : t.2.1 = t.2.2
    · exact Eventually.of_forall fun ρ h => absurd hij h
    obtain ⟨r, hr, hlt⟩ := Metric.exists_pos_forall_lt_edist (hKc t.1 t.2.1)
      (hKc t.1 t.2.2).isClosed (hKd _ _ _ hij)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < r from NNReal.coe_pos.2 hr))]
      with ρ hρ _ x hx y hy
    have := hlt x hx y hy
    rw [edist_nndist, ENNReal.coe_lt_coe] at this
    exact (le_of_lt hρ).trans (le_of_lt (NNReal.coe_lt_coe.2 this))
  obtain ⟨ρ, hall, hρ⟩ := ((eventually_all.2 hgap).and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ, fun G W hW hsmall b => ?_⟩
  by_contra hno
  have hhit : ∀ i, ∃ j, W j ∈ G.2 ∧ ∃ q, (W j).1 q ∈ K b '' band i := fun i => by
    by_contra h'
    push Not at h'
    refine hno ⟨L i, L i + h, (hL i).1, by linarith, (hL i).2, fun w hw q => ?_⟩
    obtain ⟨j, rfl⟩ := hW w hw
    exact h' j hw q
  choose f hfG hfq using hhit
  obtain ⟨i, i', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨q, hq⟩ := hfq i
  obtain ⟨q', hq'⟩ := hfq i'
  rw [heq] at hq
  linarith [hall (b, i, i') hne _ hq _ hq', hsmall _ (hfG i') q q']

variable [MonoidalCategory C] [RightRigidCategory C] {S₀ S : DecoratedSurface C}
  {M : DecoratedCobordism S₀ S} {U : Set (ℝ × ℝ × ℝ)} {a b s : ℝ}

/-- **What a shown figure has in a tube is near the axis**, if the figure lies in a set that meets
the tube in a square about its axis. -/
theorem IsShown.exists_radius (hG : IsShown M G) (hGO : PointsIn G O)
    (hK : IsChartInto (drawingSpace M) (overSquare (Icc a b)) U K) (hs : 0 < s)
    (hmem : ∀ p ∈ overSquare (Icc a b), K p ∈ O → |p.1 - 1 / 2| < s ∧ |p.2.1 - 1 / 2| < s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < s ∧
      (∀ z ∈ G.1, ∀ p ∈ overSquare (Icc a b), z.1 = K p →
        |p.1 - 1 / 2| < ρ ∧ |p.2.1 - 1 / 2| < ρ) ∧
      ∀ w ∈ G.2, ∀ q, ∀ p ∈ overSquare (Icc a b), w.1 q = K p →
        |p.1 - 1 / 2| < ρ ∧ |p.2.1 - 1 / 2| < ρ := by
  obtain ⟨hU, hsub, hc, -, hmaps, -⟩ := hK
  obtain ⟨D, -, g, hg, he⟩ := hG
  set Q := overSquare (Icc a b) ∩ (⇑g ∘ K) ⁻¹' D.support
  have hsupp : IsCompact D.support :=
    (isCompact_iUnion fun r => isCompact_Icc.image (D.strand_contDiff r).continuous).union
      (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
        (D.plaque_contDiff c).continuous)
  have hQc : IsCompact Q := (isCompact_overSquare a b).of_isClosed_subset
    ((g.continuous.comp_continuousOn (hc.continuousOn.mono hsub)).preimage_isClosed_of_isClosed
      (isCompact_overSquare a b).isClosed hsupp.isClosed) inter_subset_left
  have hQO : ∀ p ∈ Q, K p ∈ O := by
    rintro p ⟨hp, hp'⟩
    have hcube : g (K p) ∈ openCube := (hg.apply_mem_iff.2 (hmaps (hsub hp))).2
    rcases hp' with hp' | hp'
    · obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 hp'
      have hmem' : ((D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
          (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) :
            (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ (G.map g).1 := by
        rw [← he]
        exact ⟨⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩,
          show D.strand r s ∈ openCube by rw [e]; exact hcube⟩
      obtain ⟨z, hz, ez⟩ := hmem'
      exact g.injective ((congrArg Prod.fst ez).trans e) ▸ hGO.1 z hz
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hp'
      have hmem' : ((unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) :
          (unitSquare → ℝ × ℝ × ℝ) × Arrow C) ∈ (G.map g).2 := by
        rw [← he]
        exact ⟨c, rfl⟩
      obtain ⟨w, hw, ew⟩ := hmem'
      exact g.injective ((congrFun (congrArg Prod.fst ew) ⟨q, hq⟩).trans e) ▸ hGO.2 w hw _
  set f : ℝ × ℝ × ℝ → ℝ := fun p => max |p.1 - 1 / 2| |p.2.1 - 1 / 2|
  have hf : ∀ p ∈ Q, f p < s := fun p hp => max_lt_iff.2 (hmem p hp.1 (hQO p hp))
  obtain ⟨ρ, hρ, hρs, hρQ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < s ∧ ∀ p ∈ Q, f p < ρ := by
    rcases Q.eq_empty_or_nonempty with h | h
    · exact ⟨s / 2, by linarith, by linarith, fun p hp => absurd hp (h ▸ notMem_empty p)⟩
    · obtain ⟨p₀, hp₀, hmax⟩ := hQc.exists_isMaxOn h (f := f) (by fun_prop)
      refine ⟨(f p₀ + s) / 2, ?_, by linarith [hf p₀ hp₀], fun p hp => ?_⟩
      · have : 0 ≤ f p₀ := le_max_of_le_left (abs_nonneg _)
        linarith
      · have : f p ≤ f p₀ := hmax hp
        linarith [hf p₀ hp₀]
  refine ⟨ρ, hρ, hρs, fun z hz p hp e => max_lt_iff.1 (hρQ p ⟨hp, ?_⟩),
    fun w hw q p hp e => max_lt_iff.1 (hρQ p ⟨hp, ?_⟩)⟩
  · have hmem' : (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2) ∈
        (innerFigure D.figure).1 := he ▸ mem_image_of_mem _ hz
    rw [mem_preimage, Function.comp_apply, ← e]
    exact D.fst_mem_support_of_mem_figure hmem'.1
  · obtain ⟨c, hc'⟩ : (⇑g ∘ w.1, w.2) ∈ (innerFigure D.figure).2 := he ▸ mem_image_of_mem _ hw
    rw [mem_preimage, Function.comp_apply, ← e]
    have e' : D.plaque c q = g (w.1 q) := congrFun (congrArg Prod.fst hc') q
    exact e' ▸ D.plaque_mem_support c q.2

end SkeinStructure.GraphBasis

end
