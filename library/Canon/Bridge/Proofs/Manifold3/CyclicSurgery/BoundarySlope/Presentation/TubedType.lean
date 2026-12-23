/-
The type of a part of a closed tubed surface that is bordered by some of its circles.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Collar
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Surface.Basic.Witnesses.Invariants

/-!
# Parts of a tubed surface bordered by its circles

In an orientable closed manifold the tubed surface of a flat straight position is a closed
orientable surface, in which each circle has a collar, upwards into the straight surface and
downwards into the tube at it.  So a part that consists of the straight surface and some of the
tubes is a surface of some type, whose boundary consists of the circles off those tubes.

## Main results

* `CyclicSurgery.TubedPosition.isOrientableManifold_tubed`: the closed surface.
* `CyclicSurgery.TubedPosition.exists_isOfType_part`: the type of a part.
-/

open Set Function Metric Topology Real Surface

noncomputable section

namespace CyclicSurgery.TubedPosition

variable {W : Type} [TopologicalSpace W] (P : TubedPosition W)

/-- The point at angle `t * π / num` on the torus. -/
def rimPoint (t : ℝ) (u : Circle) : W := P.chart ((u, Circle.exp (π * t / P.num)), 0)

/-- The height test at the angle `t * π / num`. -/
theorem im_exp_pow_rim (t : ℝ) :
    ((Circle.exp (π * t / P.num) : ℂ) ^ P.num).im = sin (π * t) := by
  have h : (P.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.num_pos.ne'
  rw [im_exp_pow, show (P.num : ℝ) * (π * t / P.num) = π * t by field_simp]

/-- The tubed surface of a flat position in an orientable closed manifold is a closed orientable
surface. -/
theorem isOrientableManifold_tubed [T2Space W] [CompactSpace W] [SecondCountableTopology W]
    (hW : Canon.manifoldInterior 3 W = univ) (hor : Canon.IsOrientableManifold 3 W)
    (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
      ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0)) :
    Canon.manifoldInterior 2 P.tubed = univ ∧ Canon.IsOrientableManifold 2 P.tubed := by
  have hS := P.isProperlyEmbeddedSurface_tubed hflat
  have hbd : Canon.manifoldBoundary 2 P.tubed = ∅ := image_eq_empty.1
    (hS.boundary_eq.trans (by rw [Canon.manifoldBoundary_eq_empty_iff.2 hW, inter_empty]))
  have hint := Canon.manifoldBoundary_eq_empty_iff.1 hbd
  refine ⟨hint, ?_⟩
  obtain ⟨C, hC, -, -⟩ := P.exists_twoSidedCut hW hflat
  have : Nonempty C.surface := by
    rw [hC]
    refine ⟨⟨P.rimPoint 0 1, Or.inl ⟨(P.chart_mem_pieceOne _).2 ⟨le_rfl, ?_⟩,
      (P.chart_mem_pieceTwo _).2 ⟨le_rfl, ?_⟩⟩⟩⟩ <;> simp
  rw [← hC] at hint ⊢
  exact C.isOrientableManifold_surface hor hint

/-- Half the way into the tube next to a circle, as a fraction of the distance. -/
def tubeDepth (t : ℝ) : ℝ := max (-t) 0 / (3 * (1 + max (-t) 0))

theorem tubeDepth_nonneg (t : ℝ) : 0 ≤ tubeDepth t :=
  div_nonneg (le_max_right _ _) (by positivity)

theorem tubeDepth_lt (t : ℝ) : tubeDepth t < 1 / 3 := by
  have h : (0 : ℝ) ≤ max (-t) 0 := le_max_right _ _
  rw [tubeDepth, div_lt_iff₀ (by positivity)]
  linarith

theorem tubeDepth_of_nonneg {t : ℝ} (ht : 0 ≤ t) : tubeDepth t = 0 := by
  simp [tubeDepth, ht]

theorem tubeDepth_pos {t : ℝ} (ht : t < 0) : 0 < tubeDepth t := by
  rw [tubeDepth, max_eq_left (by linarith)]
  exact div_pos (by linarith) (by linarith)

/-- The collar of the circle `i`: upwards into the straight surface, downwards into the tube. -/
def rimCollar (i : ℕ) (p : Circle × ℝ) : W :=
  P.chart ((p.1, Circle.exp (π * (i + (-1) ^ (i + 1) * tubeDepth p.2) / P.num)), max p.2 0)

theorem rimCollar_mem_surface (i : ℕ) {p : Circle × ℝ} (ht : 0 ≤ p.2) :
    P.rimCollar i p ∈ P.surface := by
  have h : ((Circle.exp (π * ((i : ℝ) + (-1) ^ (i + 1) * tubeDepth p.2) / P.num) : ℂ) ^ P.num).im =
      0 := by
    rw [P.im_exp_pow_rim, tubeDepth_of_nonneg ht, mul_zero, add_zero, mul_comm π, sin_nat_mul_pi]
  exact ⟨(P.chart_mem_pieceOne _).2 ⟨le_max_right _ _, h.le⟩,
    (P.chart_mem_pieceTwo _).2 ⟨le_max_right _ _, h.ge⟩⟩

theorem rimCollar_mem_tubed (i : ℕ) (p : Circle × ℝ) : P.rimCollar i p ∈ P.tubed := by
  obtain ⟨u, t⟩ := p
  rcases le_or_gt 0 t with ht | ht
  · exact Or.inl (P.rimCollar_mem_surface i ht)
  · refine Or.inr ⟨(P.chart_mem_pieceOne _).2 ⟨le_max_right _ _, ?_⟩,
      (P.chart_mem_solid _).2 (max_le ht.le le_rfl)⟩
    simp only [P.im_exp_pow_rim]
    set a := tubeDepth t
    have ha := tubeDepth_nonneg t
    have ha' := tubeDepth_lt t
    have hs : 0 ≤ sin (π * a) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_right pi_pos.le (by linarith))
    rcases Nat.even_or_odd i with hi | hi
    · rw [(hi.add_one).neg_one_pow, show π * ((i : ℝ) + -1 * a) = -(π * a) + i * π by ring,
        sin_add_nat_mul_pi, hi.neg_one_pow, one_mul, sin_neg]
      linarith
    · rw [(hi.add_one).neg_one_pow, show π * ((i : ℝ) + 1 * a) = π * a + i * π by ring,
        sin_add_nat_mul_pi, hi.neg_one_pow]
      linarith

theorem continuous_rimCollar (i : ℕ) : Continuous (P.rimCollar i) := by
  have hd : Continuous tubeDepth := Continuous.div₀ (by fun_prop) (by fun_prop) fun t => by
    have : (0 : ℝ) ≤ max (-t) 0 := le_max_right _ _
    positivity
  exact P.isOpenEmbedding_chart.continuous.comp (by fun_prop)

/-- The collars of different circles are apart, and each is injective. -/
theorem rimCollar_inj {i k : ℕ} (hi : i < 2 * P.num) (hk : k < 2 * P.num) {p q : Circle × ℝ}
    (h : P.rimCollar i p = P.rimCollar k q) : i = k ∧ p = q := by
  obtain ⟨u, t⟩ := p
  obtain ⟨v, s⟩ := q
  obtain ⟨⟨rfl, hexp⟩, hmax⟩ : (u = v ∧ _) ∧ max t 0 = max s 0 := by
    simpa [Prod.ext_iff] using P.isOpenEmbedding_chart.injective h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
  have hn : (P.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.num_pos.ne'
  have hlin : ((i : ℝ) + (-1) ^ (i + 1) * tubeDepth t) =
      (k : ℝ) + (-1) ^ (k + 1) * tubeDepth s + m * (2 * P.num) := by
    field_simp at hm
    linarith
  have hb : ∀ (j : ℕ) (r : ℝ), |(-1 : ℝ) ^ (j + 1) * tubeDepth r| < 1 / 3 := fun j r => by
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (tubeDepth_nonneg r)]
    exact tubeDepth_lt r
  have hz : ((i : ℤ) - k - m * (2 * P.num)) = 0 := by
    refine Int.abs_lt_one_iff.1 ?_
    have h1 := abs_lt.1 (hb i t)
    have h2 := abs_lt.1 (hb k s)
    exact_mod_cast (abs_lt.2 ⟨by linarith, by linarith⟩ :
      |((i : ℝ) - k - m * (2 * P.num))| < 1)
  obtain rfl : m = 0 := by
    by_contra hm0
    rcases lt_or_gt_of_ne hm0 with h | h <;> nlinarith [hz]
  obtain rfl : i = k := by omega
  refine ⟨rfl, Prod.ext rfl ?_⟩
  have hd : tubeDepth t = tubeDepth s := by
    simpa using hlin
  rcases le_or_gt 0 t with ht | ht <;> rcases le_or_gt 0 s with hs | hs
  · simpa [ht, hs] using hmax
  · linarith [tubeDepth_pos hs, tubeDepth_of_nonneg ht]
  · linarith [tubeDepth_pos ht, tubeDepth_of_nonneg hs]
  · simp only [tubeDepth, max_eq_left (neg_nonneg.2 ht.le), max_eq_left (neg_nonneg.2 hs.le)] at hd
    rw [div_eq_div_iff (by linarith) (by linarith)] at hd
    show t = s
    linarith

/-- **The type of a part of the tubed surface.**  A closed connected part, off which the straight
surface is closed, that contains the circles of `R`, misses the tube next to each of them, and
contains a neighbourhood in the tubed surface of each of its points in the solid part off these
circles, is a surface of some type with the circles of `R` as its boundary. -/
theorem exists_isOfType_part [T2Space W] [CompactSpace W] [SecondCountableTopology W]
    (hW : Canon.manifoldInterior 3 W = univ) (hor : Canon.IsOrientableManifold 3 W)
    (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
      ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
    {Q : Set W} (hQ : IsClosed Q) (hQc : IsConnected Q) (hsQ : IsClosed (P.surface \ Q))
    (hQt : Q ⊆ P.tubed) (R : Finset ℕ) (hR : ∀ i ∈ R, i < 2 * P.num)
    (hRQ : ∀ i ∈ R, ∀ u, P.rimPoint i u ∈ Q)
    (hrim : ∀ i ∈ R, ∀ u (a : ℝ), 0 < a → a < 1 / 3 →
      P.rimPoint (i + (-1) ^ (i + 1) * a) u ∉ Q)
    (hin : ∀ y ∈ Q, y ∈ P.solid → (∃ i ∈ R, ∃ u, P.rimPoint i u = y) ∨
      ∃ O, IsOpen O ∧ y ∈ O ∧ O ∩ P.tubed ⊆ Q) :
    ∃ g, Surface.IsOfType Q g R.card 0 ∧
      ∀ y : Q, ¬ IsPlanarAt y ↔ ∃ i ∈ R, ∃ u, P.rimPoint i u = y := by
  classical
  obtain ⟨hint, hYo⟩ := P.isOrientableManifold_tubed hW hor hflat
  have hY := Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hint
  have hcyl : Canon.HasPlaneCharts (Circle × ℝ) := fun q => by
    obtain ⟨a, ha⟩ := Circle.exp_surjective q.1
    obtain ⟨c, hc, hce⟩ := isLocalHomeomorph_circleExp a
    refine ⟨(c.symm.prod (OpenPartialHomeomorph.refl ℝ)).trans
      Complex.equivRealProdCLM.symm.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
    have : q.1 ∈ c.target := by
      rw [← ha, hce]
      exact c.map_source hc
    simp [this]
  let κ : R → Circle × ℝ → P.tubed := fun i p => ⟨P.rimCollar i p, P.rimCollar_mem_tubed i p⟩
  have hκi : ∀ i, Injective (κ i) := fun i p q h =>
    (P.rimCollar_inj (hR i i.2) (hR i i.2) (congrArg Subtype.val h)).2
  have hκc : ∀ i, Continuous (κ i) := fun i => (P.continuous_rimCollar i).subtype_mk _
  have hκ : ∀ i, IsOpenEmbedding (κ i) := fun i =>
    .of_continuous_injective_isOpenMap (hκc i) (hκi i) fun _ hU =>
      Canon.isOpen_image_of_planeCharts hcyl hY hU (hκc i).continuousOn (hκi i).injOn
  let Q' : Set P.tubed := Subtype.val ⁻¹' Q
  let e : Q' ≃ₜ Q :=
    { toFun := fun y => ⟨(y : P.tubed), y.2⟩
      invFun := fun y => ⟨⟨y, hQt y.2⟩, y.2⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hQ'c : IsConnected Q' := by
    have := isConnected_iff_connectedSpace.1 hQc
    exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  have hκ0 : ∀ (i : R) z, (κ i (z, 0) : W) = P.rimPoint i z := fun i z => by
    show P.chart _ = P.chart _
    simp [tubeDepth_of_nonneg le_rfl]
  have hmem : ∀ i p, κ i p ∈ Q' ↔ 0 ≤ p.2 := by
    rintro i ⟨u, t⟩
    refine ⟨fun h => not_lt.1 fun ht => hrim i i.2 u (tubeDepth t) (tubeDepth_pos ht)
      (tubeDepth_lt t) ?_, fun ht => ?_⟩
    · have e : max t 0 = 0 := max_eq_right ht.le
      simpa [Q', κ, rimCollar, rimPoint, e] using h
    · -- the collar upwards is connected in the surface, so in the part
      have hray : IsPreconnected (P.rimCollar i '' ({u} ×ˢ Ici 0)) :=
        (isPreconnected_singleton.prod isPreconnected_Ici).image _
          (P.continuous_rimCollar i).continuousOn
      by_contra hout
      have hsub : P.rimCollar i '' ({u} ×ˢ Ici 0) ⊆ P.surface := by
        rintro _ ⟨p, hp, rfl⟩
        exact P.rimCollar_mem_surface i hp.2
      obtain ⟨y, hy, hyQ, hyo⟩ := isPreconnected_closed_iff.1 hray Q _ hQ hsQ
        (fun y hy => (em (y ∈ Q)).imp id fun h => ⟨hsub hy, h⟩)
        ⟨_, ⟨(u, 0), ⟨rfl, Set.self_mem_Ici⟩, rfl⟩,
          (show P.rimCollar i (u, 0) = P.rimPoint i u from hκ0 i u) ▸ hRQ i i.2 u⟩
        ⟨_, ⟨(u, t), ⟨rfl, ht⟩, rfl⟩, P.rimCollar_mem_surface i ht, hout⟩
      exact hyo.2 hyQ
  obtain ⟨g, n, hg, hnp⟩ := BordismPresentation.Markings.exists_isOfType_of_collars hY hYo hκ
    (fun i k hik => disjoint_left.2 fun y ⟨p, hp⟩ ⟨q, hq⟩ => hik (Subtype.ext
      (P.rimCollar_inj (hR i i.2) (hR k k.2) (congrArg Subtype.val (hp.trans hq.symm))).1))
    (Q := Q') (by
      have := isCompact_iff_compactSpace.1 P.isClosed_tubed.isCompact
      exact (hQ.preimage continuous_subtype_val).isCompact)
    hQ'c hmem fun y hy => by
      by_cases hys : (y : W) ∈ P.solid
      · rcases hin _ hy hys with ⟨i, hi, u, hu⟩ | ⟨O, hO, hyO, hOQ⟩
        · exact Or.inr ⟨⟨i, hi⟩, u, Subtype.ext ((hκ0 _ u).trans hu)⟩
        · exact Or.inl (mem_interior.2 ⟨Subtype.val ⁻¹' O,
            fun z hz => hOQ ⟨hz, z.2⟩, hO.preimage continuous_subtype_val, hyO⟩)
      · exact Or.inl (mem_interior.2 ⟨Subtype.val ⁻¹' (P.solid ∪ P.surface \ Q)ᶜ,
          fun z hz => by_contra fun h => hz (.inr ⟨z.2.resolve_right fun h' => hz (.inl h'.2), h⟩),
          (P.isClosed_solid.union hsQ).isOpen_compl.preimage continuous_subtype_val,
          fun h => h.elim hys fun h' => h'.2 hy⟩)
  have hnp' : ∀ y : Q, ¬ IsPlanarAt y ↔ ∃ i ∈ R, ∃ u, P.rimPoint i u = y := fun y => by
    rw [← isPlanarAt_homeomorph_iff e.symm, hnp]
    constructor
    · rintro ⟨i, u, h⟩
      exact ⟨i, i.2, u, (hκ0 i u).symm.trans (congrArg Subtype.val h)⟩
    · rintro ⟨i, hi, u, h⟩
      exact ⟨⟨i, hi⟩, u, Subtype.ext ((hκ0 _ u).trans h)⟩
  have hg' : Surface.IsOfType Q g n 0 := hg.of_homeomorph e
  obtain rfl : n = R.card := by
    -- the circles, counted
    let C : R → Set Q := fun i => {y | ∃ u, P.rimPoint i u = y}
    have hpt : ∀ (i : R) u, P.rimPoint i u ∈ Q := fun i u =>
      hRQ i i.2 u
    let c : ∀ i : R, C(Circle, Q) := fun i => ⟨fun u => ⟨P.rimPoint i u, hpt i u⟩,
      Continuous.subtype_mk (P.isOpenEmbedding_chart.continuous.comp (by fun_prop)) _⟩
    have hC : ∀ i, C i = range (c i) := fun i => ext fun y =>
      ⟨fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩, fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩⟩
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have hset : {y : Q | ¬ IsPlanarAt y} = ⋃ i, C i := by
      ext y
      simp [hnp', C]
    rw [← hg'.card_connectedComponents_not_isPlanarAt,
      FinitePieces.card_connectedComponents_congr
        (show {y : Q // ¬ IsPlanarAt y} ≃ₜ ↥(⋃ i, C i) from Homeomorph.setCongr hset),
      FinitePieces.card_connectedComponents
        (fun i => hC i ▸ isConnected_range (c i).continuous)
        (fun i => hC i ▸ (isCompact_range (c i).continuous).isClosed)
        (fun i k hik => show Disjoint (C i) (C k) from disjoint_left.2 fun y ⟨u, hu⟩ ⟨v, hv⟩ =>
          hik (Subtype.ext
          (P.rimCollar_inj (hR i i.2) (hR k k.2) (p := (u, 0)) (q := (v, 0))
            (((hκ0 i u).trans (hu.trans hv.symm)).trans (hκ0 k v).symm)).1)),
      Nat.card_eq_finsetCard]
  exact ⟨g, hg', hnp'⟩

end CyclicSurgery.TubedPosition

end
