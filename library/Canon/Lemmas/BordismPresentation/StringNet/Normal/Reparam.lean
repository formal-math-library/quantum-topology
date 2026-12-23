import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimOrder
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Uniqueness
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LocalityDisc
import Canon.Lemmas.BordismPresentation.StringNet.Local.PathInDisc
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Square
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Value.Split

/-!
# Values in a changed coordinate of the square

A piecewise-linear positive embedding of the square onto itself keeps the cyclic order of the
points of its sides, so it carries the legs of a graph in the new coordinates to the legs in the
old ones and values to values.

## Main results

* `BordismPresentation.StringNets.ccw_comp_of_positive`: the cyclic order is kept.
* `BordismPresentation.StringNets.HasLegs.comp`: the legs.
* `BordismPresentation.StringNets.hasValue_comp_of_forest`: the value of a forest.
* `BordismPresentation.StringNets.hasValue_comp_reparam`: every value.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- A piecewise-linear positive embedding of the plane that maps the square onto itself. -/
structure IsSquareChange (κ : ℂ → ℂ) : Prop where
  continuous : Continuous κ
  injective : Function.Injective κ
  selection : ∀ w, PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) κ w
  image_square : κ '' unitSquare = unitSquare
  image_open : κ '' openUnitSquare = openUnitSquare

/-- Every point of a side is a frontier point. -/
theorem mem_frontier_of_notMem {z : ℂ} (hz : z ∈ unitSquare) (hz' : z ∉ openUnitSquare) :
    z ∈ frontier unitSquare :=
  ⟨subset_closure hz, fun h => hz' (interior_unitSquare ▸ h)⟩

variable {κ : ℂ → ℂ}

theorem IsSquareChange.mem_frontier (hκ : IsSquareChange κ) {z : ℂ}
    (hz : z ∈ frontier unitSquare) : κ z ∈ frontier unitSquare := by
  obtain ⟨h1, h2⟩ := frontier_unitSquare_subset hz
  refine mem_frontier_of_notMem (hκ.image_square ▸ mem_image_of_mem κ h1) fun h => h2 ?_
  rw [← hκ.image_open] at h
  obtain ⟨w, hw, e⟩ := h
  exact hκ.injective e ▸ hw

/-- Near a point only the members with the value of the map there are in use. -/
theorem eventually_member (hκ : IsSquareChange κ) (A : Finset (ℂ →ᵃ[ℝ] ℂ)) (z : ℂ) :
    ∀ᶠ w in 𝓝 z, ∀ T ∈ A, κ w = T w → T z = κ z := by
  rw [Finset.eventually_all]
  intro T _
  by_cases hT : T z = κ z
  · exact Eventually.of_forall fun w _ => hT
  · filter_upwards [(hκ.continuous.continuousAt.sub
      T.continuous_of_finiteDimensional.continuousAt).eventually_ne
        (sub_ne_zero.2 (Ne.symm hT))] with w hw e
    exact absurd (sub_eq_zero.2 e) hw

/-- Three equally spaced points of a line, at the first of which it is a frontier line, turn
positively round the centre if the inside is on their left. -/
theorem ccw_of_left {p w q : ℂ} (hp : p ∈ frontier unitSquare)
    (hp₁ : p + w ∈ frontier unitSquare) (hp₂ : p + (2 : ℝ) • w ∈ frontier unitSquare)
    (hq : q ∈ openUnitSquare) (hcross : 0 < cross w (q - p)) :
    Ccw squareCentre p (p + w) (p + (2 : ℝ) • w) := by
  have hc : squareCentre ∈ openUnitSquare := interior_unitSquare ▸ squareCentre_mem_interior
  have hleft : 0 < cross w (squareCentre - p) := by
    by_contra hn
    rw [not_lt] at hn
    -- an inner point on the line
    set a := cross w (q - p) with ha
    set b := cross w (squareCentre - p) with hb
    set r := q + (a / (a - b)) • (squareCentre - q) with hr
    have hab : 0 < a - b := by linarith
    have hr0 : r ∈ interior unitSquare := by
      refine isPiece_unitSquare.convex.interior.add_smul_sub_mem (interior_unitSquare ▸ hq)
        squareCentre_mem_interior ⟨div_nonneg hcross.le hab.le, (div_le_one hab).2 (by linarith)⟩
    have hw : w ≠ 0 := fun e => hcross.ne' (by simp [ha, e, cross])
    have hline : cross w (r - p) = 0 := by
      have : cross w (r - p) = a + a / (a - b) * (b - a) := by
        simp only [hr, ha, hb, cross, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        ring
      rw [this]
      field_simp
      ring
    obtain ⟨l, hl⟩ := exists_eq_smul_of_cross_eq_zero hw hline
    have hrl : r = p + l • w := by rw [← hl]; abel
    have hin : ∀ x ∈ frontier unitSquare, ∀ m k : ℝ, x = p + m • w → 0 ≤ k → k < 1 →
        ∀ y ∈ frontier unitSquare, ∀ n : ℝ, y = p + n • w → (1 - k) * l + k * n = m → False := by
      intro x hx m k hxm hk0 hk1 y hy n hyn hmn
      refine hx.2 ?_
      have : x = r + k • (y - r) := by
        rw [hxm, hyn, hrl, ← hmn]
        simp only [smul_sub, smul_add, smul_smul, add_smul, sub_smul, sub_mul, one_mul]
        abel
      rw [this]
      rcases hk0.eq_or_lt with rfl | hk0
      · simpa using hr0
      · exact isPiece_unitSquare.convex.openSegment_interior_closure_subset_interior hr0
          (subset_closure (isPiece_unitSquare.frontier_subset hy))
          ⟨1 - k, k, by linarith, hk0, by ring, by module⟩
    rcases le_total l 1 with h | h
    · rcases h.eq_or_lt with rfl | h
      · exact hp₁.2 (by simpa [hrl] using hr0)
      · refine hin _ hp₁ 1 ((1 - l) / (2 - l)) (by simp) (div_nonneg (by linarith) (by linarith))
          ((div_lt_one (by linarith)).2 (by linarith)) _ hp₂ 2 rfl ?_
        have : (2 : ℝ) - l ≠ 0 := by linarith
        field_simp
        ring
    · rcases h.eq_or_lt with rfl | h
      · exact hp₁.2 (by simpa [hrl] using hr0)
      · refine hin _ hp₁ 1 ((l - 1) / l) (by simp) (div_nonneg (by linarith) (by linarith))
          ((div_lt_one (by linarith)).2 (by linarith)) _ hp 0 (by simp) ?_
        have : l ≠ 0 := by linarith
        field_simp
        ring
  refine ccw_of_cross ?_ ?_ <;>
    simp only [cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] at hleft ⊢ <;> linarith

/-- One triple of points of the sides is kept counterclockwise. -/
theorem exists_ccw_triple (hκ : IsSquareChange κ) : ∃ a b c : ℝ, 0 ≤ a ∧ a < b ∧ b < c ∧ c < 1 ∧
    Ccw squareCentre (κ (rim a)) (κ (rim b)) (κ (rim c)) := by
  set z₀ : ℂ := ⟨1 / 2, 0⟩ with hz₀
  obtain ⟨u, hu, A, hA, hsel⟩ := hκ.selection z₀
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 (inter_mem hu (eventually_member hκ A z₀))
  obtain ⟨ρ, hρ, hhom⟩ := exists_homogeneous_of_selection convex_univ (mem_univ z₀) hr
    hκ.continuous.continuousOn (A := A) fun w hw => hsel w (hru hw.2).1
  set ε : ℝ := min (ρ / 4) (1 / 8)
  have hε : 0 < ε := lt_min (by linarith [hρ.1]) (by norm_num)
  have hε8 : ε ≤ 1 / 8 := min_le_right _ _
  set z₂ : ℂ := z₀ + ((2 * ε : ℝ) : ℂ) with hz₂
  have hdist : dist z₂ z₀ < ρ := by
    rw [dist_eq_norm, hz₂, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith [min_le_left (ρ / 4) (1 / 8 : ℝ), hρ.1]
  have hmid := (hhom z₂ ⟨mem_univ _, hdist⟩ (1 / 2) (by norm_num)).2
  -- an inner point next to the segment with one affine member on it
  have hto : Tendsto (fun δ : ℝ => z₂ + (δ : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z₂) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun δ : ℝ =>
      z₂ + (δ : ℂ) * Complex.I).tendsto' 0 z₂ (by simp))
  obtain ⟨δ, ⟨hδ₁, hδ₂⟩, hδ⟩ := (((hto.eventually (Metric.isOpen_ball.mem_nhds
    (show z₂ ∈ Metric.ball z₀ ρ from hdist))).and (hto.eventually (eventually_member hκ A z₂))).and
      (Ioo_mem_nhdsGT one_pos)).exists
  set q := z₂ + (δ : ℂ) * Complex.I with hq
  obtain ⟨hqu, hq₀⟩ := hru (Metric.ball_subset_ball hρ.2 hδ₁)
  obtain ⟨T, hT, eq⟩ := hsel q hqu
  have e₀ := hq₀ T hT eq
  have e₂ := hδ₂ T hT eq
  have hdet : 0 < LinearMap.det T.linear := by simpa using hA T hT
  have hqo : q ∈ openUnitSquare := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hq, hz₂, hz₀] <;> linarith [hδ.1, hδ.2]
  have hfr : ∀ x ∈ Icc (0 : ℝ) 1, rim (x / 4) ∈ frontier unitSquare := fun x hx =>
    rim_mem_frontier ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hrim : ∀ x ∈ Icc (0 : ℝ) 1, rim (x / 4) = ⟨x, 0⟩ := fun x hx => rim_bottom hx
  have r₀ : z₀ = rim ((1 / 2) / 4) := (hrim _ (by norm_num)).symm
  have r₁ : z₀ + (ε : ℂ) = rim ((1 / 2 + ε) / 4) := by
    rw [hrim _ ⟨by linarith, by linarith⟩]; apply Complex.ext <;> simp [hz₀]
  have r₂ : z₂ = rim ((1 / 2 + 2 * ε) / 4) := by
    rw [hrim _ ⟨by linarith, by linarith⟩]; apply Complex.ext <;> simp [hz₂, hz₀]
  refine ⟨(1 / 2) / 4, (1 / 2 + ε) / 4, (1 / 2 + 2 * ε) / 4, by norm_num, by linarith,
    by linarith, by linarith, ?_⟩
  rw [← r₀, ← r₁, ← r₂]
  have hp : κ (z₀ + (ε : ℂ)) = κ z₀ + (1 / 2 : ℝ) • (κ z₂ - κ z₀) := by
    rw [← hmid]
    congr 1
    rw [hz₂, add_sub_cancel_left, Complex.real_smul, ← Complex.ofReal_mul]
    congr 2
    ring
  have hw : κ z₂ = κ z₀ + (2 : ℝ) • ((1 / 2 : ℝ) • (κ z₂ - κ z₀)) := by
    rw [smul_smul]; norm_num
  have f₁ := hκ.mem_frontier (hfr (1 / 2 + ε) ⟨by linarith, by linarith⟩)
  have f₂ := hκ.mem_frontier (hfr (1 / 2 + 2 * ε) ⟨by linarith, by linarith⟩)
  rw [← r₁, hp] at f₁
  rw [← r₂] at f₂
  rw [hp]
  generalize hv : (1 / 2 : ℝ) • (κ z₂ - κ z₀) = v at hw f₁ ⊢
  rw [hw] at f₂ ⊢
  refine ccw_of_left (r₀ ▸ hκ.mem_frontier (hfr _ (by norm_num))) f₁ f₂
    (hκ.image_open ▸ mem_image_of_mem κ hqo) ?_
  have d₁ : κ z₂ - κ z₀ = T.linear (z₂ - z₀) := by
    rw [← e₀, ← e₂]; exact (T.linearMap_vsub z₂ z₀).symm
  have d₂ : κ q - κ z₀ = T.linear (q - z₀) := by
    rw [← e₀, eq]; exact (T.linearMap_vsub q z₀).symm
  rw [← hv, d₂, d₁, cross_smul_left, cross_map]
  refine mul_pos (by norm_num) (mul_pos hdet ?_)
  have e : cross (z₂ - z₀) (q - z₀) = 2 * ε * δ := by simp [cross, hq, hz₂]
  rw [e]
  exact mul_pos (by linarith) hδ.1

/-- **The cyclic order on the sides is kept.** -/
theorem ccw_comp_of_positive (hκ : IsSquareChange κ) {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c < 1) : Ccw squareCentre (κ (rim a)) (κ (rim b)) (κ (rim c)) := by
  let T : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 1}
  have hT : _root_.IsPreconnected T := by
    refine Convex.isPreconnected fun p hp r hr u v hu hv huv => ?_
    obtain ⟨p1, p2, p3, p4⟩ := hp
    obtain ⟨r1, r2, r3, r4⟩ := hr
    simp only [T, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul]
    rcases eq_or_lt_of_le hu with rfl | hu
    · obtain rfl : v = 1 := by linarith
      simp [r1, r2, r3, r4]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · positivity
      · linarith [mul_lt_mul_of_pos_left p2 hu, mul_le_mul_of_nonneg_left r2.le hv]
      · linarith [mul_lt_mul_of_pos_left p3 hu, mul_le_mul_of_nonneg_left r3.le hv]
      · linarith [mul_lt_mul_of_pos_left p4 hu, mul_le_mul_of_nonneg_left r4.le hv]
  have hne : ∀ {s t : ℝ}, 0 ≤ s → s < t → t < 1 →
      ¬ SameRay ℝ (κ (rim s) - squareCentre) (κ (rim t) - squareCentre) := fun h h' h'' =>
    not_sameRay isPiece_unitSquare.convex squareCentre_mem_interior
      (hκ.mem_frontier (rim_mem_frontier ⟨h, by linarith⟩))
      (hκ.mem_frontier (rim_mem_frontier ⟨by linarith, h''.le⟩))
      fun e => h'.ne (rim_injOn ⟨h, by linarith⟩ ⟨by linarith, h''⟩ (hκ.injective e))
  have hp : ∀ {f g : ℂ × ℂ × ℂ → ℂ}, Continuous f → Continuous g →
      IsOpen {x | 0 < cross (f x - squareCentre) (g x - squareCentre)} := fun hf hg =>
    isOpen_lt continuous_const (by unfold cross; fun_prop)
  have hopen : ∀ f g h : ℂ × ℂ × ℂ → ℂ, Continuous f → Continuous g → Continuous h →
      IsOpen {x | Ccw squareCentre (f x) (g x) (h x)} := by
    intro f g h hf hg hh
    simp only [Ccw, CcwVec, ofPred_or, ofPred_and]
    exact ((hp hf hg).inter (hp hg hh)).union
      (((hp hg hh).inter (hp hh hf)).union ((hp hh hf).inter (hp hf hg)))
  have hm : (fun p : ℝ × ℝ × ℝ => (κ (rim p.1), κ (rim p.2.1), κ (rim p.2.2))) '' T ⊆
      {x | Ccw squareCentre x.1 x.2.1 x.2.2} ∪ {x | Ccw squareCentre x.1 x.2.2 x.2.1} := by
    rintro - ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact CcwVec.total (hne h1 h2 (h3.trans h4)) (hne (h1.trans h2.le) h3 h4)
      (hne h1 (h2.trans h3) h4)
  have h₁ := hopen (fun x => x.1) (fun x => x.2.1) (fun x => x.2.2) (by fun_prop) (by fun_prop)
    (by fun_prop)
  have h₂ := hopen (fun x => x.1) (fun x => x.2.2) (fun x => x.2.1) (by fun_prop) (by fun_prop)
    (by fun_prop)
  have hcont : Continuous fun p : ℝ × ℝ × ℝ => (κ (rim p.1), κ (rim p.2.1), κ (rim p.2.2)) := by
    have := continuous_rim
    have := hκ.continuous
    fun_prop
  obtain ⟨a₀, b₀, c₀, g1, g2, g3, g4, g5⟩ := exists_ccw_triple hκ
  exact (hT.image _ hcont.continuousOn).subset_left_of_subset_union h₁ h₂
    (disjoint_left.2 fun x hx hx' => hx.asymm hx') hm
    ⟨_, ⟨(a₀, b₀, c₀), ⟨g1, g2, g3, g4⟩, rfl⟩, g5⟩ ⟨(a, b, c), ⟨ha, hab, hbc, hc⟩, rfl⟩

/-- Three points of the sides in counterclockwise order stay so. -/
theorem IsSquareChange.ccw (hκ : IsSquareChange κ) {x y z : ℂ} (hx : x ∈ frontier unitSquare)
    (hy : y ∈ frontier unitSquare) (hz : z ∈ frontier unitSquare)
    (h : Ccw squareCentre x y z) : Ccw squareCentre (κ x) (κ y) (κ z) := by
  obtain ⟨a, ha, rfl⟩ := exists_rim_eq (frontier_unitSquare_subset hx)
  obtain ⟨b, hb, rfl⟩ := exists_rim_eq (frontier_unitSquare_subset hy)
  obtain ⟨c, hc, rfl⟩ := exists_rim_eq (frontier_unitSquare_subset hz)
  have hc' : squareCentre ∈ openUnitSquare := interior_unitSquare ▸ squareCentre_mem_interior
  have hab : a ≠ b := fun e => CcwVec.ne h (e ▸ SameRay.refl _)
  have hbc : b ≠ c := fun e => CcwVec.ne h.rotate (e ▸ SameRay.refl _)
  have hca : c ≠ a := fun e => CcwVec.ne h.rotate.rotate (e ▸ SameRay.refl _)
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne hbc with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hca with h₃ | h₃
  · linarith
  · exact ccw_comp_of_positive hκ ha.1 h₁ h₂ hc.2
  · exact (ccw_comp_of_positive hκ hc.1 h₃ h₁ hb.2).rotate
  · exact absurd (ccw_rim hc' ha.1 h₃ h₂ hb.2) h.asymm
  · exact (ccw_comp_of_positive hκ hb.1 h₂ h₃ ha.2).rotate.rotate
  · exact absurd (ccw_rim hc' hb.1 h₁ h₃ hc.2).rotate.rotate.rotate (fun h' =>
      h.rotate.asymm h')
  · exact absurd (ccw_rim hc' hc.1 h₂ h₁ ha.2).rotate.rotate h.asymm
  · linarith

/-- A list of points of the sides in counterclockwise order stays so. -/
theorem isCcwList_map {A : Type u} (hκ : IsSquareChange κ) {l : List (Leg A)}
    (h : IsCcwList squareCentre Leg.point l) (hl : ∀ x ∈ l, x.point ∈ frontier unitSquare) :
    IsCcwList squareCentre Leg.point (l.map (moveLeg κ)) := by
  induction h with
  | nil => exact .nil
  | @cons a t h1 _ ih =>
    refine .cons (List.pairwise_map.2 (h1.imp_of_mem fun hx hy h' => ?_))
      (ih fun x hx => hl x (.tail _ hx))
    exact hκ.ccw (hl a List.mem_cons_self) (hl _ (.tail _ hx)) (hl _ (.tail _ hy)) h'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  {h : ℂ → S}

/-- The image of the square in the changed coordinates. -/
theorem IsSquareChange.image_comp (hκ : IsSquareChange κ) (h : ℂ → S) :
    (h ∘ κ) '' unitSquare = h '' unitSquare := by
  rw [Set.image_comp, hκ.image_square]

/-- **The legs in the changed coordinates are the legs moved.** -/
theorem HasLegs.comp (hκ : IsSquareChange κ) {G : GraphData C S} {L : List (Leg C)}
    (H : HasLegs G (h ∘ κ) unitSquare L) :
    HasLegs G h unitSquare (L.map (moveLeg κ)) := by
  have hback : ∀ z ∈ frontier unitSquare, ∃ w ∈ frontier unitSquare, κ w = z := fun z hz => by
    obtain ⟨h1, h2⟩ := frontier_unitSquare_subset hz
    obtain ⟨w, hw, rfl⟩ := hκ.image_square.symm ▸ h1
    exact ⟨w, mem_frontier_of_notMem hw fun ho => h2 (hκ.image_open ▸ mem_image_of_mem κ ho),
      rfl⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, fun z hz => ?_, fun z hz hs => ?_,
    fun z hz v hv => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hκ.mem_frontier (H.mem_frontier y hy)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e, τ, hτ, he, hc, hev⟩ := H.isLegAt y hy
    exact ⟨e, τ, hτ, he, hc, by simpa only [hκ.image_comp h] using hev⟩
  · have := H.nodup.map hκ.injective
    simpa [Function.comp_def] using this
  · refine IsCcwList.of_interior (z := squareCentre) ?_ isPiece_unitSquare.convex
      squareCentre_mem_interior hz (fun x hx => ?_) ?_
    rotate_left
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hκ.mem_frontier (H.mem_frontier y hy)
    · simpa [Function.comp_def] using H.nodup.map hκ.injective
    · exact isCcwList_map hκ (H.isCcw squareCentre squareCentre_mem_interior) H.mem_frontier
  · obtain ⟨w, hw, rfl⟩ := hback z hz
    obtain ⟨x, hx, rfl⟩ := H.exists_leg w hw hs
    exact ⟨_, List.mem_map_of_mem hx, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := hback z hz
    exact H.vertex_ne w hw v hv

variable [PivotalCategoryB C] [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}

omit [PivotalCategoryB C] [T2Space S] in
/-- The changed coordinates give a disc. -/
theorem IsSquareChange.isEmbeddedDisc (hκ : IsSquareChange κ) (hd : IsEmbeddedDisc σ U h) :
    IsEmbeddedDisc σ U (h ∘ κ) :=
  isEmbeddedDisc_comp hd hκ.continuous hκ.injective
    (mapsTo_iff_image_subset.2 hκ.image_square.subset)
    (mapsTo_iff_image_subset.2 hκ.image_open.subset) hκ.selection

/-- **The value of a forest in the changed coordinates is its value.** -/
theorem hasValue_comp_of_forest (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hκ : IsSquareChange κ)
    (hone : ∀ v w, G.vertex v ∈ h '' unitSquare → G.vertex w ∈ h '' unitSquare → v = w)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' unitSquare) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData (h ∘ κ) unitSquare L c) :
    HasValue G.toGraphData h unitSquare (L.map (moveLeg κ))
      (c ≫ castLine (map_colour_moveLeg κ L).symm) := by
  have hd' := hκ.isEmbeddedDisc hd
  have H := HasLegs.comp hκ (hasLegs_of_hasValue G hd' hv isPiece_unitSquare)
  have hi : (interior unitSquare).Nonempty := ⟨_, squareCentre_mem_interior⟩
  obtain ⟨L', c', hv'⟩ := exists_hasValue G hd isPiece_unitSquare
    (isTransverse_of_hasLegs G hd isPiece_unitSquare hi H)
  obtain ⟨a, ht⟩ := exists_turned
    ((hasLegs_of_hasValue G hd hv' isPiece_unitSquare).isRotated G hi H) c'
  have ha := ht.hasValue hv'
  suffices e : c ≫ castLine (map_colour_moveLeg κ L).symm = a by rwa [e]
  obtain ⟨st, hs⟩ := exists_isStopMap (h := h) G
  have hs' : IsStopMap G.toGraphData (h ∘ κ) (st ∘ κ) := fun z hz e τ hτ he =>
    hs _ (hκ.image_square ▸ mem_image_of_mem κ hz) e τ hτ he
  obtain ⟨nl, f, hN⟩ := exists_isNode G.toGraphData h unitSquare
  have hN' : IsNode G.toGraphData (h ∘ κ) unitSquare nl f := by
    cases hN with
    | empty hn => exact IsNode.empty fun v hv => hn v (hκ.image_comp h ▸ hv)
    | vertex v hv => exact IsNode.vertex v ((hκ.image_comp h).symm ▸ hv)
  have h1 := isForest_of_hasValue G hd' hs' hv isPiece_unitSquare
    (fun v w hv hw => hone v w (hκ.image_comp h ▸ hv) (hκ.image_comp h ▸ hw))
    (fun e he => hwhole e (hκ.image_comp h ▸ he)) hN'
  have h2 := isForest_of_hasValue G hd hs ha isPiece_unitSquare hone hwhole hN
  have hk : (L.map (moveLeg κ)).map (markLeg st) = L.map (markLeg (st ∘ κ)) := by
    simp [Function.comp_def]
  exact LetterPairing.IsForest.value_unique linePairing_isCyclic hC.isCentral hN.nodup_keys _
    le_rfl (h1.congr (by rw [legStops, legStops, hk]) (map_colour_moveLeg κ L).symm
      (by simp [Autonomous.castIso, castLine])) h2

/-- **Values in changed coordinates of the square**: the value with the legs moved. -/
theorem hasValue_comp_reparam (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hκ : IsSquareChange κ) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData (h ∘ κ) unitSquare L c) :
    HasValue G.toGraphData h unitSquare (L.map (moveLeg κ))
      (c ≫ castLine (map_colour_moveLeg κ L).symm) := by
  have hd' := hd.mono (subset_univ U)
  have hg := hκ.isEmbeddedDisc hd'
  let G' := G.ofSubset (subset_univ U')
  obtain ⟨G₀, v, ha, hv₀, hs⟩ := exists_starReplace (G := G') hg (z := squareCentre) hv
    (interior_unitSquare ▸ squareCentre_mem_interior) c
  obtain ⟨-, hq, hlen, -, hψ, hone, -⟩ := id hs
  have H := hasLegs_of_hasValue G₀ hg hv₀ isPiece_unitSquare
  refine hasValue_of_agreeOutside_disc hC G₀ G' hd' hg (hκ.image_comp h).subset
    (by rw [Set.image_comp, hκ.image_open]) ⟨ha.2, ha.1⟩ hv₀ hv ?_
  refine hasValue_comp_of_forest hC G₀ hd' hκ (fun u w hu hw => ?_) (fun e he => ?_) hv₀
  · rw [← hκ.image_comp h] at hu hw
    exact (hone u hu).trans (hone w hw).symm
  · rw [← hκ.image_comp h] at he
    have hsrc : G₀.source e = v := hone _ (by rw [← G₀.edge_zero]; exact he ⟨0, by simp, rfl⟩)
    obtain ⟨i, hi, hie⟩ :=
      List.getElem_of_mem ((G₀.mem_halfEdges v (e, true)).2 (by simpa using hsrc))
    obtain ⟨ψ, -, -, -, hψI, hgerm⟩ := hψ i _ _
      (List.getElem?_eq_getElem hi |>.trans (by rw [hie]))
      (List.getElem?_eq_getElem (l := L.map Leg.point) (by rw [hlen]; exact hi))
    have hz := hq _ (List.getElem_mem (l := L.map Leg.point) (n := i) (by rw [hlen]; exact hi))
    exact not_image_subset_of_mem_frontier G₀ H (hψI ⟨zero_le_one, le_rfl⟩) hz
      (by simpa [GraphData.germ] using hgerm 1 ⟨zero_le_one, le_rfl⟩) he

end BordismPresentation.StringNets
