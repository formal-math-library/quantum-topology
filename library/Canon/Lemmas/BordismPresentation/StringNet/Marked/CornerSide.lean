import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossPieces
import Canon.Lemmas.BordismPresentation.StringNet.Marked.RimRun
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SlideSplit

/-!
# A corner of a loop on one side of a marked point

Below the centre of a disc let a loop round the centre be joined to a strand at its lower corners.
In the bent coordinates of the disc the part of the graph on one side of the centre has the colour
of the corner there as value. The two sides are treated together.

## Main definitions and results

* `BordismPresentation.StringNets.IsSide`: one side of the middle of the square.
* `BordismPresentation.StringNets.IsSide.hasValue`: the value of the part on this side.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- One side of the middle of the square: `p x` is the point at the distance `x` from the middle,
`o` is the end of the side, and the part from the distance `β / 2` on is `[a₁, a₂]`. -/
structure IsSide (β : ℝ) (p : ℝ → ℝ) (o a₁ a₂ : ℝ) : Prop where
  nonneg : 0 ≤ a₁
  lt : a₁ < a₂
  le_one : a₂ ≤ 1
  map_zero : p 0 = 1 / 2
  map_half : p (1 / 2) = o
  abs_sub : ∀ x, 0 ≤ x → |p x - 1 / 2| = x
  mem_iff : ∀ x, p x ∈ Icc a₁ a₂ ↔ x ∈ Icc (β / 2) (1 / 2)
  end_iff : ∀ x, p x = a₁ ∨ p x = a₂ ↔ x = β / 2 ∨ x = 1 / 2
  map_abs : ∀ y ∈ Icc a₁ a₂, p |y - 1 / 2| = y
  combination : ∀ k k' a b t : ℝ, (⟨p ((1 - t) * a + t * b), (1 - t) * k + t * k'⟩ : ℂ) =
    ((1 - t : ℝ) : ℂ) * ⟨p a, k⟩ + (t : ℂ) * ⟨p b, k'⟩

/-- The side on the right. -/
theorem isSide_right {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    IsSide β (fun x => 1 / 2 + x) 1 (1 / 2 + β / 2) 1 where
  nonneg := by linarith [hβ.1]
  lt := by linarith [hβ.2]
  le_one := le_rfl
  map_zero := add_zero _
  map_half := by norm_num
  abs_sub x hx := by rw [add_sub_cancel_left, abs_of_nonneg hx]
  mem_iff x := by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  end_iff x := or_congr ⟨fun h => by linarith, fun h => by linarith⟩
    ⟨fun h => by linarith, fun h => by linarith⟩
  map_abs y hy := by rw [abs_of_nonneg (by linarith [hy.1, hβ.1]), add_sub_cancel]
  combination k k' a b t := by apply Complex.ext <;> simp; ring

/-- The side on the left. -/
theorem isSide_left {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    IsSide β (fun x => 1 / 2 - x) 0 0 (1 / 2 - β / 2) where
  nonneg := le_rfl
  lt := by linarith [hβ.2]
  le_one := by linarith [hβ.1]
  map_zero := sub_zero _
  map_half := sub_self _
  abs_sub x hx := by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hx]
  mem_iff x := by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  end_iff x := or_comm.trans (or_congr ⟨fun h => by linarith, fun h => by linarith⟩
    ⟨fun h => by linarith, fun h => by linarith⟩)
  map_abs y hy := by rw [abs_of_nonpos (by linarith [hy.2, hβ.1])]; ring
  combination k k' a b t := by apply Complex.ext <;> simp; ring

/-- The points of the rim of a piece with a lower corner that are on the graph. -/
theorem corner_cases {α β X y : ℝ} (hβ : 0 < β) (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16)
    (hX : β / 2 ≤ X) (hy : 1 / 2 + β / 2 ≤ y)
    (hfr : X = β / 2 ∨ X = 1 / 2 ∨ y = 1 / 2 + β / 2 ∨ y = 7 / 8)
    (h : (∃ t ∈ Icc (0 : ℝ) 1, X = (1 - t) * α + t * (1 / 2) ∧
      y - X = (1 - t) * (1 / 2 - β) + t * (1 / 4)) ∨ X ≤ α ∧ (y - X = 1 / 2 - β ∨
        y - X = 1 / 2 + β ∨ X = α ∧ |y - X - 1 / 2| ≤ β)) :
    X = 3 * β / 2 ∧ y = 1 / 2 + β / 2 ∨ X = 1 / 2 ∧ y = 3 / 4 ∨
      X = β / 2 ∧ y = 1 / 2 + 3 * β / 2 := by
  rcases h with ⟨t, ht, rfl, h⟩ | ⟨h, h' | h' | ⟨rfl, h'⟩⟩
  · have ht1 := sub_nonneg.2 ht.2
    rcases hfr with h1 | h1 | h1 | h1
    · linarith [mul_nonneg ht.1 (show 0 ≤ 1 / 2 - α by linarith)]
    · have h2 : (1 - t) * (1 / 2 - α) = 0 := by linarith
      have h3 := (mul_eq_zero.1 h2).resolve_right (by linarith)
      exact .inr (.inl ⟨h1, by rw [h3] at h; linarith⟩)
    · linarith [mul_nonneg ht1 (show 0 ≤ α - 2 * β by linarith),
        mul_nonneg ht.1 (show 0 ≤ 1 / 4 - β by linarith)]
    · linarith [mul_nonneg ht1 (show 0 ≤ 1 / 4 - α + β by linarith)]
  · rcases hfr with h1 | h1 | h1 | h1
    · linarith
    · linarith
    · exact .inl ⟨by linarith, h1⟩
    · linarith
  · rcases hfr with h1 | h1 | h1 | h1
    · exact .inr (.inr ⟨h1, by linarith⟩)
    · linarith
    · linarith
    · linarith
  · have := abs_le.1 h'
    rcases hfr with h1 | h1 | h1 | h1 <;> linarith [this.1, this.2]

variable {S : Type s} {g : ℂ → S} {α β : ℝ} {p : ℝ → ℝ} {o a₁ a₂ : ℝ}

namespace IsSide

/-- The points of a side are in the square. -/
theorem mem_unitSquare (hp : IsSide β p o a₁ a₂) {x k : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2))
    (hk : k ∈ Icc (0 : ℝ) 1) : (⟨p x, k⟩ : ℂ) ∈ unitSquare := by
  have := abs_le.1 ((hp.abs_sub x hx.1).le.trans hx.2)
  exact ⟨⟨by linarith [this.1], by linarith [this.2]⟩, hk⟩

/-- The middle is in neither part. -/
theorem ne_half (hp : IsSide β p o a₁ a₂) (hβ : 0 < β) {y : ℝ} (hy : y ∈ Icc a₁ a₂) :
    y ≠ 1 / 2 := by
  rintro rfl
  have h1 := hp.map_abs _ hy
  rw [sub_self, abs_zero] at h1
  have := ((hp.mem_iff 0).1 (h1 ▸ hy)).1
  linarith

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

/-- The points of the piece on this side. -/
theorem mem_bentDisc_iff (hp : IsSide β p o a₁ a₂) (hd : IsEmbeddedDisc σ univ g) (hβ : 0 < β)
    {x k : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hk : k ∈ Icc (0 : ℝ) 1) :
    g ⟨p x, k⟩ ∈ bentDisc g '' (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) ↔
      β / 2 ≤ x ∧ k + x ∈ Icc (1 / 2 + β / 2) (7 / 8) := by
  rw [StringNets.mem_bentDisc_iff hd hp.nonneg hp.le_one (by linarith) (by norm_num)
    (hp.mem_unitSquare hx hk), hp.mem_iff, hp.abs_sub x hx.1, mem_Icc, and_iff_left hx.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A run on a level line from or to the middle that crosses the rim of the piece. -/
theorem isLegAt (hp : IsSide β p o a₁ a₂) (hd : IsEmbeddedDisc σ univ g) (hβ : 0 < β)
    (hα : α ≤ 1 / 2) {G : GraphData C S} {k x₀ : ℝ} {X : C} {e : Bool} (hk : k ∈ Icc (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo 0 α) (hkα : k + α ≤ 7 / 8)
    (hx : ∀ x, β / 2 ≤ x ∧ 1 / 2 + β / 2 ≤ k + x ↔ x₀ ≤ x)
    (hr : IsRun G g (cond e ⟨p α, k⟩ ⟨1 / 2, k⟩) (cond e ⟨1 / 2, k⟩ ⟨p α, k⟩) X) :
    IsLegAt G (bentDisc g) (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) ⟨⟨p x₀, k + x₀⟩, (X, e)⟩ := by
  have hz : bentDisc g ⟨p x₀, k + x₀⟩ = g ⟨p x₀, k⟩ := by
    simp only [bentDisc, hp.abs_sub x₀ hx₀.1.le, add_sub_cancel_right]
  have hγ : ∀ a b t : ℝ, (⟨p ((1 - t) * a + t * b), k⟩ : ℂ) =
      ((1 - t : ℝ) : ℂ) * ⟨p a, k⟩ + (t : ℂ) * ⟨p b, k⟩ := fun a b t => by
    rw [← hp.combination, show (1 - t) * k + t * k = k by ring]
  have hev : ∀ᶠ x in 𝓝[≠] x₀, (g ⟨p x, k⟩ ∈
      bentDisc g '' (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) ↔ x₀ ≤ x) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx₀.1 hx₀.2)] with x hx'
    rw [hp.mem_bentDisc_iff hd hβ ⟨hx'.1.le, by linarith [hx'.2]⟩ hk, ← hx, mem_Icc,
      and_iff_left (show k + x ≤ 7 / 8 by linarith [hx'.2])]
  rw [← hp.map_zero] at hr
  cases e
  · refine IsRun.isLegAt_line (γ := fun x => ⟨p x, k⟩) hγ (x₁ := 0) (x₂ := α) hr hx₀ hz ?_
    filter_upwards [hev] with x hx
    rw [hx]
    simp
  · refine IsRun.isLegAt_line_neg (γ := fun x => ⟨p x, k⟩) hγ (x₁ := α) (x₂ := 0) hr hx₀ hz ?_
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hne
    rw [hx]
    simpa using ⟨fun h => h.lt_of_ne' hne, le_of_lt⟩

variable {U : Set S} {G : ColouredGraph C σ U}

/-- **The points of the graph on one side**: the leg to the end of the side, and those of the loop
and of the strand joined to it. -/
theorem of_mem_support (hp : IsSide β p o a₁ a₂) (hd : IsEmbeddedDisc σ univ g) (hβ : 0 < β)
    (hβα : β ≤ α) (hα : α ≤ 1 / 2) {R : Set ℂ} (hR : ∀ z ∈ lowerBox β, z.re ∈ Icc a₁ a₂ → z ∈ R)
    {v : Fin G.numVertices} {q : List ℂ} (hst : G.IsStar g R v ⟨p α, 1 / 2 - β⟩ q)
    (hq : ∀ z ∈ q, z = ⟨1 / 2, 1 / 2 - β⟩ ∨ z = ⟨o, 1 / 4⟩ ∨ z = ⟨p α, 1 / 2 - β / 2⟩)
    (hs : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ G.support → z.re = 1 / 2 ∨ z ∈ boxRim α β) {w : ℂ}
    (hw : w ∈ unitSquare) (hwI : w.re ∈ Icc a₁ a₂) (hws : g w ∈ G.support) :
    w ∈ segment ℝ ⟨p α, 1 / 2 - β⟩ ⟨o, 1 / 4⟩ ∨ |w.re - 1 / 2| ≤ α ∧ (w.im = 1 / 2 - β ∨
      w.im = 1 / 2 + β ∨ |w.re - 1 / 2| = α ∧ |w.im - 1 / 2| ≤ β) := by
  have hα₀ := hβ.le.trans hβα
  have hm : (⟨p α, 1 / 2 - β⟩ : ℂ) ∈ unitSquare :=
    hp.mem_unitSquare ⟨hα₀, hα⟩ ⟨by linarith, by linarith⟩
  by_cases hlow : w ∈ lowerBox β
  · obtain ⟨-, -, -, hvm, -, hone, hedge⟩ := hst
    rcases hws with ⟨w', hw'⟩ | hx
    · obtain rfl := hone w' ⟨w, hR w hlow hwI, hw'.symm⟩
      exact .inl (hd.injOn hm hw (hvm.symm.trans hw') ▸ left_mem_segment ℝ _ _)
    · obtain ⟨e, t, ht, hx⟩ := mem_iUnion.1 hx
      obtain ⟨z, hz, w', hw', hwe⟩ := hedge e t ht ⟨w, hR w hlow hwI, hx.symm⟩
      have hz' : z ∈ unitSquare := by
        rcases hq z hz with rfl | rfl | rfl
        · exact ⟨by norm_num, by simp only; linarith, by simp only; linarith⟩
        · exact hp.map_half ▸ hp.mem_unitSquare ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩
        · exact hp.mem_unitSquare ⟨hα₀, hα⟩ ⟨by linarith, by linarith⟩
      obtain rfl := hd.injOn (isPiece_unitSquare.convex.segment_subset hm hz' hw') hw
        (hwe.trans hx)
      rcases hq z hz with rfl | rfl | rfl
      · obtain ⟨l, hl, rfl⟩ := mem_segment_iff_exists.1 hw'
        have h0 : (0 : ℝ) ≤ (1 - l) * α := mul_nonneg (sub_nonneg.2 hl.2) hα₀
        have h1 := hp.combination (1 / 2 - β) (1 / 2 - β) α 0 l
        rw [hp.map_zero, mul_zero, add_zero] at h1
        rw [← h1, hp.abs_sub _ h0]
        exact .inr ⟨mul_le_of_le_one_left hα₀ (sub_le_self _ hl.1), .inl (by simp only; ring)⟩
      · exact .inl hw'
      · obtain ⟨l, hl, rfl⟩ := mem_segment_iff_exists.1 hw'
        rw [← vertical_combination]
        refine .inr ⟨(hp.abs_sub α hα₀).le, .inr (.inr ⟨hp.abs_sub α hα₀, ?_⟩)⟩
        have h1 := mul_nonneg hl.1 hβ.le
        have h2 := mul_nonneg (sub_nonneg.2 hl.2) hβ.le
        exact abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩
  · rcases hs w ⟨hw, hlow⟩ hws with h | h | h
    · exact absurd h (hp.ne_half hβ hwI)
    · exact .inr ⟨h.1.le, .inr (.inr h)⟩
    · refine .inr ⟨h.2, ?_⟩
      rcases (abs_eq hβ.le).1 h.1 with h | h
      · exact .inr (.inl (by linarith))
      · exact .inl (by linarith)

variable [T2Space S]

/-- **The leg at the end of the side.** -/
theorem isLegAt_end (hp : IsSide β p o a₁ a₂) (hd : IsEmbeddedDisc σ univ g) (hβ : 0 < β)
    (hβα : 2 * β ≤ α) (hα : α ≤ 1 / 16) {a : C × Bool}
    (hr : IsRun G.toGraphData g (cond a.2 ⟨p α, 1 / 2 - β⟩ ⟨o, 1 / 4⟩)
      (cond a.2 ⟨o, 1 / 4⟩ ⟨p α, 1 / 2 - β⟩) a.1) (hv : g ⟨o, 1 / 4⟩ ∉ range G.vertex)
    (hs : ∀ w ∈ unitSquare, w.re ∈ Icc a₁ a₂ → g w ∈ G.support →
      w ∈ segment ℝ ⟨p α, 1 / 2 - β⟩ ⟨o, 1 / 4⟩ ∨ |w.re - 1 / 2| ≤ α) :
    IsLegAt G.toGraphData (bentDisc g) (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) (7 / 8))
      ⟨⟨o, 3 / 4⟩, a⟩ := by
  have hα₀ : 0 ≤ α := by linarith
  have ho := hp.abs_sub (1 / 2) (by norm_num)
  rw [hp.map_half] at ho
  have hz : (⟨o, 1 / 4⟩ : ℂ) ∈ unitSquare :=
    hp.map_half ▸ hp.mem_unitSquare ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩
  have hm : (⟨p α, 1 / 2 - β⟩ : ℂ) ∈ unitSquare :=
    hp.mem_unitSquare ⟨hα₀, by linarith⟩ ⟨by linarith, by linarith⟩
  refine IsRun.isLegAt_end G hd (fun h => ?_) (isPiece_unitSquare.convex.segment_subset hm hz) hr hv
    (by simp only [bentDisc, ho]; norm_num) ?_ ?_
  · have := hp.abs_sub α hα₀
    rw [show p α = o from congrArg Complex.re h, ho] at this
    linarith
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht₀, ht₁⟩
    have h0 := sub_nonneg.2 ht₁.le
    have h1 := mul_nonneg h0 hβ.le
    have h2 := mul_nonneg h0 (sub_nonneg.2 hβα)
    have h3 := mul_nonneg h0 (sub_nonneg.2 hα)
    have h4 := mul_nonneg ht₀.le (show 0 ≤ 1 / 32 - β by linarith)
    rw [← hp.map_half, ← hp.combination, hp.mem_bentDisc_iff hd hβ]
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · -- the other points near the end are far from it
    have hK : IsCompact (g '' (unitSquare ∩ {w | |w.re - 1 / 2| ≤ α})) :=
      (isCompact_unitSquare.inter_right (isClosed_le (by fun_prop)
        continuous_const)).image_of_continuousOn ((continuousOn_disc hd).mono inter_subset_left)
    have hzK : g ⟨o, 1 / 4⟩ ∉ g '' (unitSquare ∩ {w | |w.re - 1 / 2| ≤ α}) := by
      rintro ⟨w, ⟨hw, hwα⟩, h⟩
      obtain rfl := hd.injOn hw hz h
      rw [mem_ofPred_eq, ho] at hwα
      linarith
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with x hxK hxs ⟨z, hz, hzx⟩
    subst hzx
    have hb := bend_mem_unitSquare hp.nonneg hp.le_one (by linarith) (by norm_num) hz
    rcases hs _ hb hz.1 hxs with h | h
    · exact ⟨_, h, rfl⟩
    · exact absurd ⟨_, ⟨hb, h⟩, rfl⟩ hxK

variable [PivotalCategoryB C]

/-- **The value of the part of a graph on one side** of the middle. -/
theorem hasValue (hp : IsSide β p o a₁ a₂) (hd : IsEmbeddedDisc σ univ g) (hβ : 0 < β)
    (hβα : 4 * β ≤ α) (hα : α ≤ 1 / 16)
    (hs : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ G.support → z.re = 1 / 2 ∨ z ∈ boxRim α β)
    (hv : ∀ z ∈ unitSquare \ lowerBox β, g z ∈ range G.vertex → z.re = 1 / 2)
    {R : Set ℂ} (hR : ∀ z ∈ lowerBox β, z.re ∈ Icc a₁ a₂ → z ∈ R) {v : Fin G.numVertices}
    {q : List ℂ} (hst : G.IsStar g R v ⟨p α, 1 / 2 - β⟩ q)
    (hq : ∀ z ∈ q, z = ⟨1 / 2, 1 / 2 - β⟩ ∨ z = ⟨o, 1 / 4⟩ ∨ z = ⟨p α, 1 / 2 - β / 2⟩)
    {d : Bool} (hout : ∀ (j : ℕ) e, (G.halfEdges v)[j]? = some (e, d) →
      ∃ z, q[j]? = some z ∧ (z = ⟨1 / 2, 1 / 2 - β⟩ ∨ z = ⟨o, 1 / 4⟩)) {r i : C} {a : C × Bool}
    (h₁ : IsRun G.toGraphData g (cond d ⟨p α, 1 / 2 - β⟩ ⟨1 / 2, 1 / 2 - β⟩)
      (cond d ⟨1 / 2, 1 / 2 - β⟩ ⟨p α, 1 / 2 - β⟩) r)
    (h₂ : IsRun G.toGraphData g (cond a.2 ⟨p α, 1 / 2 - β⟩ ⟨o, 1 / 4⟩)
      (cond a.2 ⟨o, 1 / 4⟩ ⟨p α, 1 / 2 - β⟩) a.1)
    (h₃ : IsRun G.toGraphData g (cond (!d) ⟨p α, 1 / 2 + β⟩ ⟨1 / 2, 1 / 2 + β⟩)
      (cond (!d) ⟨1 / 2, 1 / 2 + β⟩ ⟨p α, 1 / 2 + β⟩) i)
    {L : List (Leg C)} (hL : ∀ x, x ∈ L ↔ x = ⟨⟨p (3 * β / 2), 1 / 2 + β / 2⟩, (r, d)⟩ ∨
      x = ⟨⟨o, 3 / 4⟩, a⟩ ∨ x = ⟨⟨p (β / 2), 1 / 2 + 3 * β / 2⟩, (i, !d)⟩)
    (hccw : IsCcwList ⟨p α, 1 / 2 - β + α⟩ Leg.point L) (hn : (L.map Leg.point).Nodup)
    (he : G.ends v = L.map Leg.colour) {s : List Bool} (hsg : L.map (fun x => x.colour.2) = s)
    (hrot : ∀ n < s.length, s.rotate n = s → n = 0) :
    HasValue G.toGraphData (bentDisc g) (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) L
      (G.vertexColour v ≫ castLine he) := by
  have hα₀ : α ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hm : (⟨p α, 1 / 2 - β⟩ : ℂ) ∈ unitSquare := hp.mem_unitSquare hα₀ ⟨by linarith, by linarith⟩
  have hsupp := fun w hw => hp.of_mem_support (w := w) hd hβ (by linarith) hα₀.2 hR hst hq hs hw
  have hbend : ∀ z ∈ Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) (7 / 8),
      (⟨z.re, z.im - |z.re - 1 / 2|⟩ : ℂ) ∈ unitSquare := fun z hz =>
    bend_mem_unitSquare hp.nonneg hp.le_one (by linarith) (by norm_num) hz
  obtain ⟨-, -, -, hvm, hlegs, hone, -⟩ := hst
  -- the only vertex
  have hvert : ∀ w ∈ unitSquare, w.re ∈ Icc a₁ a₂ → ∀ w', G.vertex w' = g w →
      w' = v ∧ w = ⟨p α, 1 / 2 - β⟩ := fun w hw hwI w' hw' => by
    by_cases hlow : w ∈ lowerBox β
    · obtain rfl := hone w' ⟨w, hR w hlow hwI, hw'.symm⟩
      exact ⟨rfl, hd.injOn hw hm (hw'.symm.trans hvm)⟩
    · exact absurd (hv w ⟨hw, hlow⟩ ⟨w', hw'⟩) (hp.ne_half hβ hwI)
  have ho := hp.abs_sub (1 / 2) (by norm_num)
  have hoI : o ∈ Icc a₁ a₂ := hp.map_half ▸ (hp.mem_iff _).2 ⟨by linarith, le_rfl⟩
  have hosq : (⟨o, 1 / 4⟩ : ℂ) ∈ unitSquare :=
    hp.map_half ▸ hp.mem_unitSquare ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩
  rw [hp.map_half] at ho
  have hpo : p α ≠ o := fun h => by
    have := hp.abs_sub α hα₀.1
    rw [h, ho] at this
    linarith
  have hrim : ∀ z ∈ frontier (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) (7 / 8)), z.re ∈ Icc a₁ a₂ ∧
      z.im ∈ Icc (1 / 2 + β / 2) (7 / 8) ∧ (|z.re - 1 / 2| = β / 2 ∨ |z.re - 1 / 2| = 1 / 2 ∨
        z.im = 1 / 2 + β / 2 ∨ z.im = 7 / 8) := fun z hz => by
    obtain ⟨h3, h4, h5⟩ := of_mem_frontier_box hz
    refine ⟨h3, h4, ?_⟩
    rw [← or_assoc, ← hp.end_iff, hp.map_abs _ h3, or_assoc]
    exact h5
  -- the legs
  have H : HasLegs G.toGraphData (bentDisc g) (Icc a₁ a₂ ×ℂ Icc (1 / 2 + β / 2) (7 / 8)) L := by
    refine hasLegs_of_isCcwList (isPiece_box hp.nonneg hp.le_one (by linarith) (by norm_num)).convex
      ?_ hccw hn (fun x hx => ?_) (fun x hx => ?_) (fun z hz hzs => ?_) fun z hz ⟨w', hw'⟩ => ?_
    · rw [interior_box]
      have h1 := (hp.mem_iff α).2 ⟨by linarith, hα₀.2⟩
      have h2 : ¬ (p α = a₁ ∨ p α = a₂) := by
        rw [hp.end_iff]
        rintro (h | h) <;> linarith
      rw [not_or] at h2
      exact ⟨⟨h1.1.lt_of_ne' h2.1, h1.2.lt_of_ne h2.2⟩, by simp only; linarith,
        by simp only; linarith⟩
    · rcases (hL x).1 hx with rfl | rfl | rfl
      · exact mem_frontier_box ((hp.mem_iff _).2 ⟨by linarith, by linarith⟩)
          ⟨le_rfl, by simp only; linarith⟩ (by simp)
      · exact mem_frontier_box hoI ⟨by simp only; linarith, by norm_num⟩
          ((hp.map_half ▸ (hp.end_iff _).2 (.inr rfl) : o = a₁ ∨ o = a₂).imp id .inl)
      · exact mem_frontier_box ((hp.mem_iff _).2 ⟨le_rfl, by linarith⟩)
          ⟨by simp only; linarith, by simp only; linarith⟩
          (((hp.end_iff _).2 (.inl rfl)).imp id .inl)
    · rcases (hL x).1 hx with rfl | rfl | rfl
      · have := hp.isLegAt hd hβ hα₀.2 (k := 1 / 2 - β) (x₀ := 3 * β / 2)
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
          (fun x => ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩) h₁
        rwa [show 1 / 2 - β + 3 * β / 2 = 1 / 2 + β / 2 by ring] at this
      · refine hp.isLegAt_end hd hβ (by linarith) hα h₂ (fun ⟨w', hw'⟩ => ?_)
          fun w hw hwI hws => (hsupp w hw hwI hws).imp_right And.left
        exact hpo (congrArg Complex.re (hvert _ hosq hoI w' hw').2).symm
      · have := hp.isLegAt hd hβ hα₀.2 (k := 1 / 2 + β) (x₀ := β / 2) ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)
          (fun x => ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩) h₃
        rwa [show 1 / 2 + β + β / 2 = 1 / 2 + 3 * β / 2 by ring] at this
    · obtain ⟨h3, h4, h5⟩ := hrim z hz
      have h6 := hp.map_abs _ h3
      have h7 := (hsupp _ (hbend z ⟨h3, h4⟩) h3 hzs).imp_left fun h =>
        (show ∃ t ∈ Icc (0 : ℝ) 1, |z.re - 1 / 2| = (1 - t) * α + t * (1 / 2) ∧
            z.im - |z.re - 1 / 2| = (1 - t) * (1 / 2 - β) + t * (1 / 4) by
          obtain ⟨t, ht, e⟩ := mem_segment_iff_exists.1 h
          rw [← hp.map_half, ← hp.combination] at e
          have e' : p ((1 - t) * α + t * (1 / 2)) = z.re := congrArg Complex.re e
          refine ⟨t, ht, ?_, (congrArg Complex.im e).symm⟩
          rw [← e', hp.abs_sub]
          linarith [mul_nonneg (sub_nonneg.2 ht.2) hα₀.1, ht.1])
      rcases corner_cases hβ hβα hα ((hp.mem_iff _).1 (h6.symm ▸ h3)).1 h4.1 h5 h7 with h | h | h
      · exact ⟨_, (hL _).2 (.inl rfl), Complex.ext (h.1 ▸ h6) h.2.symm⟩
      · exact ⟨_, (hL _).2 (.inr (.inl rfl)), Complex.ext (hp.map_half ▸ h.1 ▸ h6) h.2.symm⟩
      · exact ⟨_, (hL _).2 (.inr (.inr rfl)), Complex.ext (h.1 ▸ h6) h.2.symm⟩
    · obtain ⟨h3, h4, h5⟩ := hrim z hz
      have h6 := (hvert _ (hbend z ⟨h3, h4⟩) h3 w' hw').2
      have h7 : z.re = p α := congrArg Complex.re h6
      have h8 : z.im - |z.re - 1 / 2| = 1 / 2 - β := congrArg Complex.im h6
      rw [h7, hp.abs_sub α hα₀.1] at h5 h8
      rcases h5 with h | h | h | h <;> linarith
  obtain ⟨E, hE, -, himg, hdE⟩ := exists_bentChart hd (P := ∅) (by simp) hp.lt
    (show 1 / 2 + β / 2 < 7 / 8 by linarith) hp.nonneg hp.le_one (by linarith) (by norm_num)
  refine H.hasValue_vertex_image hE hdE himg ?_
    (fun w' ⟨z, hz, hzw⟩ => (hvert _ (hbend z hz) hz.1 w' hzw.symm).1) ⟨d, fun e hed => ?_⟩ he hsg
    hrot
  · rw [hvm, hp.mem_bentDisc_iff hd hβ hα₀ ⟨by linarith, by linarith⟩]
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hed
    obtain ⟨z, hz, hz'⟩ := hout j e hj
    obtain ⟨ψ, -, -, -, hψI, hψ⟩ := hlegs j _ z hj hz
    obtain ⟨t, ht, h⟩ : ∃ t ∈ Icc (0 : ℝ) 1, G.edge e t = g z := by
      have h1 := hψ 1 (right_mem_Icc.2 zero_le_one)
      have h2 := hψI (right_mem_Icc.2 zero_le_one)
      cases d
      · exact ⟨1 - ψ 1, ⟨by linarith [h2.2], by linarith [h2.1]⟩,
          by simpa [GraphData.germ] using h1⟩
      · exact ⟨ψ 1, h2, by simpa [GraphData.germ] using h1⟩
    refine ⟨t, ht, hz'.imp ?_ ?_⟩
    · rintro rfl hn
      have h3 := hp.mem_bentDisc_iff hd hβ (x := 0) (k := 1 / 2 - β) ⟨le_rfl, by norm_num⟩
        ⟨by linarith, by linarith⟩
      rw [hp.map_zero, ← h] at h3
      linarith [(h3.1 hn).1]
    · rintro rfl
      refine ⟨_, (hL _).2 (.inr (.inl rfl)), h.trans ?_⟩
      simp only [bentDisc, ho]
      norm_num

end IsSide

end BordismPresentation.StringNets
