/-
Homeomorphisms of the square which turn its boundary and fix one edge.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.CalculusProduct

/-!
# Turning the boundary of a square

The square, with coordinates `(s, τ)`, is the cone with apex `(1 / 2, 1)` over its three edges
away from `τ = 1`, read on the segment from `(0, 1)` through `(0, 0)` and `(1, 0)` to `(1, 1)`.
An increasing map of the segment which fixes its ends gives a homeomorphism of the square which
moves the three edges by that map and fixes the fourth.  Two such maps are used for the
Frobeniusators: one folds the edge `τ = 0` into the half of the edge `s = 0` next to it, the
other opens a part of the edge `τ = 0` onto the whole of it.

## Main results

* `BordismPresentation.Rigidity.exists_square_homeomorph`: the homeomorphism of a map of the
  segment.
* `BordismPresentation.Rigidity.exists_foldingSquare`,
  `BordismPresentation.Rigidity.exists_openingSquare`: the two homeomorphisms.
-/

open Set Function
open scoped unitInterval
open BordismPresentation.Fold (coneWidth coneHeight coneEdgeWidth coneEdgeHeight cone_mem
  cone_eq_iff exists_cone_eq coneEdge_cases)

noncomputable section

namespace BordismPresentation.Rigidity

/-- The point of the cone at `(a, t)`. -/
def conePoint (p : I × I) : I × I :=
  (⟨coneWidth p.1 p.2, (cone_mem p.1 p.2).1⟩, ⟨coneHeight p.1 p.2, (cone_mem p.1 p.2).2⟩)

/-- The cone is continuous. -/
theorem continuous_conePoint : Continuous conePoint := by
  have hw : Continuous fun p : I × I => coneWidth p.1 p.2 := by
    unfold coneWidth coneEdgeWidth; fun_prop
  have hh : Continuous fun p : I × I => coneHeight p.1 p.2 := by
    unfold coneHeight coneEdgeHeight; fun_prop
  exact (hw.subtype_mk _).prodMk (hh.subtype_mk _)

/-- The cone covers the square. -/
theorem surjective_conePoint : Surjective conePoint := fun q => by
  obtain ⟨a, t, hw, hh⟩ := exists_cone_eq q.1 q.2
  exact ⟨(a, t), Prod.ext (Subtype.ext hw) (Subtype.ext hh)⟩

/-- Two points of the cone agree only at the apex. -/
theorem conePoint_eq_iff (p q : I × I) :
    conePoint p = conePoint q ↔ (p.1 = q.1 ∨ (p.2 : ℝ) = 1) ∧ p.2 = q.2 := by
  rw [← cone_eq_iff]
  simp [conePoint, Subtype.ext_iff]

/-- An increasing map of the segment which fixes the ends gives a homeomorphism of the square:
it fixes the edge `τ = 1`, keeps the others away from it, carries the boundary onto the boundary
and moves the cone by the map. -/
theorem exists_square_homeomorph {φ : I → I} (hφ : Continuous φ) (hmono : StrictMono φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    ∃ G : I × I ≃ₜ I × I, (∀ p, G (conePoint p) = conePoint (φ p.1, p.2)) ∧
      ∀ s, G (s, 1) = (s, 1) := by
  have hs : Surjective φ := fun y => by
    have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
    refine intermediate_value_univ (0 : I) 1 hφ ?_
    rw [h0, h1]
    exact ⟨y.2.1, y.2.2⟩
  have hc : Continuous fun p : I × I => conePoint (φ p.1, p.2) :=
    continuous_conePoint.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  have hcs : Surjective fun p : I × I => conePoint (φ p.1, p.2) := fun q => by
    obtain ⟨⟨a, t⟩, rfl⟩ := surjective_conePoint q
    obtain ⟨b, rfl⟩ := hs a
    exact ⟨(b, t), rfl⟩
  let G := Topology.IsQuotientMap.homeomorphOfKerEq
    (Topology.IsQuotientMap.of_compact_t2 continuous_conePoint surjective_conePoint)
    (Topology.IsQuotientMap.of_compact_t2 hc hcs) fun p q => by
      simp [conePoint_eq_iff, hmono.injective.eq_iff]
  have hG : ∀ p, G (conePoint p) = conePoint (φ p.1, p.2) := fun p =>
    Topology.IsQuotientMap.homeomorphOfKerEq_apply _ _ _ p
  refine ⟨G, hG, fun s => ?_⟩
  rcases le_total (s : ℝ) (1 / 2) with hs' | hs'
  · have e : (s, (1 : I)) = conePoint (0, ⟨2 * s, by linarith [s.2.1], by linarith⟩) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show (s : ℝ) = coneWidth ((0 : I) : ℝ) (2 * s)
        norm_num [coneWidth, coneEdgeWidth]
      · show (1 : ℝ) = coneHeight ((0 : I) : ℝ) (2 * s)
        norm_num [coneHeight, coneEdgeHeight]
    rw [e, hG, h0]
  · have e : (s, (1 : I)) = conePoint (1, ⟨2 - 2 * s, by linarith [s.2.2], by linarith⟩) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show (s : ℝ) = coneWidth ((1 : I) : ℝ) (2 - 2 * s)
        norm_num [coneWidth, coneEdgeWidth]
        linarith
      · show (1 : ℝ) = coneHeight ((1 : I) : ℝ) (2 - 2 * s)
        norm_num [coneHeight, coneEdgeHeight]
    rw [e, hG, h1]

/-- The value of such a homeomorphism at a point of the three edges. -/
theorem apply_edge {φ : I → I} {G : I × I ≃ₜ I × I}
    (hG : ∀ p, G (conePoint p) = conePoint (φ p.1, p.2)) {q : I × I} {a : I}
    (hw : coneEdgeWidth a = q.1) (hh : coneEdgeHeight a = q.2) {x y : ℝ}
    (hx : coneEdgeWidth (φ a) = x) (hy : coneEdgeHeight (φ a) = y) :
    ((G q).1 : ℝ) = x ∧ ((G q).2 : ℝ) = y := by
  have e : q = conePoint (a, 0) := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (q.1 : ℝ) = coneWidth (a : ℝ) ((0 : I) : ℝ)
      simp [coneWidth, hw]
    · show (q.2 : ℝ) = coneHeight (a : ℝ) ((0 : I) : ℝ)
      simp [coneHeight, hh]
  rw [e, hG]
  constructor
  · show coneWidth (φ a : ℝ) ((0 : I) : ℝ) = x
    simp [coneWidth, hx]
  · show coneHeight (φ a : ℝ) ((0 : I) : ℝ) = y
    simp [coneHeight, hy]

/-- The value of the left, lower and right edge at a parameter. -/
theorem edge_left {a : ℝ} (h : a ≤ 1 / 4) : coneEdgeWidth a = 0 ∧ coneEdgeHeight a = 1 - 4 * a := by
  rcases coneEdge_cases a with ⟨-, b, c⟩ | ⟨a', -, b, c⟩ | ⟨a', b, c⟩
  · exact ⟨b, c⟩
  · exact ⟨by rw [b]; linarith, by rw [c]; linarith⟩
  · linarith

/-- The lower edge. -/
theorem edge_bottom {a : ℝ} (h : 1 / 4 ≤ a) (h' : a ≤ 3 / 4) :
    coneEdgeWidth a = 2 * a - 1 / 2 ∧ coneEdgeHeight a = 0 := by
  rcases coneEdge_cases a with ⟨a', b, c⟩ | ⟨-, -, b, c⟩ | ⟨a', b, c⟩
  · exact ⟨by rw [b]; linarith, by rw [c]; linarith⟩
  · exact ⟨b, c⟩
  · exact ⟨by rw [b]; linarith, by rw [c]; linarith⟩

/-- The right edge. -/
theorem edge_right {a : ℝ} (h : 3 / 4 ≤ a) :
    coneEdgeWidth a = 1 ∧ coneEdgeHeight a = 4 * a - 3 := by
  rcases coneEdge_cases a with ⟨a', b, c⟩ | ⟨-, a', b, c⟩ | ⟨-, b, c⟩
  · linarith
  · exact ⟨by rw [b]; linarith, by rw [c]; linarith⟩
  · exact ⟨b, c⟩

/-- **Folding an edge into the next one.**  A homeomorphism of the square fixes `τ = 1`, carries
the edge `τ = 0` onto the lower half of `s = 0`, backwards, that edge onto its upper half, and
the edge `s = 1` into the boundary. -/
theorem exists_foldingSquare : ∃ G : I × I ≃ₜ I × I, (∀ s, G (s, 1) = (s, 1)) ∧
    (∀ s, ((G (s, 0)).1 : ℝ) = 0 ∧ ((G (s, 0)).2 : ℝ) = (1 - (s : ℝ)) / 2) ∧
    (∀ τ, ((G (0, τ)).1 : ℝ) = 0 ∧ ((G (0, τ)).2 : ℝ) = (1 + (τ : ℝ)) / 2) ∧
    ∀ τ, (G (1, τ)).2 = 0 ∨ (G (1, τ)).1 = 1 := by
  let f : ℝ → ℝ := fun a => a / 2 - max 0 (a - 1 / 4) / 4 + 11 / 4 * max 0 (a - 3 / 4)
  have hf : ∀ a, (a ≤ 1 / 4 → f a = a / 2) ∧ (1 / 4 ≤ a → a ≤ 3 / 4 → f a = a / 4 + 1 / 16) ∧
      (3 / 4 ≤ a → f a = 3 * a - 2) := fun a => by
    refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
    · simp only [f]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · simp only [f]
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · simp only [f]
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  have hmem : ∀ a : I, f a ∈ I := fun a => by
    obtain ⟨h₁, h₂, h₃⟩ := hf a
    rcases le_total (a : ℝ) (1 / 4) with h | h
    · rw [h₁ h]; constructor <;> linarith [a.2.1]
    rcases le_total (a : ℝ) (3 / 4) with h' | h'
    · rw [h₂ h h']; constructor <;> linarith
    · rw [h₃ h']; constructor <;> linarith [a.2.2]
  let φ : I → I := fun a => ⟨f a, hmem a⟩
  have hφ : Continuous φ := Continuous.subtype_mk (by fun_prop) _
  have hmono : StrictMono φ := fun a b hab => by
    have hab' : (a : ℝ) < b := hab
    show f a < f b
    obtain ⟨a₁, a₂, a₃⟩ := hf a
    obtain ⟨b₁, b₂, b₃⟩ := hf b
    rcases le_total (a : ℝ) (1 / 4) with h | h <;> rcases le_total (a : ℝ) (3 / 4) with h' | h' <;>
      rcases le_total (b : ℝ) (1 / 4) with k | k <;>
      rcases le_total (b : ℝ) (3 / 4) with k' | k' <;>
      first
        | linarith
        | ((first | rw [a₁ h] | rw [a₂ h h'] | rw [a₃ h'])
           (first | rw [b₁ k] | rw [b₂ k k'] | rw [b₃ k'])
           linarith)
  obtain ⟨G, hG, hfix⟩ := exists_square_homeomorph hφ hmono
    (Subtype.ext ((hf 0).1 (by norm_num) |>.trans (by norm_num)))
    (Subtype.ext ((hf 1).2.2 (by norm_num) |>.trans (by norm_num)))
  refine ⟨G, hfix, fun s => ?_, fun τ => ?_, fun τ => ?_⟩
  · let a : I := ⟨s / 2 + 1 / 4, by linarith [s.2.1], by linarith [s.2.2]⟩
    have e := edge_bottom (a := a) (by simp only [a]; linarith [s.2.1])
      (by simp only [a]; linarith [s.2.2])
    have v : (φ a : ℝ) = (s : ℝ) / 8 + 1 / 8 := by
      show f a = _
      rw [(hf a).2.1 (by simp only [a]; linarith [s.2.1]) (by simp only [a]; linarith [s.2.2])]
      simp only [a]; ring
    have e' := edge_left (a := φ a) (by rw [v]; linarith [s.2.2])
    refine apply_edge hG (a := a) (e.1.trans ?_) (e.2.trans ?_) e'.1 (e'.2.trans ?_)
    · simp only [a]; ring
    · rfl
    · rw [v]; ring
  · let a : I := ⟨(1 - τ) / 4, by linarith [τ.2.2], by linarith [τ.2.1]⟩
    have e := edge_left (a := a) (by simp only [a]; linarith [τ.2.1])
    have v : (φ a : ℝ) = (1 - (τ : ℝ)) / 8 := by
      show f a = _
      rw [(hf a).1 (by simp only [a]; linarith [τ.2.1])]
      simp only [a]; ring
    have e' := edge_left (a := φ a) (by rw [v]; linarith [τ.2.1])
    refine apply_edge hG (a := a) (e.1.trans rfl) (e.2.trans ?_) e'.1 (e'.2.trans ?_)
    · simp only [a]; ring
    · rw [v]; ring
  · let a : I := ⟨(3 + τ) / 4, by linarith [τ.2.1], by linarith [τ.2.2]⟩
    have e := edge_right (a := a) (by simp only [a]; linarith [τ.2.1])
    have hlo : 1 / 4 ≤ (φ a : ℝ) := by
      show 1 / 4 ≤ f a
      rw [(hf a).2.2 (by simp only [a]; linarith [τ.2.1])]
      simp only [a]; linarith [τ.2.1]
    have he := apply_edge hG (q := (1, τ)) (a := a) (e.1.trans rfl)
      (e.2.trans (by simp only [a]; ring)) (x := _) (y := _) rfl rfl
    rcases le_total (φ a : ℝ) (3 / 4) with h | h
    · exact .inl (Subtype.ext (he.2.trans (edge_bottom hlo h).2))
    · exact .inr (Subtype.ext (he.1.trans (edge_right h).1))

/-- **Opening a part of an edge.**  A homeomorphism of the square fixes `τ = 1` and `s = 0`,
carries the part `s ≤ 1 / 8` of the edge `τ = 0` linearly onto that edge, the rest of it into
`s = 1`, and that edge into itself. -/
theorem exists_openingSquare : ∃ G : I × I ≃ₜ I × I, (∀ s, G (s, 1) = (s, 1)) ∧
    (∀ τ, G (0, τ) = (0, τ)) ∧
    (∀ s : I, (s : ℝ) ≤ 1 / 8 → ((G (s, 0)).1 : ℝ) = 8 * (s : ℝ) ∧ (G (s, 0)).2 = 0) ∧
    (∀ s : I, 1 / 8 ≤ (s : ℝ) → (G (s, 0)).1 = 1) ∧
    (∀ s : I, 1 / 8 < (s : ℝ) → 0 < ((G (s, 0)).2 : ℝ)) ∧
    ∀ τ, (G (1, τ)).1 = 1 := by
  let f : ℝ → ℝ := fun a =>
    a + 7 * max 0 (a - 1 / 4) - 54 / 7 * max 0 (a - 5 / 16) + 3 / 14 * max 0 (a - 3 / 4)
  have hf : ∀ a, (a ≤ 1 / 4 → f a = a) ∧ (1 / 4 ≤ a → a ≤ 5 / 16 → f a = 8 * a - 7 / 4) ∧
      (5 / 16 ≤ a → a ≤ 3 / 4 → f a = 2 / 7 * a + 37 / 56) ∧
      (3 / 4 ≤ a → f a = a / 2 + 1 / 2) := fun a => by
    refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩
    · simp only [f]
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · simp only [f]
      rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · simp only [f]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · simp only [f]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  have hmem : ∀ a : I, f a ∈ I := fun a => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hf a
    rcases le_total (a : ℝ) (1 / 4) with h | h
    · rw [h₁ h]; exact a.2
    rcases le_total (a : ℝ) (5 / 16) with h' | h'
    · rw [h₂ h h']; constructor <;> linarith
    rcases le_total (a : ℝ) (3 / 4) with h'' | h''
    · rw [h₃ h' h'']; constructor <;> linarith
    · rw [h₄ h'']; constructor <;> linarith [a.2.2]
  let φ : I → I := fun a => ⟨f a, hmem a⟩
  have hφ : Continuous φ := Continuous.subtype_mk (by fun_prop) _
  have hmono : StrictMono φ := fun a b hab => by
    have hab' : (a : ℝ) < b := hab
    show f a < f b
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hf a
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hf b
    rcases le_total (a : ℝ) (1 / 4) with h | h <;> rcases le_total (a : ℝ) (5 / 16) with h' | h' <;>
      rcases le_total (a : ℝ) (3 / 4) with h'' | h'' <;>
      rcases le_total (b : ℝ) (1 / 4) with k | k <;>
      rcases le_total (b : ℝ) (5 / 16) with k' | k' <;>
      rcases le_total (b : ℝ) (3 / 4) with k'' | k'' <;>
      first
        | linarith
        | ((first | rw [a₁ h] | rw [a₂ h h'] | rw [a₃ h' h''] | rw [a₄ h''])
           (first | rw [b₁ k] | rw [b₂ k k'] | rw [b₃ k' k''] | rw [b₄ k''])
           linarith)
  obtain ⟨G, hG, hfix⟩ := exists_square_homeomorph hφ hmono
    (Subtype.ext ((hf 0).1 (by norm_num) |>.trans (by norm_num)))
    (Subtype.ext ((hf 1).2.2.2 (by norm_num) |>.trans (by norm_num)))
  refine ⟨G, hfix, fun τ => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun τ => ?_⟩
  · let a : I := ⟨(1 - τ) / 4, by linarith [τ.2.2], by linarith [τ.2.1]⟩
    have e := edge_left (a := a) (by simp only [a]; linarith [τ.2.1])
    have v : (φ a : ℝ) = a := (hf a).1 (by simp only [a]; linarith [τ.2.1])
    have hh : coneEdgeHeight (a : ℝ) = τ := e.2.trans (by simp only [a]; ring)
    obtain ⟨x, y⟩ := apply_edge hG (q := (0, τ)) (a := a) (e.1.trans rfl) hh
      (x := 0) (y := τ) (by rw [v]; exact e.1) (by rw [v]; exact hh)
    exact Prod.ext (Subtype.ext x) (Subtype.ext y)
  · let a : I := ⟨s / 2 + 1 / 4, by linarith [s.2.1], by linarith [s.2.2]⟩
    have e := edge_bottom (a := a) (by simp only [a]; linarith [s.2.1])
      (by simp only [a]; linarith [s.2.2])
    have v : (φ a : ℝ) = 4 * (s : ℝ) + 1 / 4 := by
      show f a = _
      rw [(hf a).2.1 (by simp only [a]; linarith [s.2.1]) (by simp only [a]; linarith)]
      simp only [a]; ring
    have e' := edge_bottom (a := φ a) (by rw [v]; linarith [s.2.1]) (by rw [v]; linarith)
    obtain ⟨x, y⟩ := apply_edge hG (q := (s, 0)) (a := a) (e.1.trans (by simp only [a]; ring))
      (e.2.trans rfl) (x := 8 * (s : ℝ)) (y := 0) (e'.1.trans (by rw [v]; ring)) e'.2
    exact ⟨x, Subtype.ext y⟩
  · let a : I := ⟨s / 2 + 1 / 4, by linarith [s.2.1], by linarith [s.2.2]⟩
    have e := edge_bottom (a := a) (by simp only [a]; linarith [s.2.1])
      (by simp only [a]; linarith [s.2.2])
    have hlo : 3 / 4 ≤ (φ a : ℝ) := by
      show _ ≤ f a
      rw [(hf a).2.2.1 (by simp only [a]; linarith) (by simp only [a]; linarith [s.2.2])]
      simp only [a]; linarith
    exact Subtype.ext (apply_edge hG (q := (s, 0)) (a := a) (e.1.trans (by simp only [a]; ring))
      (e.2.trans rfl) (edge_right hlo).1 rfl).1
  · let a : I := ⟨s / 2 + 1 / 4, by linarith [s.2.1], by linarith [s.2.2]⟩
    have e := edge_bottom (a := a) (by simp only [a]; linarith [s.2.1])
      (by simp only [a]; linarith [s.2.2])
    have hlo : 3 / 4 < (φ a : ℝ) := by
      show _ < f a
      rw [(hf a).2.2.1 (by simp only [a]; linarith) (by simp only [a]; linarith [s.2.2])]
      simp only [a]; linarith
    rw [(apply_edge hG (q := (s, 0)) (a := a) (e.1.trans (by simp only [a]; ring))
      (e.2.trans rfl) rfl (edge_right hlo.le).2).2]
    linarith
  · let a : I := ⟨(3 + τ) / 4, by linarith [τ.2.1], by linarith [τ.2.2]⟩
    have e := edge_right (a := a) (by simp only [a]; linarith [τ.2.1])
    have hlo : 3 / 4 ≤ (φ a : ℝ) := by
      show _ ≤ f a
      rw [(hf a).2.2.2 (by simp only [a]; linarith [τ.2.1])]
      simp only [a]; linarith [τ.2.1]
    exact Subtype.ext (apply_edge hG (q := (1, τ)) (a := a) (e.1.trans rfl)
      (e.2.trans (by simp only [a]; ring)) (edge_right hlo).1 rfl).1

end BordismPresentation.Rigidity
