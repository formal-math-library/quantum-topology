/-
Coloured G-ribbon graphs in 3-manifolds with a map to a pointed space.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.RibbonGraph.SpaceOrientation

/-!
# Coloured ribbon graphs in manifolds with a map to a pointed space

A ribbon graph is given by thickened pieces: the image of a box `[0, 1] × [0, 1] × [-1, 1]` for
every coupon and every arc.  The coordinates of a box are to the right, upwards and along the
framing; the coupon is the square at height `0`, the arc the middle line at height `0`, run
downwards, and the parallel copy of the graph is at height `1`.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.RibbonGraph`: ribbon graphs in a 3-dimensional cobordism, off its
  boundary.
* `FieldTheoryResults.SurgeryHQFT.Colouring`: colourings of a ribbon graph with a map on its complement,
  given by a system of tracks.
-/

open Set CategoryTheory TensorCat DefectTQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- The box `[0, 1] × [0, 1] × [-1, 1]`. -/
def box : Set (ℝ × ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-1) 1

/-- The place on a base of a coupon with `n` inputs of the point `s` across its `i`-th arc. -/
def portPlace (n i : ℕ) (s : ℝ) : ℝ :=
  (4 * (i : ℝ) + 1 + s) / (4 * (n : ℝ) - 1)

/-- An orientation preserving smooth embedding of a neighbourhood of the box into the interior. -/
def IsBoxEmbedding (W : HQFT.Cobordism.{0} 2) (e : ℝ × ℝ × ℝ → W.W) : Prop :=
  ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ box ⊆ U ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ e U ∧ InjOn e U ∧
    MapsTo e U ((𝓡∂ (2 + 1)).interior W.W) ∧
    ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      W.orientation.toOrientation e p

/-- A **ribbon graph** in the interior of the cobordism `W`, with thickened strata: finitely many
coupons, each with `size c` inputs on its bottom and as many outputs on its top base, and arcs,
each directed out of an input into an output, the arc `a` starting at the input `a` and ending at
the output `perm a`.  Near its ends the box of an arc continues the boxes of its coupons, a
coupon being a third as long as an arc, and otherwise the boxes are disjoint.

See more: turaev-virelizier-3-dimensional-homotopy p.10
See more: turaev-virelizier-3-dimensional-homotopy p.11
See more: turaev-virelizier-3-dimensional-homotopy p.12
Convention: only graphs without free circles, with all signs `+` and as many inputs as outputs at each coupon, to which others are brought by stabilisation, dual colours and arcs with the unit colour; the framing is the third coordinate of the boxes, which are positively oriented, so inputs and outputs are numbered in the order opposite to p.10's: the source's crossed categories, with `X ⊗ Y → Y ⊗ φ X`, become `BraidedGCrossed` ones by reversing the product and inverting the degrees. -/
structure RibbonGraph (W : HQFT.Cobordism.{0} 2) where
  /-- The number of coupons. -/
  coupons : ℕ
  /-- The number of inputs, and of outputs, of a coupon. -/
  size : Fin coupons → ℕ
  size_pos : ∀ c, 0 < size c
  /-- The output at which the arc that starts at an input ends. -/
  perm : Equiv.Perm ((c : Fin coupons) × Fin (size c))
  /-- The thickened coupon. -/
  coupon : Fin coupons → ℝ × ℝ × ℝ → W.W
  /-- The thickened arc that starts at an input. -/
  arc : (c : Fin coupons) × Fin (size c) → ℝ × ℝ × ℝ → W.W
  isBoxEmbedding_coupon : ∀ c, IsBoxEmbedding W (coupon c)
  isBoxEmbedding_arc : ∀ a, IsBoxEmbedding W (arc a)
  /-- An arc leaves its input as the straight continuation of the coupon. -/
  arc_start : ∀ a, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
    arc a (s, 1 + t, z) = coupon a.1 (portPlace (size a.1) a.2 s, 3 * t, z)
  /-- An arc enters its output as the straight continuation of the coupon. -/
  arc_end : ∀ a, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
    arc a (s, t, z) = coupon (perm a).1 (portPlace (size (perm a).1) (perm a).2 s, 1 + 3 * t, z)
  coupon_disjoint : ∀ c c', c ≠ c' → Disjoint (coupon c '' box) (coupon c' '' box)
  arc_disjoint : ∀ a a', a ≠ a' → Disjoint (arc a '' box) (arc a' '' box)
  /-- An arc meets a coupon only where it starts or ends. -/
  arc_coupon : ∀ a c, ∀ p ∈ box, ∀ q ∈ box, arc a p = coupon c q →
    (p.2.1 = 1 ∧ c = a.1) ∨ (p.2.1 = 0 ∧ c = (perm a).1)

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- An arc of a ribbon graph, named by the input at which it starts. -/
abbrev Arc : Type :=
  (c : Fin Γ.coupons) × Fin (Γ.size c)

/-- The points of the graph: the coupons and the arcs, without their thickening. -/
def support : Set W.W :=
  (⋃ c, Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) ∪
    ⋃ a, Γ.arc a '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})

/-- The graph lies in the interior. -/
theorem support_subset_interior : Γ.support ⊆ (𝓡∂ (2 + 1)).interior W.W := by
  have hb : ∀ e : ℝ × ℝ × ℝ → W.W, IsBoxEmbedding W e → ∀ p ∈ box,
      e p ∈ (𝓡∂ (2 + 1)).interior W.W := by
    rintro e ⟨U, -, hU, -, -, hm, -⟩ p hp
    exact hm (hU hp)
  rintro y (hy | hy) <;> simp only [mem_iUnion, mem_image] at hy <;>
    obtain ⟨i, ⟨s, t, z⟩, hp, rfl⟩ := hy
  · obtain ⟨hs, ht, rfl : z = 0⟩ := hp
    exact hb _ (Γ.isBoxEmbedding_coupon i) _ ⟨hs, ht, by norm_num⟩
  · obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := hp
    exact hb _ (Γ.isBoxEmbedding_arc i) _ ⟨⟨by norm_num, by norm_num⟩, ht, by norm_num⟩

/-- The place of an arc at its start lies on the coupon. -/
theorem portPlace_mem (a : Γ.Arc) : portPlace (Γ.size a.1) a.2 (1 / 2) ∈ Icc (0 : ℝ) 1 := by
  have h : (a.2 : ℕ) + 1 ≤ Γ.size a.1 := a.2.isLt
  have h' : ((a.2 : ℕ) : ℝ) + 1 ≤ Γ.size a.1 := by exact_mod_cast h
  have hpos : (0 : ℝ) < 4 * Γ.size a.1 - 1 := by
    have : (0 : ℝ) ≤ (a.2 : ℕ) := Nat.cast_nonneg _
    linarith
  unfold portPlace
  refine ⟨by positivity, (div_le_one hpos).2 (by linarith)⟩

/-- A point of a thickened coupon off the square is off the graph. -/
theorem coupon_notMem (c : Fin Γ.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hz : p.2.2 ≠ 0) :
    Γ.coupon c p ∈ Γ.supportᶜ := by
  have hinj : ∀ c, InjOn (Γ.coupon c) box := fun c => by
    obtain ⟨U, -, hU, -, hi, -⟩ := Γ.isBoxEmbedding_coupon c
    exact hi.mono hU
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c', ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, e⟩ := h
    have hq : (s, t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num⟩
    by_cases hc : c' = c
    · subst hc
      exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hinj c' hq hp e)).symm
    · exact (Γ.coupon_disjoint c' c hc).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) e
  · obtain ⟨a, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, e⟩ := h
    have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num⟩
    rcases Γ.arc_coupon a c _ hq _ hp e with ⟨h1, rfl⟩ | ⟨h0, rfl⟩
    · obtain ⟨δ, hδ, H⟩ := Γ.arc_start a
      have h1' : t = 1 := h1
      have e' := H _ hs 0 (by norm_num) 0 (by simpa using hδ)
      rw [add_zero, mul_zero] at e'
      subst h1'
      rw [e'] at e
      have hr : (portPlace (Γ.size a.1) a.2 (1 / 2), (0 : ℝ), (0 : ℝ)) ∈ box :=
        ⟨Γ.portPlace_mem a, by norm_num, by norm_num⟩
      exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hinj _ hr hp e)).symm
    · obtain ⟨δ, hδ, H⟩ := Γ.arc_end a
      have h0' : t = 0 := h0
      have e' := H _ hs 0 (by norm_num) 0 (by simpa using hδ)
      rw [mul_zero, add_zero] at e'
      subst h0'
      rw [e'] at e
      have hr : (portPlace (Γ.size (Γ.perm a).1) (Γ.perm a).2 (1 / 2), (1 : ℝ), (0 : ℝ)) ∈ box :=
        ⟨Γ.portPlace_mem (Γ.perm a), by norm_num, by norm_num⟩
      exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hinj _ hr hp e)).symm

/-- A point of a thickened arc above or below the middle line is off the graph. -/
theorem arc_notMem (a : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hz : p.2.2 ≠ 0) :
    Γ.arc a p ∈ Γ.supportᶜ := by
  have hinj : InjOn (Γ.arc a) box := by
    obtain ⟨U, -, hU, -, hi, -⟩ := Γ.isBoxEmbedding_arc a
    exact hi.mono hU
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, e⟩ := h
    have hq : (s, t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num⟩
    rcases Γ.arc_coupon a c _ hp _ hq e.symm with ⟨h1, rfl⟩ | ⟨h0, rfl⟩
    · obtain ⟨δ, hδ, H⟩ := Γ.arc_start a
      have e' := H _ hp.1 _ hp.2.2 0 (by simpa using hδ)
      rw [add_zero, mul_zero, ← h1, e.symm] at e'
      obtain ⟨U, -, hU, -, hi, -⟩ := Γ.isBoxEmbedding_coupon a.1
      have hr : (portPlace (Γ.size a.1) a.2 p.1, (0 : ℝ), p.2.2) ∈ box := by
        refine ⟨?_, by norm_num, hp.2.2⟩
        obtain ⟨h₀, h₁⟩ := hp.1
        have h' : ((a.2 : ℕ) : ℝ) + 1 ≤ Γ.size a.1 := by exact_mod_cast a.2.isLt
        have h'' : (0 : ℝ) ≤ (a.2 : ℕ) := Nat.cast_nonneg _
        exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩
      exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hi.mono hU hq hr e')).symm
    · obtain ⟨δ, hδ, H⟩ := Γ.arc_end a
      have e' := H _ hp.1 _ hp.2.2 0 (by simpa using hδ)
      rw [mul_zero, add_zero, ← h0, e.symm] at e'
      obtain ⟨U, -, hU, -, hi, -⟩ := Γ.isBoxEmbedding_coupon (Γ.perm a).1
      have hr : (portPlace (Γ.size (Γ.perm a).1) (Γ.perm a).2 p.1, (1 : ℝ), p.2.2) ∈ box := by
        refine ⟨?_, by norm_num, hp.2.2⟩
        obtain ⟨h₀, h₁⟩ := hp.1
        have h' : (((Γ.perm a).2 : ℕ) : ℝ) + 1 ≤ Γ.size (Γ.perm a).1 := by
          exact_mod_cast (Γ.perm a).2.isLt
        have h'' : (0 : ℝ) ≤ ((Γ.perm a).2 : ℕ) := Nat.cast_nonneg _
        exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩
      exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hi.mono hU hq hr e')).symm
  · obtain ⟨a', ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, e⟩ := h
    have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    by_cases ha : a' = a
    · subst ha
      exact hz (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hinj hq hp e)).symm
    · exact (Γ.arc_disjoint a' a ha).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) e

/-- The base point of the tracks of a coupon: the centre of its parallel copy. -/
def couponBase (c : Fin Γ.coupons) : ↥Γ.supportᶜ :=
  ⟨Γ.coupon c (1 / 2, 1 / 2, 1), Γ.coupon_notMem c
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩ one_ne_zero⟩

/-- The base point of the tracks of an arc: the start of its parallel copy. -/
def arcBase (a : Γ.Arc) : ↥Γ.supportᶜ :=
  ⟨Γ.arc a (1 / 2, 1, 1), Γ.arc_notMem a
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩ one_ne_zero⟩

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X]

/-- The path `p` in the target is the image under `g` of the curve `γ`, which misses `Ω`. -/
def LiesAlong {W : Type} [TopologicalSpace W] {Ω : Set W} (g : C(↥Ωᶜ, X)) (γ : ℝ → W)
    {a b : X} (p : Path a b) : Prop :=
  ∀ s : I, ∃ h : γ s ∈ Ωᶜ, p s = g ⟨γ s, h⟩

/-- The loop around the middle of an arc in the box: it starts at the parallel copy and goes
first to the left, clockwise as seen along the arc's direction. -/
def meridianLoop (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - Real.sin (2 * Real.pi * s) / 2, 1 / 2, Real.cos (2 * Real.pi * s))

variable {x : X} {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A **colouring** of the ribbon graph `Γ` with the map `g` on its complement, given by systems
of tracks: a path `arcTrack a` from `x` to the image of the start of the parallel copy of each
arc, with the colour `colour a` of the degree of the meridian along this track, and a path
`couponTrack c` to the image of the middle of the parallel copy of each coupon, with a morphism
between the products of the colours of its inputs and of its outputs moved by the elements
`inElem c i`, `outElem c j` that the tracks differ by.

See more: turaev-virelizier-3-dimensional-homotopy p.16
See more: turaev-virelizier-3-dimensional-homotopy p.17
See more: turaev-virelizier-3-dimensional-homotopy p.11
Convention: colourings as given by 1- and 2-systems of tracks; tracks are recorded by their images in the target, so no base point is chosen in the manifold; meridians clockwise seen along the arc, so of linking number `+1`, the inverses of p.11's, as the degrees of a `BraidedGCrossed` category are inverse to those of the source's and its product is reversed (see `RibbonGraph`); clockwise as for `DefectTQFT.IsXBraidSurgery`. -/
structure Colouring (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)
    {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (g : C(↥Γ.supportᶜ, X)) where
  /-- The track of an arc, in the target. -/
  arcTrack : ∀ a, Path x (g (Γ.arcBase a))
  /-- The track of a coupon, in the target. -/
  couponTrack : ∀ c, Path x (g (Γ.couponBase c))
  /-- The degree of an arc along its track. -/
  degree : Γ.Arc → G
  degree_eq : ∀ a, ∃ (y : X) (p : Path (g (Γ.arcBase a)) y) (l : Path y y),
    LiesAlong g (fun s => Γ.arc a (1 / 2, 1 - s / 2, 1)) p ∧
    LiesAlong g (fun s => Γ.arc a (meridianLoop s)) l ∧
    φ (FundamentalGroup.Concat.mk
      (((arcTrack a).trans ((p.trans l).trans p.symm)).trans (arcTrack a).symm)) = degree a
  /-- The colour of an arc along its track. -/
  colour : Γ.Arc → C
  colour_mem : ∀ a, S.grading.component (degree a) (colour a)
  /-- The element from the track of a coupon to that of the arc starting at an input. -/
  inElem : ∀ c, Fin (Γ.size c) → G
  inElem_eq : ∀ c i, ∃ p : Path (g (Γ.couponBase c)) (g (Γ.arcBase ⟨c, i⟩)),
    LiesAlong g (fun s => Γ.coupon c
      ((1 - s) / 2 + s * portPlace (Γ.size c) i (1 / 2), (1 - s) / 2, 1)) p ∧
    φ (FundamentalGroup.Concat.mk (((couponTrack c).trans p).trans (arcTrack ⟨c, i⟩).symm)) =
      inElem c i
  /-- The element from the track of a coupon to that of the arc ending at an output. -/
  outElem : ∀ c, Fin (Γ.size c) → G
  outElem_eq : ∀ c j, ∃ (y : X) (p : Path (g (Γ.couponBase c)) y)
    (q : Path y (g (Γ.arcBase (Γ.perm.symm ⟨c, j⟩)))),
    LiesAlong g (fun s => Γ.coupon c
      ((1 - s) / 2 + s * portPlace (Γ.size c) j (1 / 2), (1 + s) / 2, 1)) p ∧
    LiesAlong g (fun s => Γ.arc (Γ.perm.symm ⟨c, j⟩) (1 / 2, s, 1)) q ∧
    φ (FundamentalGroup.Concat.mk
      (((couponTrack c).trans (p.trans q)).trans (arcTrack (Γ.perm.symm ⟨c, j⟩)).symm)) =
      outElem c j
  /-- The morphism of a coupon along its track. -/
  hom : ∀ c, rowObj S colour (List.ofFn fun i => (inElem c i, (⟨c, i⟩ : Γ.Arc))) ⟶
    rowObj S colour (List.ofFn fun j => (outElem c j, Γ.perm.symm ⟨c, j⟩))

namespace Colouring

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {g : C(↥Γ.supportᶜ, X)}
  (u : Colouring S φ Γ g)

/-- The labels of the inputs of a coupon. -/
def inputs (c : Fin Γ.coupons) : List (G × Γ.Arc) :=
  List.ofFn fun i => (u.inElem c i, (⟨c, i⟩ : Γ.Arc))

/-- The labels of the outputs of a coupon. -/
def outputs (c : Fin Γ.coupons) : List (G × Γ.Arc) :=
  List.ofFn fun j => (u.outElem c j, Γ.perm.symm ⟨c, j⟩)

end Colouring

end FieldTheoryResults.SurgeryHQFT

end
