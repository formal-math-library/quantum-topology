/-
Axes of numbered diagrams, and the exact free stabilisation and change of families.
-/
import Canon.Lemmas.FloerAnalysis.INV.FamilyDiagrams
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Steps

/-!
# Axes between numbered points

The shadow of an arc of a link in a side is taken as the axis of a disc of the surface: the image
of the real interval from `-1` to `1`.  A family of axes joins given pairs of points, pairwise
disjointly and off a given set.  The free stabilisation in a given disc and the diagram of two
given families are kept on the same surface, so axes are read there without a diffeomorphism.

## Main definitions

* `FloerAnalysis.Link.axisSeg`, `FloerAnalysis.Link.axisSet`, `FloerAnalysis.Link.IsAxes`.
* `FloerAnalysis.Link.axisRound`: the round circle about an axis.
* `FloerAnalysis.Link.LinkPointed.freeStabilised`,
  `FloerAnalysis.Link.LinkPointed.withFamilies`.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- The real interval from `-1` to `1` in the plane. -/
def axisSeg : Set ℂ := ((↑) : ℝ → ℂ) '' Icc (-1) 1

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k : ℕ}

/-- The union of the axes of the discs. -/
def axisSet (ξ : Fin k → ℂ → S) : Set S := ⋃ i, ξ i '' axisSeg

/-- The axes of the discs `ξ` join each `x i` to `y i`, are disjoint from one another and miss
`A`. -/
structure IsAxes (x y : Fin k → S) (A : Set S) (ξ : Fin k → ℂ → S) : Prop where
  isDisc : ∀ i, ∃ O, BP.IsDisc (ξ i) O ∧ axisSeg ⊆ O
  left : ∀ i, ξ i (-1) = x i
  right : ∀ i, ξ i 1 = y i
  disjoint : Pairwise fun i j => Disjoint (ξ i '' axisSeg) (ξ j '' axisSeg)
  avoids : ∀ i, Disjoint (ξ i '' axisSeg) A

/-- The round circle about the axis of a disc which holds the closed disc of radius two. -/
def axisRound (ψ : ℂ → S) (u : Circle) : S := ψ ((3 / 2 : ℝ) • (u : ℂ))

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The round circle is the image of the circle of radius three halves. -/
theorem range_axisRound (ψ : ℂ → S) :
    range (axisRound ψ) = ψ '' sphere (0 : ℂ) (3 / 2) := by
  refine Subset.antisymm (fun _ ⟨u, hu⟩ => ⟨_, ?_, hu⟩) fun _ ⟨z, hz, hzx⟩ => ?_
  · simp [Circle.norm_coe]
  · rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨⟨(2 / 3 : ℝ) • z, ?_⟩, ?_⟩
    · simp [Submonoid.unitSphere, hz]
    · rw [← hzx]
      show ψ ((3 / 2 : ℝ) • (2 / 3 : ℝ) • z) = ψ z
      rw [smul_smul]
      norm_num

/-- Axes off a set are off every smaller one. -/
theorem IsAxes.mono {x y : Fin k → S} {A B : Set S} {ξ : Fin k → ℂ → S} (h : IsAxes x y A ξ)
    (hBA : B ⊆ A) : IsAxes x y B ξ :=
  { h with avoids := fun i => (h.avoids i).mono_right hBA }

end

namespace LinkPointed

variable {k : ℕ}

/-- The free stabilisation at the further point of the pair `i` in the disc `ψ`, on the surface of
`P`: the pair `i` gets `ψ 1` and the last pair is `ψ 0`, `ψ (-1)`. -/
abbrev freeStabilised (P : LinkPointed k) (i : Fin k) {ψ : ℂ → P.D.Surface} {O : Set ℂ}
    (h : BP.IsFreeDisc P.D (range P.z) (P.z i) ψ O) : LinkPointed (k + 1) where
  D := h.stabilised
  w := Fin.snoc P.w (ψ 0)
  z := Fin.snoc (Function.update P.z i (ψ 1)) (ψ (-1))
  w_injective := Fin.snoc_injective_iff.2 ⟨P.w_injective, fun hm =>
    h.notMem (mem_closedBall_self zero_le_two) (.inl (.inr (P.range_w ▸ hm)))⟩
  range_w := by rw [Fin.range_snoc, P.range_w]; exact h.range_w.symm

/-- The exact free stabilisation is a free step. -/
theorem isFreeStep_freeStabilised (P : LinkPointed k) (i : Fin k) {ψ : ℂ → P.D.Surface} {O : Set ℂ}
    (h : BP.IsFreeDisc P.D (range P.z) (P.z i) ψ O) : P.IsFreeStep i (P.freeStabilised i h) :=
  ⟨ψ, O, h, _, BP.isPointedDiffeomorphism_refl h.stabilised, fun j => by simp, by simp,
    fun j hj => by simp [hj], by simp, by simp⟩

/-- The diagram of two families on the surface of `P` with the numbered pairs of `P`. -/
abbrev withFamilies (P : LinkPointed k) {a b : Fin P.D.d → Circle → P.D.Surface}
    (ha : INV.IsPointedFamily P.D.w a) (hb : INV.IsPointedFamily P.D.w b)
    (hx : HeegaardFloer.CurveFamily.Crosses a b) : LinkPointed k where
  D := Isotopy.withCircles ha.isDiagramFamily hb.isDiagramFamily hx
  w := P.w
  z := P.z
  w_injective := P.w_injective
  range_w := P.range_w

end LinkPointed

end FloerAnalysis.Link

end
