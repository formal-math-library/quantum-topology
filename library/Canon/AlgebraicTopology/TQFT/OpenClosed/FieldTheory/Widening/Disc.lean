import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Direction
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.DiscSurfaces
import Canon.Lemmas.Manifold3.DiscNhds
import Canon.Manifold.Models.ClosedBallBoundaryArc

/-!
Enumerated open-closed surfaces on the closed disc, for the tests of open-closed topological
field theories.

* The strings of `OpenClosedHalfStrip.strip a b δ` with their directions and sectors: an arc of
  the boundary circle read counterclockwise runs along the boundary orientation.
* `OpenClosedHalfStrip.isEnumeration_strip_identity`: the half-strip, with one incoming and one
  outgoing open string boundary of the same sector.
* `OpenClosedHalfStrip.isEnumeration_strip_incoming`: the strip with two incoming open string
  boundaries, of opposite sectors.
* `OpenClosedHalfStrip.nonempty_homeomorph_square`: the closed disc is homeomorphic to the
  square `[0, 1] × [0, 1]`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedHalfStrip

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory Skein Skein.HalfPlaneBoundary
  Manifold

variable {L : Type}

/-! ### Arcs of the boundary circle -/

/-- A short arc of the boundary circle of the disc, read counterclockwise, runs along the
boundary in the direction of the boundary orientation. -/
theorem hasDirection_discEdge {t₀ t₁ : ℝ} (h : t₀ < t₁) (h1 : t₁ ≤ t₀ + 1) :
    HasDirection (ClosedBall.orientation 2) true
      (discEdge t₀ t₁, Sum.inr (discPt t₀, discPt t₁)) := by
  obtain ⟨ψ, hψ, hp⟩ := exists_isOrientedHalfDisc_discEdgeParam h h1
  refine ⟨ψ, hψ, ?_, ?_, ?_⟩
  · rw [← range_discEdgeParam h]
    exact congrArg range (funext fun t => (hp t).symm)
  · have h0 := hp 0
    have e : ((0 : unitInterval) : ℝ) = 0 := rfl
    simp only [discEdgeParam, e, zero_mul, add_zero, neg_zero] at h0
    exact h0.symm
  · have h0 := hp 1
    have e : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [discEdgeParam, e, one_mul, add_sub_cancel] at h0
    exact h0.symm

/-- A short arc of the boundary circle of the disc, read clockwise, runs along the boundary
against the boundary orientation. -/
theorem hasDirection_discEdge_rev {t₀ t₁ : ℝ} (h : t₀ < t₁) (h1 : t₁ ≤ t₀ + 1) :
    HasDirection (ClosedBall.orientation 2) false
      (discEdge t₀ t₁, Sum.inr (discPt t₁, discPt t₀)) := by
  obtain ⟨ψ, hψ, hr, h0, h1⟩ := hasDirection_discEdge h h1
  exact ⟨ψ, hψ, hr, h0, h1⟩

/-- A short arc of the boundary circle with the mark `ε` has the direction `ε`. -/
theorem hasDirection_edge (ε : Bool) {s t : ℝ} (h : s < t) (h1 : t ≤ s + 1) :
    HasDirection (ClosedBall.orientation 2) ε (discEdge s t, Sum.inr (edgeEnds ε s t)) := by
  cases ε
  · exact hasDirection_discEdge_rev h h1
  · exact hasDirection_discEdge h h1

/-! ### The strings of the strip -/

/-- The piece `0` of `strip a b δ` has the direction `δ 0`. -/
theorem hasDirection_strip_zero (a b : L) (δ : Fin 2 → Bool) :
    HasDirection (strip a b δ).orientation (δ 0) ((strip a b δ).piece (0 : Fin 4)) :=
  hasDirection_edge (δ 0) (s := 0) (t := 1) (by norm_num) (by norm_num)

/-- The piece `2` of `strip a b δ` has the direction `δ 1`. -/
theorem hasDirection_strip_two (a b : L) (δ : Fin 2 → Bool) :
    HasDirection (strip a b δ).orientation (δ 1) ((strip a b δ).piece (2 : Fin 4)) :=
  hasDirection_edge (δ 1) (s := 2) (t := 3) (by norm_num) (by norm_num)

/-- Read counterclockwise, the piece `0` of the strip is an open string boundary from the curve
labelled `b` to the curve labelled `a`. -/
theorem isOpenStringBoundary_strip_zero (a b : L) {δ : Fin 2 → Bool} (h : δ 0 = true) :
    (strip a b δ).IsOpenStringBoundary (0 : Fin 4) b a := by
  have h3 := three_lt_two_pi
  refine ⟨rfl, discEdge 0 1, discPt 0, discPt 1, ?_,
    ⟨(3 : Fin 4), discPt_two_pi ▸ right_mem_discEdge h3.le, rfl⟩,
    (1 : Fin 4), left_mem_discEdge (by norm_num), rfl⟩
  change (discEdge 0 1, Sum.inr (edgeEnds (δ 0) 0 1)) = _
  rw [h]
  rfl

/-- Read clockwise, the piece `0` of the strip is an open string boundary from the curve
labelled `a` to the curve labelled `b`. -/
theorem isOpenStringBoundary_strip_zero_rev (a b : L) {δ : Fin 2 → Bool} (h : δ 0 = false) :
    (strip a b δ).IsOpenStringBoundary (0 : Fin 4) a b := by
  have h3 := three_lt_two_pi
  refine ⟨rfl, discEdge 0 1, discPt 1, discPt 0, ?_,
    ⟨(1 : Fin 4), left_mem_discEdge (by norm_num), rfl⟩,
    (3 : Fin 4), discPt_two_pi ▸ right_mem_discEdge h3.le, rfl⟩
  change (discEdge 0 1, Sum.inr (edgeEnds (δ 0) 0 1)) = _
  rw [h]
  rfl

/-- Read counterclockwise, the piece `2` of the strip is an open string boundary from the curve
labelled `a` to the curve labelled `b`. -/
theorem isOpenStringBoundary_strip_two (a b : L) {δ : Fin 2 → Bool} (h : δ 1 = true) :
    (strip a b δ).IsOpenStringBoundary (2 : Fin 4) a b := by
  have h3 := three_lt_two_pi
  refine ⟨rfl, discEdge 2 3, discPt 2, discPt 3, ?_,
    ⟨(1 : Fin 4), right_mem_discEdge (by norm_num), rfl⟩,
    (3 : Fin 4), left_mem_discEdge h3.le, rfl⟩
  change (discEdge 2 3, Sum.inr (edgeEnds (δ 1) 2 3)) = _
  rw [h]
  rfl

/-- Read clockwise, the piece `2` of the strip is an open string boundary from the curve
labelled `b` to the curve labelled `a`. -/
theorem isOpenStringBoundary_strip_two_rev (a b : L) {δ : Fin 2 → Bool} (h : δ 1 = false) :
    (strip a b δ).IsOpenStringBoundary (2 : Fin 4) b a := by
  have h3 := three_lt_two_pi
  refine ⟨rfl, discEdge 2 3, discPt 3, discPt 2, ?_,
    ⟨(3 : Fin 4), left_mem_discEdge h3.le, rfl⟩,
    (1 : Fin 4), right_mem_discEdge (by norm_num), rfl⟩
  change (discEdge 2 3, Sum.inr (edgeEnds (δ 1) 2 3)) = _
  rw [h]
  rfl

/-- A string of `strip a b δ` is the piece `0`, with the direction `δ 0`, or the piece `2`, with
the direction `δ 1`. -/
theorem eq_of_isString_strip {a b : L} {δ : Fin 2 → Bool} {e : Bool} {s : Option (L × L)}
    {k : Fin 4} (h : IsString (strip a b δ) e s k) :
    (k = 0 ∧ δ 0 = e) ∨ (k = 2 ∧ δ 1 = e) := by
  fin_cases k
  · exact Or.inl ⟨rfl, HasDirection.eq (hasDirection_strip_zero a b δ) h.2.1⟩
  · exact absurd h.1 (by simp [strip, stripLabel])
  · exact Or.inr ⟨rfl, HasDirection.eq (hasDirection_strip_two a b δ) h.2.1⟩
  · exact absurd h.1 (by simp [strip, stripLabel])

/-! ### Enumerations -/

/-- **The half-strip.**  The piece `0` is an incoming open string boundary and the piece `2` an
outgoing one, both from the curve labelled `b` to the curve labelled `a`. -/
theorem isEnumeration_strip_identity (a b : L) :
    IsEnumeration (strip a b ![true, false]) (fun _ : Fin 1 => some (b, a))
      (fun _ : Fin 1 => some (b, a)) (![0] : Fin 1 → Fin 4) (![2] : Fin 1 → Fin 4) := by
  refine ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _, ?_, ?_,
    ?_, ?_⟩
  · intro i
    fin_cases i
    exact ⟨rfl, hasDirection_strip_zero a b ![true, false],
      isOpenStringBoundary_strip_zero a b (δ := ![true, false]) rfl⟩
  · intro j
    fin_cases j
    exact ⟨rfl, hasDirection_strip_two a b ![true, false],
      isOpenStringBoundary_strip_two_rev a b (δ := ![true, false]) rfl⟩
  · intro k s hk
    rcases eq_of_isString_strip hk with ⟨rfl, -⟩ | ⟨-, h⟩
    · exact ⟨0, rfl⟩
    · exact absurd h (by decide)
  · intro k s hk
    rcases eq_of_isString_strip hk with ⟨-, h⟩ | ⟨rfl, -⟩
    · exact absurd h (by decide)
    · exact ⟨0, rfl⟩

/-- **The strip of the boundary metric.**  Both string boundaries are incoming: the piece `0`
runs from the curve labelled `b` to the curve labelled `a`, the piece `2` from the curve
labelled `a` to the curve labelled `b`. -/
theorem isEnumeration_strip_incoming (a b : L) (c : Fin 0 → Option (L × L)) :
    IsEnumeration (strip a b ![true, true]) ![some (b, a), some (a, b)] c
      (![0, 2] : Fin 2 → Fin 4) (Fin.elim0 : Fin 0 → Fin 4) := by
  have hinj : Function.Injective (![0, 2] : Fin 2 → Fin 4) := by decide
  refine ⟨hinj, fun j => j.elim0, ?_, fun j => j.elim0, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨rfl, hasDirection_strip_zero a b ![true, true],
        isOpenStringBoundary_strip_zero a b (δ := ![true, true]) rfl⟩
    · exact ⟨rfl, hasDirection_strip_two a b ![true, true],
        isOpenStringBoundary_strip_two a b (δ := ![true, true]) rfl⟩
  · intro k s hk
    rcases eq_of_isString_strip hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro k s hk
    rcases eq_of_isString_strip hk with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-! ### The disc and the square -/

/-- The closed disc is homeomorphic to the square `[0, 1] × [0, 1]`. -/
theorem nonempty_homeomorph_square : Nonempty (ClosedBall 2 ≃ₜ unitInterval × unitInterval) := by
  obtain ⟨e⟩ := Manifold3.nonempty_homeomorph_Icc_prod_Icc_closedBall
  have hs : Function.Surjective ClosedBall.unitDisc := fun p => by
    refine ⟨⟨HalfPlane.planeEquiv.symm p.val, ?_⟩, ClosedBall.ext ?_⟩
    · rw [mem_closedBall_zero_iff, ← ClosedBall.norm_planeEquiv,
        HalfPlane.planeEquiv.apply_symm_apply]
      exact ClosedBall.norm_val_le p
    · rw [ClosedBall.val_unitDisc]
      exact HalfPlane.planeEquiv.apply_symm_apply p.val
  exact ⟨(e.trans (ClosedBall.isEmbedding_unitDisc.toHomeomorphOfSurjective hs)).symm⟩

end OpenClosedHalfStrip

end
