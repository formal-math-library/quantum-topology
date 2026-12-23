/-
The tangents of framed tangles and the positions of their ends.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Joins
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Completion
import Canon.Lemmas.FieldTheoryResults.FramedCurves.FramedMotion

/-!
# The ends of a framed tangle

The bases of a framed tangle direct its curves: the cross product of a basis is a tangent vector.
At the ends it points up or down, as the sign of the end tells.

## Main definitions

* `FieldTheoryResults.FramedCurves.HasPositions M p q`: the ends of the tangle `M` have the positions `p` at
  the bottom and `q` at the top.

## Main results

* `FieldTheoryResults.FramedCurves.cross_mem_tangentSpace`
* `FieldTheoryResults.FramedCurves.cross_signFrame_eq`
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace HigherBord
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool}

/-- The standard bases at positive and at negative points direct the curves oppositely. -/
theorem cross_signFrame_false :
    cross (signFrame false : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) =
      -cross (signFrame true) := by
  let d : Fin (k + 1) → ℝ := fun j => if j = Fin.last k then -1 else 1
  have h1 : (signFrame false : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) =
      recombine (signFrame true) (diagonal d) := by
    funext j
    rw [recombine, Finset.sum_eq_single j (fun i _ hi => by rw [diagonal_apply_ne _ hi, zero_smul])
      fun h => absurd (Finset.mem_univ j) h, diagonal_apply_eq]
    induction j using Fin.lastCases with
    | last => simp [signFrame_row, d]
    | cast j => simp [signFrame_depth, d, Fin.castSucc_ne_last]
  have h2 : (diagonal d).det = -1 := by simp [det_diagonal, d]
  rw [h1, cross_recombine, h2, neg_one_smul]

theorem cross_signFrame_eq (s : Bool) :
    (cross (signFrame s) : EuclideanSpace ℝ (Fin (k + 2))) =
      ((bif s then 1 else -1) * (cross (signFrame true) : EuclideanSpace ℝ (Fin (k + 2))) height) •
        up k := by
  have h1 : (cross (signFrame true) : EuclideanSpace ℝ (Fin (k + 2))) = _ :=
    eq_smul_up (s := true) fun j => by rw [real_inner_comm]; exact inner_cross_apply j
  cases s
  · rw [cross_signFrame_false, cond_false, neg_one_mul, neg_smul, ← h1]
  · rw [cond_true, one_mul, ← h1]

open Classical in
/-- The sign of the points where the curves go up. -/
def upSign (k : ℕ) : Bool :=
  decide (0 < (cross (signFrame true) : EuclideanSpace ℝ (Fin (k + 2))) height)

variable (M : FramedCurves k a b)

section Tangent

variable {M}

/-- The bases are orthogonal to the tangent vectors. -/
theorem inner_frameAt {x e : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ M.carrier)
    (he : e ∈ tangentSpace M.carrier x) (j : Fin (k + 1)) : ⟪e, M.frameAt x j⟫ = 0 := by
  have h : M.frameAt x j ∈ (tangentSpace M.carrier x)ᗮ := by
    rw [← M.framing.span_frame ⟨x, hx⟩, M.frameAt_eq hx]
    exact Submodule.subset_span (mem_range_self j)
  exact h e he

/-- The velocity of a curve in a framed tangle is orthogonal to the bases. -/
theorem inner_deriv_frameAt {γ : ℝ → EuclideanSpace ℝ (Fin (k + 2))} (hγ : Differentiable ℝ γ)
    (hM : ∀ t, γ t ∈ M.carrier) (t : ℝ) (j : Fin (k + 1)) :
    ⟪deriv γ t, M.frameAt (γ t) j⟫ = 0 := by
  refine inner_frameAt (hM t) (mem_tangentSpace_of_hasDerivAt (γ := fun s => γ (t + s)) ?_
    (by simp) (.of_forall fun s => hM _)) j
  have h := (hγ (t + 0)).hasDerivAt.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t)
  simpa [Function.comp_def] using h

theorem linearIndependent_frameAt {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ M.carrier) :
    LinearIndependent ℝ (M.frameAt x) := by
  rw [M.frameAt_eq hx]
  exact M.framing.linearIndependent_frame _

theorem continuousOn_frameAt : ContinuousOn M.frameAt M.carrier := by
  refine continuousOn_iff_continuous_domRestrict.2 (M.framing.continuous_frame.congr fun x => ?_)
  exact (M.frameAt_eq x.2).symm

theorem isSubmanifold_carrier : HigherBord.IsSubmanifold 1 M.carrier := fun x hx => by
  obtain ⟨F, hF⟩ := M.framing.isSubmanifold x hx
  exact ⟨_, F, by simp, hF⟩

theorem cross_mem_tangentSpace {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ M.carrier) :
    cross (M.frameAt x) ∈ tangentSpace M.carrier x := by
  rw [← Submodule.orthogonal_orthogonal (tangentSpace M.carrier x), ← M.framing.span_frame ⟨x, hx⟩,
    ← M.frameAt_eq hx, Submodule.mem_orthogonal']
  intro v hv
  refine Submodule.span_induction (p := fun v _ => ⟪cross (M.frameAt x), v⟫ = 0) ?_ (by simp)
    (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
    (fun r a _ ha => by rw [real_inner_smul_right, ha, mul_zero]) hv
  rintro _ ⟨j, rfl⟩
  exact inner_cross_apply j

end Tangent

/-- The height as a linear function. -/
abbrev heightCLM : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ := EuclideanSpace.proj height

/-- The end point `z` of a tangle whose ends have the positions `p` and `q`. -/
def endPoint (p : Fin a.length → ℝ) (q : Fin b.length → ℝ) (z : Fin a.length ⊕ Fin b.length) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  z.elim (fun r => place (p r) 0) fun r => place (q r) 1

/-- The positions of the ends. -/
structure HasPositions (p : Fin a.length → ℝ) (q : Fin b.length → ℝ) : Prop where
  strictMono_bottom : StrictMono p
  strictMono_top : StrictMono q
  bottom : Runs M.carrier M.frameAt (Iic 0) a p
  top : Runs M.carrier M.frameAt (Ici 1) b q

theorem exists_hasPositions : ∃ p q, HasPositions M p q := by
  obtain ⟨p, hp, hp'⟩ := (M.isFamily_still.bottom 0).exists_runs
  obtain ⟨q, hq, hq'⟩ := (M.isFamily_still.top 0).exists_runs
  exact ⟨p, q, hp, hq, hp', hq'⟩

namespace HasPositions

variable {M} {p : Fin a.length → ℝ} {q : Fin b.length → ℝ} (h : HasPositions M p q)
include h

theorem endPoint_mem (z : Fin a.length ⊕ Fin b.length) :
    endPoint p q z ∈ M.carrier ∧ M.frameAt (endPoint p q z) = endFrame z := by
  rcases z with r | r
  · have h1 := h.bottom (endPoint p q (.inl r)) (by simp [endPoint])
    exact ⟨h1.1.2 ⟨r, by simp [endPoint]⟩, h1.2 r (by simp [endPoint])⟩
  · have h1 := h.top (endPoint p q (.inr r)) (by simp [endPoint])
    exact ⟨h1.1.2 ⟨r, by simp [endPoint]⟩, h1.2 r (by simp [endPoint])⟩

/-- The points at the bottom and at the top of the cube are the ends. -/
theorem exists_endPoint {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ M.carrier)
    (hx' : x height = 0 ∨ x height = 1) : ∃ z, endPoint p q z = x := by
  rcases hx' with h0 | h1
  · obtain ⟨r, hr⟩ := (h.bottom x h0.le).1.1 hx
    exact ⟨.inl r, by rw [hr, h0]; rfl⟩
  · obtain ⟨r, hr⟩ := (h.top x h1.ge).1.1 hx
    exact ⟨.inr r, by rw [hr, h1]; rfl⟩

/-- Outside the cube the bases are standard. -/
theorem exists_signFrame {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ M.carrier)
    (hx' : x height ∉ Ioo (0 : ℝ) 1) : ∃ s, M.frameAt x = signFrame s := by
  by_cases h0 : x height ≤ 0
  · obtain ⟨r, hr⟩ := (h.bottom x h0).1.1 hx
    exact ⟨_, (h.bottom x h0).2 r hr⟩
  · have h1 : 1 ≤ x height := not_lt.1 fun h1 => hx' ⟨not_le.1 h0, h1⟩
    obtain ⟨r, hr⟩ := (h.top x h1).1.1 hx
    exact ⟨_, (h.top x h1).2 r hr⟩

theorem injective_endPoint : Injective (endPoint (k := k) p q) := by
  intro z z' hz
  have h0 := congrArg (fun x => x height) hz
  have h1 := congrArg (fun x => x row) hz
  rcases z with r | r <;> rcases z' with r' | r' <;> simp only [endPoint, Sum.elim_inl,
    Sum.elim_inr, place_height, place_row, zero_ne_one, one_ne_zero] at h0 h1
  · rw [h.strictMono_bottom.injective h1]
  · rw [h.strictMono_top.injective h1]

end HasPositions

/-- The part of a tangle in the cube is compact. -/
theorem isCompact_slab : IsCompact (M.carrier ∩ heightCLM ⁻¹' Icc (0 : ℝ) 1) := by
  have hK : IsCompact ((WithLp.toLp 2 : (Fin (k + 2) → ℝ) → EuclideanSpace ℝ (Fin (k + 2))) ''
      Set.pi univ fun _ => Icc (0 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine hK.of_isClosed_subset
    (M.isClosed_carrier.inter (isClosed_Icc.preimage heightCLM.continuous)) fun x hx =>
      ⟨x.ofLp, fun i _ => ?_, rfl⟩
  induction i using Fin.lastCases with
  | last => exact hx.2
  | cast i => exact Ioo_subset_Icc_self (M.mem_Ioo x hx.1 i)

end FieldTheoryResults.FramedCurves
