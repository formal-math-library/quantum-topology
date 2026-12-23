/-
Blackboard framings along moving curves.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Cup
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Reframing
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.EndPositions
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Transport

/-!
# Blackboard framings along moving curves

Curves whose projection to the plane of the row and the height has no stops carry the framing of
this projection along when they move.  Two such framings of the same curves are isotopic.

## Main definitions

* `FieldTheoryResults.FramedCurves.turned v`: the projection of the vector `v` to the plane, turned by a right
  angle.
* `FieldTheoryResults.FramedCurves.planeFrame v`: the basis of the normal space of a curve with velocity `v`.

## Main results

* `FieldTheoryResults.FramedCurves.isIsotopic_of_isBlackboard`: blackboard framings of the same arcs.
* `FieldTheoryResults.FramedCurves.exists_isBlackboard`: moving arcs carry blackboard framings along.
-/

open Set Filter Topology Function Module
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ}

section Vectors

variable {v w : EuclideanSpace ℝ (Fin (k + 2))} {F G : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- The projection of the vector `v` to the plane of the row and the height, turned to the right. -/
def turned (v : EuclideanSpace ℝ (Fin (k + 2))) : EuclideanSpace ℝ (Fin (k + 2)) :=
  v height • along k - v row • up k

theorem inner_turned : ⟪turned v, w⟫ = v height * w row - v row * w height := by
  simp [turned, along, up, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left]

theorem inner_turned_self : ⟪turned v, v⟫ = 0 := by
  rw [inner_turned]
  ring

theorem turned_depth (j : Fin k) : ⟪turned v, EuclideanSpace.single (depth j) 1⟫ = 0 := by
  have h1 : (row : Fin (k + 2)) ≠ depth j := fun h =>
    (Fin.castSucc_lt_last j).ne' (Fin.castSucc_injective _ h)
  have h2 : (height : Fin (k + 2)) ≠ depth j := (Fin.castSucc_lt_last _).ne'
  rw [inner_turned]
  simp [h1, h2]

theorem turned_eq_zero_iff : turned v = 0 ↔ v height = 0 ∧ v row = 0 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by simp [turned, h.1, h.2]⟩
  · have := inner_turned (v := v) (w := along k)
    simpa [h, along, row, height, (Fin.castSucc_ne_last _).symm] using this.symm
  · have := inner_turned (v := v) (w := up k)
    simpa [h, up, row, height, Fin.castSucc_ne_last] using this

theorem turned_smul (c : ℝ) : turned (c • v) = c • turned v := by
  simp [turned, smul_sub, smul_smul]

/-- A basis of the normal space that contains the unit vectors of the depths up to multiples of the
velocity `v`. -/
structure IsFlat (v : EuclideanSpace ℝ (Fin (k + 2)))
    (F : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) : Prop where
  exists_eq (j : Fin k) : ∃ c : ℝ, F j.castSucc = EuclideanSpace.single (depth j) 1 - c • v
  inner_ne_zero : ⟪F (Fin.last k), turned v⟫ ≠ 0

theorem IsFlat.linearIndependent (h : IsFlat v F) : LinearIndependent ℝ F := by
  choose c hc using h.exists_eq
  have hv : turned v ≠ 0 := fun h0 => h.inner_ne_zero (by rw [h0, inner_zero_right])
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  have h1 : ∀ j : Fin k, ⟪F j.castSucc, turned v⟫ = 0 := fun j => by
    rw [hc, inner_sub_left, real_inner_comm, turned_depth, real_inner_smul_left, real_inner_comm,
      inner_turned_self, mul_zero, sub_zero]
  have h2 : g (Fin.last k) = 0 := by
    have := congrArg (fun x => ⟪x, turned v⟫) hg
    simp only [inner_add_left, sum_inner, real_inner_smul_left, h1, mul_zero, Finset.sum_const_zero,
      zero_add, inner_zero_left, mul_eq_zero] at this
    exact this.resolve_right h.inner_ne_zero
  rw [h2, zero_smul, add_zero] at hg
  simp only [hc, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, sub_eq_zero] at hg
  have h3 : ∀ l : Fin (k + 2), (∑ j, g j.castSucc • EuclideanSpace.single (depth j) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (k + 2))) l = ∑ j, g j.castSucc * if l = depth j then 1 else 0 :=
    fun l => by simp [Finset.sum_apply, Pi.single_apply]
  have h4 : ∑ j, g j.castSucc * c j = 0 := by
    by_contra h4
    refine hv (turned_eq_zero_iff.2 ⟨?_, ?_⟩)
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height) hg
      simp only [h3] at this
      simpa [h4, (Fin.castSucc_lt_last _).ne', height, depth] using this
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) hg
      simp only [h3] at this
      simpa [h4, (Fin.castSucc_lt_last _).ne', row, depth] using this
  rw [h4, zero_smul] at hg
  refine Fin.lastCases h2 fun j => ?_
  have := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x (depth j)) hg
  simp only [h3] at this
  simpa [depth] using this

/-- The straight segment between two such bases with the same side consists of such bases. -/
theorem IsFlat.segment (h : IsFlat v F) (h' : IsFlat v G)
    (hs : 0 < ⟪F (Fin.last k), turned v⟫ * ⟪G (Fin.last k), turned v⟫) {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) : IsFlat v fun j => (1 - s) • F j + s • G j where
  exists_eq j := by
    obtain ⟨c, hc⟩ := h.exists_eq j
    obtain ⟨d, hd⟩ := h'.exists_eq j
    refine ⟨(1 - s) * c + s * d, ?_⟩
    rw [hc, hd]
    module
  inner_ne_zero := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    set x := ⟪F (Fin.last k), turned v⟫
    set y := ⟪G (Fin.last k), turned v⟫
    intro h0
    have h1 : (1 - s) * (x * x) + s * (x * y) = 0 := by linear_combination x * h0
    have h2 : 0 < x * x := mul_self_pos.2 h.inner_ne_zero
    rcases hs'.1.eq_or_lt with h3 | h3
    · rw [← h3] at h1
      linarith
    · have := mul_pos h3 hs
      have := mul_nonneg (sub_nonneg.2 hs'.2) h2.le
      linarith

/-- The basis of the normal space of a curve with the velocity `v` that comes from the projection to
the plane of the row and the height. -/
def planeFrame (v : EuclideanSpace ℝ (Fin (k + 2))) :
    Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
  Fin.snoc (fun j => EuclideanSpace.single (depth j) 1 - (v (depth j) / ⟪v, v⟫) • v)
    (‖v‖⁻¹ • turned v)

theorem planeFrame_castSucc (j : Fin k) : planeFrame v j.castSucc =
    EuclideanSpace.single (depth j) 1 - (v (depth j) / ⟪v, v⟫) • v := by
  simp [planeFrame]

theorem planeFrame_last : planeFrame v (Fin.last k) = ‖v‖⁻¹ • turned v := by
  simp [planeFrame]

theorem inner_planeFrame (j : Fin (k + 1)) : ⟪v, planeFrame v j⟫ = 0 := by
  induction j using Fin.lastCases with
  | last =>
    rw [planeFrame_last, real_inner_smul_right, real_inner_comm, inner_turned_self, mul_zero]
  | cast j =>
    rcases eq_or_ne v 0 with rfl | hv
    · exact inner_zero_left _
    · rw [planeFrame_castSucc, inner_sub_right, real_inner_smul_right,
        div_mul_cancel₀ _ (inner_self_ne_zero.2 hv), EuclideanSpace.inner_single_right]
      simp

theorem isFlat_planeFrame (hv : turned v ≠ 0) : IsFlat v (planeFrame v) where
  exists_eq j := ⟨_, planeFrame_castSucc j⟩
  inner_ne_zero := by
    have h : v ≠ 0 := fun h => hv (by simp [turned, h])
    rw [planeFrame_last, real_inner_smul_left]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h)) (inner_self_ne_zero.2 hv)

theorem continuous_planeFrame {X : Type*} [TopologicalSpace X]
    {f : X → EuclideanSpace ℝ (Fin (k + 2))} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    Continuous fun x => planeFrame (f x) := by
  refine continuous_pi fun j => ?_
  induction j using Fin.lastCases with
  | last =>
    simp only [planeFrame_last, turned]
    exact (hf.norm.inv₀ fun x => norm_ne_zero_iff.2 (h0 x)).smul (by fun_prop)
  | cast j =>
    simp only [planeFrame_castSucc]
    have h1 : Continuous fun x => f x (depth j) / ⟪f x, f x⟫ :=
      Continuous.div (by fun_prop) (hf.inner hf) fun x => inner_self_ne_zero.2 (h0 x)
    fun_prop

theorem planeFrame_smul_up {c : ℝ} (hc : c ≠ 0) (s : Bool)
    (hs : 0 < (bif s then 1 else -1) * c) : planeFrame (c • up k) = signFrame s := by
  have h1 : ∀ j : Fin k, (c • up k) (depth j) = 0 := fun j => by
    simp [up, (Fin.castSucc_lt_last _).ne]
  funext j
  induction j using Fin.lastCases with
  | last =>
    have h2 : ‖c • up k‖ = |c| := by rw [norm_smul]; simp [up]
    have h3 : turned (c • up k) = c • along k := by
      simp [turned, up, row, height, Fin.castSucc_ne_last]
    rw [planeFrame_last, signFrame_row, h2, h3, smul_smul]
    change _ = _ • along k
    congr 1
    cases s
    · rw [abs_of_neg (by simpa using hs), inv_neg, neg_mul, inv_mul_cancel₀ hc]
      rfl
    · rw [abs_of_pos (by simpa using hs), inv_mul_cancel₀ hc]
      rfl
  | cast j => rw [planeFrame_castSucc, h1, zero_div, zero_smul, sub_zero, signFrame_depth]

end Vectors

section Tangle

variable {a b : List Bool} {ι : Type*} [Finite ι] {p : ι → ℝ} {M N : FramedCurves k a b}
  {A : ι → ℝ → EuclideanSpace ℝ (Fin (k + 2))}

/-- The tangent spaces of a tangle that is traced by curves. -/
theorem tangentSpace_carrier (hA : IsMovingSystem p fun i (x : ℝ × ℝ) => A i x.2)
    (hM : M.carrier = ⋃ i, range (A i)) (i : ι) (t : ℝ) :
    HigherBord.tangentSpace M.carrier (A i t) = Submodule.span ℝ {deriv (A i) t} := by
  have h : M.carrier = {x | (x, (0 : ℝ)) ∈ track fun i (x : ℝ × ℝ) => A i x.2} := by
    rw [hM]
    ext x
    simp [track]
  rw [h]
  exact (hA.exists_isLocalEquation i 0 t).2

omit [Finite ι] in
theorem deriv_mem_tangentSpace {γ : ℝ → EuclideanSpace ℝ (Fin (k + 2))} (hγ : Differentiable ℝ γ)
    (hM : ∀ t, γ t ∈ M.carrier) (t : ℝ) :
    deriv γ t ∈ HigherBord.tangentSpace M.carrier (γ t) := by
  refine HigherBord.mem_tangentSpace_of_hasDerivAt (γ := fun r => γ (t + r)) ?_ (by simp)
    (.of_forall fun r => hM _)
  simpa using HasDerivAt.comp_const_add t 0 (by simpa using (hγ t).hasDerivAt)

omit [Finite ι] in
/-- The tangent spaces of a tangle are lines. -/
theorem tangentSpace_eq_span {x v : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ M.carrier)
    (hv : v ∈ HigherBord.tangentSpace M.carrier x) (h0 : v ≠ 0) :
    HigherBord.tangentSpace M.carrier x = Submodule.span ℝ {v} := by
  obtain ⟨F, hF⟩ := M.framing.isSubmanifold x hx
  refine (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).2 hv) ?_).symm
  have h1 := hF.finrank_ker_add
  rw [finrank_euclideanSpace_fin] at h1
  rw [finrank_span_singleton h0, HigherBord.tangentSpace_eq_ker hF hx]
  omega

omit [Finite ι] in
/-- Blackboard framings contain the unit vectors of the depths up to tangent vectors. -/
theorem isFlat_of_tangentSpace_eq (hB : M.IsBlackboard) {x v : EuclideanSpace ℝ (Fin (k + 2))}
    (hx : x ∈ M.carrier) (hv : v ≠ 0)
    (hT : HigherBord.tangentSpace M.carrier x = Submodule.span ℝ {v}) : IsFlat v (M.frameAt x) := by
  rw [M.frameAt_eq hx]
  set F := M.framing.frame ⟨x, hx⟩
  have hli : LinearIndependent ℝ F := M.framing.linearIndependent_frame _
  have hspan := M.framing.span_frame ⟨x, hx⟩
  have hFv : ∀ j, ⟪F j, v⟫ = 0 := fun j => by
    have h1 : F j ∈ (HigherBord.tangentSpace M.carrier x)ᗮ :=
      hspan ▸ Submodule.subset_span (mem_range_self j)
    rw [real_inner_comm]
    exact h1 v (hT ▸ Submodule.mem_span_singleton_self v)
  have hF : ∀ j : Fin k, ∃ c : ℝ, F j.castSucc = EuclideanSpace.single (depth j) 1 - c • v :=
    fun j => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hT ▸ hB ⟨x, hx⟩ j)
    exact ⟨c, by rw [hc, sub_sub_cancel]⟩
  have hturn : turned v ≠ 0 := fun h0 => by
    obtain ⟨h1, h2⟩ := turned_eq_zero_iff.1 h0
    choose c hc using hF
    have h3 : ∑ j : Fin k, v (depth j) • EuclideanSpace.single (depth j) (1 : ℝ) = v := by
      refine ext_coords ?_ ?_ fun j => ?_
      · rw [h1]
        simp [(Fin.castSucc_lt_last _).ne', height, depth]
      · rw [h2]
        simp [(Fin.castSucc_lt_last _).ne', row, depth]
      · simp [Finset.sum_apply, Pi.single_apply, depth]
    have h4 : ∑ j : Fin k, v (depth j) • F j.castSucc = (1 - ∑ j, v (depth j) * c j) • v := by
      simp only [hc, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, h3, sub_smul,
        one_smul]
    have h5 : 1 - ∑ j, v (depth j) * c j = 0 := by
      have := congrArg (fun x => ⟪x, v⟫) h4
      simp only [sum_inner, real_inner_smul_left, hFv, mul_zero, Finset.sum_const_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (inner_self_ne_zero.2 hv)
    rw [h5, zero_smul] at h4
    have h6 := Fintype.linearIndependent_iff.1 (hli.comp _ (Fin.castSucc_injective k))
      (fun j => v (depth j)) h4
    exact hv (ext_coords h1 h2 h6)
  refine ⟨hF, fun h0 => hturn ?_⟩
  have h1 : turned v ∈ (Submodule.span ℝ (range F))ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    refine Submodule.span_induction (p := fun u _ => ⟪u, turned v⟫ = 0) ?_ (inner_zero_left _)
      (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx => by rw [real_inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨j, rfl⟩
    induction j using Fin.lastCases with
    | last => exact h0
    | cast j =>
      obtain ⟨c, hc⟩ := hF j
      rw [hc, inner_sub_left, real_inner_comm, turned_depth, real_inner_smul_left, real_inner_comm,
        inner_turned_self, mul_zero, sub_zero]
  rw [hspan, Submodule.orthogonal_orthogonal, hT] at h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := inner_turned_self (v := v)
  rw [← hc, real_inner_smul_left, mul_eq_zero, inner_self_eq_zero] at h2
  rw [← hc, h2.resolve_right hv, zero_smul]

variable (hA : IsMovingSystem p fun i (x : ℝ × ℝ) => A i x.2) (hM : M.carrier = ⋃ i, range (A i))
  (hB : M.IsBlackboard)
include hA hM hB

theorem isFlat_frameAt (i : ι) (t : ℝ) : IsFlat (deriv (A i) t) (M.frameAt (A i t)) :=
  isFlat_of_tangentSpace_eq hB (hM ▸ mem_iUnion.2 ⟨i, t, rfl⟩) (hA.deriv_ne i 0 t)
    (tangentSpace_carrier hA hM i t)

/-- The last vector of the basis stays on one side along each curve. -/
theorem side_mul_pos (i : ι) (t t' : ℝ) :
    0 < ⟪M.frameAt (A i t) (Fin.last k), turned (deriv (A i) t)⟫ *
      ⟪M.frameAt (A i t') (Fin.last k), turned (deriv (A i) t')⟫ := by
  have hx : ∀ t, A i t ∈ M.carrier := fun t => hM ▸ mem_iUnion.2 ⟨i, t, rfl⟩
  have hAi : ContDiff ℝ ∞ (A i) := (hA.contDiff i).comp (contDiff_prodMk_right 0)
  have hd : Continuous (deriv (A i)) := hAi.continuous_deriv (by simp)
  have hF : Continuous fun t => M.frameAt (A i t) (Fin.last k) := by
    have h1 : (fun t => M.frameAt (A i t)) = fun t => M.framing.frame ⟨A i t, hx t⟩ :=
      funext fun t => M.frameAt_eq (hx t)
    exact (continuous_apply _).comp
      (h1 ▸ M.framing.continuous_frame.comp (hAi.continuous.subtype_mk hx))
  have hc : Continuous fun t => ⟪M.frameAt (A i t) (Fin.last k), turned (deriv (A i) t)⟫ :=
    hF.inner (by unfold turned; fun_prop)
  by_contra hle
  obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ t') (mem_univ t)
    (continuous_const.mul hc).continuousOn continuous_const.continuousOn (not_lt.1 hle)
    (mul_self_nonneg ⟪M.frameAt (A i t) (Fin.last k), turned (deriv (A i) t)⟫)
  exact mul_ne_zero (isFlat_frameAt hA hM hB i t).inner_ne_zero
    (isFlat_frameAt hA hM hB i u).inner_ne_zero hu

/-- **Blackboard framings of the same curves** are isotopic if their last vectors are on the same
side somewhere on each of the curves. -/
theorem isIsotopic_of_isBlackboard (hN : N.carrier = ⋃ i, range (A i)) (hB' : N.IsBlackboard)
    (h : ∀ i, ∃ t, 0 < ⟪M.frameAt (A i t) (Fin.last k), turned (deriv (A i) t)⟫ *
      ⟪N.frameAt (A i t) (Fin.last k), turned (deriv (A i) t)⟫) : M.IsIsotopic N := by
  have hMN : M.carrier = N.carrier := hM.trans hN.symm
  have key := isIsotopic_of_frames (M := M) N.isFamily_still (u := 0) (fun x => by rw [hMN]; rfl)
    fun x hx s hs => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hM ▸ hx)
      refine (IsFlat.segment (isFlat_frameAt hA hM hB i t) (isFlat_frameAt hA hN hB' i t) ?_
        hs).linearIndependent
      obtain ⟨t₀, h0⟩ := h i
      refine pos_of_mul_pos_left ?_ h0.le
      linarith [mul_pos (side_mul_pos hA hM hB i t t₀) (side_mul_pos hA hN hB' i t₀ t)]
  rwa [(N.isFamily_still.has_curves 0).eq (N.has_still 0)] at key

end Tangle

section Ends

variable {a b w : List Bool} {α β : Type*} {M N : FramedCurves k a b}
  {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}
  {P : Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2))}
  {A : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))}

/-- The bases at a row of points of a tangle. -/
theorem frameAt_place {s : Set ℝ} (hs : IsStandard M.carrier M.frameAt s w) {t t₀ : ℝ}
    (ht : t ∈ interior s) (ht₀ : t₀ ∈ s) {q : Fin w.length → ℝ} (hq : StrictMono q)
    (hM : ∀ r, place (q r) t₀ ∈ M.carrier) (r : Fin w.length) :
    M.frameAt (place (q r) t₀) = signFrame (w.get r) := by
  obtain ⟨p, -, hp, hpM⟩ := M.isFamily_still.exists_positions (fun _ => hs) ht
  have h1 : q = fun i => p i 0 := by
    refine eq_of_range_subset hq (hp 0) ?_
    rintro _ ⟨r, rfl⟩
    obtain ⟨i, hi⟩ := (hpM 0 (place (q r) t₀) (by simpa using ht₀)).1.1 (hM r)
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) hi
    exact ⟨i, by simpa using this.symm⟩
  exact (hpM 0 (place (q r) t₀) (by simpa using ht₀)).2 r (by rw [place_height, congrFun h1 r])

/-- The vertical half-line beyond an end contains a point of a face of the cube. -/
theorem HasEnds.exists_place (h : HasEnds e P A) (i : α) (ε : Bool) :
    ∃ u, 0 ≤ u ∧ A (.inl i) (beyond ε u) =
      place (P (e (i, ε)) row) ((e (i, ε)).elim (fun _ => 0) fun _ => 1) := by
  obtain ⟨c, hc, h1⟩ := h.beyond_eq i ε
  rcases hz : e (i, ε) with r | r <;> rw [hz] at h1
  · have h2 := (h.bottom r).1
    refine ⟨P (.inl r) height / c, by positivity, ?_⟩
    rw [h1 _ (by positivity), mul_div_cancel₀ _ hc.ne']
    refine ext_coords ?_ ?_ fun j => ?_
    · simp [outward, up]
    · simp [outward, up, row, height, Fin.castSucc_ne_last]
    · simpa [outward, up, depth, height, Fin.castSucc_ne_last] using h.depth_eq (.inl r) j
  · have h2 := sub_nonneg.2 (h.top r).2
    refine ⟨(1 - P (.inr r) height) / c, by positivity, ?_⟩
    rw [h1 _ (by positivity), mul_div_cancel₀ _ hc.ne']
    refine ext_coords ?_ ?_ fun j => ?_
    · simp [outward, up]
    · simp [outward, up, row, height, Fin.castSucc_ne_last]
    · simpa [outward, up, depth, height, Fin.castSucc_ne_last] using h.depth_eq (.inr r) j

/-- At their ends tangles have the standard bases. -/
theorem HasEnds.exists_frameAt (h : HasEnds e P A) (i : α) (ε : Bool) : ∃ u, 0 ≤ u ∧
    ∀ M : FramedCurves k a b, M.carrier = ⋃ i, range (A i) →
      M.frameAt (A (.inl i) (beyond ε u)) = endFrame (e (i, ε)) := by
  obtain ⟨u, hu, h1⟩ := h.exists_place i ε
  refine ⟨u, hu, fun M hM => ?_⟩
  have hmem : ∀ z : Fin a.length ⊕ Fin b.length,
      place (P z row) (z.elim (fun _ => 0) fun _ => 1) ∈ M.carrier := fun z => by
    obtain ⟨u, -, hu⟩ := h.exists_place (e.symm z).1 (e.symm z).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at hu
    rw [← hu, hM]
    exact mem_iUnion.2 ⟨_, _, rfl⟩
  rw [h1]
  rcases e (i, ε) with r | r
  · exact frameAt_place (M.isFamily_still.bottom 0) (t := -1) (by simp) self_mem_Iic
      h.strictMono_bottom (fun r => hmem (.inl r)) r
  · exact frameAt_place (M.isFamily_still.top 0) (t := 2) (by simp) self_mem_Ici
      h.strictMono_top (fun r => hmem (.inr r)) r

/-- Blackboard framings of the same arcs are isotopic. -/
theorem HasEnds.isIsotopic_of_isBlackboard [Finite α] [Finite β] [IsEmpty β] {p : α ⊕ β → ℝ}
    (h : HasEnds e P A) (hA : IsMovingSystem p fun i (x : ℝ × ℝ) => A i x.2)
    (hM : M.carrier = ⋃ i, range (A i)) (hB : M.IsBlackboard) (hN : N.carrier = ⋃ i, range (A i))
    (hB' : N.IsBlackboard) : M.IsIsotopic N := by
  refine FieldTheoryResults.FramedCurves.isIsotopic_of_isBlackboard hA hM hB hN hB' ?_
  rintro (i | i)
  · obtain ⟨u, -, hu⟩ := h.exists_frameAt i false
    refine ⟨beyond false u, ?_⟩
    rw [hu M hM, ← hu N hN]
    exact mul_self_pos.2 (isFlat_frameAt hA hN hB' _ _).inner_ne_zero
  · exact isEmptyElim i

theorem inner_signFrame_turned (s : Bool) (c : ℝ) :
    ⟪(signFrame s (Fin.last k) : EuclideanSpace ℝ (Fin (k + 2))), turned (c • up k)⟫ =
      (bif s then 1 else -1) * c := by
  rw [real_inner_comm, inner_turned, signFrame_row]
  simp [up, row, height, Fin.castSucc_ne_last]
  ring

/-- **Blackboard framings are carried along** by moving arcs. -/
theorem exists_isBlackboard [Finite α] [Finite β] {p : α ⊕ β → ℝ}
    {X : α ⊕ β → ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2))}
    {Q : ℝ → Fin a.length ⊕ Fin b.length → EuclideanSpace ℝ (Fin (k + 2))}
    (hX : IsMovingSystem p X) (hE : ∀ s, HasEnds e (Q s) fun i t => X i (s, t))
    (ht : ∀ i x, turned (velocity X i x) ≠ 0) (hB : M.IsBlackboard)
    (hM : M.carrier = ⋃ i, range fun t => X i (0, t)) :
    ∃ N : FramedCurves k a b, N.IsBlackboard ∧ (N.carrier = ⋃ i, range fun t => X i (1, t)) ∧
      M.IsIsotopic N := by
  have hX0 := hX.freeze 0
  let y : α ⊕ β → ℝ := fun i =>
    ⟪M.frameAt (X i (0, 0)) (Fin.last k), turned (velocity X i (0, 0))⟫
  have hy : ∀ i t, 0 < y i * ⟪M.frameAt (X i (0, t)) (Fin.last k), turned (velocity X i (0, t))⟫ :=
    fun i t => side_mul_pos (A := fun i t => X i (0, t)) hX0 hM hB i 0 t
  have hy0 : ∀ i, y i ≠ 0 := fun i h => by simpa [h] using hy i 0
  let V : α ⊕ β → ℝ × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) := fun i x =>
    planeFrame (y i • velocity X i x)
  have hv : ∀ i x, y i • velocity X i x ≠ 0 := fun i x => smul_ne_zero (hy0 i) (hX.deriv_ne i _ _)
  have hyt : ∀ i x, turned (y i • velocity X i x) ≠ 0 := fun i x => by
    rw [turned_smul]
    exact smul_ne_zero (hy0 i) (ht i x)
  have hV : IsFramedMotion p X V :=
    { hX with
      continuous_frame := fun i =>
        continuous_planeFrame ((continuous_velocity (hX.contDiff i)).const_smul (y i)) (hv i)
      frame_periodic := fun i s t => by simp only [V, hX.velocity_periodic]
      linearIndependent_frame := fun i x => (isFlat_planeFrame (hyt i x)).linearIndependent
      inner_frame := fun i s t j => by
        have h1 := inner_planeFrame (v := y i • velocity X i (s, t)) j
        rw [real_inner_smul_left] at h1
        exact (mul_eq_zero.1 h1).resolve_left (hy0 i) }
  have hEV : ∀ s, HasEndFrames e fun i t => V i (s, t) := fun s i ε u hu => by
    let d : ℝ := (bif ε then 1 else -1) * (e (i, ε)).elim (fun _ => -1) fun _ => 1
    have hvel : ∀ s, ∃ c : ℝ, 0 < c ∧ ∀ u, 0 ≤ u →
        velocity X (.inl i) (s, beyond ε u) = (c * d) • up k := fun s => by
      obtain ⟨c, hc, h1⟩ := (hE s).exists_deriv_beyond
        (((hX.contDiff (.inl i)).comp (contDiff_prodMk_right s)).differentiable (by simp)) ε
      refine ⟨c, hc, fun u hu => (h1 u hu).trans ?_⟩
      rcases hz : e (i, ε) with r | r <;> simp [outward, d, hz, mul_smul]
    obtain ⟨c, hc, h1⟩ := hvel s
    obtain ⟨c₀, hc₀, h2⟩ := hvel 0
    obtain ⟨u₀, hu₀, h3⟩ := (hE 0).exists_frameAt i ε
    have h4 := hy (.inl i) (beyond ε u₀)
    rw [h2 u₀ hu₀, h3 M hM] at h4
    change planeFrame (y (.inl i) • velocity X (.inl i) (s, beyond ε u)) = _
    rw [h1 u hu, smul_smul]
    have key : ∀ sg : Bool, endFrame (e (i, ε)) = signFrame sg →
        planeFrame ((y (.inl i) * (c * d)) • up k) = endFrame (e (i, ε)) := fun sg hsg => by
      rw [hsg, inner_signFrame_turned] at h4
      have h5 : 0 < c / c₀ := div_pos hc hc₀
      have h6 : (bif sg then 1 else -1) * (y (.inl i) * (c * d)) =
          c / c₀ * (y (.inl i) * ((bif sg then 1 else -1) * (c₀ * d))) := by
        field_simp
      have h7 := mul_pos h5 h4
      rw [hsg]
      exact planeFrame_smul_up (fun h0 => by rw [← h6, h0, mul_zero] at h7; exact h7.false) sg
        (h6 ▸ h7)
    exact key _ rfl
  have hN : ∀ s, IsTracedBy (toFramedCurves hV (hE s) (hEV s)) (fun i t => X i (s, t))
      fun i t => V i (s, t) := fun s => ⟨fun x => Iff.rfl, fun i t _ => hV.frameAt_apply i s t⟩
  have hcar : ∀ s, (toFramedCurves hV (hE s) (hEV s)).carrier = ⋃ i, range fun t => X i (s, t) :=
    fun s => Set.ext fun x => ((hN s).mem_carrier_iff x).trans (by simp)
  have hfr : ∀ s i t, (toFramedCurves hV (hE s) (hEV s)).frameAt (X i (s, t)) = V i (s, t) :=
    fun s i t => by
      have hx : X i (s, t) ∈ (toFramedCurves hV (hE s) (hEV s)).carrier := ⟨i, t, rfl⟩
      rw [frameAt_eq _ hx, (hN s).frame_apply]
  have hbb : ∀ s, (toFramedCurves hV (hE s) (hEV s)).IsBlackboard := fun s => by
    rintro ⟨x, hx⟩ j
    obtain ⟨i, t, hit⟩ := id hx
    obtain rfl : X i (s, t) = x := hit
    rw [(hN s).frame_apply,
      tangentSpace_carrier (A := fun i t => X i (s, t)) (hX.freeze s) (hcar s)]
    obtain ⟨c, hc⟩ := (isFlat_planeFrame (hyt i (s, t))).exists_eq j
    refine Submodule.mem_span_singleton.2 ⟨c * y i, ?_⟩
    change _ = _ - planeFrame (y i • velocity X i (s, t)) j.castSucc
    rw [hc, sub_sub_cancel, mul_smul]
    rfl
  refine ⟨_, hbb 1, hcar 1, IsIsotopic.trans ?_
    (isIsotopic_of_isFramedMotion hV hE hEV (hN 0) (hN 1))⟩
  refine isIsotopic_of_isBlackboard (A := fun i t => X i (0, t)) hX0 hM hB (hcar 0) (hbb 0) fun i =>
    ⟨0, ?_⟩
  rw [hfr]
  change 0 < y i *
    ⟪planeFrame (y i • velocity X i (0, 0)) (Fin.last k), turned (velocity X i (0, 0))⟫
  rw [planeFrame_last, turned_smul, smul_smul, real_inner_smul_left, ← mul_assoc, mul_left_comm]
  have h1 := inv_pos.2 (norm_pos_iff.2 (hv i (0, 0)))
  have h2 := mul_self_pos.2 (hy0 i)
  have h3 : 0 < ⟪turned (velocity X i (0, 0)), turned (velocity X i (0, 0))⟫ :=
    real_inner_self_pos.2 (ht i _)
  positivity

end Ends

end FieldTheoryResults.FramedCurves
