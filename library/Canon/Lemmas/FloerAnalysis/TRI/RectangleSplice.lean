/-
Classes of rectangles spliced from two triangles and from a disc and a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePinch

/-!
# Splices that are rectangles

Two pairs of triangles and, at each of the four vertices, a disc and a rectangle splice to a
rectangle.  The class of the result depends on the classes of the two pieces alone: not on the
neck, and not on the heights of the left vertices, so not on the modulus.  These are the ends of
the spaces of holomorphic rectangles (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.rectangleClassAt_pinchFamily`: splices along a family of pinches.
* `FloerAnalysis.Pinch.Fits.rectangleClass`: splicing of classes.
-/

noncomputable section

open Complex Metric Set HeegaardFloer
open scoped unitInterval

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X}
  {x x' y y' z z' u v v' w nd : X} {α α' k k' l l' m m' : ℝ} {f g f' g' : ShiftProfile}
  {B₁ B₂ : closedBall (0 : ℂ) 1 → Set X}

/-! ### Families of splices -/

/-- The class of the splice does not change along a continuous family of pinches and of pieces. -/
theorem rectangleClassAt_pinchFamily (Q : I → Pinch)
    (hfst : Continuous fun a : I × closedBall (0 : ℂ) 1 => (Q a.1).fst a.2)
    (hsnd : Continuous fun a : I × closedBall (0 : ℂ) 1 => (Q a.1).snd a.2)
    (hlc : IsClosed {a : I × closedBall (0 : ℂ) 1 | a.2 ∈ (Q a.1).lower})
    (huc : IsClosed {a : I × closedBall (0 : ℂ) 1 | a.2 ∈ (Q a.1).upper})
    (U₁ U₂ : C(I × closedBall (0 : ℂ) 1, X)) (B₁ B₂ : I → closedBall (0 : ℂ) 1 → Set X)
    (L M : C(I, ℝ)) (h : ∀ s, -1 < L s ∧ L s < M s ∧ M s < 1)
    (hfit : ∀ s, (Q s).Fits (B₁ s) (B₂ s)
      (rectangleBoundary (L s) (M s) Ta Tb Tc Td x y z v) nd)
    (h₁ : ∀ s, BoundaryIn (B₁ s) ⟨fun ζ => U₁ (s, ζ), by fun_prop⟩)
    (h₂ : ∀ s, BoundaryIn (B₂ s) ⟨fun ζ => U₂ (s, ζ), by fun_prop⟩) :
    rectangleClassAt (h 0) _
        (Pinch.boundaryIn_splice (h := (hfit 0).eq_node (h₁ 0) (h₂ 0)) (h₁ 0) (h₂ 0) (hfit 0).lower
          (hfit 0).upper) =
      rectangleClassAt (h 1) _
        (Pinch.boundaryIn_splice (h := (hfit 1).eq_node (h₁ 1) (h₂ 1)) (h₁ 1) (h₂ 1) (hfit 1).lower
          (hfit 1).upper) := by
  classical
  have hc : Continuous fun a : I × closedBall (0 : ℂ) 1 =>
      (Q a.1).splice ⟨fun ζ => U₁ (a.1, ζ), by fun_prop⟩ ⟨fun ζ => U₂ (a.1, ζ), by fun_prop⟩
        ((hfit a.1).eq_node (h₁ a.1) (h₂ a.1)) a.2 := by
    have hAB : {a : I × closedBall (0 : ℂ) 1 | a.2 ∈ (Q a.1).lower} ∪
        {a | a.2 ∈ (Q a.1).upper} = univ :=
      eq_univ_of_forall fun a =>
        ((Q a.1).cover.symm ▸ mem_univ a.2 : a.2 ∈ (Q a.1).lower ∪ (Q a.1).upper)
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hlc huc
    · exact ((U₁.continuous.comp (continuous_fst.prodMk hfst)).continuousOn).congr fun a ha =>
        Pinch.splice_of_mem_lower ha
    · exact ((U₂.continuous.comp (continuous_fst.prodMk hsnd)).continuousOn).congr fun a ha =>
        Pinch.splice_of_mem_upper ha
  exact rectangleClassAt_eq_of_family L M h ⟨_, hc⟩ fun s =>
    Pinch.boundaryIn_splice (h := (hfit s).eq_node (h₁ s) (h₂ s)) (h₁ s) (h₂ s) (hfit s).lower
      (hfit s).upper

/-- The class is the same for equal rectangles at equal heights. -/
theorem rectangleClassAt_congr {f₀ f₁ : C(closedBall (0 : ℂ) 1, X)}
    (h : -1 < l ∧ l < m ∧ m < 1) (h' : -1 < l' ∧ l' < m' ∧ m' < 1)
    (hu : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) f₀)
    (hu' : BoundaryIn (rectangleBoundary l' m' Ta Tb Tc Td x y z v) f₁) (hl : l = l') (hm : m = m')
    (he : f₀ = f₁) : rectangleClassAt h f₀ hu = rectangleClassAt h' f₁ hu' := by
  subst hl hm he
  rfl

/-- The linear interpolation of two heights, as a function of the parameter. -/
def heightMix (a b : ℝ) : C(I, ℝ) :=
  ⟨fun s => (1 - (s : ℝ)) * a + s * b, by fun_prop⟩

/-- Interpolated heights are admissible. -/
theorem heightMix_spec (h : -1 < l ∧ l < m ∧ m < 1) (h' : -1 < l' ∧ l' < m' ∧ m' < 1) (s : I) :
    -1 < heightMix l l' s ∧ heightMix l l' s < heightMix m m' s ∧ heightMix m m' s < 1 := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨a', b', c'⟩ := h'
  simp only [heightMix, ContinuousMap.coe_mk]
  have hs0 := s.2.1
  rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
  · rw [hs1]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hs' : 0 < 1 - (s : ℝ) := sub_pos.2 hs1
    exact ⟨by nlinarith [mul_pos hs' (show 0 < l + 1 by linarith)],
      by nlinarith [mul_pos hs' (sub_pos.2 b)], by nlinarith [mul_pos hs' (sub_pos.2 c)]⟩

/-- Pinches by strip shifts with linearly joined lengths splice to one class, whatever the heights
that they fit. -/
theorem rectangleClassAt_shiftPinch (r r₁ r₂ : Circle) {f₁ f₂ : C(closedBall (0 : ℂ) 1, X)}
    (hf : ∀ t ∈ Icc (min α α') 1, f.toFun t = -1) (hg : ∀ t ∈ Icc (-1) (max α α'), g.toFun t = 1)
    (hf' : ∀ t ∈ Icc (min α α') 1, f'.toFun t = -1)
    (hg' : ∀ t ∈ Icc (-1) (max α α'), g'.toFun t = 1)
    (h₁ : BoundaryIn B₁ f₁) (h₂ : BoundaryIn B₂ f₂) (L M : C(I, ℝ))
    (h : ∀ s, -1 < L s ∧ L s < M s ∧ M s < 1)
    (hfit : ∀ (s : I) (a : ∀ t ∈ Icc ((1 - (s : ℝ)) * α + s * α') 1, (f.mix f' s).toFun t = -1)
      (b : ∀ t ∈ Icc (-1) ((1 - (s : ℝ)) * α + s * α'), (g.mix g' s).toFun t = 1),
      (shiftPinch r r₁ r₂ ((1 - (s : ℝ)) * α + s * α') (f.mix f' s) (g.mix g' s) a b).Fits B₁ B₂
        (rectangleBoundary (L s) (M s) Ta Tb Tc Td x y z v) nd)
    (a₀ : ∀ t ∈ Icc α 1, f.toFun t = -1) (b₀ : ∀ t ∈ Icc (-1) α, g.toFun t = 1)
    (a₁ : ∀ t ∈ Icc α' 1, f'.toFun t = -1) (b₁ : ∀ t ∈ Icc (-1) α', g'.toFun t = 1)
    (e₀ : f₁ (turnedI r₁) = f₂ (turnedNegI r₂))
    (k₀ : BoundaryIn (rectangleBoundary (L 0) (M 0) Ta Tb Tc Td x y z v)
      ((shiftPinch r r₁ r₂ α f g a₀ b₀).splice f₁ f₂ e₀))
    (k₁ : BoundaryIn (rectangleBoundary (L 1) (M 1) Ta Tb Tc Td x y z v)
      ((shiftPinch r r₁ r₂ α' f' g' a₁ b₁).splice f₁ f₂ e₀)) :
    rectangleClassAt (h 0) _ k₀ = rectangleClassAt (h 1) _ k₁ := by
  have hmix : ∀ s : I, (1 - (s : ℝ)) * α + s * α' ∈ Icc (min α α') (max α α') := fun s => by
    constructor <;> nlinarith [min_le_left α α', min_le_right α α', le_max_left α α',
      le_max_right α α', s.2.1, s.2.2]
  set Q : I → Pinch := fun s => shiftPinch r r₁ r₂ ((1 - (s : ℝ)) * α + s * α')
    (f.mix f' s) (g.mix g' s)
    (fun t ht => by
      have ht' : t ∈ Icc (min α α') 1 := ⟨(hmix s).1.trans ht.1, ht.2⟩
      simp only [ShiftProfile.mix, ContinuousMap.coe_mk, hf t ht', hf' t ht']
      ring)
    (fun t ht => by
      have ht' : t ∈ Icc (-1) (max α α') := ⟨ht.1, ht.2.trans (hmix s).2⟩
      simp only [ShiftProfile.mix, ContinuousMap.coe_mk, hg t ht', hg' t ht']
      ring) with hQ
  have hh : Continuous fun a : I × closedBall (0 : ℂ) 1 => discHeight ((r : ℂ) * a.2) :=
    continuous_discHeight.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hα : Continuous fun a : I × closedBall (0 : ℂ) 1 => (1 - (a.1 : ℝ)) * α + a.1 * α' := by
    fun_prop
  have key := rectangleClassAt_pinchFamily (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := x)
    (y := y) (z := z) (v := v) Q (continuous_discShift_mix f f' r r₁)
    (continuous_discShift_mix g g' r r₂) (isClosed_le hh hα) (isClosed_le hα hh)
    ⟨fun a => f₁ a.2, by fun_prop⟩ ⟨fun a => f₂ a.2, by fun_prop⟩ (fun _ => B₁) (fun _ => B₂)
    L M h (fun s => hfit s _ _) (fun _ => h₁) (fun _ => h₂)
  refine Eq.trans (Eq.trans ?_ key) ?_ <;>
    refine rectangleClassAt_congr _ _ _ _ rfl rfl (ContinuousMap.ext fun ζ => ?_)
  · have h0 : ∀ k k' : ShiftProfile, ∀ r' : Circle, discShift (k.mix k' 0) r r' ζ =
        discShift k r r' ζ := fun k k' r' => Subtype.ext (by
      simp [coe_discShift, discShiftFun, ShiftProfile.mix])
    simp [hQ, Pinch.splice, shiftPinch, h0]
    congr 1
  · have h1 : ∀ k k' : ShiftProfile, ∀ r' : Circle, discShift (k.mix k' 1) r r' ζ =
        discShift k' r r' ζ := fun k k' r' => Subtype.ext (by
      simp [coe_discShift, discShiftFun, ShiftProfile.mix])
    simp [hQ, Pinch.splice, shiftPinch, h1]
    congr 1

/-- A pinch that fits rectangles at all heights between those of two rectangle maps does not see
the change of coordinates of the rectangle on its second part. -/
theorem rectangleClassAt_splice_comp_snd (P : Pinch) {f₁ f₂ : C(closedBall (0 : ℂ) 1, X)}
    (h : -1 < l ∧ l < m ∧ m < 1) (h' : -1 < l' ∧ l' < m' ∧ m' < 1)
    (hfit : ∀ s, P.Fits B₁ (rectangleBoundary (heightMix l' l s) (heightMix m' m s) Ta Tb Tc Td
      x' y' z' v') (rectangleBoundary (heightMix l' l s) (heightMix m' m s) Ta Tb Tc Td x y z v) nd)
    (h₁ : BoundaryIn B₁ f₁) (h₂ : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x' y' z' v') f₂)
    {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} (hp : IsRectangleMap l' m' l m p)
    (e : f₁ P.node₁ = (f₂.comp p) P.node₂) (e' : f₁ P.node₁ = f₂ P.node₂)
    (k₀ : BoundaryIn (rectangleBoundary l' m' Ta Tb Tc Td x y z v) (P.splice f₁ (f₂.comp p) e))
    (k₁ : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) (P.splice f₁ f₂ e')) :
    rectangleClassAt h' _ k₀ = rectangleClassAt h _ k₁ := by
  have hh := fun s => heightMix_spec h' h s
  obtain ⟨F, hF⟩ := exists_rectangleMapFamily (heightMix l' l) (heightMix m' m) (.const I l)
    (.const I m) hh fun _ => h
  simp only [ContinuousMap.const_apply] at hF
  have e0 : heightMix l' l 0 = l' ∧ heightMix m' m 0 = m' ∧ heightMix l' l 1 = l ∧
      heightMix m' m 1 = m := by simp [heightMix]
  have hinside : ∀ {a b : ℝ} (hab : -1 < a ∧ a < b ∧ b < 1) {q q'}
      (hq : IsRectangleMap a b l m q) (hq' : IsRectangleMap a b l m q')
      (hfit' : P.Fits B₁ (rectangleBoundary a b Ta Tb Tc Td x' y' z' v')
        (rectangleBoundary a b Ta Tb Tc Td x y z v) nd)
      (c₀ : BoundaryIn (rectangleBoundary a b Ta Tb Tc Td x y z v) (P.splice f₁ (f₂.comp q) (hfit'.eq_node h₁ (hq.boundaryIn_comp h₂))))
      (c₁ : BoundaryIn (rectangleBoundary a b Ta Tb Tc Td x y z v) (P.splice f₁ (f₂.comp q') (hfit'.eq_node h₁ (hq'.boundaryIn_comp h₂)))),
      rectangleClassAt hab _ c₀ = rectangleClassAt hab _ c₁ := by
    intro a b hab q q' hq hq' hfit' c₀ c₁
    refine rectangleClassAt_eq_of_homotopicWith hab c₀ c₁ ?_
    obtain ⟨G, g0, g1, hG⟩ := hq.exists_interpolation hq'
    refine Pinch.homotopicWith_splice (ContinuousMap.HomotopicWith.refl _ h₁)
      ⟨{ toFun := fun a => f₂ (G a), map_zero_left := fun ζ => by simp [g0],
         map_one_left := fun ζ => by simp [g1], prop' := fun s => ?_ }⟩
      hfit'.node₁ hfit'.node₂ _ _ hfit'.lower hfit'.upper
    have hs := (hG s).boundaryIn_comp (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := x')
      (y := y') (z := z') (v := v') (u := f₂)
    rw [show (1 - (s : ℝ)) * l + s * l = l by ring,
      show (1 - (s : ℝ)) * m + s * m = m by ring] at hs
    exact hs h₂
  have key := rectangleClassAt_pinchFamily (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := x)
    (y := y) (z := z) (v := v) (fun _ => P) (P.fst.continuous.comp continuous_snd)
    (P.snd.continuous.comp continuous_snd) (P.isClosed_lower.preimage continuous_snd)
    (P.isClosed_upper.preimage continuous_snd) ⟨fun a => f₁ a.2, by fun_prop⟩
    ⟨fun a => f₂ (F a), by fun_prop⟩ (fun _ => B₁)
    (fun s => rectangleBoundary (heightMix l' l s) (heightMix m' m s) Ta Tb Tc Td x' y' z' v')
    _ _ hh hfit (fun _ => h₁) (fun s => (hF s).boundaryIn_comp h₂)
  have hp' : IsRectangleMap (heightMix l' l 0) (heightMix m' m 0) l m p := by
    rw [e0.1, e0.2.1]; exact hp
  have hid : IsRectangleMap (heightMix l' l 1) (heightMix m' m 1) l m (ContinuousMap.id _) := by
    rw [e0.2.2.1, e0.2.2.2]
    exact ⟨keepsSides_id, h.2.1.le, fun _ _ _ h => h, fun _ _ _ h h' => ⟨h, h'⟩,
      fun _ _ _ h => h⟩
  refine (rectangleClassAt_congr h' (hh 0) k₀ (Pinch.boundaryIn_splice h₁
      (hp'.boundaryIn_comp h₂) (hfit 0).lower (hfit 0).upper) e0.1.symm e0.2.1.symm rfl).trans
    ((hinside (hh 0) hp' (hF 0) (hfit 0) _ (Pinch.boundaryIn_splice h₁
      ((hF 0).boundaryIn_comp h₂) (hfit 0).lower (hfit 0).upper)).trans (key.trans
        ((hinside (hh 1) (hF 1) hid (hfit 1) _ (Pinch.boundaryIn_splice h₁
          (hid.boundaryIn_comp h₂) (hfit 1).lower (hfit 1).upper)).trans ?_)))
  exact rectangleClassAt_congr _ h _ k₁ e0.2.2.1 e0.2.2.2 (by congr 1)

/-- The same for the first part. -/
theorem rectangleClassAt_splice_comp_fst (P : Pinch) {f₁ f₂ : C(closedBall (0 : ℂ) 1, X)}
    (h : -1 < l ∧ l < m ∧ m < 1) (h' : -1 < l' ∧ l' < m' ∧ m' < 1)
    (hfit : ∀ s, P.Fits (rectangleBoundary (heightMix l' l s) (heightMix m' m s) Ta Tb Tc Td
      x' y' z' v') B₂ (rectangleBoundary (heightMix l' l s) (heightMix m' m s) Ta Tb Tc Td x y z v)
      nd)
    (h₁ : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x' y' z' v') f₁) (h₂ : BoundaryIn B₂ f₂)
    {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} (hp : IsRectangleMap l' m' l m p)
    (e : (f₁.comp p) P.node₁ = f₂ P.node₂) (e' : f₁ P.node₁ = f₂ P.node₂)
    (k₀ : BoundaryIn (rectangleBoundary l' m' Ta Tb Tc Td x y z v) (P.splice (f₁.comp p) f₂ e))
    (k₁ : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) (P.splice f₁ f₂ e')) :
    rectangleClassAt h' _ k₀ = rectangleClassAt h _ k₁ := by
  have hh := fun s => heightMix_spec h' h s
  obtain ⟨F, hF⟩ := exists_rectangleMapFamily (heightMix l' l) (heightMix m' m) (.const I l)
    (.const I m) hh fun _ => h
  simp only [ContinuousMap.const_apply] at hF
  have e0 : heightMix l' l 0 = l' ∧ heightMix m' m 0 = m' ∧ heightMix l' l 1 = l ∧
      heightMix m' m 1 = m := by simp [heightMix]
  have hinside : ∀ {a b : ℝ} (hab : -1 < a ∧ a < b ∧ b < 1) {q q'}
      (hq : IsRectangleMap a b l m q) (hq' : IsRectangleMap a b l m q')
      (hfit' : P.Fits (rectangleBoundary a b Ta Tb Tc Td x' y' z' v') B₂
        (rectangleBoundary a b Ta Tb Tc Td x y z v) nd)
      (c₀ : BoundaryIn (rectangleBoundary a b Ta Tb Tc Td x y z v) (P.splice (f₁.comp q) f₂ (hfit'.eq_node (hq.boundaryIn_comp h₁) h₂)))
      (c₁ : BoundaryIn (rectangleBoundary a b Ta Tb Tc Td x y z v) (P.splice (f₁.comp q') f₂ (hfit'.eq_node (hq'.boundaryIn_comp h₁) h₂))),
      rectangleClassAt hab _ c₀ = rectangleClassAt hab _ c₁ := by
    intro a b hab q q' hq hq' hfit' c₀ c₁
    refine rectangleClassAt_eq_of_homotopicWith hab c₀ c₁ ?_
    obtain ⟨G, g0, g1, hG⟩ := hq.exists_interpolation hq'
    refine Pinch.homotopicWith_splice
      ⟨{ toFun := fun a => f₁ (G a), map_zero_left := fun ζ => by simp [g0],
         map_one_left := fun ζ => by simp [g1], prop' := fun s => ?_ }⟩
      (ContinuousMap.HomotopicWith.refl _ h₂) hfit'.node₁ hfit'.node₂ _ _ hfit'.lower hfit'.upper
    have hs := (hG s).boundaryIn_comp (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := x')
      (y := y') (z := z') (v := v') (u := f₁)
    rw [show (1 - (s : ℝ)) * l + s * l = l by ring,
      show (1 - (s : ℝ)) * m + s * m = m by ring] at hs
    exact hs h₁
  have key := rectangleClassAt_pinchFamily (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := x)
    (y := y) (z := z) (v := v) (fun _ => P) (P.fst.continuous.comp continuous_snd)
    (P.snd.continuous.comp continuous_snd) (P.isClosed_lower.preimage continuous_snd)
    (P.isClosed_upper.preimage continuous_snd) ⟨fun a => f₁ (F a), by fun_prop⟩
    ⟨fun a => f₂ a.2, by fun_prop⟩
    (fun s => rectangleBoundary (heightMix l' l s) (heightMix m' m s) Ta Tb Tc Td x' y' z' v')
    (fun _ => B₂) _ _ hh hfit (fun s => (hF s).boundaryIn_comp h₁) (fun _ => h₂)
  have hp' : IsRectangleMap (heightMix l' l 0) (heightMix m' m 0) l m p := by
    rw [e0.1, e0.2.1]; exact hp
  have hid : IsRectangleMap (heightMix l' l 1) (heightMix m' m 1) l m (ContinuousMap.id _) := by
    rw [e0.2.2.1, e0.2.2.2]
    exact ⟨keepsSides_id, h.2.1.le, fun _ _ _ h => h, fun _ _ _ h h' => ⟨h, h'⟩,
      fun _ _ _ h => h⟩
  refine (rectangleClassAt_congr h' (hh 0) k₀ (Pinch.boundaryIn_splice
      (hp'.boundaryIn_comp h₁) h₂ (hfit 0).lower (hfit 0).upper) e0.1.symm e0.2.1.symm rfl).trans
    ((hinside (hh 0) hp' (hF 0) (hfit 0) _ (Pinch.boundaryIn_splice
      ((hF 0).boundaryIn_comp h₁) h₂ (hfit 0).lower (hfit 0).upper)).trans (key.trans
        ((hinside (hh 1) (hF 1) hid (hfit 1) _ (Pinch.boundaryIn_splice
          (hid.boundaryIn_comp h₁) h₂ (hfit 1).lower (hfit 1).upper)).trans ?_)))
  exact rectangleClassAt_congr _ h _ k₁ e0.2.2.1 e0.2.2.2 (by congr 1)

/-- Splicing classes to a class of rectangles. -/
def Pinch.Fits.rectangleClass {P : Pinch} {Q₁ Q₂ : C(closedBall (0 : ℂ) 1, X) → Prop}
    (h : -1 < l ∧ l < m ∧ m < 1)
    (hP : P.Fits B₁ B₂ (rectangleBoundary l m Ta Tb Tc Td x y z v) nd)
    (h₁ : ∀ f, Q₁ f ↔ BoundaryIn B₁ f) (h₂ : ∀ f, Q₂ f ↔ BoundaryIn B₂ f) :
    (Quot fun a b : {f // Q₁ f} => ContinuousMap.HomotopicWith a.1 b.1 Q₁) →
      (Quot fun a b : {f // Q₂ f} => ContinuousMap.HomotopicWith a.1 b.1 Q₂) →
        RectangleClass Ta Tb Tc Td x y z v :=
  Quot.lift₂
    (fun a b => rectangleClassAt h _ (Pinch.boundaryIn_splice
      (h := hP.eq_node ((h₁ _).1 a.2) ((h₂ _).1 b.2)) ((h₁ _).1 a.2) ((h₂ _).1 b.2) hP.lower
      hP.upper))
    (fun a _ _ hb => rectangleClassAt_eq_of_homotopicWith h _ _
      (Pinch.homotopicWith_splice (ContinuousMap.HomotopicWith.refl _ ((h₁ _).1 a.2))
        (Pinch.homotopicWith_congr (fun f => (h₂ f).1) hb) hP.node₁ hP.node₂ _ _ hP.lower
        hP.upper))
    fun _ _ b ha => rectangleClassAt_eq_of_homotopicWith h _ _
      (Pinch.homotopicWith_splice (Pinch.homotopicWith_congr (fun f => (h₁ f).1) ha)
        (ContinuousMap.HomotopicWith.refl _ ((h₂ _).1 b.2)) hP.node₁ hP.node₂ _ _ hP.lower
        hP.upper)

end FloerAnalysis
