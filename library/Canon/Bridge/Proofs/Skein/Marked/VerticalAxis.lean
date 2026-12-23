/-
Axes of a link with a crossing in a ball, vertical along the two strands.
-/
import Canon.Bridge.Proofs.Skein.Marked.CrossingTurn
import Canon.Bridge.Proofs.Skein.Marked.Axis
import Canon.Bridge.Proofs.Skein.Marked.SameFace
import Canon.Bridge.Proofs.Skein.Marked.WindowGerm

/-!
# Axes vertical at a crossing

Let a good centred link have windows along the two strands of the crossing in a ball.  An axis
points to one of the two sides of the ball at the middle of each strand.  If the two sides agree
whenever the windows lie on one component or on two arcs, the axis can be changed on the loops so
that it points upwards on both strands in the ball or in the ball turned over.  If the vertical of
the ball is the vertical of the thickened surface, such an axis can be made equal to the vertical
of the ball along both windows.

## Main definitions and results

* `Skein.MarkedBridge.IsCrossWindow`: a window along a strand of the crossing in a ball.
* `Skein.MarkedBridge.IsWindowUp`: the axis points upwards at the middle of a window.
* `Skein.MarkedBridge.exists_axis_up`: an axis pointing upwards, after turning the ball if needed.
* `Skein.MarkedBridge.exists_axis_vertical`: an axis vertical along both windows.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
  {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}

/-- The parameters `t₀ + v X`, `|X| ≤ 3`, of the component `i` run along the strand `k` of the
crossing in the ball `φ`, the band being the strand with the sign `e` across. -/
def IsCrossWindow (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (k : Fin 2) (i : Fin n ⊕ Fin m) (t₀ v e : ℝ) : Prop :=
  v ≠ 0 ∧ |e| = 1 ∧ ∀ X ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    t₀ + v * X ∈ coreDom i ∧ Sum.elim c a i (t₀ + v * X, e * s) = φ (crossStrip k (X, s))

/-- The field points to the upper side of the ball at the middle of the window. -/
def IsWindowUp (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (loop : Fin n → ℝ → FramedPoint F)
    (arc : Fin m → ℝ → FramedPoint F) (k : Fin 2) (i : Fin n ⊕ Fin m) (t₀ : ℝ) : Prop :=
  IsUpAt φ (crossStrip k (0, 0)) (curveVector loop arc i t₀)

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The bands of a crossing give windows. -/
theorem exists_crossWindow {k : Fin 2}
    (h : IsCrossStrip c φ (crossStrip k) ∨ IsArcCrossStrip a φ (crossStrip k)) :
    ∃ i t₀ v e, IsCrossWindow c a φ k i t₀ v e := by
  rcases h with ⟨i, t₀, v, e, hv, he, hs⟩ | ⟨j, t₀, v, e, hv, he, hs⟩
  · exact ⟨.inl i, t₀, v, e, hv, he, fun X hX s hs' => ⟨mem_univ _, hs X hX s hs'⟩⟩
  · exact ⟨.inr j, t₀, v, e, hv, he, fun X hX s hs' =>
      ⟨⟨(hs X hX s hs').1, (hs X hX s hs').2.1⟩, (hs X hX s hs').2.2⟩⟩

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A window of a strand is a window of the other strand in the turned ball. -/
theorem IsCrossWindow.turn {k : Fin 2} {i : Fin n ⊕ Fin m} {t₀ v e : ℝ}
    (h : IsCrossWindow c a φ k.rev i t₀ v e) :
    IsCrossWindow c a (φ ∘ crossingTurn) k i t₀ v e :=
  ⟨h.1, h.2.1, fun X hX s hs => ⟨(h.2.2 X hX s hs).1, by
    rw [comp_apply, crossingTurn_crossStrip]; exact (h.2.2 X hX s hs).2⟩⟩

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
theorem abs_crossStrip_le {k : Fin 2} {X : ℝ} (hX : |X| ≤ 3) :
    crossStrip k (X, 0) ∈ standardBall := by
  fin_cases k
  exacts [overStrip_mem_standardBall hX (by norm_num), underStrip_mem_standardBall hX (by norm_num)]

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- Fields along the cores of a good link give an axis. -/
theorem isAxis_of_fields (h : IsGoodParam B c a)
    {L : Fin n → ℝ → FramedPoint F} (hL : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (L i))
    (hLp : ∀ i t, (L i t).proj = c i (t, 0))
    (hper : ∀ i t, (L i (t + 1)).vector = (L i t).vector)
    (hli : ∀ i t, LinearIndependent ℝ
      ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), (L i t).vector])
    {R : Fin m → ℝ → FramedPoint F}
    (hR : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (R j t).proj = a j (t, coreLevel B (a j) t))
    (hn : ∀ j, IsNormal (a j) (coreLevel B (a j)) fun t => (R j t).vector) :
    IsAxis B c a L R := by
  refine ⟨isMarkedCurves_of_fields h hL hLp hper (fun i t => ?_) hR hn, hLp, hli, hR, hn⟩
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have := Fintype.linearIndependent_iff.1 (hli i t) ![x, 0, y]
    (by simpa [Fin.sum_univ_three] using hxy)
  exact ⟨this 0, this 2⟩

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The middle of a window is the strand of the crossing. -/
theorem IsCrossWindow.curvePoint_eq {k : Fin 2} {i : Fin n ⊕ Fin m} {t₀ v e X : ℝ}
    (h : IsCrossWindow c a φ k i t₀ v e) (hX : X ∈ Icc (-3 : ℝ) 3) :
    Sum.elim c a i (t₀ + v * X, 0) = φ (crossStrip k (X, 0)) := by
  simpa using (h.2.2 X hX 0 (by norm_num)).2

/-- A horizontal vector lies in the plane of the middle of a strand. -/
private theorem not_linearIndependent_of_horizontal (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3)
    (k : Fin 2) (z : EuclideanSpace ℝ (Fin 3)) (hz : z 2 = 0) {v e : ℝ} (hv : v ≠ 0)
    (he : |e| = 1) {V A u : Vec3} (hV : V = v⁻¹ • L (fderiv ℝ (crossStrip k) (0, 0) (1, 0)))
    (hA : A = e • L (fderiv ℝ (crossStrip k) (0, 0) (0, 1))) (hu : L z = u) :
    ¬LinearIndependent ℝ ![V, A, u] := by
  intro hli
  have hee : e * e = 1 := by nlinarith [sq_abs e, congrArg (· ^ 2) he]
  have hd := eq_crossStrip_combination k 0 z
  rw [hz, zero_smul, add_zero] at hd
  have e' := congrArg L hd
  rw [map_add, map_smul, map_smul, hu] at e'
  have := Fintype.linearIndependent_iff.1 hli
    ![z (crossAxis k) * v, 4 * z (sideAxis k) * e, -1] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hV, hA, smul_smul, mul_assoc, mul_inv_cancel₀ hv, hee, mul_one]
      rw [e']
      module) 2
  simp at this

section Sides

variable (o : ManifoldOrientation (𝓡∂ 2) F)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- At the middle of a window a transversal vector points to one of the two sides. -/
theorem isUpAt_or_neg (h : IsGoodParam B c a) (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p)) {k : Fin 2} {i : Fin n ⊕ Fin m}
    {t₀ v e : ℝ} (hw : IsCrossWindow c a φ k i t₀ v e) {u : Vec3}
    (hu : IsTransversalAt (stripDom i) (Sum.elim c a i) t₀ u) :
    IsUpAt φ (crossStrip k (0, 0)) u ∨ IsUpAt φ (crossStrip k (0, 0)) (-u) := by
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (Sum.elim c a i) (stripDom i) := by
    cases i
    exacts [(h.1.1.1.1 _).contMDiffOn, h.1.1.2.1 _]
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨e1, e2⟩ := mfderivWithin_window hφ hsm hw.1 hw.2.1
    (fun X hX s hs => ⟨mem_stripDom (hw.2.2 X hX s hs).1 (abs_le.1 (by
      rw [abs_mul, hw.2.1, one_mul]; exact abs_le.2 hs)), (hw.2.2 X hX s hs).2⟩)
    (t := t₀) ⟨0, by norm_num, by simp⟩ h0
  rw [show ((v⁻¹ * (t₀ - t₀), e * 0) : ℝ × ℝ) = (0, 0) by simp] at e1 e2
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 :=
    mfderiv (𝓡 3) thickeningModel φ (crossStrip k (0, 0))
  obtain ⟨z, hz⟩ : ∃ z, L z = u := (hbij (crossStrip k (0, 0))).2 u
  rcases lt_trichotomy (z 2) 0 with hlt | heq | hgt
  · exact .inr ⟨-z, show L (-z) = -u by rw [map_neg, hz], by simpa using hlt⟩
  · exact (not_linearIndependent_of_horizontal L k z heq hw.1 hw.2.1 e1 e2 hz hu).elim
  · exact .inl ⟨z, hz, hgt⟩

include o in
/-- **An axis pointing upwards on both strands**, in the ball or in the ball turned over: the
sides are equal when the windows lie on one component or on two arcs. -/
theorem exists_axis_up (h : IsGoodParam B c a) (hmid : ∀ j b, (a j (endTime b, 0)).1 ∈ B)
    (hT : IsAxis B c a loop arc) (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p)) {ι : Fin 2 → Fin n ⊕ Fin m}
    {τ v e : Fin 2 → ℝ} (hw : ∀ k, IsCrossWindow c a φ k (ι k) (τ k) (v k) (e k))
    (hface : (ι 0 = ι 1 ∨ ((ι 0).isRight ∧ (ι 1).isRight)) →
      (IsWindowUp φ loop arc 0 (ι 0) (τ 0) ↔ IsWindowUp φ loop arc 1 (ι 1) (τ 1))) :
    ∃ loop', IsAxis B c a loop' arc ∧
      ((∀ k, IsWindowUp φ loop' arc k (ι k) (τ k)) ∨
        ∀ k, IsWindowUp (φ ∘ crossingTurn) loop' arc k (ι k.rev) (τ k.rev)) := by
  classical
  have hproj : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0) := fun j t ht => by
    rw [hT.2.2.2.1 j t ht, coreLevel_eq_zero (h.1.2.2.1 j) (hmid j)]
  have hor : ∀ k, IsWindowUp φ loop arc k (ι k) (τ k) ∨
      IsUpAt φ (crossStrip k (0, 0)) (-curveVector loop arc (ι k) (τ k)) := fun k =>
    isUpAt_or_neg h hφ hbij (hw k) (IsAxis.isTransversalAt h hT hproj
      (by simpa using ((hw k).2.2 0 (by norm_num) 0 (by norm_num)).1))
  have hsame : ∀ k l, ι k = ι l ∨ ((ι k).isRight ∧ (ι l).isRight) →
      (IsWindowUp φ loop arc k (ι k) (τ k) ↔ IsWindowUp φ loop arc l (ι l) (τ l)) := by
    intro k l
    fin_cases k <;> fin_cases l
    exacts [fun _ => Iff.rfl, hface,
      fun hkl => (hface (hkl.imp Eq.symm And.symm)).symm, fun _ => Iff.rfl]
  -- whether the ball is to be turned, and which loops are to be reversed
  set turn : Prop := ∃ k, (ι k).isRight ∧ ¬IsWindowUp φ loop arc k (ι k) (τ k)
  set bad : Fin 2 → Prop := fun k => (IsWindowUp φ loop arc k (ι k) (τ k) ↔ turn) with hbad
  set sgn : Fin n → ℝ := fun i => if ∃ k, ι k = .inl i ∧ bad k then -1 else 1 with hsgn
  have hne : ∀ i, sgn i ≠ 0 := fun i => by simp only [hsgn]; split_ifs <;> norm_num
  set loop' : Fin n → ℝ → FramedPoint F := fun i t => ⟨c i (t, 0), sgn i • (loop i t).vector⟩
  have hT' : IsAxis B c a loop' arc := by
    refine isAxis_of_fields h (fun i => ?_) (fun i t => rfl) (fun i t => ?_) (fun i t => ?_)
      hT.2.2.2.1 hT.2.2.2.2
    · have hl : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
          (fun t => (⟨c i (t, 0), (loop i t).vector⟩ : FramedPoint F)) univ :=
        (hT.1.loops.smooth i).contMDiffOn.congr fun t _ => framedPoint_ext (hT.2.1 i t).symm rfl
      rw [← contMDiffOn_univ]
      exact (contMDiffOn_combination hl hl (contDiffOn_const (c := sgn i))
        (contDiffOn_const (c := (0 : ℝ)))).congr fun t _ => framedPoint_ext rfl (by simp [loop'])
    · show sgn i • (loop i (t + 1)).vector = sgn i • (loop i t).vector
      rw [show loop i (t + 1) = loop i t from hT.1.loops.periodic i t]
    · refine linearIndependent_of_vol_ne_zero o (x := (c i (t, 0)).1) ?_
      show vol o _ _ _ (sgn i • (loop i t).vector) ≠ 0
      rw [vol_smul_right]
      exact mul_ne_zero (hne i) (mul_ne_zero (chartSign_ne_zero o _)
        (det3_ne_zero_of_linearIndependent (hT.2.2.1 i t)))
  have hres : ∀ k, IsUpAt φ (crossStrip k (0, 0))
      (if turn then -curveVector loop' arc (ι k) (τ k)
        else curveVector loop' arc (ι k) (τ k)) := by
    intro k
    have h1 := hor k
    cases hk : ι k with
    | inl i =>
      rw [hk] at h1
      have hb : (∃ l, ι l = .inl i ∧ bad l) ↔ bad k := ⟨fun ⟨l, hl, hb⟩ => by
        simp only [hbad] at hb ⊢
        rwa [hsame k l (.inl (hk.trans hl.symm))], fun hb => ⟨k, hk, hb⟩⟩
      have hs : curveVector loop' arc (.inl i) (τ k) =
          if bad k then -(loop i (τ k)).vector else (loop i (τ k)).vector := by
        show sgn i • (loop i (τ k)).vector = _
        simp only [hsgn, hb]
        split_ifs <;> simp
      rw [hs]
      simp only [hbad, hk]
      by_cases ht : turn <;> by_cases hu : IsWindowUp φ loop arc k (.inl i) (τ k) <;>
        simp only [ht, hu, iff_true, iff_false, not_true_eq_false, if_true,
          if_false, neg_neg]
      exacts [hu, h1.resolve_left hu, hu, h1.resolve_left hu]
    | inr j =>
      show IsUpAt φ _ (if turn then -curveVector loop arc (.inr j) (τ k)
        else curveVector loop arc (.inr j) (τ k))
      rw [hk] at h1
      by_cases ht : turn
      · rw [if_pos ht]
        obtain ⟨l, hl, hl'⟩ := id ht
        refine h1.resolve_left fun hu => hl' ?_
        exact (hsame l k (.inr ⟨hl, by simp [hk]⟩)).2 (hk ▸ hu)
      · rw [if_neg ht]
        refine h1.elim id fun _ => ?_
        by_contra hu
        exact ht ⟨k, by simp [hk], by rwa [hk]⟩
  refine ⟨loop', hT', ?_⟩
  by_cases ht : turn
  · refine .inr fun k => (isUpAt_comp_crossingTurn_iff hφ _ _).2 ?_
    have := hres k.rev
    rw [if_pos ht] at this
    rwa [crossingTurn_crossStrip]
  · exact .inl fun k => by simpa [IsWindowUp, ht] using hres k

end Sides

/-! ### Making the axis vertical -/

section Vertical

variable (o : ManifoldOrientation (𝓡∂ 2) F)

/-- The parameters of the component `i` on the window of the strand `k`. -/
private def windowTimes (i : Fin n ⊕ Fin m) (k : Fin 2) (ι : Fin 2 → Fin n ⊕ Fin m)
    (τ v : Fin 2 → ℝ) : Set ℝ :=
  {t | ι k = i ∧ ∃ z : ℤ, (i.isRight → z = 0) ∧ ∃ X ∈ Icc (-3 : ℝ) 3, t = τ k + v k * X + z}

private theorem isClosed_windowTimes (i : Fin n ⊕ Fin m) (k : Fin 2)
    (ι : Fin 2 → Fin n ⊕ Fin m) (τ v : Fin 2 → ℝ) : IsClosed (windowTimes i k ι τ v) := by
  by_cases hk : ι k = i
  swap
  · simp [windowTimes, hk]
  have hK : IsCompact ((fun X => τ k + v k * X) '' Icc (-3 : ℝ) 3) :=
    isCompact_Icc.image (continuous_const.add (continuous_const.mul continuous_id))
  cases i with
  | inr j =>
    convert hK.isClosed using 1
    ext t
    simp [windowTimes, hk, eq_comm]
  | inl i =>
    convert Int.isClosedEmbedding_coe_real.isClosed_range.add_left_of_isCompact hK using 1
    ext t
    simp only [windowTimes, hk, true_and, mem_ofPred_eq, Sum.isRight_inl, Bool.false_eq_true,
      IsEmpty.forall_iff, Set.mem_add, mem_image, mem_range]
    exact ⟨fun ⟨z, X, hX, e⟩ => ⟨_, ⟨X, hX, rfl⟩, _, ⟨z, rfl⟩, e.symm⟩,
      fun ⟨_, ⟨X, hX, rfl⟩, _, ⟨z, rfl⟩, e⟩ => ⟨z, X, hX, e.symm⟩⟩

variable {ι : Fin 2 → Fin n ⊕ Fin m} {τ v e : Fin 2 → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The two windows are apart. -/
private theorem notMem_windowTimes (h : IsGoodParam B c a) (hinj : InjOn φ standardBall)
    (hw : ∀ k, IsCrossWindow c a φ k (ι k) (τ k) (v k) (e k)) {k : Fin 2} {X : ℝ}
    (hX : X ∈ Icc (-3 : ℝ) 3) : τ k + v k * X ∉ windowTimes (ι k) k.rev ι τ v := by
  rintro ⟨hi, z, hz, Y, hY, e'⟩
  have hper : Sum.elim c a (ι k) (τ k + v k * X, 0) =
      Sum.elim c a (ι k) (τ k.rev + v k.rev * Y, 0) := by
    rw [e']
    revert hz
    cases ι k with
    | inl i =>
      intro _
      have hp : Periodic (fun t => c i (t, (0 : ℝ))) 1 := fun t => h.1.1.1.2.1 i t 0
      simpa using hp.int_mul z (τ k.rev + v k.rev * Y)
    | inr j => intro hz; simp [hz rfl]
  rw [(hw k).curvePoint_eq hX, ← hi, (hw k.rev).curvePoint_eq hY] at hper
  have := eq_of_crossStrip_eq (by simp) (by simp)
    (hinj (abs_crossStrip_le (abs_le.2 hX)) (abs_crossStrip_le (abs_le.2 hY)) hper)
  fin_cases k <;> simp [Fin.rev] at this

include o in
/-- **An axis vertical along both windows**: the vertical of the ball is that of the thickened
surface and the axis points upwards at the two middles. -/
theorem exists_axis_vertical (h : IsGoodParam B c a) (hmid : ∀ j b, (a j (endTime b, 0)).1 ∈ B)
    (hT : IsAxis B c a loop arc) (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p)) (hinj : InjOn φ standardBall)
    (hvert : ∀ p ∈ standardBall, ∃ d > (0 : ℝ),
      (mfderiv (𝓡 3) thickeningModel φ p vertical : Vec3) = (0, d))
    (hw : ∀ k, IsCrossWindow c a φ k (ι k) (τ k) (v k) (e k))
    (hup : ∀ k, IsWindowUp φ loop arc k (ι k) (τ k)) :
    ∃ loop' arc', IsAxis B c a loop' arc' ∧
      ∀ k, ∀ X ∈ Icc (-3 : ℝ) 3, curveVector loop' arc' (ι k) (τ k + v k * X) =
        mfderiv (𝓡 3) thickeningModel φ (crossStrip k (X, 0)) vertical := by
  have hz : ∀ j, coreLevel B (a j) = fun _ => 0 := fun j =>
    coreLevel_eq_zero (h.1.2.2.1 j) (hmid j)
  set Vert : Fin n ⊕ Fin m → (ℝ → Vec3) → Fin 2 → Prop := fun i w k =>
    ι k = i → ∀ X ∈ Icc (-3 : ℝ) 3, w (τ k + v k * X) =
      mfderiv (𝓡 3) thickeningModel φ (crossStrip k (X, 0)) vertical with hVert
  set Up : Fin n ⊕ Fin m → (ℝ → Vec3) → Fin 2 → Prop := fun i w k =>
    ι k = i → IsUpAt φ (crossStrip k (0, 0)) (w (τ k)) with hUp
  have keep : ∀ i k, ∀ w w' : ℝ → Vec3, EqOn w' w (windowTimes i k ι τ v) →
      (Up i w k → Up i w' k) ∧ (Vert i w k → Vert i w' k) := by
    refine fun i k w w' he => ⟨fun hu hk => ?_, fun hv hk X hX => ?_⟩
    · rw [he ⟨hk, 0, fun _ => rfl, 0, by norm_num, by simp⟩]
      exact hu hk
    · rw [he ⟨hk, 0, fun _ => rfl, X, hX, by simp⟩]
      exact hv hk X hX
  -- loops
  have hloop : ∀ i : Fin n, ∃ w : ℝ → Vec3,
      ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞
        (fun t => (⟨c i (t, 0), w t⟩ : FramedPoint F)) ∧ Periodic w 1 ∧
      (∀ t, LinearIndependent ℝ ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), w t]) ∧
      ∀ k, Vert (.inl i) w k := by
    intro i
    let Q : (ℝ → Vec3) → Prop := fun w =>
      ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞
        (fun t => (⟨c i (t, 0), w t⟩ : FramedPoint F)) ∧ Periodic w 1 ∧
      ∀ t, LinearIndependent ℝ ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), w t]
    have step : ∀ k w, Q w → Up (.inl i) w k → ∃ w', Q w' ∧ Vert (.inl i) w' k ∧
        EqOn w' w (windowTimes (.inl i) k.rev ι τ v) := by
      rintro k w ⟨h1, h2, h3⟩ hu
      by_cases hk : ι k = .inl i
      swap
      · exact ⟨w, ⟨h1, h2, h3⟩, fun hk' => absurd hk' hk, eqOn_refl _ _⟩
      have hk' := hw k
      rw [hk] at hk'
      obtain ⟨w', a1, a2, a3, a4, a5⟩ := exists_periodicNormal_window o hφ hbij hinj hvert
        h.1.1.1 i h1 h2 h3 hk'.1 hk'.2.1 (fun X hX s hs => (hk'.2.2 X hX s hs).2) (hu hk)
        (K' := windowTimes (.inl i) k.rev ι τ v) (isClosed_windowTimes _ _ _ _ _)
        (fun t ⟨ht, z, _, X, hX, e'⟩ z' =>
          ⟨ht, z + z', by simp, X, hX, by rw [e']; push_cast; ring⟩)
        (fun X hX => hk ▸ notMem_windowTimes h hinj hw hX)
      exact ⟨w', ⟨a1, a2, a3⟩, fun _ => a4, a5⟩
    have h0 : Q fun t => (loop i t).vector :=
      ⟨(hT.1.loops.smooth i).congr fun t => framedPoint_ext (hT.2.1 i t).symm rfl,
        fun t => by
          show (loop i (t + 1)).vector = (loop i t).vector
          rw [show loop i (t + 1) = loop i t from hT.1.loops.periodic i t],
        hT.2.2.1 i⟩
    have hup' : ∀ k, Up (.inl i) (fun t => (loop i t).vector) k := fun k hk => by
      have := hup k
      rwa [IsWindowUp, hk] at this
    obtain ⟨w₁, hQ₁, hV₁, he₁⟩ := step 0 _ h0 (hup' 0)
    obtain ⟨w₂, hQ₂, hV₂, he₂⟩ := step 1 _ hQ₁ ((keep _ _ _ _ he₁).1 (hup' 1))
    exact ⟨w₂, hQ₂.1, hQ₂.2.1, hQ₂.2.2, Fin.forall_fin_two.2 ⟨(keep _ _ _ _ he₂).2 hV₁, hV₂⟩⟩
  -- arcs
  have harc : ∀ j : Fin m, ∃ w : ℝ → Vec3, IsNormal (a j) (fun _ => 0) w ∧
      ∀ k, Vert (.inr j) w k := by
    intro j
    have step : ∀ k w, IsNormal (a j) (fun _ => 0) w → Up (.inr j) w k → ∃ w',
        IsNormal (a j) (fun _ => 0) w' ∧ Vert (.inr j) w' k ∧
        EqOn w' w (windowTimes (.inr j) k.rev ι τ v) := by
      intro k w h1 hu
      by_cases hk : ι k = .inr j
      swap
      · exact ⟨w, h1, fun hk' => absurd hk' hk, eqOn_refl _ _⟩
      have hk' := hw k
      rw [hk] at hk'
      obtain ⟨w', a1, a2, a3⟩ := exists_isNormal_window o hφ hbij hvert
        (isRectBand_of_param h.1 j) contDiff_const (fun _ _ => by norm_num) h1 hk'.1 hk'.2.1
        (fun X hX s hs => ⟨(hk'.2.2 X hX s hs).1.1, (hk'.2.2 X hX s hs).1.2,
          (hk'.2.2 X hX s hs).2⟩) (by simpa using hu hk)
        (isClosed_windowTimes (.inr j) k.rev ι τ v)
        (fun X hX => hk ▸ notMem_windowTimes h hinj hw hX)
      exact ⟨w', a1, fun _ X hX => by have := a2 X hX; rwa [mul_zero] at this, a3⟩
    have h0 : IsNormal (a j) (fun _ => 0) fun t => (arc j t).vector := hz j ▸ hT.2.2.2.2 j
    have hup' : ∀ k, Up (.inr j) (fun t => (arc j t).vector) k := fun k hk => by
      have := hup k
      rwa [IsWindowUp, hk] at this
    obtain ⟨w₁, hQ₁, hV₁, he₁⟩ := step 0 _ h0 (hup' 0)
    obtain ⟨w₂, hQ₂, hV₂, he₂⟩ := step 1 _ hQ₁ ((keep _ _ _ _ he₁).1 (hup' 1))
    exact ⟨w₂, hQ₂, Fin.forall_fin_two.2 ⟨(keep _ _ _ _ he₂).2 hV₁, hV₂⟩⟩
  choose wl hl1 hl2 hl3 hl4 using hloop
  choose wa ha1 ha2 using harc
  refine ⟨fun i t => ⟨c i (t, 0), wl i t⟩, fun j t => ⟨a j (t, 0), wa j t⟩,
    isAxis_of_fields h hl1 (fun _ _ => rfl) hl2 hl3 (fun j t _ => by rw [hz j])
      (fun j => by rw [hz j]; exact ha1 j), fun k X hX => ?_⟩
  cases hk : ι k with
  | inl i => exact hl4 i k hk X hX
  | inr j => exact ha2 j k hk X hX

end Vertical

end Skein.MarkedBridge
