import Canon.HigherFusion.Ribbon.Proofs.EndsIdentity
import Canon.Lemmas.HigherFusion.Ribbon.LineEnds

/-!
# Ends that move

A straightening can be preceded by a motion of the configuration.  When a family in the box moves
with the parameter, and its two end configurations along motions, the class of its last member for
two straightenings is that of its first member for the straightenings preceded by the motions.
Lines that follow a motion have the identity as class for straightenings that deform into each
other over the motion.

## Main definitions

* `HigherFusion.Ribbon.IsMotion`: motions of configurations.
* `HigherFusion.Ribbon.Straightening.precede`: a straightening preceded by a motion.

## Main results

* `HigherFusion.Ribbon.IsEndsClass.exists_precede`.
* `HigherFusion.Ribbon.IsEndsClass.eq_strands_of_motion`, `eq_strands_of_deformation`.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {m n : ℕ} {P P' : PointConfig m} {Q Q' : PointConfig n}

/-- Points at rest along the heights that move with the parameter from `P` at zero to `P'` at
one. -/
structure IsMotion (Φ : EndMoves m) (P P' : PointConfig m) : Prop where
  rest : ∀ i h h' u, Φ.point i (h, u) = Φ.point i (h', u) ∧ Φ.frame i (h, u) = Φ.frame i (h', u)
  start : ∀ i h, Φ.point i (h, 0) = P.point i ∧ Φ.frame i (h, 0) = P.frame i
  stop : ∀ i h, Φ.point i (h, 1) = P'.point i ∧ Φ.frame i (h, 1) = P'.frame i
  start_speed : ∀ i, Φ.speed i 0 = P.speed i
  stop_speed : ∀ i, Φ.speed i 1 = P'.speed i

variable {Φ : EndMoves m} {Ψ : EndMoves n}

/-- A motion keeps the signs. -/
theorem IsMotion.decide_eq (hΦ : IsMotion Φ P P') (i : Fin m) :
    decide (P.speed i < 0) = decide (P'.speed i < 0) := by
  rw [← hΦ.start_speed, ← hΦ.stop_speed, decide_eq_decide]
  by_contra h
  obtain ⟨u, -, hu⟩ : ∃ u ∈ Icc (0 : ℝ) 1, Φ.speed i u = 0 := by
    have hc := (Φ.speed_continuous i).continuousOn (s := Icc (0 : ℝ) 1)
    rcases lt_or_gt_of_ne (Φ.speed_ne i 0) with h0 | h0
    · exact intermediate_value_Icc zero_le_one hc ⟨h0.le, not_lt.1 fun h1 => h (iff_of_true h0 h1)⟩
    · exact intermediate_value_Icc' zero_le_one hc
        ⟨(lt_of_not_ge fun h1 => h (iff_of_false h0.le.not_gt h1.not_gt)).le, h0.le⟩
  exact Φ.speed_ne i u hu

/-- The two variables of a straightening preceded by a motion: that of the straightening and the
place of the motion. -/
def precedeTime (s u : ℝ) : ℝ × ℝ :=
  (4 * s - 1, 1 - Real.smoothTransition (4 * s - 3) * (1 - u))

variable (S : Straightening P') (hΦ : IsMotion Φ P P')

/-- The points of a straightening and then of a motion, with the parameter as the place where the
motion stops. -/
def precedePoint (f : Fin m → ℝ × ℝ → ℝ × ℝ) (g : Fin m → ℝ × ℝ → ℝ × ℝ) (i : Fin m) (s u : ℝ) :
    ℝ × ℝ :=
  if (precedeTime s u).1 ≤ 3 / 2 then f i ((precedeTime s u).1, 0)
  else g i (0, (precedeTime s u).2)

include hΦ in
/-- Where both are defined they agree. -/
theorem precede_agree {s u : ℝ} (h : 1 ≤ (precedeTime s u).1) (h' : (precedeTime s u).1 ≤ 2)
    (i : Fin m) :
    S.moves.point i ((precedeTime s u).1, 0) = Φ.point i (0, (precedeTime s u).2) ∧
      S.moves.frame i ((precedeTime s u).1, 0) = Φ.frame i (0, (precedeTime s u).2) := by
  obtain ⟨e1, e2⟩ := S.fixed i _ 0 h
  have e : (precedeTime s u).2 = 1 := by
    simp only [precedeTime] at h' ⊢
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]
  rw [e, e1, e2, (hΦ.stop i 0).1, (hΦ.stop i 0).2]
  exact ⟨rfl, rfl⟩

/-- The collars of a straightening preceded by a motion up to a variable place, read along a
function of the height. -/
def precedeMoves (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ) : EndMoves m where
  point i q := precedePoint S.moves.point Φ.point i (τ q.1) q.2
  frame i q := precedePoint S.moves.frame Φ.frame i (τ q.1) q.2
  speed := Φ.speed
  point_contDiff i := by
    have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => (precedeTime (τ q.1) q.2).1 :=
      (contDiff_const.mul hτ.fst').sub contDiff_const
    have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => (precedeTime (τ q.1) q.2).2 :=
      contDiff_const.sub ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul hτ.fst').sub contDiff_const)).mul (contDiff_const.sub contDiff_snd))
    have hf := (S.moves.point_contDiff i).comp (ha.prodMk (contDiff_const (c := (0 : ℝ))))
    have hg := (Φ.point_contDiff i).comp ((contDiff_const (c := (0 : ℝ))).prodMk hb)
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    rcases lt_or_ge (precedeTime (τ q.1) q.2).1 (3 / 2) with h | h
    · refine hf.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage ha.continuous).mem_nhds h] with z hz
      exact if_pos (le_of_lt hz)
    · refine hg.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage ha.continuous).mem_nhds
        (show (1 : ℝ) < _ by linarith : (precedeTime (τ q.1) q.2).1 ∈ Ioi 1)] with z hz
      simp only [precedePoint]
      split_ifs with hz'
      · exact (precede_agree S hΦ (le_of_lt hz) (by linarith) i).1
      · rfl
  frame_continuous i := by
    have ha : Continuous fun q : ℝ × ℝ => (precedeTime (τ q.1) q.2).1 :=
      (continuous_const.mul (hτ.continuous.comp continuous_fst)).sub continuous_const
    have hb : Continuous fun q : ℝ × ℝ => (precedeTime (τ q.1) q.2).2 :=
      continuous_const.sub ((Real.smoothTransition.continuous.comp
        ((continuous_const.mul (hτ.continuous.comp continuous_fst)).sub continuous_const)).mul
          (continuous_const.sub continuous_snd))
    refine continuous_if_le ha continuous_const
      ((S.moves.frame_continuous i).comp (ha.prodMk continuous_const)).continuousOn
      ((Φ.frame_continuous i).comp (continuous_const.prodMk hb)).continuousOn fun z hz => ?_
    exact (precede_agree S hΦ (by linarith) (by linarith) i).2
  speed_continuous := Φ.speed_continuous
  frame_ne i q := by
    simp only [precedePoint]
    split_ifs
    exacts [S.moves.frame_ne i _, Φ.frame_ne i _]
  speed_ne := Φ.speed_ne
  point_injective q i j h := by
    simp only [precedePoint] at h
    split_ifs at h
    exacts [S.moves.point_injective _ h, Φ.point_injective _ h]
  point_mem i q := by
    simp only [precedePoint]
    split_ifs
    exacts [S.moves.point_mem i _, Φ.point_mem i _]

/-- Where the variable is at least one the collars are at the place where the motion stops. -/
theorem precedeMoves_fixed {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (i : Fin m) {h : ℝ} (hs : 1 ≤ τ h)
    (u : ℝ) : (precedeMoves S hΦ τ hτ).point i (h, u) = Φ.point i (h, u) ∧
      (precedeMoves S hΦ τ hτ).frame i (h, u) = Φ.frame i (h, u) := by
  have ha : ¬ (precedeTime (τ h) u).1 ≤ 3 / 2 := by simp only [precedeTime]; linarith
  have hb : (precedeTime (τ h) u).2 = u := by
    simp only [precedeTime]
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, sub_sub_cancel]
  simp only [precedeMoves, precedePoint, ha, if_false, hb]
  exact hΦ.rest i 0 h u

/-- Where the variable is at most zero they are the straightened points. -/
theorem precedeMoves_standard {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (i : Fin m) {h : ℝ}
    (hs : τ h ≤ 0) (u : ℝ) : (precedeMoves S hΦ τ hτ).point i (h, u) = (S.base i, 0) ∧
      (precedeMoves S hΦ τ hτ).frame i (h, u) = (0, -1) := by
  have ha : (precedeTime (τ h) u).1 ≤ 3 / 2 := by simp only [precedeTime]; linarith
  simp only [precedeMoves, precedePoint, ha, if_true]
  exact S.standard i _ 0 (by simp only [precedeTime]; linarith)

/-- Where the motion has not started they are the straightening. -/
theorem precedeMoves_one {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (i : Fin m) (h : ℝ) :
    (precedeMoves S hΦ τ hτ).point i (h, 1) = S.moves.point i (4 * τ h - 1, 0) ∧
      (precedeMoves S hΦ τ hτ).frame i (h, 1) = S.moves.frame i (4 * τ h - 1, 0) := by
  by_cases ha : (precedeTime (τ h) 1).1 ≤ 3 / 2
  · simp only [precedeMoves, precedePoint, ha, if_true]
    exact ⟨rfl, rfl⟩
  · simp only [precedeMoves, precedePoint, ha, if_false]
    simp only [precedeTime, sub_self, mul_zero, sub_zero] at ha ⊢
    obtain ⟨e1, e2⟩ := S.fixed i (4 * τ h - 1) 0 (by linarith)
    exact ⟨(hΦ.stop i 0).1.trans e1.symm, (hΦ.stop i 0).2.trans e2.symm⟩

/-- A straightening preceded by a motion. -/
def Straightening.precede : Straightening P where
  moves :=
    { point := fun i q => (precedeMoves S hΦ id contDiff_id).point i (q.1, 0)
      frame := fun i q => (precedeMoves S hΦ id contDiff_id).frame i (q.1, 0)
      speed := fun i _ => P.speed i
      point_contDiff := fun i => ((precedeMoves S hΦ id contDiff_id).point_contDiff i).comp
        (contDiff_fst.prodMk contDiff_const)
      frame_continuous := fun i => ((precedeMoves S hΦ id contDiff_id).frame_continuous i).comp
        (continuous_fst.prodMk continuous_const)
      speed_continuous := fun _ => continuous_const
      frame_ne := fun i _ => (precedeMoves S hΦ id contDiff_id).frame_ne i _
      speed_ne := fun i _ => P.speed_ne i
      point_injective := fun _ => (precedeMoves S hΦ id contDiff_id).point_injective _
      point_mem := fun i _ => (precedeMoves S hΦ id contDiff_id).point_mem i _ }
  base := S.base
  speed_eq _ _ := rfl
  still _ _ _ _ := ⟨rfl, rfl⟩
  fixed i s _ hs := by
    obtain ⟨e1, e2⟩ := precedeMoves_fixed S hΦ contDiff_id i (h := s) hs 0
    exact ⟨e1.trans (hΦ.start i s).1, e2.trans (hΦ.start i s).2⟩
  standard i s _ hs := precedeMoves_standard S hΦ contDiff_id i (h := s) hs 0

/-- It has the word of the straightening. -/
theorem Straightening.word_precede : (S.precede hΦ).word = S.word := by
  simp only [Straightening.word, Straightening.precede, hΦ.decide_eq]

variable {S}

/-- Moving points that agree over an open set of heights have the same graphs and fields there. -/
theorem EndMoves.graph_agree {k : ℕ} {Δ Θ : EndMoves k} {J : Set ℝ} (hJ : IsOpen J)
    (h : ∀ i, ∀ t ∈ J, ∀ u, Δ.point i (t, u) = Θ.point i (t, u) ∧
      Δ.frame i (t, u) = Θ.frame i (t, u))
    (hs : ∀ i u, Δ.speed i u = Θ.speed i u) :
    Δ.graphSet J = Θ.graphSet J ∧ ∀ y ∈ Θ.graphSet J,
      Δ.field Δ.velocity y = Θ.field Θ.velocity y ∧
        Δ.field Δ.normalVector y = Θ.field Θ.normalVector y := by
  have hl : ∀ i t u, t ∈ J → Δ.lift i (t, u) = Θ.lift i (t, u) := fun i t u ht => by
    simp only [EndMoves.lift, (h i t ht u).1]
  refine ⟨Set.ext fun y => and_congr_right fun hy => exists_congr fun i => by rw [hl i _ _ hy],
    fun y hy => ?_⟩
  obtain ⟨hy, i, hi⟩ := hy
  have hi' : y = Δ.lift i (height y.1, y.2) := hi.trans (hl i _ _ hy).symm
  constructor <;> (conv_lhs => rw [hi', EndMoves.field_lift]) <;>
    (conv_rhs => rw [hi, EndMoves.field_lift])
  · have hd := (Δ.hasDerivAt_point i (height y.1) y.2).congr_of_eventuallyEq
      (eventually_of_mem (hJ.mem_nhds hy) fun t ht => ((h i t ht y.2).1).symm)
    simp only [EndMoves.velocity, hd.unique (Θ.hasDerivAt_point i (height y.1) y.2), hs]
  · simp only [EndMoves.normalVector, (h i _ hy y.2).2]

/-- Moving points read along a function of the height times the parameter. -/
def EndMoves.along (Φ : EndMoves m) (e : ℝ → ℝ) (he : ContDiff ℝ ∞ e) : EndMoves m where
  point i q := Φ.point i (0, q.2 * e q.1)
  frame i q := Φ.frame i (0, q.2 * e q.1)
  speed := Φ.speed
  point_contDiff i := (Φ.point_contDiff i).comp
    (contDiff_const.prodMk (contDiff_snd.mul he.fst'))
  frame_continuous i := (Φ.frame_continuous i).comp
    (continuous_const.prodMk (continuous_snd.mul (he.continuous.comp continuous_fst)))
  speed_continuous := Φ.speed_continuous
  frame_ne i _ := Φ.frame_ne i _
  speed_ne := Φ.speed_ne
  point_injective _ := Φ.point_injective _
  point_mem i _ := Φ.point_mem i _

/-- **Moving ends.**  A member that is, between the collars, the first member of a family whose
configurations next to the faces move, has for the straightenings preceded by the motions the
class of the last member for the straightenings. -/
theorem IsEndsClass.exists_precede {T : Straightening Q'} (hΨ : IsMotion Ψ Q Q')
    {N M₀ M₁ : Set (EuclideanThree × ℝ)}
    {v ν v₀ ν₀ v₁ ν₁ : EuclideanThree × ℝ → EuclideanThree} (hN : IsRawFamily N v ν)
    (hb : N ∩ {y | height y.1 ∈ Ioo (1 / 9 : ℝ) (1 / 4)} = Φ.graphSet (Ioo (1 / 9 : ℝ) (1 / 4)))
    (fb : ∀ y ∈ N, height y.1 ∈ Ioo (1 / 9 : ℝ) (1 / 4) →
      Φ.field Φ.velocity y = v y ∧ Φ.field Φ.normalVector y = ν y)
    (ht : N ∩ {y | height y.1 ∈ Ioo (3 / 4 : ℝ) (8 / 9)} = Ψ.graphSet (Ioo (3 / 4 : ℝ) (8 / 9)))
    (ft : ∀ y ∈ N, height y.1 ∈ Ioo (3 / 4 : ℝ) (8 / 9) →
      Ψ.field Ψ.velocity y = v y ∧ Ψ.field Ψ.normalVector y = ν y)
    {u₁ : ℝ} {f : FramedHom S.word T.word} (hf : IsEndsClass M₁ v₁ ν₁ S T u₁ f)
    (hst : IsStill M₁ v₁ ν₁)
    (h₁ : ∀ x, height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) → ((x, u₁) ∈ M₁ ↔ (x, 1) ∈ N))
    (c₁ : ∀ x, (x, u₁) ∈ M₁ → height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) →
      (∃ c : ℝ, 0 < c ∧ v (x, 1) = c • v₁ (x, u₁)) ∧
        ∃ s : ℝ, ν (x, 1) = ν₁ (x, u₁) + s • v₁ (x, u₁))
    (hM₀ : IsEnded M₀ v₀ ν₀ P Q) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (h₀ : ∀ x, height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) → ((x, 0) ∈ N ↔ (x, u₀) ∈ M₀))
    (c₀ : ∀ x, (x, 0) ∈ N → height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) →
      (∃ c : ℝ, 0 < c ∧ v₀ (x, u₀) = c • v (x, 0)) ∧
        ∃ s : ℝ, ν₀ (x, u₀) = ν (x, 0) + s • v (x, 0)) :
    ∃ g : FramedHom (S.precede hΦ).word (T.precede hΨ).word,
      IsEndsClass M₀ v₀ ν₀ (S.precede hΦ) (T.precede hΨ) u₀ g ∧ HEq g f := by
  have hσ : ContDiff ℝ ∞ fun h : ℝ => 18 * h - 1 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have hσ' : ContDiff ℝ ∞ fun h : ℝ => 18 * (1 - h) - 1 :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const
  set Γ₀ := precedeMoves S hΦ _ hσ
  set Γ₁ := precedeMoves T hΨ _ hσ'
  -- the moving collars
  obtain ⟨a0, b0⟩ := EndMoves.graph_agree (Δ := Γ₀) (Θ := Φ)
    (isOpen_Ioo (a := (1 / 9 : ℝ)) (b := 1 / 4))
    (fun i t ht u => precedeMoves_fixed S hΦ hσ i (by linarith [ht.1]) u) fun _ _ => rfl
  obtain ⟨a1, b1⟩ := EndMoves.graph_agree (Δ := Γ₁) (Θ := Ψ)
    (isOpen_Ioo (a := (3 / 4 : ℝ)) (b := 8 / 9))
    (fun i t ht u => precedeMoves_fixed T hΨ hσ' i (by linarith [ht.2]) u) fun _ _ => rfl
  have hC : IsCollared N v ν Γ₀ Γ₁ := by
    refine hN.isCollared (hb.trans a0.symm) (ht.trans a1.symm) (fun y hy hh => ?_)
      (fun y hy hh => ?_) (fun i u => ?_) fun i u => ?_
    · obtain ⟨e1, e2⟩ := b0 y (hb.subset ⟨hy, hh⟩)
      exact ⟨e1.trans (fb y hy hh).1, e2.trans (fb y hy hh).2⟩
    · obtain ⟨e1, e2⟩ := b1 y (ht.subset ⟨hy, hh⟩)
      exact ⟨e1.trans (ft y hy hh).1, e2.trans (ft y hy hh).2⟩
    · obtain ⟨e1, e2⟩ := precedeMoves_standard S hΦ hσ i (h := 0) (by norm_num) u
      exact ⟨by rw [e1], e2⟩
    · obtain ⟨e1, e2⟩ := precedeMoves_standard T hΨ hσ' i (h := 1) (by norm_num) u
      exact ⟨by rw [e1], e2⟩
  -- the last member, with the collars of the straightenings run faster
  have hτ₀ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 4 * (18 * q.1 - 1) - 1 :=
    (contDiff_const.mul hσ.fst').sub contDiff_const
  have hτ₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 4 * (18 * (1 - q.1) - 1) - 1 :=
    (contDiff_const.mul hσ'.fst').sub contDiff_const
  have hbot : IsBottomFn fun q : ℝ × ℝ => 4 * (18 * q.1 - 1) - 1 :=
    ⟨fun h hh _ => by simp only; linarith [hh.1], fun _ => by norm_num⟩
  have htop : IsTopFn fun q : ℝ × ℝ => 4 * (18 * (1 - q.1) - 1) - 1 :=
    ⟨fun h hh _ => by simp only; linarith [hh.2], fun _ => by norm_num⟩
  have hlast := hf.change_collars hst hτ₀ hbot hτ₁ htop (u' := u₁)
  have hC₁ : IsCollared M₁ v₁ ν₁ (S.moves.comap _ hτ₀) (T.moves.comap _ hτ₁) :=
    hf.1.isCollared hτ₀ hbot hτ₁ htop S T
  have e₀ := fun i h => EndMoves.congr_slice (Γ := S.moves.comap _ hτ₀) (Γ' := Γ₀) (u := u₁)
    (u' := 1) (fun i h => ⟨((S.still i _ u₁ 0).1).trans (precedeMoves_one S hΦ hσ i h).1.symm,
      ((S.still i _ u₁ 0).2).trans (precedeMoves_one S hΦ hσ i h).2.symm⟩)
    (fun i => (S.speed_eq i u₁).trans (hΦ.stop_speed i).symm) i h
  have e₁ := fun i h => EndMoves.congr_slice (Γ := T.moves.comap _ hτ₁) (Γ' := Γ₁) (u := u₁)
    (u' := 1) (fun i h => ⟨((T.still i _ u₁ 0).1).trans (precedeMoves_one T hΨ hσ' i h).1.symm,
      ((T.still i _ u₁ 0).2).trans (precedeMoves_one T hΨ hσ' i h).2.symm⟩)
    (fun i => (T.speed_eq i u₁).trans (hΨ.stop_speed i).symm) i h
  have hN₁ := hC₁.class_congr_mod hlast e₀ e₁ h₁ (fun x hx hh => (c₁ x hx hh).1)
    fun x hx hh => (c₁ x hx hh).2
  -- the first member
  obtain ⟨g₀, hg₀⟩ := hM₀.exists_isEndsClass (S.precede hΦ) (T.precede hΨ) hu₀
  have e₀' := fun i h => EndMoves.congr_slice (Γ := (S.precede hΦ).bottom) (Γ' := Γ₀) (u := u₀)
    (u' := 0) (fun i h => ⟨rfl, rfl⟩) (fun i => (hΦ.start_speed i).symm) i h
  have e₁' := fun i h => EndMoves.congr_slice (Γ := (T.precede hΨ).top) (Γ' := Γ₁) (u := u₀)
    (u' := 0) (fun i h => ⟨rfl, rfl⟩) (fun i => (hΨ.start_speed i).symm) i h
  have hC₀ : IsCollared M₀ v₀ ν₀ (S.precede hΦ).bottom (T.precede hΨ).top :=
    hM₀.isCollared _ isBottomFn_standard _ isTopFn_standard _ _
  have hrev : ∀ x, (x, u₀) ∈ M₀ → height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) →
      (∃ c : ℝ, 0 < c ∧ v (x, 0) = c • v₀ (x, u₀)) ∧
        ∃ s : ℝ, ν (x, 0) = ν₀ (x, u₀) + s • v₀ (x, u₀) := by
    intro x hx hh
    obtain ⟨⟨c, hc, e⟩, s, e'⟩ :=
      c₀ x ((h₀ x ⟨by linarith [hh.1], by linarith [hh.2]⟩).2 hx) hh
    refine ⟨⟨c⁻¹, inv_pos.2 hc, by rw [e, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩,
      -s * c⁻¹, ?_⟩
    rw [e', e, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one, neg_smul,
      add_neg_cancel_right]
  have hN₀ := IsCurveClass.of_family hC.isBoxFamily hC.isFibreField hC.isFramingField
    (hC₀.class_congr_mod hg₀.2 e₀' e₁' (fun x hx => (h₀ x hx).symm)
      (fun x hx hh => (hrev x hx hh).1) fun x hx hh => (hrev x hx hh).2)
  refine ⟨g₀, hg₀, ?_⟩
  have key : ∀ {a b : List Bool} (g : FramedHom a b), a = S.word → b = T.word →
      IsCurveClass (slice (collared N Γ₀ Γ₁) 1) 1 1
        (fun x => collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity (x, 1))
        (fun x => collaredField Γ₀ Γ₁ ν Γ₀.normalVector Γ₁.normalVector (x, 1)) g → HEq g f := by
    intro a b g ha hb hg
    subst ha hb
    exact heq_of_eq
      (hg.unique (hC.isBoxFamily.isFramedCurve hC.isFibreField hC.isFramingField 1) hN₁)
  exact key g₀ (S.word_precede hΦ) (T.word_precede hΨ) hN₀

/-- **Lines that move.**  A member that is, between the collars, the lines through the points of a
motion that keeps the speeds, has the identity as class for straightenings that are the two ends of
a deformation lying over the motion. -/
theorem IsEndsClass.eq_strands_of_motion (hΦ : IsMotion Φ P P') {S₀ : Straightening P}
    {S₁ : Straightening P'} {Θ : EndMoves m} (hs : ∀ i w, Φ.speed i w = P.speed i)
    (hfix : ∀ i s w, 1 ≤ s →
      Θ.point i (s, w) = Φ.point i (0, w) ∧ Θ.frame i (s, w) = Φ.frame i (0, w))
    (hstd : ∀ i s w, s ≤ 0 → (Θ.point i (s, w)).2 = 0 ∧ Θ.frame i (s, w) = (0, -1))
    (hsΘ : ∀ i w, Θ.speed i w = P.speed i)
    (h₀ : ∀ i s, Θ.point i (s, 0) = S₀.moves.point i (s, 0) ∧
      Θ.frame i (s, 0) = S₀.moves.frame i (s, 0))
    (h₁ : ∀ i s, Θ.point i (s, 1) = S₁.moves.point i (s, 0) ∧
      Θ.frame i (s, 1) = S₁.moves.frame i (s, 0))
    {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) (he₀ : ∀ h < 1 / 4, e h = 0)
    (he₁ : ∀ h, 3 / 4 < h → e h = 1)
    {M : Set (EuclideanThree × ℝ)} {v ν : EuclideanThree × ℝ → EuclideanThree} {u : ℝ}
    {f : FramedHom S₀.word S₁.word} (hf : IsEndsClass M v ν S₀ S₁ u f)
    (hmem : ∀ x, height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) →
      ((x, u) ∈ M ↔ (x, 1) ∈ (Φ.along e he).graphSet (Ioo (-1) 2)))
    (hc : ∀ x, (x, u) ∈ M → height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) →
      (∃ c : ℝ, 0 < c ∧ v (x, u) = c • (Φ.along e he).field (Φ.along e he).velocity (x, 1)) ∧
        ∃ s : ℝ, ν (x, u) = (Φ.along e he).field (Φ.along e he).normalVector (x, 1) +
          s • (Φ.along e he).field (Φ.along e he).velocity (x, 1)) :
    HEq f (FramedHom.strands S₀.word) := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 18 * (1 - q.1) - 1 :=
    (contDiff_const.mul (contDiff_const.sub contDiff_fst)).sub contDiff_const
  have hσ₀ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 18 * q.1 - 1 :=
    (contDiff_const.mul contDiff_fst).sub contDiff_const
  set Λ := Φ.along e he
  set Γ := Θ.comap _ hσ
  obtain ⟨a0, b0⟩ := EndMoves.graph_agree (Δ := S₀.moves.comap _ hσ₀) (Θ := Λ)
    (isOpen_Ioo (a := (1 / 9 : ℝ)) (b := 1 / 4)) (fun i t ht w => by
      have h1 : 1 ≤ 18 * t - 1 := by linarith [ht.1]
      obtain ⟨e1, e2⟩ := S₀.comap_fixed hσ₀ i (q := (t, w)) h1
      simp only [Λ, EndMoves.along, he₀ t ht.2, mul_zero, (hΦ.start i 0).1, (hΦ.start i 0).2]
      exact ⟨e1, e2⟩) fun i w => (S₀.speed_eq i w).trans (hs i w).symm
  obtain ⟨a1, b1⟩ := EndMoves.graph_agree (Δ := Γ) (Θ := Λ)
    (isOpen_Ioo (a := (3 / 4 : ℝ)) (b := 8 / 9)) (fun i t ht w => by
      simp only [Λ, EndMoves.along, he₁ t ht.1, mul_one]
      exact hfix i _ w (by linarith [ht.2])) fun i w => (hsΘ i w).trans (hs i w).symm
  have hsub : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 2 →
      Λ.graphSet (Ioo (-1) 2) ∩ {y | height y.1 ∈ Ioo a b} = Λ.graphSet (Ioo a b) :=
    fun ha hb => Set.ext fun y => ⟨fun h => ⟨h.2, h.1.2⟩,
      fun h => ⟨⟨⟨ha.trans_lt h.1.1, h.1.2.trans_le hb⟩, h.2⟩, h.1⟩⟩
  have hC : IsCollared (Λ.graphSet (Ioo (-1) 2)) (Λ.field Λ.velocity) (Λ.field Λ.normalVector)
      S₀.bottom Γ := by
    refine Λ.isRawFamily.isCollared ((hsub (by norm_num) (by norm_num)).trans a0.symm)
      ((hsub (by norm_num) (by norm_num)).trans a1.symm) (fun y hy hh => b0 y ⟨hh, hy.2⟩)
      (fun y hy hh => b1 y ⟨hh, hy.2⟩) (fun i w => ?_)
      fun i w => hstd i _ w (by norm_num)
    obtain ⟨e1, e2⟩ := S₀.comap_standard hσ₀ i (q := (0, w)) (by norm_num)
    exact ⟨congrArg Prod.snd e1, e2⟩
  -- the first member is straight
  set K := Φ.along (fun _ => 0) contDiff_const
  have hline : ∀ i t w, K.lift i (t, w) = (P.above i t, w) := fun i t w => by
    simp only [K, EndMoves.lift, EndMoves.along, mul_zero, PointConfig.above, (hΦ.start i 0).1]
  have hvel : ∀ i t w, K.velocity i (t, w) = P.speed i • toBox.symm (0, 0, 1) ∧
      K.normalVector i (t, w) = toBox.symm ((P.frame i).1, (P.frame i).2, 0) := fun i t w => by
    have hd := (K.hasDerivAt_point i t w).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by
        simp only [K, EndMoves.along, mul_zero, (hΦ.start i 0).1] : (fun _ => P.point i) =ᶠ[𝓝 t] _)
    constructor
    · simp only [EndMoves.velocity, hd.unique (hasDerivAt_const _ (P.point i)), Prod.fst_zero,
        Prod.snd_zero, show K.speed i w = P.speed i from hs i w]
    · simp only [EndMoves.normalVector, K, EndMoves.along, mul_zero, (hΦ.start i 0).2]
  set N := K.graphSet (Ioo (-1) 2)
  have hP : P.IsAlong (Ioo (-1) 2) N (K.field K.velocity) (K.field K.normalVector) := by
    refine ⟨fun y hy => ⟨fun h => ?_, fun ⟨i, hi⟩ => ⟨hy, i, ?_⟩⟩, fun y _ _ i hi => ?_⟩
    · obtain ⟨i, hi⟩ := h.2
      exact ⟨i, congrArg Prod.fst (hi.trans (hline i _ _))⟩
    · exact (Prod.ext hi rfl : y = (P.above i (height y.1), y.2)).trans (hline i _ _).symm
    · have hy' : y = K.lift i (height y.1, y.2) :=
        (Prod.ext hi rfl : y = (P.above i (height y.1), y.2)).trans (hline i _ _).symm
      constructor <;> conv_lhs => rw [hy', EndMoves.field_lift]
      exacts [(hvel i _ _).1, (hvel i _ _).2]
  have hres : ∀ J ⊆ Ioo (-1 : ℝ) 2, P.IsAlong J N (K.field K.velocity) (K.field K.normalVector) :=
    fun J hJ => ⟨fun y hy => hP.1 y (hJ hy), fun y hy hh => hP.2 y hy (hJ hh)⟩
  have hN : IsEnded N (K.field K.velocity) (K.field K.normalVector) P P :=
    ⟨K.isRawFamily, hres _ (Ioo_subset_Ioo le_rfl (by norm_num)),
      hres _ (Ioo_subset_Ioo (by norm_num) le_rfl)⟩
  obtain ⟨g, hg⟩ := hN.exists_isEndsClass S₀ S₀ (u := 0) (by simp)
  have hid : g = FramedHom.strands S₀.word := hg.eq_strands hP
  have h0 : ∀ i t, Λ.point i (t, 0) = K.point i (t, 0) ∧ Λ.frame i (t, 0) = K.frame i (t, 0) :=
    fun i t => by simp only [Λ, K, EndMoves.along, zero_mul, and_self]
  have hK := EndMoves.congr_slice (Γ := K) (Γ' := Λ) (u := 0) (u' := 0)
    (fun i t => ⟨(h0 i t).1.symm, (h0 i t).2.symm⟩) fun _ => rfl
  have hC₀ : IsCollared N (K.field K.velocity) (K.field K.normalVector) S₀.bottom S₀.top :=
    hN.isCollared _ isBottomFn_standard _ isTopFn_standard _ _
  have hg0 := hC₀.class_congr_mod (Γ₀' := S₀.bottom) (Γ₁' := Γ) (u' := 0) hg.2
    (fun i t => ⟨rfl, rfl, rfl⟩)
    (EndMoves.congr_slice (fun i t => ⟨(h₀ i _).1.symm, (h₀ i _).2.symm⟩)
      fun i => (S₀.speed_eq i 0).trans (hsΘ i 0).symm)
    (v' := Λ.field Λ.velocity) (ν' := Λ.field Λ.normalVector)
    (fun x _ => (EndMoves.graph_congr hK x).1)
    (fun x hx _ => ⟨1, one_pos, by rw [one_smul]; exact ((EndMoves.graph_congr hK x).2 hx).1⟩)
    fun x hx _ => ⟨0, by rw [zero_smul, add_zero]; exact ((EndMoves.graph_congr hK x).2 hx).2⟩
  have hg1 := IsCurveClass.of_family hC.isBoxFamily hC.isFibreField hC.isFramingField hg0
  have hC₁ : IsCollared M v ν S₀.bottom S₁.top :=
    hf.1.isCollared _ isBottomFn_standard _ isTopFn_standard _ _
  have hf1 := hC.class_congr_mod (Γ₀' := S₀.bottom) (Γ₁' := S₁.top) (u' := u) hg1
    (fun i h => S₀.comap_congr (τ := fun q => 18 * q.1 - 1) (τ' := fun q => 18 * q.1 - 1)
      (u := 1) (u' := u) _ _ (fun _ => rfl) i h)
    (EndMoves.congr_slice (fun i h => ⟨(h₁ i _).1.trans (S₁.still i _ 0 u).1,
      (h₁ i _).2.trans (S₁.still i _ 0 u).2⟩)
      fun i => (hsΘ i 1).trans ((hs i 1).symm.trans ((hΦ.stop_speed i).trans
        (S₁.speed_eq i u).symm)))
    (M' := M) (v' := v) (ν' := ν) (fun x hx => (hmem x hx).symm)
    (fun x hx hh => (hc x ((hmem x ⟨by linarith [hh.1], by linarith [hh.2]⟩).2 hx) hh).1)
    fun x hx hh => ?_
  rotate_left
  · obtain ⟨⟨c, -, e1⟩, s, e2⟩ :=
      hc x ((hmem x ⟨by linarith [hh.1], by linarith [hh.2]⟩).2 hx) hh
    exact ⟨s, e2⟩
  have hS := hC₁.isBoxFamily.isFramedCurve hC₁.isFibreField hC₁.isFramingField u
  have key : ∀ {a b : List Bool} (f' : FramedHom a b),
      IsCurveClass (slice (collared M S₀.bottom S₁.top) u) 1 1
        (fun x => collaredField S₀.bottom S₁.top v S₀.bottom.velocity S₁.top.velocity (x, u))
        (fun x => collaredField S₀.bottom S₁.top ν S₀.bottom.normalVector S₁.top.normalVector
          (x, u)) f' → a = S₀.word → b = S₀.word → HEq f' (FramedHom.strands S₀.word) := by
    intro a b f' h' ha hb
    subst ha hb
    rw [← hid]
    exact heq_of_eq (h'.unique hS hf1)
  exact key f hf.2 rfl (((IsCurveClass.words hS hf.2).2).trans (IsCurveClass.words hS hf1).2.symm)

/-- **Deformed straightenings.**  Two straightenings that are the two ends of a deformation
through straightenings differ by the identity. -/
theorem IsEndsClass.eq_strands_of_deformation {S₀ S₁ : Straightening P} {Θ : EndMoves m}
    (hfix : ∀ i s w, 1 ≤ s → Θ.point i (s, w) = P.point i ∧ Θ.frame i (s, w) = P.frame i)
    (hstd : ∀ i s w, s ≤ 0 → (Θ.point i (s, w)).2 = 0 ∧ Θ.frame i (s, w) = (0, -1))
    (hs : ∀ i w, Θ.speed i w = P.speed i)
    (h₀ : ∀ i s, Θ.point i (s, 0) = S₀.moves.point i (s, 0) ∧
      Θ.frame i (s, 0) = S₀.moves.frame i (s, 0))
    (h₁ : ∀ i s, Θ.point i (s, 1) = S₁.moves.point i (s, 0) ∧
      Θ.frame i (s, 1) = S₁.moves.frame i (s, 0))
    {M : Set (EuclideanThree × ℝ)} {v ν : EuclideanThree × ℝ → EuclideanThree} {u : ℝ}
    {f : FramedHom S₀.word S₁.word}
    (hf : IsEndsClass M v ν S₀ S₁ u f) (hP : P.IsAlong (Ioo (-1) 2) M v ν) :
    HEq f (FramedHom.strands S₀.word) := by
  let Φ : EndMoves m :=
    { point := fun i _ => P.point i
      frame := fun i _ => P.frame i
      speed := fun i _ => P.speed i
      point_contDiff := fun _ => contDiff_const
      frame_continuous := fun _ => continuous_const
      speed_continuous := fun _ => continuous_const
      frame_ne := fun i _ => P.frame_ne i
      speed_ne := fun i _ => P.speed_ne i
      point_injective := fun _ => P.point_injective
      point_mem := fun i _ => P.point_mem i }
  have hΦ : IsMotion Φ P P :=
    ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl,
      fun _ => rfl⟩
  let e : ℝ → ℝ := fun h => Real.smoothTransition (2 * h - 1 / 2)
  have he : ContDiff ℝ ∞ e :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set Λ := Φ.along e he
  have hl : ∀ i t, Λ.lift i (t, 1) = (P.above i t, 1) := fun i t => rfl
  refine IsEndsClass.eq_strands_of_motion hΦ (fun _ _ => rfl) hfix hstd hs h₀ h₁ he
    (fun h hh => Real.smoothTransition.zero_of_nonpos (by linarith))
    (fun h hh => Real.smoothTransition.one_of_one_le (by linarith)) hf
    (fun x hx => ?_) fun x hx hh => ?_
  · have hx' : height x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hP.1 (x, u) hx']
    exact ⟨fun ⟨i, hi⟩ => ⟨hx', i, (Prod.ext hi rfl :
        (x, (1 : ℝ)) = (P.above i (height x), 1)).trans (hl i _).symm⟩,
      fun ⟨_, i, hi⟩ => ⟨i, congrArg Prod.fst (hi.trans (hl i _))⟩⟩
  · have hx' : height x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    obtain ⟨i, hi⟩ := (hP.1 (x, u) hx').1 hx
    have hxl : (x, (1 : ℝ)) = Λ.lift i (height x, 1) :=
      (Prod.ext hi rfl : (x, (1 : ℝ)) = (P.above i (height x), 1)).trans (hl i _).symm
    obtain ⟨e1, e2⟩ := hP.2 _ hx hx' i hi
    rw [hxl, EndMoves.field_lift, EndMoves.field_lift, e1, e2,
      show Λ.velocity i (height x, 1) = P.speed i • toBox.symm (0, 0, 1) from
        EndMoves.velocity_of_const (Γ := Λ) (c := P.point i) (fun _ => rfl) _]
    exact ⟨⟨1, one_pos, (one_smul _ _).symm⟩, 0, by rw [zero_smul, add_zero]; rfl⟩

end HigherFusion.Ribbon
