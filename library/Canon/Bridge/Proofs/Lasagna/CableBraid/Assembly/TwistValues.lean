/-
Full twists and twists of trivial class with one formal value.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Values.FormalValues
import Canon.Lemmas.Lasagna.CableBraid.Slide.Exists
import Canon.Lemmas.Lasagna.CableBraid.Slide.Opposite

/-!
# The formal values of twists

A twist is an exchange followed by the exchange back.  The first may be replaced by a sweep, whose
formal value is that of the opposite sweep; as formal values compose, the twist and that with the
first exchange reversed have one value.

## Main results

* `Lasagna.CableBraid.Exchange.exists_isFormalValue_twistParallels`: one value.
-/

open scoped Manifold ContDiff
open Diagram Set Knot Metric CategoryTheory

noncomputable section

namespace Lasagna.CableBraid.Exchange

variable {m n n₀ : ℕ} {W : Winding m} {η σ γ : ℝ}

/-- One formal value for a sweep and the opposite sweep. -/
def HasTwinValue {X : Exchange W n} (S : X.Sweep) : Prop :=
  ∀ {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (e₀ : Fin n ≃ Fin n₀) (e₁ : Fin n ≃ Fin n₁)
    (_ : ∀ a θ, mirrorMap ((S.winding 0).curve a θ) = L₀ (e₀ a) θ)
    (_ : ∀ a θ, mirrorMap ((S.winding 1).curve a θ) = L₁ (e₁ a) θ)
    (T T' : LinkCobordism L₀ L₁)
    (_ : ∀ x t, (x, t) ∈ T.carrier ↔ ∃ a θ, mirrorMap ((S.winding t).curve a θ) = x)
    (_ : ∀ x t, (x, t) ∈ T'.carrier ↔ ∃ a θ, mirrorMap ((S.opposite.winding t).curve a θ) = x),
    ∃ (D₀ D₁ : Canon.LinkDiagram) (V₀ : D₀.Drawing L₀.toPeriodOne)
      (V₁ : D₁.Drawing L₁.toPeriodOne) (g : _),
      T.toSlab.IsFormalValue V₀ V₁ g ∧ T'.toSlab.IsFormalValue V₀ V₁ g

/-- A stack of two swept families is swept by the joined family. -/
theorem mem_stack_iff_pathJoin {n₁ n₂ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
    {T : LinkCobordism L₀ L₁} {T' : LinkCobordism L₁ L₂} {P Q : ℝ → Parallels W n}
    (hT : ∀ x t, (x, t) ∈ T.carrier ↔ ∃ a θ, mirrorMap ((P t).winding.curve a θ) = x)
    (hT' : ∀ x t, (x, t) ∈ T'.carrier ↔ ∃ a θ, mirrorMap ((Q t).winding.curve a θ) = x)
    (hj : (P 1).winding.curve = (Q 0).winding.curve) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ (T.stack T').carrier ↔
      ∃ a θ, mirrorMap ((pathJoin P Q t).winding.curve a θ) = x := by
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ T.carrier) ∨ (1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ T'.carrier) ↔ _
  rw [hT, hT']
  rcases lt_trichotomy t (1 / 2) with h | h | h
  · rw [pathJoin_of_le h.le]
    exact ⟨fun h' => h'.elim And.right fun h' => absurd h'.1 (not_le.2 h),
      fun h' => Or.inl ⟨h.le, h'⟩⟩
  · subst h
    norm_num [pathJoin, hj]
  · rw [pathJoin_of_lt h]
    exact ⟨fun h' => h'.elim (fun h' => absurd h'.1 (not_le.2 h)) And.right,
      fun h' => Or.inr ⟨h.le, h'⟩⟩

/-- **The two twists have one formal value.** -/
theorem exists_isFormalValue_twistParallels (hW : W.IsWindows η σ γ) {X : Exchange W n}
    (l : ℤˣ) (hX : ∀ a, |X.level a| < γ / 2 ∧ |X.level a| < σ / 2) (S : X.Sweep)
    (hw : S.width = X.half) (hS : HasTwinValue S)
    {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {DM : Canon.LinkDiagram} (VM : DM.Drawing M.toPeriodOne) (e : Fin n ≃ Fin n₀)
    (hM : ∀ a θ, mirrorMap ((X.step 0).parallels.winding.curve a θ) = M (e a) θ)
    (T T' : LinkCobordism M M)
    (hT : ∀ x t, (x, t) ∈ T.carrier ↔
      ∃ a θ, mirrorMap ((X.twistParallels l t).winding.curve a θ) = x)
    (hT' : ∀ x t, (x, t) ∈ T'.carrier ↔
      ∃ a θ, mirrorMap ((X.opposite.twistParallels l t).winding.curve a θ) = x) :
    ∃ (D₀ : Canon.LinkDiagram) (V₀ : D₀.Drawing M.toPeriodOne) (g : _),
      T.toSlab.IsFormalValue V₀ VM g ∧ T'.toSlab.IsFormalValue V₀ VM g := by
  obtain ⟨δ, hδ, hlo, hhi⟩ := S.profile.exists_still
  set ε := min δ (1 / 3)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε3 : ε ≤ 1 / 3 := min_le_right _ _
  -- the states of the sweeps at the ends
  have hstate : ∀ (Y : Exchange W n) (R : Y.Sweep), R.width = Y.half → R.profile = S.profile →
      (∀ t < ε, R.state t = Y.step 0) ∧ ∀ t > 1 - ε, R.state t = Y.step 1 := by
    intro Y R hRw hRp
    constructor <;> intro t ht
    · have e1 : R.profile.turn t = fun _ => flatTurn 0 := funext fun τ => by
        rw [hRp, hlo t (by linarith) τ, flatTurn_of_le (by norm_num)]
      simp only [Sweep.state, step, hRw, e1]
    · have e1 : R.profile.turn t = fun _ => flatTurn 1 := funext fun τ => by
        rw [hRp, hhi t (by linarith) τ, flatTurn_of_ge (by norm_num)]
      simp only [Sweep.state, step, hRw, e1]
  have hsweep : ∀ (Y : Exchange W n) (R : Y.Sweep),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => (R.state p.1).width p.2) ∧
        ContDiff ℝ ∞ fun p : ℝ × ℝ => (R.state p.1).turn p.2 := fun Y R =>
    ⟨contDiff_const, R.profile.contDiff_turn⟩
  have hback : ∀ a, |(X.back l).level a| < γ / 2 ∧ |(X.back l).level a| < σ / 2 := fun a => hX _
  have hemb : ∀ (Y : Exchange W n) (Z : Y.State),
      (∀ a, |Y.level a| < γ / 2 ∧ |Y.level a| < σ / 2) → Z.parallels.winding.IsEmbedded :=
    fun Y Z h => Parallels.isEmbedded (State.isClose Z h) hW fun a b υ hc hne =>
      State.offset_ne Z hc hne
  let M₁ := ((X.back l).step 0).parallels.mirrorLink (hemb _ _ hback)
  have hj : (X.step 1).parallels.winding.curve = ((X.back l).step 0).parallels.winding.curve :=
    Parallels.curve_congr rfl rfl (offset_step_one X l)
  have hjo : (X.opposite.step 1).parallels.winding.curve =
      ((X.back l).step 0).parallels.winding.curve :=
    Parallels.curve_congr rfl rfl (offset_step_one X.opposite l)
  have h00 : (X.opposite.step 0).parallels.winding.curve = (X.step 0).parallels.winding.curve :=
    Parallels.curve_congr rfl rfl (funext fun a => funext fun υ =>
      ((X.opposite.step 0).offset_of_turn_eq_neg_one (fun _ => rfl)
        (fun _ => flatTurn_of_le (by norm_num)) a υ).trans
        ((X.step 0).offset_of_turn_eq_neg_one (fun _ => rfl)
          (fun _ => flatTurn_of_le (by norm_num)) a υ).symm)
  -- a swept cobordism of a sweep
  have hU : ∀ (Y : Exchange W n) (R : Y.Sweep)
      (_ : ∀ a, |Y.level a| < γ / 2 ∧ |Y.level a| < σ / 2) (_ : R.width = Y.half)
      (_ : R.profile = S.profile)
      (_ : ∀ a θ, mirrorMap ((Y.step 0).parallels.winding.curve a θ) = M (e a) θ)
      (_ : ∀ a θ, mirrorMap ((Y.step 1).parallels.winding.curve a θ) = M₁ a θ),
      ∃ U : LinkCobordism M M₁, ∀ x t, (x, t) ∈ U.carrier ↔
        ∃ a θ, mirrorMap ((R.winding t).curve a θ) = x := by
    intro Y R hY hRw hRp h0 h1
    let Φ := fun t => (R.state t).parallels.mirrorLink (hemb _ _ hY)
    refine ⟨LinkCobordism.ofFamilyBetween Φ (Parallels.contDiff_mirror_curve
      (fun t => (R.state t).parallels) (fun _ => rfl) (fun _ => rfl) fun a =>
        State.contDiff_offset_family R.state (hsweep Y R).1 (hsweep Y R).2 a) hε
      (fun t ht => ?_) (fun t ht => ?_) e (Equiv.refl _) ?_ ?_, fun x t =>
        (LinkCobordism.mem_ofFamilyBetween_iff ..).trans
          (Parallels.mem_carrier_mirrorLink_iff _ (hemb _ _ hY))⟩
    · simp only [Φ, (hstate Y R hRw hRp).1 t ht, (hstate Y R hRw hRp).1 0 hε]
    · simp only [Φ, (hstate Y R hRw hRp).2 t ht, (hstate Y R hRw hRp).2 1 (by linarith)]
    · intro a θ
      simp only [Φ, (hstate Y R hRw hRp).1 0 hε, Parallels.mirrorLink_apply, h0]
    · intro a θ
      simp only [Φ, (hstate Y R hRw hRp).2 1 (by linarith), Parallels.mirrorLink_apply, h1,
        Equiv.refl_apply]
  obtain ⟨U, hUc⟩ := hU X S hX hw rfl hM fun a θ => by rw [hj]; rfl
  obtain ⟨U', hUc'⟩ := hU X.opposite S.opposite hX hw rfl (fun a θ => by rw [h00]; exact hM a θ)
    fun a θ => by rw [hjo]; rfl
  obtain ⟨D₀, D₁, V₀, V₁, g, hg, hg'⟩ := hS e (Equiv.refl _)
    (fun a θ => by
      show mirrorMap ((S.state 0).parallels.winding.curve a θ) = _
      rw [(hstate X S hw rfl).1 0 hε, hM])
    (fun a θ => by
      show mirrorMap ((S.state 1).parallels.winding.curve a θ) = _
      rw [(hstate X S hw rfl).2 1 (by linarith), hj]
      rfl)
    U U' hUc hUc'
  -- the second half
  have hend : ∀ a θ, mirrorMap (((X.back l).step 1).parallels.winding.curve a θ) = M (e a) θ := by
    intro a θ
    rw [← hM, Parallels.curve_congr (P := ((X.back l).step 1).parallels)
      (Q := (X.step 0).parallels) rfl rfl]
    funext c υ
    refine (((X.back l).step 1).offset_of_turn_eq_one (fun _ => rfl)
      (fun _ => flatTurn_of_ge (by norm_num)) c υ).trans ?_
    refine Eq.trans ?_ ((X.step 0).offset_of_turn_eq_neg_one (fun _ => rfl)
      (fun _ => flatTurn_of_le (by norm_num)) c υ).symm
    show ((X.level (Equiv.swap X.fst X.snd (Equiv.swap X.snd X.fst c)) : ℝ) : ℂ) = _
    rw [Equiv.swap_comm X.snd X.fst, Equiv.swap_apply_self]
  let B := fun t => ((X.back l).step t).parallels
  let U₂ : LinkCobordism M₁ M := LinkCobordism.ofFamilyBetween
    (fun t => (B t).mirrorLink (hemb _ _ hback))
    (Parallels.contDiff_mirror_curve B (fun _ => rfl) (fun _ => rfl) fun a =>
      State.contDiff_offset_family (X.back l).step (X.back l).contDiff_step.1
        (X.back l).contDiff_step.2 a) (ε := 1 / 3) (by norm_num)
    (fun t ht => by simp only [B, step_eq_zero ht.le])
    (fun t ht => by simp only [B, step_eq_one (show 2 / 3 ≤ t by linarith)]) (Equiv.refl _) e
    (fun a θ => rfl) hend
  have hU₂ : ∀ x t, (x, t) ∈ U₂.carrier ↔ ∃ a θ, mirrorMap ((B t).winding.curve a θ) = x :=
    fun x t => (LinkCobordism.mem_ofFamilyBetween_iff ..).trans
      (Parallels.mem_carrier_mirrorLink_iff _ (hemb _ _ hback))
  obtain ⟨g₂, hg₂⟩ := U₂.toSlab.exists_isFormalValue V₁ VM
  -- the isotopies
  have key : ∀ (Y : Exchange W n) (R : Y.Sweep) (_ : Y.twistParallels l = pathJoin (fun u => (Y.step u).parallels)
        fun u => ((X.back l).step u).parallels)
      (_ : ∀ a, |Y.level a| < γ / 2 ∧ |Y.level a| < σ / 2) (_ : R.width = Y.half)
      (_ : R.profile = S.profile) (_ : Y.comp = X.comp) (_ : Y.dir = X.dir)
      (_ : (Y.step 1).offset = ((X.back l).step 0).offset)
      (_ : (Y.step 0).parallels.winding.curve = (X.step 0).parallels.winding.curve)
      (T : LinkCobordism M M) (U : LinkCobordism M M₁)
      (_ : ∀ x t, (x, t) ∈ T.carrier ↔
        ∃ a θ, mirrorMap ((Y.twistParallels l t).winding.curve a θ) = x)
      (_ : ∀ x t, (x, t) ∈ U.carrier ↔ ∃ a θ, mirrorMap ((R.winding t).curve a θ) = x),
      T.IsotopicB (U.stack U₂) := by
    intro Y R hb hY hRw hRp hc hd hj' h0 T U hT hU
    obtain ⟨r0, r1⟩ := hstate Y R hRw hRp
    refine isotopicB_of_pathJoin (X := Y) (X' := X.back l) hW hc.symm hd.symm hY hback Y.step
      R.state (X.back l).step (X.back l).step ?_ ?_ hε (by linarith) (fun t ht => ?_)
      (fun t ht => ?_) hj' e e (fun a θ => by rw [h0, hM]) ?_ T (U.stack U₂) ?_ ?_
    · rintro V (rfl | rfl)
      exacts [Y.contDiff_step, hsweep Y R]
    · rintro V (rfl | rfl) <;> exact (X.back l).contDiff_step
    · exact ⟨step_eq_zero (by linarith), r0 t ht, step_eq_zero (by linarith),
        step_eq_zero (by linarith)⟩
    · exact ⟨step_eq_one (by linarith), r1 t ht, step_eq_one (by linarith),
        step_eq_one (by linarith)⟩
    · exact hend
    · intro x t
      rw [hT]
      rw [hb]
    · refine mem_stack_iff_pathJoin hU hU₂ ?_
      show (R.state 1).parallels.winding.curve = _
      rw [r1 1 (by linarith)]
      exact Parallels.curve_congr hc hd hj'
  refine ⟨D₀, V₀, g ≫ g₂, ?_, ?_⟩
  · exact (Knot.LinkCobordism.isFormalValue_stack hg hg₂).of_isotopic
      (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab
        (key X S rfl hX hw rfl rfl rfl (offset_step_one X l) rfl T U hT hUc))
  · exact (Knot.LinkCobordism.isFormalValue_stack hg' hg₂).of_isotopic
      (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab
        (key X.opposite S.opposite rfl hX hw rfl rfl rfl (offset_step_one X.opposite l) h00 T' U'
          hT' hUc'))

end Lasagna.CableBraid.Exchange

end
