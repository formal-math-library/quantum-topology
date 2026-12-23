/-
Bigons between two lifted lines are lunes in a chart in which the first line is the axis.
-/
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.LineWalk
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.AxisModel
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneFace
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneOnLine

/-!
# Bigons and lunes of a lifted pair

In a disc chart in which the first lift is the axis, the translate by `g` of the second lift is a
line of the plane that crosses the axis transversely exactly at the crossings with label `g`.  A
bigon between two of these crossings is the same as a lune of the walk of the line from one to the
other.

## Main results

* `BorderedFloer.CurveFloer.LiftedPair.isBigon_iff_isLune`: bigons are lunes.
* `BorderedFloer.CurveFloer.LiftedPair.snd_ne_of_isBigon`: the corners of a bigon are at different
  parameters of the second curve.
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer.LiftedPair

open CurvePosition PuncturedTorus

variable {γ γ' : ℝ → ℝ × ℝ} {L : LiftedPair γ γ'} {Φ : DiscChart L.period₁}
  {g : FreeGroup (Fin 2)}

/-- The second line in the chart is a transverse line of the plane. -/
theorem isTransverseLine_otherLine (h : ContDiff ℝ ∞ γ) (h' : ContDiff ℝ ∞ γ')
    (hd' : ∀ t, deriv γ' t ≠ 0) (htr : IsTransverse γ γ') (hinj : Function.Injective L.lift₂)
    (haxis : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0)) :
    IsTransverseLine fun t => equivRealProdCLM.symm (L.otherLine Φ g t) :=
  isTransverseLine_symm_equivRealProd (L.contDiff_otherLine Φ g h') (L.injective_otherLine Φ g hinj)
    (fun t => L.deriv_otherLine_ne Φ g h' (hd' t)) fun _ h0 =>
      L.snd_deriv_otherLine_ne haxis h h' htr h0

/-- A bigon seen in the chart has its corners at two parameters of the second curve, and the
crossings in between form a lune. -/
theorem exists_isLune_of_isBigon (h : ContDiff ℝ ∞ γ) (h' : ContDiff ℝ ∞ γ')
    (htr : IsTransverse γ γ') (hinj : Function.Injective L.lift₂)
    (haxis : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0)) {x y : ℝ × ℝ} (hx : x ∈ L.liftCrossings g)
    (hb : IsBigon γ γ' x.1 y.1 x.2 y.2) :
    ∃ (m : ℕ) (s : ℕ → ℝ) (up : ℕ → Bool), 0 < m ∧ s 0 = x.2 ∧ s m = y.2 ∧
      (StrictMonoOn s (Iic m) ∨ StrictAntiOn s (Iic m)) ∧
      s '' Iic m = {τ | τ ∈ uIcc x.2 y.2 ∧ (L.otherLine Φ g τ).2 = 0} ∧
      (∀ k < m, up (k + 1) = !up k ∧ ∀ τ ∈ uIoo (s k) (s (k + 1)),
        if up k then 0 < (L.otherLine Φ g τ).2 else (L.otherLine Φ g τ).2 < 0) ∧
      IsLune (fun k => (L.otherLine Φ g (s k)).1) (up 0) 0 m := by
  obtain ⟨f, φ, ψ, hf, -, hψ, -, -, hψ₀, hψ₁, -, hside⟩ :=
    L.exists_axisLens_of_isBigon (g := g) haxis h h' htr hb hx.2
  obtain ⟨m, s, up, hm, hs₀, hsm, hmono, himg, hsteps, -, -, hlune⟩ :=
    exists_isLune_of_immersion ((L.contDiff_otherLine Φ g h').differentiable (by simp))
      (L.injective_otherLine Φ g hinj) (fun _ h0 => L.snd_deriv_otherLine_ne haxis h h' htr h0)
      hf.smooth (hψ.differentiable (by simp)) hf.jacobian_pos hf.lower fun u hu => (hside u hu).2
  rw [hψ₀] at hs₀
  rw [hψ₁] at hsm
  exact ⟨m, s, up, hm, hs₀, hsm, hmono, by rw [himg, hψ₀, hψ₁], hsteps, hlune⟩

/-- The corners of a bigon are at different parameters of the second curve. -/
theorem snd_ne_of_isBigon (h : ContDiff ℝ ∞ γ) (h' : ContDiff ℝ ∞ γ')
    (htr : IsTransverse γ γ') (hinj : Function.Injective L.lift₂)
    (haxis : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0)) {x y : ℝ × ℝ} (hx : x ∈ L.liftCrossings g)
    (hb : IsBigon γ γ' x.1 y.1 x.2 y.2) : x.2 ≠ y.2 := by
  obtain ⟨m, s, -, hm, hs₀, hsm, hmono, -⟩ := exists_isLune_of_isBigon h h' htr hinj haxis hx hb
  rw [← hs₀, ← hsm]
  exact fun e => hm.ne ((hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn)
    (Nat.zero_le m : 0 ∈ Iic m) (le_refl m : m ∈ Iic m) e)

/-- Bigons between two crossings with one label are the lunes of the walk of the line between
them. -/
theorem isBigon_iff_isLune (h : ContDiff ℝ ∞ γ) (h' : ContDiff ℝ ∞ γ')
    (hd' : ∀ t, deriv γ' t ≠ 0) (htr : IsTransverse γ γ') (hinj : Function.Injective L.lift₂)
    (haxis : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0)) {x y : ℝ × ℝ} (hx : x ∈ L.liftCrossings g)
    (hy : y ∈ L.liftCrossings g) {T : ℕ → ℝ} {side : ℕ → Bool} {i j : ℕ} (hij : i < j)
    (hW : IsCrossingWalk (fun t => equivRealProdCLM.symm (L.otherLine Φ g t)) T side i j)
    (hTi : T i = x.2) (hTj : T j = y.2) :
    IsBigon γ γ' x.1 y.1 x.2 y.2 ↔
      IsLune (fun k => (L.otherLine Φ g (T k)).1) (side i) i j := by
  have hl := isTransverseLine_otherLine (g := g) h h' hd' htr hinj haxis
  constructor
  · intro hb
    obtain ⟨m, s, up, hm, hs₀, hsm, hmono, himg, hsteps, hlune⟩ :=
      exists_isLune_of_isBigon h h' htr hinj haxis hx hb
    -- the walk numbers the same crossings
    set n := j - i with hn
    have hmaps : MapsTo (fun k => i + k) (Iic n) (Icc i j) := fun k (hk : k ≤ n) =>
      ⟨Nat.le_add_right i k, show i + k ≤ j by omega⟩
    have hT' : StrictMonoOn (fun k => T (i + k)) (Iic n) ∨ StrictAntiOn (fun k => T (i + k)) (Iic n) :=
      hW.monotone_times.imp (fun m => fun a ha b hb hab => m (hmaps ha) (hmaps hb) (show i + a < i + b by omega))
        fun m => fun a ha b hb hab => m (hmaps ha) (hmaps hb) (show i + a < i + b by omega)
    have himg' : (fun k => T (i + k)) '' Iic n =
        {τ | τ ∈ uIcc x.2 y.2 ∧ (L.otherLine Φ g τ).2 = 0} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨k, hk : k ≤ n, rfl⟩
        refine ⟨hTi ▸ hTj ▸ hW.times_subset (le_refl i) (Nat.le_add_right i k) (by omega)
          right_mem_uIcc, ?_⟩
        simpa using hW.im_eq (i + k) ⟨Nat.le_add_right i k, by omega⟩
      · rintro τ ⟨hτ, h0⟩
        by_contra hnot
        have key : ∀ d, d ≤ n → τ ∉ uIcc (T i) (T (i + d)) := by
          intro d
          induction d with
          | zero =>
            intro _ hmem
            rw [add_zero, uIcc_self, mem_singleton_iff] at hmem
            exact hnot ⟨0, Nat.zero_le n, by simp [hmem]⟩
          | succ d ih =>
            intro hd hmem
            rcases uIcc_subset_uIcc_union_uIcc (b := T (i + d)) hmem with e | e
            · exact ih (by omega) e
            · rcases eq_or_eq_or_mem_uIoo e with e | e | e
              · exact hnot ⟨d, by simp only [mem_Iic]; omega, e.symm⟩
              · exact hnot ⟨d + 1, hd, e.symm⟩
              · have := hW.arc_side (i + d) (Nat.le_add_right i d) (by omega) τ
                  (by simpa [add_assoc] using e)
                split_ifs at this <;> simp [h0] at this
        exact key n le_rfl (by rwa [show i + n = j by omega, hTi, hTj])
    obtain ⟨hmn, heq⟩ := eqOn_of_monotone hmono hT' (by simp [hs₀, hTi])
      (by simp [hsm, show i + n = j by omega, hTj]) (himg.trans himg'.symm) hm
    have hup : side i = up 0 := by
      obtain ⟨τ, hτ⟩ : (uIoo (T i) (T (i + 1))).Nonempty := nonempty_uIoo.2 fun e => by
        have := (hW.monotone_times.elim StrictMonoOn.injOn StrictAntiOn.injOn)
          (left_mem_Icc.2 hij.le) ⟨Nat.le_succ i, hij⟩ e
        omega
      have h₁ := hW.arc_side i le_rfl hij τ hτ
      have h₂ := (hsteps 0 hm).2 τ (by
        rwa [heq (Nat.zero_le m : 0 ∈ Iic m), heq (show 0 + 1 ∈ Iic m from hm)])
      simp only [equivRealProdCLM_symm_apply] at h₁
      cases hs : side i <;> cases hu : up 0 <;> simp [hs, hu] at h₁ h₂ ⊢ <;> linarith
    have := hlune.comp (w' := fun k => (L.otherLine Φ g (T k)).1) (g := fun k => i + k)
      (fun k _ hk => by simp only [heq (show k ∈ Iic m from hk)]) fun k _ _ => rfl
    rwa [add_zero, show i + m = j by omega, ← hup] at this
  · intro hlune
    obtain ⟨f, φ, ψ, hf, hφ, hψ, hφ₀, hφ₁, hψ₀, hψ₁, hlens, hside⟩ :=
      exists_immersedBigon_of_isLune hl hW hlune
    have hb := L.isBigon_of_axisLens haxis hf (fun z hz => (hlens z hz).1) hφ hψ hside
    rw [hφ₀, hφ₁, hψ₀, hψ₁, hTi, hTj, (L.mem_liftCrossings_iff_otherLine haxis).1 hx,
      (L.mem_liftCrossings_iff_otherLine haxis).1 hy] at hb
    exact hb

end BorderedFloer.CurveFloer.LiftedPair
