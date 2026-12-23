import Canon.CobordismGeneral.FramedFunctions.Proofs.Engine.Patch
import Canon.CobordismLow.DimensionTwo.Proofs.OneVariable.Lemma

/-!
# The one-variable lemma with several transverse variables

Lines in a fibre `ℝ × E` carry a family of labelled functions of one variable.  The sweep and the
preparation of dimension two only use the position on the line and a point of a parameter space,
and their results are smooth expressions in that point; so a family valid over a closed set becomes
valid everywhere by a change which stays smooth in all the variables of the fibre together.

## Main results

* `CobordismGeneral.Engine.exists_isValidAt_family`: the lemma.
-/

open Set Filter Function Canon.Bordism Real
open CobordismLow CobordismLow.DimensionTwo
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Engine

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- The prepared and swept family is smooth in the line and the transverse variables together:
it is a smooth expression in the old family and in smooth functions of the parameters. -/
theorem isSmoothAlongFibres_sweptFun {F : (ℝ × E) × P → ℝ} (hF : IsSmoothAlongFibres F univ)
    {θ c w : E × P → ℝ} (hθ : ContDiff ℝ ∞ θ) (hcs : ContDiff ℝ ∞ c) (hws : ContDiff ℝ ∞ w)
    (m ρ δ M T : ℝ) :
    IsSmoothAlongFibres (fun q : (ℝ × E) × P ↦
      sweptFun (preparedFun (fun q : ℝ × E × P ↦ F ((q.1, q.2.1), q.2.2)) m ρ θ) m ρ δ M T c w
        (q.1.1, q.1.2, q.2)) univ := by
  have hz : ContDiff ℝ ∞ fun v : (ℝ × E) × P ↦ (v.1.2, v.2) := by fun_prop
  have hH : ContDiff ℝ ∞ fun v : (ℝ × E) × P ↦
      -humpPath (θ (v.1.2, v.2)) ((v.1.1 - m) / ρ) :=
    (contDiff_humpPath.comp ((hθ.comp hz).prodMk
      (by fun_prop : ContDiff ℝ ∞ fun v : (ℝ × E) × P ↦ (v.1.1 - m) / ρ))).neg
  have hS : ContDiff ℝ ∞ fun v : (ℝ × E) × P ↦ sweepCutoff m ρ v.1.1 *
      sweepTerm δ M T (sweepCutoff (m + ρ + δ) δ (c (v.1.2, v.2)) * w (v.1.2, v.2))
        (c (v.1.2, v.2) - v.1.1) := by
    unfold sweepCutoff sweepTerm
    have hsT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    have hr : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
    fun_prop
  exact IsSmoothAlongFibres.comp_contDiff
    (f := fun q : (ℝ × E) × P ↦
      (-humpPath (θ (q.1.2, q.2)) ((q.1.1 - m) / ρ), F q,
        sweepCutoff m ρ q.1.1 * sweepTerm δ M T
          (sweepCutoff (m + ρ + δ) δ (c (q.1.2, q.2)) * w (q.1.2, q.2))
            (c (q.1.2, q.2) - q.1.1)))
    (g := fun v : ℝ × ℝ × ℝ ↦ v.1 * v.2.1 + v.2.2) (by fun_prop)
    ((IsSmoothAlongFibres.of_contDiff_param hH continuous_id univ).prodMk
      (hF.prodMk (IsSmoothAlongFibres.of_contDiff_param hS continuous_id univ))) isOpen_univ

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

/-- A prepared family has constants and a smooth label number for which the swept one is valid,
over any finite-dimensional space of parameters: the statement of dimension two with one
parameter that nothing depends on. -/
theorem exists_isValidAt_prepared_swept {f e : ℝ × E × P → ℝ} {σ τ : E × P → ℝ} {a b ρ : ℝ}
    (hf : IsSmoothAlongFibres f univ) (he : Continuous e) (hσs : ContDiff ℝ ∞ σ)
    (hτs : ContDiff ℝ ∞ τ) (hρ : 0 < ρ) (hρab : 18 * ρ ≤ b - a) {Q : Set (E × P)}
    (hQ : IsCompact Q)
    (hband : ∀ z ∈ Q, (∀ s ∈ Icc a (a + 17 * ρ), 0 < f (a, z) * f (s, z)) ∧
      ∀ s ∈ Icc (b - ρ) b, f (s, z) ≠ 0)
    (hτ : ∀ z ∈ Q, (0 < f (a, z) ∧ τ z = 0) ∨ (f (a, z) < 0 ∧ τ z = 1))
    (hval : ∀ z ∈ Q, σ z ≠ 1 → ∀ s ∈ Icc a b,
      IsValidAt (fun u ↦ f (u, z)) (fun u ↦ e (u, z)) s)
    {c : E × P → ℝ} (hcs : ContDiff ℝ ∞ c) (hcI : ∀ z, c z ∈ Icc (a + 9 * ρ) (b - ρ))
    (hc₁ : ∀ z, σ z = 1 → c z = b - ρ) :
    ∃ (δ M T L : ℝ) (w : E × P → ℝ), 0 < δ ∧ ContDiff ℝ ∞ w ∧
      ∀ z ∈ Q, 2 / 3 ≤ σ z → ∀ s ∈ Icc (a + 8 * ρ) b, IsValidAt
        (fun u ↦ sweptFun (preparedFun f (a + 9 * ρ) ρ (stageFun σ τ)) (a + 9 * ρ) ρ δ M T c w
          (u, z))
        (fun u ↦ sweptLabel (preparedLabel e (a + 9 * ρ) ρ (stageLabel σ τ)) (a + 9 * ρ) ρ δ L c
          (u, z)) s := by
  obtain ⟨δ, M, T, L, w, hδ, hw, h⟩ := DimensionTwo.exists_isValidAt_prepared_swept
    (P := E × P) (f := fun q ↦ f (q.1, q.2.2)) (e := fun q ↦ e (q.1, q.2.2))
    (σ := fun z ↦ σ z.2) (τ := fun z ↦ τ z.2) (hf.pullback continuous_snd)
    (he.comp (by fun_prop)) (hσs.comp contDiff_snd) (hτs.comp contDiff_snd) hρ hρab
    ((isCompact_singleton (x := (0 : ℝ))).prod hQ) (fun z hz ↦ hband z.2 hz.2)
    (fun z hz ↦ hτ z.2 hz.2) (fun z hz hσ ↦ hval z.2 hz.2 hσ)
    (c := fun z ↦ c z.2) (hcs.comp contDiff_snd) (fun z ↦ hcI z.2) (fun z hz ↦ hc₁ z.2 hz)
  exact ⟨δ, M, T, L, fun z ↦ w (0, z), hδ, hw.comp (contDiff_const.prodMk contDiff_id),
    fun z hz hσ ↦ h (0, z) ⟨rfl, hz⟩ hσ⟩

/-- Two smooth controls on the parameters over a compact set: one is zero on the closed set and
one where the family is not valid on the whole interval, the other tells its sign at the left
end. -/
theorem exists_controls {f e : ℝ × E × P → ℝ} (hf : IsSmoothAlongFibres f univ) (he : Continuous e)
    {a b : ℝ} {Q A : Set (E × P)} (hQ : IsCompact Q) (hA : IsClosed A)
    (hends : ∀ z ∈ Q, f (a, z) ≠ 0)
    (hvalid : ∀ z ∈ A ∩ Q, ∀ s ∈ Icc a b, IsValidAt (fun u ↦ f (u, z)) (fun u ↦ e (u, z)) s) :
    ∃ σ τ : E × P → ℝ, ContDiff ℝ ∞ σ ∧ EqOn σ 0 A ∧
      (∀ z ∈ Q, σ z ≠ 1 → ∀ s ∈ Icc a b,
        IsValidAt (fun u ↦ f (u, z)) (fun u ↦ e (u, z)) s) ∧
      ContDiff ℝ ∞ τ ∧ (∀ z, τ z ∈ Icc (0 : ℝ) 1) ∧
      ∀ z ∈ Q, (0 < f (a, z) ∧ τ z = 0) ∨ (f (a, z) < 0 ∧ τ z = 1) := by
  let V : Set (ℝ × E × P) := {q | IsValidAt (fun u ↦ f (u, q.2)) (fun u ↦ e (u, q.2)) q.1}
  have hK : IsCompact (Prod.snd '' ((Icc a b ×ˢ Q) \ V)) :=
    ((isCompact_Icc.prod hQ).diff
      (isOpen_setOf_isValidAt (hf.contDiffAlongFibres 2) he)).image continuous_snd
  obtain ⟨σ, hσs, hσA, hσK, -⟩ := exists_smooth_separating hA hK.isClosed
    (disjoint_left.2 fun z hzA ⟨q, ⟨⟨hs, hzQ⟩, hq⟩, hqz⟩ ↦ hq (by
      subst hqz
      exact hvalid q.2 ⟨hzA, hzQ⟩ q.1 hs))
  have hval : ∀ z ∈ Q, σ z ≠ 1 → ∀ s ∈ Icc a b,
      IsValidAt (fun u ↦ f (u, z)) (fun u ↦ e (u, z)) s := fun z hz hσ s hs ↦
    by_contra fun h ↦ hσ (hσK ⟨(s, z), ⟨⟨hs, hz⟩, h⟩, rfl⟩)
  have hfa : Continuous fun z : E × P ↦ f (a, z) :=
    (continuousOn_univ.1 hf.continuousOn).comp (Continuous.prodMk_right a)
  obtain ⟨τ, hτs, hτp, hτn, hτI⟩ := exists_smooth_separating
    (s := Q ∩ {z | 0 ≤ f (a, z)}) (t := Q ∩ {z | f (a, z) ≤ 0})
    (hQ.inter_right (isClosed_le continuous_const hfa)).isClosed
    (hQ.inter_right (isClosed_le hfa continuous_const)).isClosed
    (disjoint_left.2 fun z hz hz' ↦ (hends z hz.1) (le_antisymm hz'.2 hz.2))
  have hτ : ∀ z ∈ Q, (0 < f (a, z) ∧ τ z = 0) ∨ (f (a, z) < 0 ∧ τ z = 1) := fun z hz ↦
    (hends z hz).lt_or_gt.symm.imp (fun h ↦ ⟨h, hτp ⟨hz, h.le⟩⟩)
      fun h ↦ ⟨h, hτn ⟨hz, h.le⟩⟩
  exact ⟨σ, τ, hσs, hσA, hval, hτs, hτI, hτ⟩

/-- **The one-variable lemma.** A family of labelled functions on the lines of `ℝ × E`, without
zeros at both ends of `[a, b]` over a compact set `Q` and valid over a closed set `A`, changes,
away from `A` and from the ends, into one valid on all of `[a, b]` over `Q`, still smooth in the
variables of the fibre together and continuous in the parameters. -/
theorem exists_isValidAt_family {F g : (ℝ × E) × P → ℝ} (hF : IsSmoothAlongFibres F univ)
    (hg : Continuous g) {a b : ℝ} (hab : a < b) {Q A : Set (E × P)} (hQ : IsCompact Q)
    (hA : IsClosed A) (hends : ∀ z ∈ Q, F ((a, z.1), z.2) ≠ 0 ∧ F ((b, z.1), z.2) ≠ 0)
    (hvalid : ∀ z ∈ A ∩ Q, ∀ s ∈ Icc a b,
      IsValidAt (fun u ↦ F ((u, z.1), z.2)) (fun u ↦ g ((u, z.1), z.2)) s) :
    ∃ F' g' : (ℝ × E) × P → ℝ, IsSmoothAlongFibres F' univ ∧ Continuous g' ∧
      (∃ ε > 0, ∀ (s : ℝ) (z : E × P), s ≤ a + ε ∨ b - ε ≤ s ∨ z ∈ A →
        F' ((s, z.1), z.2) = F ((s, z.1), z.2) ∧ g' ((s, z.1), z.2) = g ((s, z.1), z.2)) ∧
      ∀ z ∈ Q, ∀ s ∈ Icc a b,
        IsValidAt (fun u ↦ F' ((u, z.1), z.2)) (fun u ↦ g' ((u, z.1), z.2)) s := by
  let f : ℝ × E × P → ℝ := fun q ↦ F ((q.1, q.2.1), q.2.2)
  let e : ℝ × E × P → ℝ := fun q ↦ g ((q.1, q.2.1), q.2.2)
  have hf : IsSmoothAlongFibres f univ := isSmoothAlongFibres_lines hF
  have he : Continuous e := hg.comp (by fun_prop)
  obtain ⟨ρ, hρ, hρab, hband⟩ := exists_band (continuousOn_univ.1 hf.continuousOn) hab hQ hends
  set m := a + 9 * ρ with hm
  -- a cut-off which is one where the family is not yet valid, and one telling the sign at `a`
  obtain ⟨σ, τ, hσs, hσA, hval, hτs, hτI, hτ⟩ :=
    exists_controls hf he hQ hA (fun z hz ↦ (hends z hz).1) hvalid
  -- the position of the sweep
  let c : E × P → ℝ := fun z ↦ m + smoothTransition (3 * σ z - 2) * (b - ρ - m)
  have hcs : ContDiff ℝ ∞ c := contDiff_const.add ((smoothTransition.contDiff.comp
    ((contDiff_const.mul hσs).sub contDiff_const)).mul contDiff_const)
  have hcI : ∀ z, c z ∈ Icc m (b - ρ) := fun z ↦ by
    have h₀ := smoothTransition.nonneg (3 * σ z - 2)
    have h₁ := smoothTransition.le_one (3 * σ z - 2)
    constructor <;> simp only [c] <;> nlinarith
  have hc₁ : ∀ z, σ z = 1 → c z = b - ρ := fun z h ↦ by norm_num [c, h]
  have hc₀ : ∀ z, σ z ≤ 2 / 3 → c z = m := fun z h ↦ by
    simp [c, smoothTransition.zero_of_nonpos (show 3 * σ z - 2 ≤ 0 by linarith)]
  obtain ⟨δ, M, T, L, w, hδ, hws, hsweep⟩ :=
    exists_isValidAt_prepared_swept hf he hσs hτs hρ hρab hQ hband hτ hval hcs hcI hc₁
  let F₂ := sweptFun (preparedFun f m ρ (stageFun σ τ)) m ρ δ M T c w
  let g₂ := sweptLabel (preparedLabel e m ρ (stageLabel σ τ)) m ρ δ L c
  have heq : ∀ z u, u ≤ m ∨ c z ≤ u → F₂ (u, z) = preparedFun f m ρ (stageFun σ τ) (u, z) ∧
      g₂ (u, z) = preparedLabel e m ρ (stageLabel σ τ) (u, z) :=
    fun z u hu ↦ swept_eq_self hρ hδ hu
  have hθ : ContDiff ℝ ∞ (stageFun σ τ) := hτs.mul ((contDiff_const.mul hσs).sub contDiff_const)
  have hκ : Continuous (bandCutoff m ρ) :=
    contDiff_gadgetCutoff.continuous.comp (by fun_prop)
  have ht : Continuous (stageLabel σ τ) :=
    hτs.continuous.mul (smoothTransition.continuous.comp (continuous_const.mul hσs.continuous))
  refine ⟨fun q ↦ F₂ (q.1.1, q.1.2, q.2), fun q ↦ g₂ (q.1.1, q.1.2, q.2),
    isSmoothAlongFibres_sweptFun hF hθ hcs hws _ ρ δ M T,
    (continuous_sweptLabel (by unfold preparedLabel; fun_prop) hcs.continuous).comp (by fun_prop),
    ⟨ρ, hρ, fun s z h ↦ ?_⟩, fun z hz s hs ↦ ?_⟩
  · obtain ⟨e₁, e₂⟩ := heq z s (by
      rcases h with h | h | h
      · exact .inl (by linarith)
      · exact .inr ((hcI z).2.trans h)
      · exact (le_total s m).imp id ((hc₀ z (by rw [hσA h]; norm_num)).trans_le ·))
    obtain ⟨e₃, e₄⟩ := prepared_eq_self (f := f) (e := e) (σ := σ) (m := m) (s := s) hρ
      (hτI z).1 (by
      rcases h with h | h | h
      · exact .inl (le_trans (by linarith) (neg_le_abs _))
      · exact .inl (le_trans (by linarith) (le_abs_self _))
      · exact .inr (hσA h))
    exact ⟨e₁.trans e₃, e₂.trans e₄⟩
  change IsValidAt (fun u ↦ F₂ (u, z)) (fun u ↦ g₂ (u, z)) s
  have hprep : IsValidAt (fun u ↦ f (u, z)) (fun u ↦ e (u, z)) s →
      IsValidAt (fun u ↦ preparedFun f m ρ (stageFun σ τ) (u, z))
        (fun u ↦ preparedLabel e m ρ (stageLabel σ τ) (u, z)) s :=
    isValidAt_preparedFun hρ (contDiff_infty.1 (hf.contDiff_fibre z) 2) (hband z hz).1 (hτ z hz)
  rcases le_or_gt (2 / 3) (σ z) with hσ | hσ
  · rcases le_or_gt (a + 8 * ρ) s with hsm | hsm
    · exact hsweep z hz hσ s ⟨hsm, hs.2⟩
    · refine (hprep (isValidAt_of_ne_zero (right_ne_zero_of_mul
        ((hband z hz).1 s ⟨hs.1, by linarith⟩).ne'))).congr ?_ (heq z s (.inl (by linarith))).2
      exact (gt_mem_nhds (show s < m by linarith)).mono fun u hu ↦ (heq z u (.inl hu.le)).1
  · have hall : ∀ u, u ≤ m ∨ c z ≤ u := fun u ↦
      (le_total u m).imp id ((hc₀ z hσ.le).trans_le ·)
    exact (hprep (hval z hz (by linarith) s hs)).congr
      (.of_eq (funext fun u ↦ (heq z u (hall u)).1)) (heq z s (hall s)).2

end CobordismGeneral.Engine
