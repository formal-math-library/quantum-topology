/-
Meetings of a stabilised pair joined to the trivial one.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.HandlePath
import Canon.InstantonFloer.Closed.Proofs.Casson.NullFill
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.GridLift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LocalSection
import Canon.Other.Proofs.Lemmas.Manifold.Casson.QuaternionExample
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change.WordAutomorphism

/-!
# Paths of meetings

A meeting of the two handlebodies after twists becomes, with two more handles, a meeting that is
joined to the trivial one by a path of meetings for varying times of more twists: the handles are
turned onto two axes, the rectangle spanned by the paths of the generators to `1` and the twists
is filled by irreducible tuples and lifted to times of twists, and the handles are turned back.

## Main statements

* `FarTopology.InstantonClosed.Casson.exists_meetingPath`
-/

noncomputable section

open Set Canon Canon.CassonHeegaard SU2Rep
open scoped ContDiff Topology

namespace FarTopology.InstantonClosed.Casson

variable {g N M : ℕ}

/-- Times concatenated depend continuously on the parts. -/
theorem continuousOn_append {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → Fin N → ℝ}
    {h : X → Fin M → ℝ} (hf : ContinuousOn f S) (hh : ContinuousOn h S) :
    ContinuousOn (fun x => Fin.append (f x) (h x)) S :=
  continuousOn_pi.2 (Fin.addCases (fun i => by simpa using continuousOn_pi.1 hf i)
    fun i => by simpa using continuousOn_pi.1 hh i)

/-- A tuple is joined to the trivial one by a smooth path. -/
theorem exists_tuplePath (a : SUTwoTuple (Fin g)) :
    ∃ c : ℝ → SUTwoTuple (Fin g), Continuous c ∧ ContDiff ℝ 1 (fun t => entries (c t)) ∧
      c 0 = a ∧ c 1 = 1 := by
  choose k θ hk using fun i => exists_axisRotation_eq (a i)
  refine ⟨fun t i => axisRotation (k i) ((1 - t) * θ i), continuous_pi fun i =>
    (continuous_axisRotation (k i)).comp (by fun_prop), ?_, funext fun i => by simp [hk],
    funext fun i => by simp⟩
  exact contDiff_pi.2 fun i => contDiff_pi.2 fun r => contDiff_pi.2 fun l =>
    (contDiff_axisRotation (k i) r l).comp ((contDiff_const.sub contDiff_id).mul contDiff_const)

/-- The generators of the stabilised handlebodies: old ones beside rotations of angle `α`. -/
def padGenerators (a : SUTwoTuple (Fin g)) (α : ℝ) : SUTwoTuple (Fin (g + 1 + 1)) :=
  Fin.snoc (α := fun _ => SUTwoGroup)
    (Fin.snoc (α := fun _ => SUTwoGroup) a (axisRotation (handleAxis 0) α))
    (axisRotation (handleAxis 1) α)

/-- The generators depend continuously on the old ones and the angle. -/
theorem continuousOn_padGenerators {X : Type*} [TopologicalSpace X] {S : Set X}
    {a : X → SUTwoTuple (Fin g)} {α : X → ℝ} (ha : ContinuousOn a S) (hα : ContinuousOn α S) :
    ContinuousOn (fun x => padGenerators (a x) (α x)) S := by
  refine continuousOn_pi.2 fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa [padGenerators] using (continuous_axisRotation _).comp_continuousOn' hα
  | cast i =>
    induction i using Fin.lastCases with
    | last => simpa [padGenerators] using (continuous_axisRotation _).comp_continuousOn' hα
    | cast i => simpa [padGenerators] using continuousOn_pi.1 ha i

/-- The trivial generators. -/
theorem padGenerators_one_zero : padGenerators (1 : SUTwoTuple (Fin g)) 0 = 1 := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [padGenerators]
  | cast i => induction i using Fin.lastCases <;> simp [padGenerators]

/-- The sine quotient of an angle in a quarter turn is positive. -/
theorem sinc_quarterTurn_ne_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sinc (t * (Real.pi / 2)) ≠ 0 := by
  rcases ht.1.eq_or_lt with rfl | hpos
  · simp
  · have hs : 0 < Real.sin (t * (Real.pi / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos, ht.2])
    rw [Real.sinc_of_ne_zero (by positivity)]
    positivity

/-- The times of the handle twists are continuous on a quarter turn. -/
theorem continuousOn_handleTimes :
    ContinuousOn (fun t : ℝ => handleTimes (t * (Real.pi / 2))) (Icc 0 1) := by
  have h : ContinuousOn (fun t : ℝ => (Real.sinc (t * (Real.pi / 2)))⁻¹) (Icc 0 1) :=
    (Real.continuous_sinc.comp (by fun_prop)).continuousOn.inv₀
      fun t ht => sinc_quarterTurn_ne_zero ht
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i <;> simp [handleTimes] <;> first | exact h | exact h.neg

/-- **Every meeting after twists is joined to the trivial one** through meetings of the twice
stabilised pair, given fillings. -/
theorem exists_meetingPath
    {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)} (hp : IsSplittingPair wU wV)
    (T : Fin N → TwistCurve g) (s : Fin N → ℝ) {a b : SUTwoTuple (Fin g)}
    (h : layerWord T s (restriction wU a) = restriction wV b) :
    ∃ (M : ℕ) (T' : Fin M → TwistCurve (g + 1 + 1)) (A B : ℝ → SUTwoTuple (Fin (g + 1 + 1)))
      (u : ℝ → Fin (N + M) → ℝ),
      Continuous A ∧ Continuous B ∧ Continuous u ∧
      A 0 = Fin.snoc (α := fun _ => SUTwoGroup) (Fin.snoc (α := fun _ => SUTwoGroup) a 1) 1 ∧
      B 0 = Fin.snoc (α := fun _ => SUTwoGroup) (Fin.snoc (α := fun _ => SUTwoGroup) b 1) 1 ∧
      u 0 = Fin.append s 0 ∧ A 1 = 1 ∧ B 1 = 1 ∧ u 1 = 0 ∧
      ∀ t, layerWord (Fin.append (fun i => (T i).stabilise.stabilise) T') (u t)
          (restriction (stabiliseLeft (stabiliseLeft wU)) (A t)) =
        restriction (stabiliseRight (stabiliseRight wV)) (B t) := by
  -- the boundary of the rectangle
  obtain ⟨ca, hca, hca', ha0, ha1⟩ := exists_tuplePath a
  obtain ⟨cb, hcb, hcb', hb0, hb1⟩ := exists_tuplePath b
  obtain ⟨WU, hWU, hWU'⟩ := exists_contDiff_wordMap wU
  obtain ⟨WV, hWV, hWV'⟩ := exists_contDiff_wordMap wV
  obtain ⟨F, hF, hF'⟩ := exists_layerWord_extension T
  set clamp : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) with hclamp
  have hclamp0 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → clamp t = t := fun ht => by
    simp [hclamp, projIcc_of_mem _ ht]
  let P : ℝ → SUTwoTuple (Fin 2 × Fin 2) := fun τ => handlePath (Real.pi / 2) (clamp τ)
  have hPc : Continuous P := by
    have hc : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
    refine continuous_pi fun ⟨i, l⟩ => ?_
    fin_cases l <;> simp [P, handlePath] <;>
      exact (continuous_axisRotation _).comp (by fun_prop)
  have hlift : ∀ w : FreeGroup (Fin g), FreeGroup.lift (1 : SUTwoTuple (Fin g)) w = 1 :=
    fun w => DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift (1 : SUTwoTuple (Fin g))) 1
      fun i => by simp) w
  obtain ⟨Γ, hΓc, hΓ, hΓt, hΓτ⟩ := exists_irreducibleFill (fun t => restriction wU (ca t))
    (fun t => restriction wV (cb t)) (fun τ => layerWord T (τ • s) (restriction wU a)) P
    (by
      have : (fun t => entries (restriction wU (ca t))) = fun t => WU (entries (ca t)) :=
        funext fun t => (hWU' _).symm
      rw [this]; exact (hWU.of_le (by simp)).comp hca')
    (by
      have : (fun t => entries (restriction wV (cb t))) = fun t => WV (entries (cb t)) :=
        funext fun t => (hWV' _).symm
      rw [this]; exact (hWV.of_le (by simp)).comp hcb')
    (by
      simp only [← hF']
      exact (hF.of_le (by simp)).comp
        ((contDiff_id.smul contDiff_const).prodMk contDiff_const))
    (fun t => relatorValue_restriction hp.relator_left _)
    (fun t => relatorValue_restriction hp.relator_right _)
    (fun τ => by
      rw [← relator_eq_relatorValue, relator_layerWord, relator_eq_relatorValue]
      exact relatorValue_restriction hp.relator_left _)
    (by simp [ha0, layerWord_zero]) (by simp [hb0, h])
    (by simp only [ha1]; funext j; simp [restriction, hlift])
    (by simp only [hb1]; funext j; simp [restriction, hlift])
    hPc (fun τ => relatorValue_handlePath _ _)
    (fun τ => isIrreducibleTuple_handlePath (projIcc (0 : ℝ) 1 zero_le_one τ).2)
    (by simp [P, hclamp, handlePath])
  -- the lift of the rectangle
  set old : Fin N → TwistCurve (g + 1 + 1) := fun i => (T i).stabilise.stabilise
  have hsinc : Real.sinc (Real.pi / 2) ≠ 0 := by
    simpa using sinc_quarterTurn_ne_zero (t := 1) (by simp)
  have hcomb : ∀ (σ : Fin N → ℝ) (α τ : ℝ) (x : SUTwoTuple (Fin g × Fin 2)),
      Real.sinc α ≠ 0 → layerWord (Fin.append old (handleTwists g))
        (Fin.append σ (τ • handleTimes α)) (padTwo x (handlePath α 0)) =
          padTwo (layerWord T σ x) (handlePath α τ) := fun σ α τ x hα => by
    rw [layerWord_append, layerWord_stabilise_padTwo, layerWord_handleTwists hα]
  have hsmul : ∀ (τ : ℝ) (σ : Fin N → ℝ) (δ : Fin 4 → ℝ),
      τ • Fin.append σ δ = Fin.append (τ • σ) (τ • δ) := fun τ σ δ => by
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  obtain ⟨n, T'', c, v, φ, hc, hv, hφ, hφI, hφ0, hφ1, hv0, hv1, hlifted⟩ :=
    exists_gridLift_of_sections hΓc
      (fun z hz => (relator_eq_relatorValue _).trans (hΓ z hz).1)
      (fun z hz => by
        obtain ⟨n', T₁, c₁, W, u₁, h1, h2, h3, h4, h5⟩ := exists_localSection (Γ z)
          ((relator_eq_relatorValue _).trans (hΓ z hz).1)
          ((Canon.CassonHeegaard.isIrreducibleTuple_iff _).1 (hΓ z hz).2)
        exact ⟨W, h2, h3, n', T₁, c₁, u₁, h1, h4, h5⟩)
      (Fin.append old (handleTwists g)) (Fin.append s (handleTimes (Real.pi / 2)))
      (Fin.append 0 (handleTimes (Real.pi / 2)))
      (fun τ hτ => by
        rw [(hΓτ τ hτ).1, (hΓτ 0 (by simp)).1, hsmul]
        simp only [zero_smul, layerWord_zero, P, hclamp0 (show (0 : ℝ) ∈ Icc 0 1 by simp),
          hclamp0 hτ]
        rw [hcomb _ _ _ _ hsinc])
      (fun τ hτ => by
        rw [(hΓτ τ hτ).2, (hΓτ 0 (by simp)).2, hsmul]
        simp only [smul_zero, P, hclamp0 (show (0 : ℝ) ∈ Icc 0 1 by simp), hclamp0 hτ]
        rw [hcomb _ _ _ _ hsinc, layerWord_zero])
  -- the meetings
  let S : Set (SUTwoTuple (Fin (g + 1 + 1)) × SUTwoTuple (Fin (g + 1 + 1)) ×
      (Fin (N + (4 + n)) → ℝ)) :=
    {z | layerWord (Fin.append old (Fin.append (handleTwists g) T'')) z.2.2
      (restriction (stabiliseLeft (stabiliseLeft wU)) z.1) =
        restriction (stabiliseRight (stabiliseRight wV)) z.2.1}
  have hmem : ∀ {a' b' : SUTwoTuple (Fin g)} {α : ℝ} {σ : Fin N → ℝ} {δ : Fin 4 → ℝ}
      {e : Fin n → ℝ} (_ : layerWord T'' e (layerWord (Fin.append old (handleTwists g))
        (Fin.append σ δ) (padTwo (restriction wU a') (handlePath α 0))) =
          padTwo (restriction wV b') (handlePath α 1)) (_ : Real.sinc α ≠ 0),
      (padGenerators a' α, padGenerators b' α, Fin.append σ (Fin.append δ e)) ∈ S := by
    intro a' b' α σ δ e he hα
    have hl : (fun j : Fin 2 × Fin 2 => ![![axisRotation (handleAxis 0) α, 1],
        ![axisRotation (handleAxis 1) α, 1]] j.1 j.2) = handlePath α 0 := by
      funext ⟨i, l⟩; fin_cases i <;> fin_cases l <;> simp [handlePath]
    have hr : (fun j : Fin 2 × Fin 2 => ![![1, axisRotation (handleAxis 0) α],
        ![1, axisRotation (handleAxis 1) α]] j.1 j.2) = handlePath α 1 := by
      have hs : (Real.sinc α)⁻¹ * Real.sin α = α := by
        by_cases h0 : α = 0
        · simp [h0]
        · rw [Real.sinc_of_ne_zero h0] at hα ⊢
          have : Real.sin α ≠ 0 := fun h1 => hα (by simp [h1])
          field_simp
      funext ⟨i, l⟩; fin_cases i <;> fin_cases l <;> simp [handlePath, hs]
    show layerWord _ _ _ = _
    rw [padGenerators, padGenerators, restriction_stabiliseLeft_snoc,
      restriction_stabiliseRight_snoc, hl, hr, layerWord_append, layerWord_append]
    rwa [layerWord_append] at he
  have hT'' : ∀ (r : ℝ) y, layerWord T'' (r • c) y = y := hc
  have hid : ∀ y, layerWord T'' c y = y := fun y => by simpa using hT'' 1 y
  -- raising the handles
  have seg0 : JoinedIn S (padGenerators a 0, padGenerators b 0, Fin.append s (Fin.append 0 0))
      (padGenerators a 0, padGenerators b 0, Fin.append s (Fin.append (handleTimes 0) 0)) := by
    refine JoinedIn.ofLine (f := fun r : ℝ =>
      (padGenerators a 0, padGenerators b 0, Fin.append s (Fin.append (r • handleTimes 0) 0)))
      (continuousOn_const.prodMk (continuousOn_const.prodMk (continuousOn_append continuousOn_const
        (continuousOn_append (by fun_prop) continuousOn_const)))) (by simp) (by simp) ?_
    rintro _ ⟨r, -, rfl⟩
    refine hmem ?_ (by simp)
    rw [hcomb _ _ _ _ (by simp), h, layerWord_zero]
    congr 1
    funext j; obtain ⟨i, l⟩ := j; fin_cases l <;> simp [handlePath]
  have seg1 : JoinedIn S
      (padGenerators a 0, padGenerators b 0, Fin.append s (Fin.append (handleTimes 0) 0))
      (padGenerators a (Real.pi / 2), padGenerators b (Real.pi / 2),
        Fin.append s (Fin.append (handleTimes (Real.pi / 2)) c)) := by
    refine JoinedIn.ofLine (f := fun r : ℝ => (padGenerators a (r * (Real.pi / 2)),
      padGenerators b (r * (Real.pi / 2)),
      Fin.append s (Fin.append (handleTimes (r * (Real.pi / 2))) (r • c))))
      ((continuousOn_padGenerators continuousOn_const (by fun_prop)).prodMk
        ((continuousOn_padGenerators continuousOn_const (by fun_prop)).prodMk
          (continuousOn_append continuousOn_const
            (continuousOn_append continuousOn_handleTimes (by fun_prop))))) (by simp) (by simp) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hne := sinc_quarterTurn_ne_zero hr
    refine hmem ?_ hne
    have := hcomb s (r * (Real.pi / 2)) 1 (restriction wU a) hne
    rw [one_smul, h] at this
    rw [this, hT'']
  -- across the rectangle
  have seg2 : JoinedIn S
      (padGenerators a (Real.pi / 2), padGenerators b (Real.pi / 2),
        Fin.append s (Fin.append (handleTimes (Real.pi / 2)) c))
      (padGenerators 1 (Real.pi / 2), padGenerators 1 (Real.pi / 2),
        Fin.append 0 (Fin.append (handleTimes (Real.pi / 2)) c)) := by
    let v₁ : ℝ → Fin N → ℝ := fun t i => v t (Fin.castAdd n (Fin.castAdd 4 i))
    let v₂ : ℝ → Fin 4 → ℝ := fun t i => v t (Fin.castAdd n (Fin.natAdd N i))
    let v₃ : ℝ → Fin n → ℝ := fun t i => v t (Fin.natAdd (N + 4) i)
    have hv' : ∀ t, Fin.append (Fin.append (v₁ t) (v₂ t)) (v₃ t) = v t := fun t => by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [v₁, v₂]
      · simp [v₃]
    have hcv : ∀ {K : ℕ} (e : Fin K → Fin (N + 4 + n)),
        ContinuousOn (fun t i => v t (e i)) (Icc 0 1) := fun e =>
      continuousOn_pi.2 fun i => continuousOn_pi.1 hv (e i)
    refine JoinedIn.ofLine (f := fun t : ℝ => (padGenerators (ca (φ t)) (Real.pi / 2),
      padGenerators (cb (φ t)) (Real.pi / 2), Fin.append (v₁ t) (Fin.append (v₂ t) (v₃ t))))
      ((continuousOn_padGenerators (hca.comp hφ).continuousOn continuousOn_const).prodMk
        ((continuousOn_padGenerators (hcb.comp hφ).continuousOn continuousOn_const).prodMk
          (continuousOn_append (hcv _) (continuousOn_append (hcv _) (hcv _))))) ?_ ?_ ?_
    · simp [v₁, v₂, v₃, hv0, hφ0, ha0, hb0]
    · simp [v₁, v₂, v₃, hv1, hφ1, ha1, hb1, Pi.zero_def]
    · rintro _ ⟨t, ht, rfl⟩
      refine hmem ?_ hsinc
      have := hlifted t ht
      rw [← hv', (hΓt _ (hφI ht)).1, (hΓt _ (hφI ht)).2, layerWord_append] at this
      simpa [P, hclamp0] using this
  -- lowering the handles
  have seg3 : JoinedIn S
      (padGenerators 1 (Real.pi / 2), padGenerators 1 (Real.pi / 2),
        Fin.append 0 (Fin.append (handleTimes (Real.pi / 2)) c))
      (padGenerators 1 0, padGenerators 1 0, Fin.append 0 (Fin.append (handleTimes 0) 0)) := by
    refine (JoinedIn.ofLine (f := fun r : ℝ => (padGenerators 1 (r * (Real.pi / 2)),
      padGenerators 1 (r * (Real.pi / 2)),
      Fin.append 0 (Fin.append (handleTimes (r * (Real.pi / 2))) (r • c))))
      ((continuousOn_padGenerators continuousOn_const (by fun_prop)).prodMk
        ((continuousOn_padGenerators continuousOn_const (by fun_prop)).prodMk
          (continuousOn_append continuousOn_const
            (continuousOn_append continuousOn_handleTimes (by fun_prop))))) (by simp)
      (by simp) ?_).symm
    rintro _ ⟨r, hr, rfl⟩
    have hne := sinc_quarterTurn_ne_zero hr
    refine hmem ?_ hne
    have := hcomb 0 (r * (Real.pi / 2)) 1 (restriction wU 1) hne
    rw [one_smul, layerWord_zero] at this
    rw [this, hT'']
    congr 1
    funext j; simp [restriction, hlift]
  have seg4 : JoinedIn S
      (padGenerators 1 0, padGenerators 1 0, Fin.append 0 (Fin.append (handleTimes 0) 0))
      (padGenerators 1 0, padGenerators 1 0, 0) := by
    refine (JoinedIn.ofLine (f := fun r : ℝ => (padGenerators 1 0, padGenerators 1 0,
      r • Fin.append (0 : Fin N → ℝ) (Fin.append (handleTimes 0) (0 : Fin n → ℝ))))
      (by fun_prop) (by simp) (by simp) ?_).symm
    rintro _ ⟨r, -, rfl⟩
    show layerWord _ _ _ = _
    have h1 : ∀ w : Fin (g + 1 + 1) × Fin 2 → FreeGroup (Fin (g + 1 + 1)),
        restriction w 1 = 1 := fun w => funext fun j => DFunLike.congr_fun (FreeGroup.ext_hom
          (FreeGroup.lift (1 : SUTwoTuple (Fin (g + 1 + 1)))) 1 fun i => by simp) (w j)
    rw [padGenerators_one_zero, h1, h1, layerWord_one]
  have hj := (((seg0.trans seg1).trans seg2).trans seg3).trans seg4
  refine ⟨4 + n, Fin.append (handleTwists g) T'', fun t => (hj.somePath.extend t).1,
    fun t => (hj.somePath.extend t).2.1, fun t => (hj.somePath.extend t).2.2,
    hj.somePath.continuous_extend.fst, hj.somePath.continuous_extend.snd.fst,
    hj.somePath.continuous_extend.snd.snd, ?_, ?_, ?_, ?_, ?_, ?_,
    fun t => hj.somePath_mem (projIcc (0 : ℝ) 1 zero_le_one t)⟩
  · simp [padGenerators]
  · simp [padGenerators]
  · have h00 : Fin.append (0 : Fin 4 → ℝ) (0 : Fin n → ℝ) = 0 := by
      funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    simp [h00]
  · simp [padGenerators_one_zero]
  · simp [padGenerators_one_zero]
  · simp

end FarTopology.InstantonClosed.Casson

end
