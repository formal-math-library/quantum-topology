/-
Continuous paths of framings transport orientations to orientations.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation

/-!
# Varying borders

Along a norm continuous path of realised Fredholm maps a continuous path of framings, of fixed
numbers of unknowns and equations, carries the orientation of the first to that of the last: its
transported sign is one.

## Main results

* `FloerAnalysis.Orientation.Realisation.relSign_eq_of_varying`: the relative sign to a fixed
  framing is constant.
* `FloerAnalysis.Orientation.Realisation.transportSign_of_varying`: the transported sign is one.
-/

open Set SingularInstanton
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

namespace Realisation

variable (R : Realisation U0 T0 Q0 W E) {Dt : ℝ → U → T} {Lt : ℝ → W →L[ℝ] E} {m n : ℕ}
  {ψ : ℝ → Fin m → T} {Q : ℝ → U → Fin n → ℝ} {M : ℝ → Matrix (Fin n) (Fin m) ℝ}
  {eψ : ℝ → Fin m → E} {ℓ : ℝ → Fin n → W →L[ℝ] ℝ}

/-- The relative sign of a continuous path of framings to a fixed framing is constant. -/
theorem relSign_eq_of_varying {a b : ℝ} (hR : ∀ τ ∈ Icc a b, R.Realises (Dt τ) (Lt τ))
    (hL : ∀ τ ∈ Icc a b, IsFredholm (Lt τ)) (hc : ContinuousOn Lt (Icc a b))
    (hfr : ∀ τ ∈ Icc a b,
      Border.IsFraming (⟨m, n, ψ τ, Q τ, M τ⟩ : Border U T) (Dt τ) U0 T0 Q0)
    (heψ : ∀ τ ∈ Icc a b, ∀ j (h : ψ τ j ∈ T0), eψ τ j = R.tgt ⟨ψ τ j, h⟩)
    (hψc : ContinuousOn eψ (Icc a b))
    (hℓ : ∀ τ ∈ Icc a b, ∀ i, ∀ u : U0, Q τ u i = ℓ τ i (R.emb u))
    (hℓc : ContinuousOn ℓ (Icc a b)) (hMc : ContinuousOn M (Icc a b)) {g : Border U T}
    (hg : ∀ τ ∈ Icc a b, g.IsFraming (Dt τ) U0 T0 Q0) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    relSign (Dt s) (U0 : Set U) T0 Q0 (⟨m, n, ψ s, Q s, M s⟩ : Border U T) g =
      relSign (Dt t) (U0 : Set U) T0 Q0 (⟨m, n, ψ t, Q t, M t⟩ : Border U T) g := by
  let f : ℝ → Border U T := fun τ => ⟨m, n, ψ τ, Q τ, M τ⟩
  have hidx : n + g.m = g.n + m := (hfr s hs).index_eq (hR s hs).isLinearMap (hg s hs)
  set μ := m + g.m with hμ
  set ν := n + g.m with hν
  have hμg : μ = g.m + m := add_comm _ _
  have hνg : ν = g.n + m := hidx
  have hgU : ∀ τ ∈ Icc a b, Border.IsUniquelySolvable (Dt τ) U0 T0 (g.padψ μ) (g.padQ ν)
      (g.padM μ ν) := fun τ hτ => (hg τ hτ).isUniquelySolvable_pad m hμg hνg
  -- the padded fixed border, as a border of its own
  have hg' : ∀ τ ∈ Icc a b, Border.IsFraming
      (⟨μ, ν, g.padψ μ, g.padQ ν, g.padM μ ν⟩ : Border U T) (Dt τ) U0 T0
      (Q0 ∪ {fun _ => 0}) := fun τ hτ => by
    have H := hgU τ hτ
    refine ⟨H.mem, fun i => ?_, fun u hu v hv => H.isLinearMap.map_add ⟨u, hu⟩ ⟨v, hv⟩,
      fun c u hu => H.isLinearMap.map_smul c ⟨u, hu⟩, H.existsUnique⟩
    show (fun u => g.padQ ν u i) ∈ Q0 ∪ {fun _ => 0}
    unfold Border.padQ
    split
    · exact Or.inl ((hg τ hτ).2.1 _)
    · exact Or.inr rfl
  let R' : Realisation U0 T0 (Q0 ∪ {fun _ => 0}) W E :=
    { R with
      exists_form := fun q hq => by
        rcases hq with hq | hq
        · exact R.exists_form q hq
        · exact ⟨0, fun u => by rw [mem_singleton_iff.1 hq]; simp⟩
      forms_separate := fun u hu => R.forms_separate u fun q hq => hu q (Or.inl hq) }
  have hR' : ∀ τ ∈ Icc a b, R'.Realises (Dt τ) (Lt τ) := fun τ hτ =>
    ⟨(hR τ hτ).isLinearMap, (hR τ hτ).mapsTo, (hR τ hτ).comm, (hR τ hτ).regular⟩
  -- the forms of the padded borders
  obtain ⟨ℓg, hℓg⟩ := R'.exists_borderForms (hg' s hs).2.1
  let ℓf : ℝ → Fin ν → W →L[ℝ] ℝ := fun τ i => if h : (i : ℕ) < n then ℓ τ ⟨i, h⟩ else 0
  have hℓf : ∀ τ ∈ Icc a b, ∀ i, ∀ u : U0, (f τ).padQ ν u i = ℓf τ i (R.emb u) :=
    fun τ hτ i u => by
      show (if h : (i : ℕ) < n then Q τ u ⟨i, h⟩ else 0) = _
      simp only [ℓf]
      split
      · exact hℓ τ hτ _ u
      · simp
  have hℓfc : ContinuousOn ℓf (Icc a b) := continuousOn_pi.2 fun i => by
    by_cases h : (i : ℕ) < n
    · simpa [ℓf, h] using continuousOn_pi.1 hℓc ⟨i, h⟩
    · simpa [ℓf, h] using continuousOn_const
  have hMf : ContinuousOn (fun τ => (f τ).padM μ ν) (Icc a b) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    show ContinuousOn (fun τ => if hi : (i : ℕ) < n then if hj : (j : ℕ) < m then
        M τ ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if m ≤ (j : ℕ) ∧ (i : ℕ) - n = (j : ℕ) - m then (1 : ℝ) else 0) (Icc a b)
    by_cases hi : (i : ℕ) < n
    · by_cases hj : (j : ℕ) < m
      · simpa [hi, hj] using continuousOn_pi.1 (continuousOn_pi.1 hMc ⟨i, hi⟩) ⟨j, hj⟩
      · simpa [hi, hj] using continuousOn_const
    · simpa [hi] using continuousOn_const
  -- the right-hand sides of the comparison
  let rhs : ℝ → Fin μ ⊕ Fin ν → T × (Fin ν → ℝ) := fun τ =>
    Sum.elim (fun j => ((f τ).padψ μ j - g.padψ μ j, (0 : Fin ν → ℝ)))
      (fun i => ((0 : T), Pi.single i (1 : ℝ)))
  have hrhs : ∀ k, ∀ τ ∈ Icc a b, (rhs τ k).1 ∈ T0 := fun k τ hτ => by
    rcases k with j | i
    · exact T0.sub_mem ((hfr τ hτ).padψ_mem T0.zero_mem μ j) ((hgU τ hτ).mem j)
    · exact T0.zero_mem
  have hsol : ∀ k, ∃ x : ℝ → W × (Fin μ → ℝ), ContinuousOn x (Icc a b) ∧ ∀ τ ∈ Icc a b, ∃ u : U0,
      R.emb u = (x τ).1 ∧ Border.solve (Dt τ) U0 (g.padψ μ) (g.padQ ν) (g.padM μ ν) (rhs τ k) =
        ((u : U), (x τ).2) := by
    intro k
    classical
    let eF : ℝ → E := fun τ => if h : (rhs τ k).1 ∈ T0 then R.tgt ⟨_, h⟩ else 0
    refine R'.exists_continuousOn_solution (g := ⟨μ, ν, g.padψ μ, g.padQ ν, g.padM μ ν⟩) hR' hL hc
      hg' (f := fun τ => (rhs τ k).1) (hrhs k) (eF := eF)
      (fun τ hτ => dif_pos (hrhs k τ hτ)) ?_ (y := fun τ => (rhs τ k).2) ?_
    · rcases k with j | i
      · have hgj : g.padψ μ j ∈ T0 := (hgU s hs).mem j
        by_cases hj : (j : ℕ) < m
        · refine ((continuousOn_pi.1 hψc ⟨j, hj⟩).sub
            (continuousOn_const (c := R.tgt ⟨_, hgj⟩))).congr fun τ hτ => ?_
          have hj' : ψ τ ⟨j, hj⟩ ∈ T0 := (hfr τ hτ).1 ⟨j, hj⟩
          have e : (⟨_, hrhs (Sum.inl j) τ hτ⟩ : T0) = ⟨_, hj'⟩ - ⟨_, hgj⟩ :=
            Subtype.ext (congrArg (· - g.padψ μ j) (dif_pos hj :))
          simp only [eF, dif_pos (hrhs (Sum.inl j) τ hτ), Pi.sub_apply]
          rw [e, map_sub, heψ τ hτ _ hj']
        · refine (continuousOn_const (c := -R.tgt ⟨_, hgj⟩)).congr fun τ hτ => ?_
          have e : (⟨_, hrhs (Sum.inl j) τ hτ⟩ : T0) = -⟨_, hgj⟩ :=
            Subtype.ext (by
              show (f τ).padψ μ j - g.padψ μ j = -g.padψ μ j
              rw [show (f τ).padψ μ j = 0 from dif_neg hj, zero_sub])
          simp only [eF, dif_pos (hrhs (Sum.inl j) τ hτ)]
          rw [e, map_neg]
      · exact (continuousOn_const (c := R.tgt ⟨0, T0.zero_mem⟩)).congr fun τ hτ =>
          dif_pos T0.zero_mem
    · rcases k with j | i <;> exact continuousOn_const
  choose x hx hux using hsol
  let A : ℝ → Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ := fun τ => Matrix.of fun l k =>
    (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k +
      Sum.elim (x k τ).2 ((fun i => (ℓf τ i - ℓg i) (x k τ).1) +
        ((f τ).padM μ ν - g.padM μ ν).mulVec (x k τ).2) l
  have hA : ∀ τ ∈ Icc a b, Border.compMatrix (Dt τ) (U0 : Set U) ((f τ).padψ μ) (g.padψ μ)
      ((f τ).padQ ν) (g.padQ ν) ((f τ).padM μ ν) (g.padM μ ν) = A τ := by
    intro τ hτ
    ext l k
    obtain ⟨u, hu, hs'⟩ := hux k τ hτ
    simp only [Border.compMatrix, Matrix.of_apply, A]
    rw [show Border.solve (Dt τ) (U0 : Set U) (g.padψ μ) (g.padQ ν) (g.padM μ ν)
      (Sum.elim (fun j => ((f τ).padψ μ j - g.padψ μ j, (0 : Fin ν → ℝ)))
        (fun i => ((0 : T), Pi.single i (1 : ℝ))) k) = _ from hs']
    congr 2
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, sub_apply]
    rw [hℓf τ hτ l u, show g.padQ ν u l = ℓg l (R.emb u) from hℓg l u, hu]
  have hAc : ContinuousOn (fun τ => (A τ).det) (Icc a b) := by
    refine Continuous.comp_continuousOn (g := Matrix.det) (continuous_id.matrix_det) ?_
    refine continuousOn_pi.2 fun l => continuousOn_pi.2 fun k => continuousOn_const.add ?_
    rcases l with j | i
    · exact continuousOn_pi.1 (hx k).snd j
    · simp only [Sum.elim_inr, Pi.add_apply]
      refine (((continuousOn_pi.1 hℓfc i).sub continuousOn_const).clm_apply (hx k).fst).add ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
      exact continuousOn_finsetSum _ fun j _ =>
        ((continuousOn_pi.1 (continuousOn_pi.1 hMf i) j).sub continuousOn_const).mul
          (continuousOn_pi.1 (hx k).snd j)
  have hval : ∀ τ ∈ Icc a b, relSign (Dt τ) (U0 : Set U) T0 Q0 (f τ) g =
      (SignType.sign (A τ).det : ℤ) ∧ (A τ).det ≠ 0 := by
    intro τ hτ
    rw [← hA τ hτ]
    exact ⟨relSign_eq (hR τ hτ).isLinearMap (hfr τ hτ) (hg τ hτ) (a := g.m) (b := m) rfl rfl
        hμg hνg,
      Border.IsUniquelySolvable.det_compMatrix_ne_zero (hR τ hτ).isLinearMap
        ((hfr τ hτ).isUniquelySolvable_pad g.m rfl rfl) (hgU τ hτ)⟩
  show relSign (Dt s) (U0 : Set U) T0 Q0 (f s) g = relSign (Dt t) (U0 : Set U) T0 Q0 (f t) g
  rw [(hval s hs).1, (hval t ht).1]
  have hsgn : ContinuousOn (fun τ => SignType.sign (A τ).det) (Icc a b) := fun τ hτ =>
    ContinuousAt.comp_continuousWithinAt (g := fun a : ℝ => SignType.sign a)
      (f := fun τ => (A τ).det) (continuousAt_sign_of_ne_zero (hval τ hτ).2) (hAc τ hτ)
  exact congrArg (fun z : SignType => (z : ℤ)) (isPreconnected_Icc.constant hsgn hs ht)

/-- **Varying borders.**  A continuous path of framings transports with the sign one. -/
theorem transportSign_of_varying (hR : ∀ τ ∈ Icc (0 : ℝ) 1, R.Realises (Dt τ) (Lt τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (Lt τ)) (hc : ContinuousOn Lt (Icc 0 1))
    (hfr : ∀ τ ∈ Icc (0 : ℝ) 1,
      Border.IsFraming (⟨m, n, ψ τ, Q τ, M τ⟩ : Border U T) (Dt τ) U0 T0 Q0)
    (heψ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j (h : ψ τ j ∈ T0), eψ τ j = R.tgt ⟨ψ τ j, h⟩)
    (hψc : ContinuousOn eψ (Icc 0 1))
    (hℓ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u : U0, Q τ u i = ℓ τ i (R.emb u))
    (hℓc : ContinuousOn ℓ (Icc 0 1)) (hMc : ContinuousOn M (Icc 0 1)) :
    TransportSign Dt (U0 : Set U) T0 Q0 (⟨m, n, ψ 0, Q 0, M 0⟩ : Border U T)
      ⟨m, n, ψ 1, Q 1, M 1⟩ 1 := by
  let f : ℝ → Border U T := fun τ => ⟨m, n, ψ τ, Q τ, M τ⟩
  obtain ⟨s, hs⟩ := R.exists_transportSign hR hL hc (f 0) (f 1)
  suffices s = 1 by rwa [this] at hs
  obtain ⟨-, N, r, g, h0, h1, hm, hg, -, rfl⟩ := hs
  have hr : ∀ i, r i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨h0 ▸ hm.monotone (Fin.zero_le i), h1 ▸ hm.monotone (Fin.le_last i)⟩
  have hsub : ∀ i : Fin (N + 1), Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 := fun i =>
    Icc_subset_Icc (hr _).1 (hr _).2
  have hm' : ∀ i : Fin (N + 1), r i.castSucc ≤ r i.succ := fun i =>
    hm.monotone (Fin.castSucc_le_succ i)
  -- the constant relative sign on each part
  let c : Fin (N + 1) → ℤ := fun i =>
    relSign (Dt (r i.castSucc)) (U0 : Set U) T0 Q0 (f (r i.castSucc)) (g i)
  have hcv : ∀ i, ∀ τ ∈ Icc (r i.castSucc) (r i.succ),
      relSign (Dt τ) (U0 : Set U) T0 Q0 (f τ) (g i) = c i := fun i τ hτ =>
    R.relSign_eq_of_varying (fun σ hσ => hR σ (hsub i hσ)) (fun σ hσ => hL σ (hsub i hσ))
      (hc.mono (hsub i)) (fun σ hσ => hfr σ (hsub i hσ)) (fun σ hσ => heψ σ (hsub i hσ))
      (hψc.mono (hsub i)) (fun σ hσ => hℓ σ (hsub i hσ)) (hℓc.mono (hsub i))
      (hMc.mono (hsub i)) (hg i) hτ ⟨le_rfl, hm' i⟩
  have hunit : ∀ i, c i * c i = 1 := fun i => by
    have h := relSign_trans (hR _ (hsub i ⟨le_rfl, hm' i⟩)).isLinearMap
      (hfr _ (hsub i ⟨le_rfl, hm' i⟩)) (hg i _ ⟨le_rfl, hm' i⟩)
      (hfr _ (hsub i ⟨le_rfl, hm' i⟩))
    rw [relSign_comm (T0 := T0) (Q0 := Q0) (hR _ (hsub i ⟨le_rfl, hm' i⟩)).isLinearMap
        (f := g i) (g := f (r i.castSucc)),
      relSign_self (hfr _ (hsub i ⟨le_rfl, hm' i⟩)) U0.zero_mem T0.zero_mem
        (hR _ (hsub i ⟨le_rfl, hm' i⟩)).isLinearMap.map_zero] at h
    exact h
  have hnode : ∀ i : Fin N, relSign (Dt (r i.succ.castSucc)) (U0 : Set U) T0 Q0 (g i.castSucc)
      (g i.succ) = c i.castSucc * c i.succ := by
    intro i
    have a := (⟨hm' i.castSucc, le_of_eq rfl⟩ :
      r i.succ.castSucc ∈ Icc (r i.castSucc.castSucc) (r i.castSucc.succ))
    have b := (⟨le_rfl, hm' i.succ⟩ : r i.succ.castSucc ∈ Icc (r i.succ.castSucc) (r i.succ.succ))
    have hlin := (hR _ (hr i.succ.castSucc)).isLinearMap
    rw [← relSign_trans hlin (hg _ _ a) (hfr _ (hr _)) (hg _ _ b),
      relSign_comm (T0 := T0) (Q0 := Q0) hlin (f := g i.castSucc) (g := f _), hcv _ _ a, hcv _ _ b]
  have h00 : (0 : ℝ) ∈ Icc (r (Fin.castSucc 0)) (r (Fin.succ (0 : Fin (N + 1)))) :=
    ⟨by simp [h0], (hr _).1⟩
  have h11 : (1 : ℝ) ∈ Icc (r (Fin.last N).castSucc) (r (Fin.last N).succ) :=
    ⟨(hr _).2, by rw [Fin.succ_last, h1]⟩
  rw [hcv 0 0 h00, relSign_comm (T0 := T0) (Q0 := Q0)
    (hR 1 (right_mem_Icc.2 zero_le_one)).isLinearMap (f := g (Fin.last N)) (g := f 1), hcv _ 1 h11, Finset.prod_congr rfl fun i _ => hnode i,
    Finset.prod_mul_distrib]
  have e := Fin.prod_univ_succ c
  have e' := Fin.prod_univ_castSucc c
  calc c 0 * ((∏ i : Fin N, c i.castSucc) * ∏ i : Fin N, c i.succ) * c (Fin.last N)
      = (c 0 * ∏ i : Fin N, c i.succ) * ((∏ i : Fin N, c i.castSucc) * c (Fin.last N)) := by ring
    _ = 1 := by
      rw [← e, ← e', ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => hunit i

end Realisation

end FloerAnalysis.Orientation
