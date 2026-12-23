/-
Complex framings along a path of complex linear operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TwoFramings
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying

/-!
# Complex framings along a path

Along a path of Fredholm operators that commute with complex structures, which may move, too, the
orientations given by complex framings correspond to each other.

## Main result

* `FloerAnalysis.Orientation.Realisation.transportSign_of_isComplexFraming`: the transported sign
  is one.
-/

open Filter Set SingularInstanton Topology
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace W] [CompleteSpace E] in
/-- The bordered extension depends continuously on the operator and the border. -/
private theorem continuousOn_bordered {S : Set ℝ} {m n : ℕ} {L : ℝ → W →L[ℝ] E}
    (hL : ContinuousOn L S) {e : ℝ → Fin m → E} (he : ContinuousOn e S)
    {ℓ : ℝ → Fin n → W →L[ℝ] ℝ} (hℓ : ContinuousOn ℓ S) (M : Matrix (Fin n) (Fin m) ℝ) :
    ContinuousOn (fun t => bordered (L t) (e t) (ℓ t) M) S := by
  have h1 : ContinuousOn (fun t => ∑ j, ((ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ W (Fin m → ℝ))).smulRight (e t j)) S :=
    continuousOn_finsetSum _ fun j _ =>
      (ContinuousLinearMap.smulRightL ℝ (W × (Fin m → ℝ)) E _).continuous.comp_continuousOn
        (continuousOn_pi.1 he j)
  have h2 : ContinuousOn (fun t => ContinuousLinearMap.pi (ℓ t)) S := by
    have h3 (t : ℝ) : ContinuousLinearMap.pi (ℓ t) =
        ∑ i, (ℓ t i).smulRight (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      ext w i
      simp [Pi.single_apply]
    simp only [h3]
    exact continuousOn_finsetSum _ fun i _ =>
      ((ContinuousLinearMap.smulRightL ℝ W (Fin n → ℝ)).flip _).continuous.comp_continuousOn
        (continuousOn_pi.1 hℓ i)
  have h3 := ((((ContinuousLinearMap.compL ℝ (W × (Fin m → ℝ)) W E).flip
    (ContinuousLinearMap.fst ℝ W (Fin m → ℝ))).continuous.comp_continuousOn hL).add h1).prodMk
      ((((ContinuousLinearMap.compL ℝ (W × (Fin m → ℝ)) W (Fin n → ℝ)).flip
        (ContinuousLinearMap.fst ℝ W (Fin m → ℝ))).continuous.comp_continuousOn h2).add
          (continuousOn_const (c := (LinearMap.toContinuousLinearMap M.mulVecLin).comp
            (ContinuousLinearMap.snd ℝ W (Fin m → ℝ)))))
  have h4 := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := W × (Fin m → ℝ)) (F := E)
    (G := Fin n → ℝ) ℝ).continuous.comp_continuousOn h3
  exact h4

/-- **Complex framings along a path.**  If the operators of a path commute with complex structures
that depend continuously on the time, the complex orientations of the first operator and of the last
one correspond to each other. -/
theorem transportSign_of_isComplexFraming (R : Realisation U0 T0 Q0 W E) {D : ℝ → U → T}
    {L : ℝ → W →L[ℝ] E} (hR : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t))
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L t)) (hc : ContinuousOn L (Icc 0 1)) {J : ℝ → U → U}
    {JT : ℝ → T → T} (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ U0,
      J t u ∈ U0 ∧ J t (J t u) = -u ∧ D t (J t u) = JT t (D t u))
    (hJT : ∀ t ∈ Icc (0 : ℝ) 1, ∃ K : T →ₗ[ℝ] T, (∀ f ∈ T0, JT t f = K f) ∧ ∀ f, K (K f) = -f)
    (hJc : ∀ f ∈ T0, ∃ e : ℝ → E, ContinuousOn e (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ h : JT t f ∈ T0, R.tgt ⟨_, h⟩ = e t)
    (hQc : ∀ q ∈ Q0, ∃ ℓ : ℝ → W →L[ℝ] ℝ, ContinuousOn ℓ (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (fun u => -q (J t u)) ∈ Q0 ∧ ∀ u : U0, -q (J t u) = ℓ t (R.emb u)) {f : ℝ → Border U T}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, (f t).IsComplexFraming (D t) (J t) (JT t) U0 T0 Q0) :
    TransportSign D (U0 : Set U) T0 Q0 (f 0) (f 1) 1 := by
  have hlin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (hR t ht).isLinearMap
  have hF {t : ℝ} {b : Border U T} (hb : b.IsComplexFraming (D t) (J t) (JT t) U0 T0 Q0) :
      b.IsFraming (D t) U0 T0 Q0 := by
    obtain ⟨-, -, -, -, -, -, -, h⟩ := hb
    exact h
  -- two complex framings have the same orientation
  have hone {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b c : Border U T}
      (hb : b.IsComplexFraming (D t) (J t) (JT t) U0 T0 Q0)
      (hc : c.IsComplexFraming (D t) (J t) (JT t) U0 T0 Q0) :
      relSign (D t) (U0 : Set U) T0 Q0 b c = 1 := by
    obtain ⟨K, hK, hK2⟩ := hJT t ht
    exact relSign_complexFramings (hlin t ht) (fun u hu => (hJ t ht u hu).1)
      hK (fun u hu => (hJ t ht u hu).2.2.trans (hK _ ((hR t ht).mapsTo ⟨u, hu⟩))) hK2 hb hc
      ((hF hb).index_eq (hlin t ht) (hF hc))
  have key (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) : ∃ S ∈ 𝓝[Icc (0 : ℝ) 1] t₀,
      FarTopology.InstantonClosed.IsContinuousFraming D U0 T0 Q0 S (f t₀) ∧
        ∀ t ∈ S, t ∈ Icc (0 : ℝ) 1 ∧ relSign (D t) (U0 : Set U) T0 Q0 (f t) (f t₀) = 1 := by
    obtain ⟨k, l, ψ, Q, M, hb, hQ, hfr, hψ⟩ := exists_eq_ofComplex (hf t₀ ht₀)
    -- the forms and vectors of the moved border
    have hq (i : Fin l) : (fun u => (Q u i).re) ∈ Q0 := by
      rw [hb] at hfr
      obtain ⟨p, hp, hp'⟩ : ∃ p : Fin (l * 2), p.divNat = i ∧ p.modNat = 0 :=
        ⟨finProdFinEquiv (i, (0 : Fin 2)),
          congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, (0 : Fin 2))),
          congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, (0 : Fin 2)))⟩
      have h1 := hfr.2.1 p
      change (fun u => if (p.modNat : ℕ) = 0 then (Q u p.divNat).re else _) ∈ Q0 at h1
      simpa only [hp, hp', Fin.val_zero, if_true] using h1
    choose ℓ₀ hℓ₀ using fun i => R.exists_form _ (hq i)
    choose ℓ₁ hℓ₁ hℓ using fun i => hQc _ (hq i)
    choose e₁ he₁ he using fun j => hJc _ (hψ j).1
    let b (t : ℝ) : Border U T :=
      .ofComplex (JT t) k l ψ (fun u i => ⟨(Q u i).re, -(Q (J t u) i).re⟩) M
    let ℓ (t : ℝ) (i : Fin (l * 2)) : W →L[ℝ] ℝ :=
      if (i.modNat : ℕ) = 0 then ℓ₀ i.divNat else ℓ₁ i.divNat t
    let e (t : ℝ) (j : Fin (k * 2)) : E :=
      if (j.modNat : ℕ) = 0 then R.tgt ⟨ψ j.divNat, (hψ _).1⟩ else e₁ j.divNat t
    have hℓc : ContinuousOn ℓ (Icc 0 1) := continuousOn_pi.2 fun i => by
      by_cases h : (i.modNat : ℕ) = 0
      · simpa only [ℓ, h, if_true] using continuousOn_const
      · simpa only [ℓ, h, if_false] using hℓ₁ i.divNat
    have hec : ContinuousOn e (Icc 0 1) := continuousOn_pi.2 fun j => by
      by_cases h : (j.modNat : ℕ) = 0
      · simpa only [e, h, if_true] using continuousOn_const
      · simpa only [e, h, if_false] using he₁ j.divNat
    have hbψ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j) :
        ∃ h : (b t).ψ j ∈ T0, R.tgt ⟨_, h⟩ = e t j := by
      by_cases h : (j.modNat : ℕ) = 0
      · have h1 : (b t).ψ j = ψ j.divNat := if_pos h
        exact ⟨h1 ▸ (hψ _).1, by simp only [h1, e, h, if_true]⟩
      · have h1 : (b t).ψ j = JT t (ψ j.divNat) := if_neg h
        obtain ⟨h2, h3⟩ := he j.divNat t ht
        exact ⟨h1 ▸ h2, by simp only [h1, e, h, if_false, h3]⟩
    have hbQ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i) :
        (fun u => (b t).Q u i) ∈ Q0 ∧ ∀ u : U0, (b t).Q u i = ℓ t i (R.emb u) := by
      by_cases h : (i.modNat : ℕ) = 0
      · have h1 (u : U) : (b t).Q u i = (Q u i.divNat).re := if_pos h
        simp only [h1, ℓ, h, if_true]
        exact ⟨hq _, hℓ₀ _⟩
      · have h1 (u : U) : (b t).Q u i = -(Q (J t u) i.divNat).re := if_neg h
        simp only [h1, ℓ, h, if_false]
        exact hℓ _ t ht
    -- it is a framing near the time
    have hbij (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (b t).IsFraming (D t) U0 T0 Q0 ↔
        Function.Bijective (bordered (L t) (e t) (ℓ t) (b t₀).M) := by
      choose h1 h2 using hbψ t ht
      rw [R.isFraming_iff (hR t ht) (hL t ht) (b t) h1 (fun i => (hbQ t ht i).1) (ℓ t)
        fun i => (hbQ t ht i).2]
      simp only [h2]
      rfl
    have h0 : Function.Bijective (bordered (L t₀) (e t₀) (ℓ t₀) (b t₀).M) := by
      rw [hb] at hfr
      have h1 := (R.isFraming_iff (hR t₀ ht₀) (hL t₀ ht₀) _ hfr.1 hfr.2.1 (ℓ t₀) fun i u => by
        rw [← (hbQ t₀ ht₀ i).2 u]
        change (if (i.modNat : ℕ) = 0 then (Q u i.divNat).re else (Q u i.divNat).im) =
          if (i.modNat : ℕ) = 0 then (Q u i.divNat).re else -(Q (J t₀ u) i.divNat).re
        rw [hQ u u.2]
        simp).1 hfr
      rwa [show (fun j => R.tgt ⟨_, hfr.1 j⟩) = e t₀ from
        funext fun j => (hbψ t₀ ht₀ j).choose_spec] at h1
    have h1 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀,
        Function.Bijective (bordered (L t) (e t) (ℓ t) (b t₀).M) := by
      have hopen := (ContinuousLinearEquiv.isOpen (𝕜 := ℝ)).mem_nhds
        ⟨ContinuousLinearEquiv.ofBijective (bordered (L t₀) (e t₀) (ℓ t₀) (b t₀).M)
          (LinearMap.ker_eq_bot.2 h0.1) (LinearMap.range_eq_top.2 h0.2),
          ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
      filter_upwards [(continuousOn_bordered hc hec hℓc (b t₀).M t₀ ht₀).eventually hopen] with t ht
      obtain ⟨v, hv⟩ := ht
      rw [show bordered (L t) (e t) (ℓ t) (b t₀).M = _ from hv.symm]
      exact v.bijective
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1
      (h1.and (R.eventually_isFraming hR hL hc ht₀ hfr))
    -- near the time its orientation is that of the given framing
    have hS : Icc (max 0 (t₀ - ε / 2)) (min 1 (t₀ + ε / 2)) =
        Icc (0 : ℝ) 1 ∩ Icc (t₀ - ε / 2) (t₀ + ε / 2) := Icc_inter_Icc.symm
    have hS1 : ∀ t ∈ Icc (max 0 (t₀ - ε / 2)) (min 1 (t₀ + ε / 2)), t ∈ Icc (0 : ℝ) 1 ∧
        (b t).IsFraming (D t) U0 T0 Q0 ∧ (f t₀).IsFraming (D t) U0 T0 Q0 := fun t ht => by
      rw [hS] at ht
      have h3 := h2 ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.2.1, ht.2.2], ht.1⟩
      exact ⟨ht.1, (hbij t ht.1).2 h3.1, h3.2⟩
    have hS0 : t₀ ∈ Icc (max 0 (t₀ - ε / 2)) (min 1 (t₀ + ε / 2)) :=
      hS ▸ ⟨ht₀, by linarith, by linarith⟩
    have hbc (t : ℝ) (ht : t ∈ Icc (max 0 (t₀ - ε / 2)) (min 1 (t₀ + ε / 2))) :
        (b t).IsComplexFraming (D t) (J t) (JT t) U0 T0 Q0 := by
      refine ⟨k, l, ψ, _, M, rfl, fun u hu i => ?_, (hS1 t ht).2.1⟩
      obtain ⟨h3, h4, -⟩ := hJ t (hS1 t ht).1 u hu
      have h5 : (Q (J t (J t u)) i).re = -(Q u i).re := by
        rw [h4]
        have h5 := hℓ₀ i (-⟨u, hu⟩)
        rw [map_neg, map_neg, ← hℓ₀ i] at h5
        exact h5
      apply Complex.ext <;> simp [h5]
    refine ⟨_, hS ▸ inter_mem_nhdsWithin _ (Icc_mem_nhds (by linarith) (by linarith)),
      ⟨fun t ht => (hS1 t ht).2.2, R.continuousOn_solve (fun t ht => hR t (hS1 t ht).1)
        (fun t ht => hL t (hS1 t ht).1) (hc.mono fun t ht => (hS1 t ht).1)
        fun t ht => (hS1 t ht).2.2⟩, fun t ht => ⟨(hS1 t ht).1, ?_⟩⟩
    have h3 := hf t (hS1 t ht).1
    rw [← relSign_trans (hlin t (hS1 t ht).1) (hF h3) (hS1 t ht).2.1 (hS1 t ht).2.2,
      hone (hS1 t ht).1 h3 (hbc t ht), one_mul]
    refine (R.relSign_eq_of_varying (fun t ht => hR t (hS1 t ht).1) (fun t ht => hL t (hS1 t ht).1)
      (hc.mono fun t ht => (hS1 t ht).1) (m := k * 2) (n := l * 2) (ψ := fun t => (b t).ψ)
      (Q := fun t => (b t).Q) (M := fun t => (b t).M) (eψ := e) (ℓ := ℓ)
      (fun t ht => (hS1 t ht).2.1) (fun t ht j h => ((hbψ t (hS1 t ht).1 j).choose_spec).symm)
      (hec.mono fun t ht => (hS1 t ht).1) (fun t ht i => (hbQ t (hS1 t ht).1 i).2)
      (hℓc.mono fun t ht => (hS1 t ht).1) continuousOn_const (fun t ht => (hS1 t ht).2.2) ht
      hS0).trans (hone ht₀ (hbc t₀ hS0) (hf t₀ ht₀))
  refine FarTopology.InstantonClosed.transportSign_one_of_locallyConstant hlin (fun t ht => ?_) f
    fun t ht => ?_
  · obtain ⟨S, hS, h1, -⟩ := key t ht
    exact ⟨_, S, hS, h1⟩
  · obtain ⟨S, hS, h1, h2⟩ := key t ht
    exact ⟨_, S, hS, h1, fun r hr => ⟨hF (hf r (h2 r hr).1), by
      rw [(h2 r hr).2, hone ht (hf t ht) (hf t ht)]⟩⟩

end FloerAnalysis.Orientation.Realisation
