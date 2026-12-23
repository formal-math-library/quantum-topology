import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedEmbedding

/-!
# A smoothing at a time depending on the parameter as an embedding

A banded family over the parameters times the interval, with the feet in a banded family and equal
to it at the start, gives at a time depending continuously on the parameter an embedding of that
banded family into its own coordinates: each point goes to the point over it at that time, cut off
away from the family.  Where the time is zero the points stay.

## Main results

* `StrataCoords.IsBanded.exists_cutoff`: a cut-off near one stratum.
* `StrataCoords.IsBandedDefect.exists_embedding_atTime`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology unitInterval

namespace CobordismSingularities.StrataSmoothing.StrataCoords

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {B : StrataCoords E k}
  {d : Fin (k + 1) → ℕ} {S W : Fin (k + 1) → Set (E × V)} {D : Set V} {ε w : V → ℝ}

/-- A function smooth along fibres over the parameters of a banded family which is one near a
stratum and vanishes near the points outside a given neighbourhood of it. -/
theorem IsBanded.exists_cutoff (hS : B.IsBanded d S D ε) (j : Fin (k + 1))
    (hW : IsOpen (W j)) (hSW : S j ⊆ W j) :
    ∃ c : E × V → ℝ, IsSmoothAlongFibres c (Prod.snd ⁻¹' D) ∧
      (∀ q ∈ S j, c =ᶠ[𝓝 q] 1) ∧ ∀ q : E × V, q.2 ∈ D → q ∉ W j → c =ᶠ[𝓝 q] 0 := by
  have := FiniteDimensional.proper ℝ V
  set M : Set (E × V) := Prod.snd ⁻¹' D
  have hM : IsOpen M := hS.isOpen_dom.preimage continuous_snd
  let U : Fin 2 → Set (E × V) := ![W j, M \ S j]
  have hU : ∀ i, IsOpen (U i) := by
    rw [Fin.forall_fin_two]
    refine ⟨hW, isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩
    obtain ⟨K, hK, hKD, hKc⟩ := local_compact_nhds (hS.isOpen_dom.mem_nhds hx.1)
    filter_upwards [(hS.compact j K hKD hKc).isClosed.isOpen_compl.mem_nhds
        fun h : x ∈ S j ∩ Prod.snd ⁻¹' K ↦ hx.2 h.1,
      continuous_snd.continuousAt.preimage_mem_nhds hK] with y hy hyK
    exact ⟨hKD hyK, fun hyS ↦ hy ⟨hyS, hyK⟩⟩
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition hM U hU fun x hx ↦ by
    by_cases h : x ∈ S j
    · exact mem_iUnion.2 ⟨0, hSW h⟩
    · exact mem_iUnion.2 ⟨1, hx, h⟩
  refine ⟨ρ 0, isSmoothAlongFibres_of_contDiffOn hM (hρ.contDiffOn 0), fun q hq ↦ ?_,
    fun q hq hqW ↦ ?_⟩
  · obtain ⟨t, N, hN, hqN, -, hNU, hy⟩ := hρ.exists_finset q (hS.dom j q hq)
    have h1 : (1 : Fin 2) ∉ t := fun h ↦ (hNU 1 h hqN).2 hq
    filter_upwards [hN.mem_nhds hqN] with y hyN
    obtain ⟨h0, hsum⟩ := hy y hyN
    rw [Finset.sum_subset (Finset.subset_univ t) (fun i _ hi ↦ h0 i hi), Fin.sum_univ_two,
      h0 1 h1, add_zero] at hsum
    exact hsum
  · obtain ⟨t, N, hN, hqN, -, hNU, hy⟩ := hρ.exists_finset q hq
    exact eventually_of_mem (hN.mem_nhds hqN) fun y hyN ↦
      (hy y hyN).1 0 fun h ↦ hqW (hNU 0 h hqN)

variable {Γ : Set (V → V)} {g : Fin (k + 1) → E × V → E}
  {Z : Fin (k + 1) → Set (E × (V × I))} {DZ : Set (E × (V × I))} {θ : V → I}

/-- **Embeddings at a time.** At a time depending continuously on the parameter, a banded family
over the interval with feet in a banded family gives an embedding of that family, with images the
members at the times and the identity where the time is zero. -/
theorem IsBandedDefect.exists_embedding_atTime (hS : B.IsBanded d S D ε)
    (hg : B.IsBandedDefect Γ S (fun q ↦ w q.2) g W) (hw : ContinuousOn w D)
    (hw0 : ∀ s ∈ D, 0 < w s) (hwε : ∀ s ∈ D, w s ≤ ε s)
    (hZ : B.IsBandedStrata d Z DZ fun z ↦ w z.2.1 / 4)
    (hfoot : ∀ j, IsFootFamily (d j) (S j) (g j) (W j) (Z j)) (hθ : Continuous θ) :
    ∃ G : Fin (k + 1) → E × V → E,
      B.IsBandedEmbedding B S D (fun s ↦ w s / 4) G ∧
      (∀ j, ∀ q ∈ S j, θ q.2 = 0 → G j q = q.1) ∧
      ∀ j, embImage G S j = {q : E × V | (q.1, (q.2, θ q.2)) ∈ Z j} := by
  choose GI hGI using fun j ↦ (hfoot j).exists_footInverse
  choose c hc hc1 hc0 using fun j ↦ hS.exists_cutoff j (hg.isOpen j) (hg.subset j)
  let at' : E × V → E × (V × I) := fun q ↦ (q.1, (q.2, θ q.2))
  have hat : Continuous at' :=
    continuous_fst.prodMk (continuous_snd.prodMk (hθ.comp continuous_snd))
  let G : Fin (k + 1) → E × V → E := fun j q ↦ q.1 + c j q • (GI j (at' q) - q.1)
  have hWo : ∀ j, IsOpen (at' ⁻¹' overBase (W j)) := fun j ↦
    (isOpen_overBase (hg.isOpen j)).preimage hat
  have hGIs : ∀ j, IsSmoothAlongFibres (fun q ↦ GI j (at' q)) (W j) := fun j ↦
    (hGI j).smooth.pullback (g := fun v ↦ (v, θ v)) (continuous_id.prodMk hθ)
  have hGs : ∀ j, IsSmoothAlongFibres (G j) (Prod.snd ⁻¹' D) := fun j ↦
    IsSmoothAlongFibres.of_local fun q hq ↦ by
      by_cases hqW : q ∈ W j
      · refine ⟨W j ∩ Prod.snd ⁻¹' D, (hg.isOpen j).inter
          (hS.isOpen_dom.preimage continuous_snd), ⟨hqW, hq⟩, ?_⟩
        have hid : IsSmoothAlongFibres (fun q : E × V ↦ q.1) (W j ∩ Prod.snd ⁻¹' D) :=
          IsSmoothAlongFibres.of_contDiff contDiff_id
        have hsub := ((hGIs j).mono inter_subset_left).add
          (hid.comp_left (-ContinuousLinearMap.id ℝ E))
        refine (hid.add (isSmoothAlongFibres_smul ((hg.isOpen j).inter
          (hS.isOpen_dom.preimage continuous_snd)) ((hc j).mono inter_subset_right) hsub)).congr
            ((hg.isOpen j).inter (hS.isOpen_dom.preimage continuous_snd)) fun x _ ↦ ?_
        simp [G, sub_eq_add_neg]
      · obtain ⟨N, hN0, hN, hqN⟩ := eventually_nhds_iff.1 (hc0 j q hq hqW)
        exact ⟨N, hN, hqN, (IsSmoothAlongFibres.of_contDiff contDiff_id).congr hN
          fun x hx ↦ by simp [G, show c j x = 0 from hN0 x hx]⟩
  have hGS : ∀ j, ∀ q ∈ S j, G j q = GI j (at' q) := fun j q hq ↦ by
    simp [G, (hc1 j q hq).self_of_nhds]
  have hGd : ∀ j, ∀ q ∈ S j, fibreDeriv (G j) q = fibreDeriv (GI j) (at' q) := fun j q hq ↦ by
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [((Continuous.prodMk_left q.2).tendsto q.1).eventually (hc1 j q hq)] with e he
    simp [G, show c j (e, q.2) = 1 from he, at']
  have hover : ∀ j, ∀ q ∈ S j, at' q ∈ overBase (W j) := fun j q hq ↦ hg.subset j hq
  have hfootS : ∀ j, ∀ q ∈ S j, foot (g j) (at' q) = q.1 := fun j q hq ↦
    (hfoot j).foot_eq_self (q := at' q) hq
  have hS₀ : ∀ j, ∀ e v, (e, (v, (0 : I))) ∈ Z j ↔ (e, v) ∈ S j := fun j ↦ (hfoot j).mem_zero_iff
  have hmem : ∀ j, ∀ z ∈ Z j, (z.1, z.2.1) ∈ W j := fun j ↦ (hfoot j).mem
  have hw4 : ∀ s ∈ D, w s / 4 < w s := fun s hs ↦ by linarith [hw0 s hs]
  -- the band is kept and not entered
  have hrad : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
      |B.radial i q.1| < w q.2 → B.radial i (G j q) = B.radial i q.1 := fun i j hij q hq hb ↦ by
    rw [hGS j q hq]
    exact hg.footInverse_radial hGI hmem (hS₀ j) hij (q := at' q) (hover j q hq) hb le_rfl
      fun z _ hz _ ↦ (congrArg w hz).ge
  have hband : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j, ∀ t : I,
      |B.radial i (GI j (q.1, (q.2, t)))| < w q.2 →
        B.radial i (GI j (q.1, (q.2, t))) = B.radial i q.1 := fun i j hij q hq t hb ↦ by
    have hqW : ((q.1, (q.2, t)) : E × (V × I)) ∈ overBase (W j) := hg.subset j hq
    have he : GI j (q.1, (q.2, t)) - g j (GI j (q.1, (q.2, t)), q.2) = q.1 :=
      ((hGI j).foot_eq _ hqW).trans ((hfoot j).foot_eq_self hq)
    conv_rhs => rw [← he, map_sub]
    rw [hg.radial_eq_zero i j hij (GI j (q.1, (q.2, t)), q.2)
      (hmem j _ ((hGI j).mem _ hqW)) hb, sub_zero]
  refine ⟨G, ⟨hw.div_const 4, fun s hs ↦ div_pos (hw0 s hs) four_pos, hGs, fun j s _ e he e' he'
    hee ↦ ?_, fun j q hq u hu v hv huv ↦ ?_, fun j q hq ↦ ?_, fun i j hij q hq ↦ ?_,
    fun i j hij q hq hr ↦ ?_, fun i j hij q hq hr ↦ ?_, fun i j hij q hq hr a ha ↦ ?_,
    fun i j hij q hq hr ↦ ?_⟩, fun j q hq h0 ↦ ?_, fun j ↦ ?_⟩
  · -- the foot tells the points apart
    have h1 := hfootS j (e, s) he
    rw [← (hGI j).foot_eq _ (hover j _ he), ← hGS j _ he] at h1
    have h2 := hfootS j (e', s) he'
    rw [← (hGI j).foot_eq _ (hover j _ he'), ← hGS j _ he'] at h2
    have hee' : G j (e, s) = G j (e', s) := hee
    exact h1.symm.trans ((congrArg (fun x ↦ foot (g j) (x, (s, θ s))) hee').trans h2)
  · -- the derivative of the foot on the tangent space is the identity
    have hspec := fun x ↦ ((hGI j).fibreDeriv_spec (hg.isOpen j) (hg.controlled j).smooth
      (hmem j) (hover j q hq) x).2
    have hfix : ∀ x ∈ StrataCoords.tangent (S j) q,
        (1 - fibreDeriv (g j) (q.1, q.2) : E →L[ℝ] E) x = x := fun x hx ↦ by
      rw [← hg.ker_eq j q hq] at hx
      show x - fibreDeriv (g j) q x = x
      rw [show fibreDeriv (g j) q x = 0 from hx, sub_zero]
    rw [hGd j q hq] at huv
    rw [← hfix u hu, ← hfix v hv]
    exact (hspec u).symm.trans ((congrArg _ huv).trans (hspec v))
  · rw [hGS j q hq]
    exact hZ.support j _ ((hGI j).mem _ (hover j q hq))
  · have hq' := hS.flip_mem i j hij q hq
    rw [hGS j q hq, hGS j _ hq']
    exact hg.footInverse_flip hGI hZ hmem hij (q := at' q) (hover j q hq) (hover j _ hq')
  · by_cases hb : |B.radial i q.1| < w q.2
    · rwa [hrad i j hij q hq hb]
    rw [hGS j q hq]
    by_contra hneg
    have hcont : Continuous fun t : I ↦ B.radial i (GI j (q.1, (q.2, t))) :=
      (B.radial i).continuous.comp ((hGI j).smooth.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        fun t ↦ hg.subset j hq)
    have h0 : GI j (q.1, (q.2, 0)) = q.1 :=
      (hGI j).eq_self (z := (q.1, (q.2, 0))) ((hS₀ j _ _).2 hq) (hg.subset j hq)
    obtain ⟨t, ht⟩ := intermediate_value_univ (θ q.2) (0 : I) hcont
      (show (0 : ℝ) ∈ Icc (B.radial i (GI j (q.1, (q.2, θ q.2))))
        (B.radial i (GI j (q.1, (q.2, (0 : I))))) from
          ⟨(not_le.1 hneg).le, by rw [h0]; exact hr⟩)
    have hr0 : B.radial i (GI j (q.1, (q.2, t))) = 0 := ht
    have hpos : |(0 : ℝ)| < w q.2 := by rw [abs_zero]; exact hw0 _ (hS.dom j q hq)
    exact hb (by rw [← hband i j hij q hq t (hr0.symm ▸ hpos), hr0]; exact hpos)
  · rw [hGS j q hq]
    by_contra hlt
    have hlt' := (not_le.1 hlt).trans (hw4 _ (hS.dom j q hq))
    have he := hband i j hij q hq (θ q.2) hlt'
    exact hlt (show _ ≤ |B.radial i (GI j (q.1, (q.2, θ q.2)))| by rwa [he])
  · have hqD := hS.dom j q hq
    have hb := hr.trans (hw4 _ hqD)
    have hq' := hS.slide_mem i j hij q hq (hb.trans_le (hwε _ hqD)) a
      ((ha.trans (hw4 _ hqD)).trans_le (hwε _ hqD))
    rw [hGS j q hq, hGS j _ hq']
    exact hg.footInverse_slide hGI hZ hmem (hS₀ j) hij (q := at' q) (hover j q hq)
      (c := w q.2) hb le_rfl (fun z _ hz _ ↦ (congrArg w hz).ge) hr
      (ha.trans (hw4 _ hqD)) ha (hover j _ hq')
  · have hqD := hS.dom j q hq
    have hb := hr.trans (hw4 _ hqD)
    have hq' := hS.proj_mem i j hij q hq (hb.trans_le (hwε _ hqD))
    rw [hGS j q hq, hGS _ _ hq']
    exact hg.footInverse_proj hGI hZ hmem (hS₀ j) hij (q := at' q) (hover j q hq)
      (c := w q.2) hb le_rfl (fun z _ hz _ ↦ (congrArg w hz).ge) hr (hover _ _ hq')
  · rw [hGS j q hq]
    refine (hGI j).eq_self (z := at' q) ?_ (hg.subset j hq)
    show (q.1, (q.2, θ q.2)) ∈ Z j
    rw [h0]
    exact (hS₀ j _ _).2 hq
  · refine Set.ext fun q ↦ ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨p, hp, rfl⟩
      show (G j p, (p.2, θ p.2)) ∈ Z j
      rw [hGS j p hp]
      exact (hGI j).mem _ (hover j p hp)
    · have hqW : (q.1, q.2) ∈ W j := hmem j _ hq
      have hp : (foot (g j) (at' q), q.2) ∈ S j := hg.foot_mem j _ hqW
      refine ⟨_, hp, Prod.ext ?_ rfl⟩
      show G j (foot (g j) (at' q), q.2) = q.1
      rw [hGS j _ hp]
      exact (hGI j).eq_of_foot (z := at' q) (hover j _ hp) hq rfl (hfootS j _ hp).symm

end CobordismSingularities.StrataSmoothing.StrataCoords
