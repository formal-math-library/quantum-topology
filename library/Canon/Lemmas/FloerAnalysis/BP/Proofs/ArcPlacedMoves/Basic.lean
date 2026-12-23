/-
First lemmas: arc placed diagrams follow isotopies and handleslides.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Arc placed diagrams follow isotopies and handleslides: first lemmas
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Canon MOV

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier} {A : Set M.carrier}

/-- A shadow follows a homotopy of its path which stays in the side and meets the knot only at
the ends. -/
theorem HasShadow.prepend {S : Type*} [TopologicalSpace S] {e : S → M.carrier}
    {avoid avoid' : Set S} {θ θ' : ℝ} (h : HasShadow K A e avoid θ θ')
    (hpush : ∀ σ : ℝ → S, ContinuousOn σ (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ avoid) →
      e (σ 0) ∈ range K → e (σ 1) ∈ range K →
      (∀ s ∈ Ioo (0 : ℝ) 1, e (σ s) ∈ A ∧ e (σ s) ∉ range K) →
      ∃ (σ' : ℝ → S) (H : ℝ × ℝ → M.carrier), ContinuousOn σ' (Icc 0 1) ∧
        ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, σ' s ∉ avoid') ∧
        (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = e (σ' s) ∧ H (s, 1) = e (σ s)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = e (σ 0) ∧ H (1, t) = e (σ 1)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          H (s, t) ∈ A ∧ (s ∈ Ioo (0 : ℝ) 1 → H (s, t) ∉ range K)) :
    HasShadow K A e avoid' θ θ' := by
  obtain ⟨σ, G, hσ, hG, hav, hedge, hends, hA, hK⟩ := h
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hσ0 : e (σ 0) = K (Circle.exp θ) := ((hedge 0 h00).1).symm.trans (hends 0 h00).1
  have hσ1 : e (σ 1) = K (Circle.exp θ') := ((hedge 1 h11).1).symm.trans (hends 0 h00).2
  obtain ⟨σ', H, hσ', hH, hav', hedge', hends', hin⟩ := hpush σ hσ hav ⟨_, hσ0.symm⟩
    ⟨_, hσ1.symm⟩ fun s hs => (hedge s (Ioo_subset_Icc_self hs)).1 ▸
      ⟨hA (s, 0) ⟨Ioo_subset_Icc_self hs, h00⟩, hK s hs 0 ⟨le_rfl, one_pos⟩⟩
  classical
  let G' : ℝ × ℝ → M.carrier := fun p =>
    if p.2 ≤ 1 / 2 then H (p.1, 2 * p.2) else G (p.1, 2 * p.2 - 1)
  have hfst : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 :=
    fun ht h => ⟨mul_nonneg zero_le_two ht.1, by linarith⟩
  have hsnd : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 / 2 ≤ t → 2 * t - 1 ∈ Icc (0 : ℝ) 1 :=
    fun ht h => ⟨by linarith, sub_le_iff_le_add.2 ((two_mul _).trans_le (add_le_add ht.2 ht.2))⟩
  have hG'c : ContinuousOn G' (Icc 0 1 ×ˢ Icc 0 1) := by
    have hle : IsClosed {p : ℝ × ℝ | p.2 ≤ 1 / 2} := isClosed_le continuous_snd continuous_const
    have hge : IsClosed {p : ℝ × ℝ | 1 / 2 ≤ p.2} := isClosed_le continuous_const continuous_snd
    refine ContinuousOn.mono (s := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | p.2 ≤ 1 / 2} ∪
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | 1 / 2 ≤ p.2}) ?_ fun p hp =>
        (le_total p.2 (1 / 2)).imp (fun h => ⟨hp, h⟩) fun h => ⟨hp, h⟩
    refine ContinuousOn.union_of_isClosed ?_ ?_ ((isClosed_Icc.prod isClosed_Icc).inter hle)
      ((isClosed_Icc.prod isClosed_Icc).inter hge)
    · refine (hH.comp ((continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn)
        fun p hp => ⟨hp.1.1, hfst hp.1.2 hp.2⟩).congr fun p hp => if_pos hp.2
    · refine (hG.comp ((continuous_fst.prodMk
        ((continuous_const.mul continuous_snd).sub continuous_const)).continuousOn)
        fun p hp => ⟨hp.1.1, hsnd hp.1.2 hp.2⟩).congr fun p hp => ?_
      show G' p = G (p.1, 2 * p.2 - 1)
      by_cases hle' : p.2 ≤ 1 / 2
      · have he : p.2 = 1 / 2 := le_antisymm hle' hp.2
        refine (if_pos hle').trans ?_
        rw [he, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self]
        exact (hedge' _ hp.1.1).2.trans (hedge _ hp.1.1).1.symm
      · exact if_neg hle'
  refine ⟨σ', G', hσ', hG'c, hav', fun s hs => ⟨?_, ?_⟩, fun t ht => ?_, fun p hp => ?_,
    fun s hs t ht => ?_⟩
  · show (if (0 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_pos (by norm_num), mul_zero]
    exact (hedge' s hs).1
  · show (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact (hedge s hs).2
  · by_cases hle : t ≤ 1 / 2
    · exact ⟨(if_pos hle).trans ((hends' _ (hfst ht hle)).1.trans hσ0),
        (if_pos hle).trans ((hends' _ (hfst ht hle)).2.trans hσ1)⟩
    · exact ⟨(if_neg hle).trans (hends _ (hsnd ht (not_le.1 hle).le)).1,
        (if_neg hle).trans (hends _ (hsnd ht (not_le.1 hle).le)).2⟩
  · by_cases hle : p.2 ≤ 1 / 2
    · rw [show G' p = _ from if_pos hle]
      exact (hin _ hp.1 _ (hfst hp.2 hle)).1
    · rw [show G' p = _ from if_neg hle]
      exact hA _ ⟨hp.1, hsnd hp.2 (not_le.1 hle).le⟩
  · have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    by_cases hle : t ≤ 1 / 2
    · rw [show G' (s, t) = _ from if_pos hle]
      exact (hin _ (Ioo_subset_Icc_self hs) _ (hfst ht' hle)).2 hs
    · rw [show G' (s, t) = _ from if_neg hle]
      exact hK s hs _ ⟨(hsnd ht' (not_le.1 hle).le).1, sub_lt_iff_lt_add.2
          ((two_mul _).trans_lt (add_lt_add ht.2 ht.2))⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {e : S → M.carrier} {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}

/-- An isotopy of the circles of one side off a closed set `R` keeps their discs off `R` and, for
every knot in `R`, the shadows in the part `A'` of the side which meets `R` in the knot only. -/
theorem discs_and_shadows_of_isotopy {R : Set M.carrier} (hR : IsClosed R) (he : IsEmbedding e)
    (heA : ∀ x, e x ∈ A) (hγ : ∀ i, IsEmbedding (γ i)) (hγ' : ∀ j, Continuous (γ' j))
    (h : IsSmoothCircleIsotopy (e ⁻¹' R) γ γ')
    (hd : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u)) :
    (∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ' j u)) ∧
    ∀ {K : Circle → M.carrier} {A' : Set M.carrier}, range K ⊆ R →
      (∀ x, x ∈ A' ↔ x ∈ A ∧ (x ∈ R → x ∈ range K)) →
      ∀ θ θ', HasShadow K A' e (⋃ i, range (γ i)) θ θ' →
        HasShadow K A' e (⋃ j, range (γ' j)) θ θ' := by
  refine ⟨fun j => exists_disc_of_isSmoothCircleIsotopy (A := A \ R) he
    (fun x hx => ⟨heA x, hx⟩) hγ hγ' h hd j, fun {K A'} hKR hA' θ θ' hs => ?_⟩
  obtain ⟨T, hT, -, hid, hfix, hcarry⟩ := exists_diffeotopy_of_isSmoothCircleIsotopy
    (hR.preimage he.continuous) isCompact_univ (subset_univ _) h
  have himg : T 1 '' (⋃ i, range (γ i)) = ⋃ j, range (γ' j) := by
    rw [image_iUnion, ← sUnion_range, hcarry, sUnion_range]
    rfl
  refine hs.prepend fun σ hσ hav h0 h1 hmid => ?_
  have hc : Continuous fun p : ℝ × S => T p.1 p.2 := hT.continuous
  refine ⟨fun s => T 1 (σ s), fun p => e (T (1 - p.2) (σ p.1)),
    (T 1).continuous.comp_continuousOn hσ, ?_, fun s hs' hm => hav s hs' ?_,
    fun s _ => ⟨by simp, by simp [hid]⟩,
    fun t _ => ⟨congrArg e (hfix _ _ (hKR h0)), congrArg e (hfix _ _ (hKR h1))⟩,
    fun s hs' t _ => ?_⟩
  · refine he.continuous.comp_continuousOn (hc.comp_continuousOn
      (f := fun p : ℝ × ℝ => (1 - p.2, σ p.1)) ?_)
    exact (continuous_const.sub continuous_snd).continuousOn.prodMk
      (hσ.comp continuous_fst.continuousOn fun p hp => hp.1)
  · exact (T 1).injective.mem_set_image.1 (himg.symm ▸ hm)
  -- a moved point of the path which is in `R` has not moved
  have hstay : e (T (1 - t) (σ s)) ∈ R → T (1 - t) (σ s) = σ s := fun hm =>
    (T (1 - t)).injective (hfix _ _ hm)
  have hoff : s ∈ Ioo (0 : ℝ) 1 → e (T (1 - t) (σ s)) ∉ R := fun hs hm =>
    (hmid s hs).2 (((hA' _).1 (hmid s hs).1).2 (hstay hm ▸ hm))
  refine ⟨(hA' _).2 ⟨heA _, fun hm => ?_⟩, fun hs hm => hoff hs (hKR hm)⟩
  show e (T (1 - t) (σ s)) ∈ range K
  rw [hstay hm]
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs' with rfl | rfl | hs
  exacts [h0, h1, absurd hm (hoff hs)]

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- Families with the same circles have the same discs and shadows. -/
theorem discs_and_shadows_of_range_eq {R : Set M.carrier} (he : IsEmbedding e)
    (hγ : ∀ i, IsEmbedding (γ i)) (hγ' : ∀ j, Continuous (γ' j))
    (h : range (range ∘ γ) = range (range ∘ γ'))
    (hd : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u)) :
    (∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ' j u)) ∧
    ∀ {K : Circle → M.carrier} {A' : Set M.carrier} θ θ',
      HasShadow K A' e (⋃ i, range (γ i)) θ θ' → HasShadow K A' e (⋃ j, range (γ' j)) θ θ' := by
  refine ⟨fun l' => ?_, fun θ θ' hs => hs.mono ?_⟩
  · obtain ⟨l, hl : range (γ l) = range (γ' l')⟩ := h.ge (mem_range_self l')
    exact exists_disc_of_range_eq (g := fun u => e (γ' l' u)) (he.comp (hγ l))
      (he.continuous.comp (hγ' _))
      (by rw [show (fun u => e (γ' l' u)) = e ∘ γ' l' from rfl, range_comp, range_comp, hl]) (hd l)
  · exact iUnion_subset fun l' => by
      obtain ⟨l, hl : range (γ l) = range (γ' l')⟩ := h.ge (mem_range_self l')
      exact hl ▸ subset_iUnion (fun i => range (γ i)) l

end FloerAnalysis.BP

end
