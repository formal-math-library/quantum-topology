import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Existence.NonseparatingSphere
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.SmoothSphere

/-!
# A smooth sphere that does not separate

Inside the collar of a two-sided sphere with connected complement lies a smoothly collared one. The
outer parts of the collar are joined off the collar, and each half of the new collar is joined to
one of them, so the new sphere does not separate either.

## Main results

* `Canon.SpherePair.exists_smooth_sphere_of_isPreconnected_compl`
* `Canon.SpherePair.exists_smooth_nonseparating_sphere`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.SpherePair

/-- Off a sphere with a collar the two ends of the collar are joined by a connected set that
misses a given band of the collar. -/
theorem exists_isPreconnected_ends {A N : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace N] [T2Space N] {e : A × ℝ → N} (he : IsOpenEmbedding e)
    (hpre : IsPreconnected (range fun a => e (a, 0))ᶜ) {R : ℝ} (hR : 0 < R) :
    ∃ I : Set N, IsPreconnected I ∧ (∀ a t, |t| ≤ R → e (a, t) ∉ I) ∧
      ∀ a t, 2 * R ≤ |t| → e (a, t) ∈ I := by
  classical
  set S := range fun a => e (a, 0)
  set f : ℝ → ℝ := fun t => if 0 < t then max t (R + t / 2) else min t (-R + t / 2)
  have hf : ∀ t, t ≠ 0 → R < |f t| := fun t ht => by
    rcases lt_or_gt_of_ne ht with h | h
    · simp only [f, if_neg h.not_gt]
      rw [abs_of_neg (by linarith [min_le_left t (-R + t / 2)])]
      linarith [min_le_right t (-R + t / 2)]
    · simp only [f, if_pos h]
      rw [abs_of_pos (by linarith [le_max_left t (R + t / 2)])]
      linarith [le_max_right t (R + t / 2)]
  have hfid : ∀ t, 2 * R ≤ |t| → f t = t := fun t ht => by
    rcases le_or_gt t 0 with h | h
    · rw [abs_of_nonpos h] at ht
      simp only [f, if_neg h.not_gt]
      exact min_eq_left (by linarith)
    · rw [abs_of_pos h] at ht
      simp only [f, if_pos h]
      exact max_eq_left (by linarith)
  have hfc : ∀ t, t ≠ 0 → ContinuousAt f t := fun t ht => by
    rcases lt_or_gt_of_ne ht with h | h
    · refine (Continuous.continuousAt (by fun_prop : Continuous fun t => min t (-R + t / 2))).congr
        ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      exact (if_neg (not_lt.2 (le_of_lt hs))).symm
    · refine (Continuous.continuousAt (by fun_prop : Continuous fun t => max t (R + t / 2))).congr
        ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact (if_pos hs).symm
  set φ : N → N := extend e (fun q => e (q.1, f q.2)) id
  have hφe : ∀ q, φ (e q) = e (q.1, f q.2) := fun q => he.injective.extend_apply _ _ q
  have hφo : ∀ x ∉ range e, φ x = x := fun x hx => extend_apply' _ _ _ hx
  have hband : IsClosed (e '' (univ ×ˢ Icc (-(2 * R)) (2 * R))) :=
    ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
  have hφid : ∀ x ∉ e '' (univ ×ˢ Icc (-(2 * R)) (2 * R)), φ x = x := fun x hx => by
    by_cases hxe : x ∈ range e
    · obtain ⟨⟨a, t⟩, rfl⟩ := hxe
      rw [hφe, hfid t (le_of_not_gt fun h => hx ⟨(a, t), ⟨trivial, ?_⟩, rfl⟩)]
      exact ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
    · exact hφo x hxe
  have hφc : ContinuousOn φ Sᶜ := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hxe : x ∈ range e
    · obtain ⟨⟨a, t⟩, rfl⟩ := hxe
      have ht : t ≠ 0 := fun h => hx ⟨a, by rw [h]⟩
      refine he.continuousAt_iff.1 ?_
      refine ContinuousAt.congr ?_ (.of_forall fun q => (hφe q).symm)
      exact he.continuous.continuousAt.comp
        (continuousAt_fst.prodMk (ContinuousAt.comp (g := f) (f := Prod.snd) (x := (a, t))
          (hfc t ht) continuousAt_snd))
    · refine continuousAt_id.congr ?_
      filter_upwards [hband.isOpen_compl.mem_nhds fun h => hxe (image_subset_range _ _ h)] with y hy
      exact (hφid y hy).symm
  refine ⟨φ '' Sᶜ, hpre.image φ hφc, fun a t ht => ?_, fun a t ht => ⟨e (a, t), ?_, ?_⟩⟩
  · rintro ⟨x, hx, hxe⟩
    by_cases hxr : x ∈ range e
    · obtain ⟨⟨a', t'⟩, rfl⟩ := hxr
      rw [hφe] at hxe
      have ht' : t' ≠ 0 := fun h => hx ⟨a', by rw [h]⟩
      have := hf t' ht'
      rw [show f t' = t from congrArg Prod.snd (he.injective hxe)] at this
      linarith
    · rw [hφo x hxr] at hxe
      exact hxr ⟨_, hxe.symm⟩
  · rintro ⟨a', ha'⟩
    have h0 : (0 : ℝ) = t := congrArg Prod.snd (he.injective ha')
    rw [← h0, abs_zero] at ht
    linarith
  · rw [hφe, hfid t ht]

/-- A two-sided sphere that does not separate has near it a smoothly collared one that does not
separate. -/
theorem exists_smooth_sphere_of_isPreconnected_compl {N : Type} [TopologicalSpace N] [T2Space N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [SecondCountableTopology N] (o : ManifoldOrientation (𝓡 3) N) {S : Set N}
    (φ : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (h2 : IsTwoSided S)
    (hS : IsPreconnected Sᶜ) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N, IsOpenEmbedding c ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      IsPreconnected (range fun u => c (u, 0))ᶜ := by
  obtain ⟨c₀, hc₀, hc₀'⟩ := h2
  let line : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    Homeomorph.unitBall.trans (Homeomorph.setCongr (by simp [Real.ball_eq_Ioo]))
  let e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N :=
    c₀ ∘ φ.symm.prodCongr line
  have he : IsOpenEmbedding e := hc₀.comp (Homeomorph.isOpenEmbedding _)
  have he₀ : range (fun a => e (a, 0)) = S := by
    have hz : line 0 = ⟨0, by simp⟩ := Subtype.ext (Homeomorph.coe_unitBall_apply_zero (E := ℝ))
    have hv : ∀ a, e (a, 0) = (φ.symm a : N) := fun a => by
      show c₀ (φ.symm a, line 0) = _
      rw [hz]
      exact hc₀' _
    rw [funext hv]
    exact (φ.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  let U : TopologicalSpace.Opens N := ⟨range e, he.isOpen_range⟩
  let eU : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ≃ₜ U := he.isEmbedding.toHomeomorph
  have : SigmaCompactSpace U := eU.symm.isClosedEmbedding.sigmaCompactSpace
  obtain ⟨H, c, R, hH, hend, hcl, hci, hzero, hpos, hc0⟩ :=
    Smoothing.exists_sphereCollar (o.restrict U) eU
  have hco : IsOpenEmbedding c :=
    IsLocalHomeomorph.isOpenEmbedding_of_injective hcl.isLocalHomeomorph hci
  have hcU := U.isOpen.isOpenEmbedding_subtypeVal.comp hco
  refine ⟨Subtype.val ∘ c, hcU, fun p => (hcl p).comp (K := 𝓡 3) (P := N)
    (U.isLocalDiffeomorph_val _), ?_⟩
  set Q := range fun u => (Subtype.val ∘ c) (u, (0 : ℝ))
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨a₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hQc : IsClosed Q :=
    (isCompact_range (hcU.continuous.comp (Continuous.prodMk_left 0))).isClosed
  -- in the coordinates of the old collar
  let G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → ℝ := fun p => H (eU p)
  let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ := eU.symm ∘ c
  have hd : IsOpenEmbedding d := eU.symm.isOpenEmbedding.comp hco
  have hGd : ∀ u t, G (d (u, t)) = H (c (u, t)) := fun u t => by simp [G, d]
  have hed : ∀ p, e (d p) = (c p : N) := fun p => by
    show ((eU (eU.symm (c p)) : U) : N) = _
    rw [Homeomorph.apply_symm_apply]
  have hGz : {x | G x = 0} = range fun u => d (u, 0) := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hzero.subset (show eU x ∈ {y | H y = 0} from hx)
      exact ⟨u, by simp [d, hu]⟩
    · rintro ⟨u, rfl⟩
      exact (hGd u 0).trans ((hc0 u 0).2 rfl)
  -- the outer parts are joined off the new sphere
  set R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
  obtain ⟨I, hI, hIband, hIends⟩ :=
    exists_isPreconnected_ends he (he₀ ▸ hS) hR'
  have hIQ : I ⊆ Qᶜ := by
    rintro x hx ⟨u, rfl⟩
    have hg : G (d (u, 0)) = 0 := (hGd u 0).trans ((hc0 u 0).2 rfl)
    set p := d (u, (0 : ℝ)) with hp
    have habs : |p.2| ≤ R' := by
      refine le_trans ?_ (le_max_left R 1)
      by_contra! hlt
      rcases lt_abs.1 hlt with h | h
      · have := (hend p.1 p.2).2 h.le
        simp only [G, Prod.mk.eta] at this hg
        linarith
      · have := (hend p.1 p.2).1 (by linarith)
        simp only [G, Prod.mk.eta] at this hg
        linarith
    refine hIband p.1 p.2 habs ?_
    rw [Prod.mk.eta, hp, hed]
    exact hx
  unfold IsPreconnected
  intro u v hu hv hsub hu' hv'
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set A := Qᶜ ∩ u
  set B := Qᶜ ∩ v
  have hA : IsOpen A := hQc.isOpen_compl.inter hu
  have hB : IsOpen B := hQc.isOpen_compl.inter hv
  have hAB : Disjoint A B := by
    rw [disjoint_iff_inter_eq_empty, ← inter_inter_distrib_left, hne]
  have hcov : Qᶜ ⊆ A ∪ B := fun x hx => (hsub hx).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
  -- each half of the collar is in the set with the outer parts
  have hmain : ∀ A B : Set N, IsOpen A → IsOpen B → Disjoint A B → Qᶜ ⊆ A ∪ B → I ⊆ B →
      ∀ u t, t ≠ 0 → (c (u, t) : N) ∉ A := by
    intro A B hA hB hAB hcov hIB u t ht hmem
    have hDD' : Disjoint (e ⁻¹' A) (e ⁻¹' B) := hAB.preimage e
    have hcov' : ∀ x, G x ≠ 0 → x ∈ e ⁻¹' A ∪ e ⁻¹' B := fun x hx => hcov fun ⟨w, hw⟩ => hx (by
      have : x = d (w, 0) := he.injective ((hed (w, 0)).trans hw).symm
      rw [this, hGd]
      exact (hc0 w 0).2 rfl)
    have hm : d (u, t) ∈ e ⁻¹' A := by rw [mem_preimage, hed]; exact hmem
    have hR2 : R ≤ 2 * R' := by linarith [le_max_left R 1]
    rcases ht.lt_or_gt with ht | ht
    · let ν : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ ≃ₜ _ :=
        (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)
      have hν : ∀ a s, ν (a, s) = (a, -s) := fun _ _ => rfl
      have hneg : ∀ w s, G (d (w, s)) < 0 ↔ s < 0 := fun w s => by
        rw [hGd, lt_iff_not_ge, le_iff_lt_or_eq, hpos w s, eq_comm, hc0 w s]
        exact ⟨fun h => lt_of_le_of_ne (not_lt.1 fun hs => h (.inl hs)) fun hs => h (.inr hs),
          fun hs h => h.elim (fun h => lt_asymm hs h) fun h => hs.ne h⟩
      have key := mem_of_collar_side_meets (d := ν ∘ d ∘ ν) (G := fun x => -G (ν x)) (R := R)
        (D := ν ⁻¹' (e ⁻¹' A)) (D' := ν ⁻¹' (e ⁻¹' B))
        (ν.isOpenEmbedding.comp (hd.comp ν.isOpenEmbedding))
        ((hH.comp eU.continuous).comp ν.continuous).neg
        (fun a s => ⟨fun hs => by simp [G, hν, (hend a (-s)).2 (by linarith)],
          fun hs => by simp [G, hν, (hend a (-s)).1 (by linarith)]⟩)
        (by
          ext x
          refine ⟨fun hx => ?_, ?_⟩
          · obtain ⟨w, hw⟩ := hGz.subset (show G (ν x) = 0 from neg_eq_zero.1 hx)
            exact ⟨w, by simp [hν, show d (w, 0) = ν x from hw]⟩
          · rintro ⟨w, rfl⟩
            simp [hν, hGd, (hc0 w 0).2 rfl])
        (fun w s => by simp [hν, hneg])
        ((hA.preimage he.continuous).preimage ν.continuous)
        ((hB.preimage he.continuous).preimage ν.continuous) (hDD'.preimage ν)
        (fun x hx => hcov' _ (neg_ne_zero.1 hx))
        ⟨u, -t, by linarith, by simpa [hν] using hm⟩ a₀ (2 * R') hR2
      exact disjoint_left.1 hAB (show e (a₀, -(2 * R')) ∈ A by simpa [hν] using key)
        (hIB (hIends a₀ _ (by rw [abs_neg, abs_of_pos (by linarith)])))
    · exact disjoint_left.1 hAB (mem_of_collar_side_meets hd (hH.comp eU.continuous) hend hGz
        (fun w s => by show 0 < G _ ↔ _; rw [hGd]; exact hpos w s)
        (hA.preimage he.continuous) (hB.preimage he.continuous) hDD' hcov'
        ⟨u, t, ht, hm⟩ a₀ (2 * R') hR2) (hIB (hIends a₀ _ (le_abs_self _)))
  -- so the other set is closed and open
  have hfin : ∀ A B : Set N, IsOpen A → IsOpen B → Disjoint A B → Qᶜ ⊆ A ∪ B → A ⊆ Qᶜ → I ⊆ B →
      A.Nonempty → B.Nonempty → False := by
    intro A B hA hB hAB hcov hAQ hIB hAne hBne
    have hAc : IsClosed A := by
      refine isOpen_compl_iff.1 ?_
      rw [show Aᶜ = B ∪ range (Subtype.val ∘ c) from ?_]
      · exact hB.union hcU.isOpen_range
      ext x
      refine ⟨fun hx => ?_, ?_⟩
      · by_cases hxQ : x ∈ Q
        · obtain ⟨w, rfl⟩ := hxQ
          exact .inr (mem_range_self (w, 0))
        · exact .inl ((hcov hxQ).resolve_left hx)
      · rintro (hx | ⟨⟨w, t⟩, rfl⟩) hxA
        · exact disjoint_left.1 hAB hxA hx
        · exact hmain A B hA hB hAB hcov hIB w t (fun h => hAQ hxA ⟨w, by rw [h]⟩) hxA
    rcases isClopen_iff.1 ⟨hAc, hA⟩ with h | h
    · exact hAne.ne_empty h
    · exact hBne.elim fun b hb => disjoint_left.1 hAB (h ▸ mem_univ b) hb
  rcases hI.subset_or_subset hA hB hAB (hIQ.trans hcov) with hIA | hIB
  · exact hfin B A hB hA hAB.symm (hcov.trans (union_comm A B).le) inter_subset_left hIA hv' hu'
  · exact hfin A B hA hB hAB hcov inter_subset_left hIB hu' hv'

/-- A closed oriented smooth 3-manifold with infinite cyclic fundamental group has a smoothly
collared sphere that does not separate. -/
theorem exists_smooth_nonseparating_sphere (N : ClosedOrientedManifold 3)
    [ConnectedSpace N.carrier] {x₀ : N.carrier}
    (e : FundamentalGroup N.carrier x₀ ≃* Multiplicative ℤ) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N.carrier, IsOpenEmbedding c ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      IsPreconnected (range fun u => c (u, 0))ᶜ := by
  have : SecondCountableTopology N.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  let := spaceHalfCharts N.carrier
  have := isManifold_spaceHalfCharts N.carrier
  obtain ⟨C, -, h2, ⟨φ⟩, hC⟩ := exists_nonseparating_sphere
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace) e
  exact exists_smooth_sphere_of_isPreconnected_compl N.orientation φ h2 hC

end Canon.SpherePair

end
