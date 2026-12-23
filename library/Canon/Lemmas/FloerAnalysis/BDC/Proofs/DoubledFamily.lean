/-
A band pair from a Heegaard diagram whose two families of circles coincide.
-/
import Canon.Bridge.Proofs.Heegaard.Moves
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.Bridge.Proofs.Heegaard.Smoothing
import Canon.DefectTQFT.Proofs.RTDefect.BicollarSmoothing
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.OneBasepoint
import Canon.Lemmas.FloerAnalysis.ISO.BandPair
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.StableMappingClass.BirmanCraggs.Bicollar

/-!
# A Heegaard diagram with the same circles on both sides

If the circles of a topological Heegaard diagram bound discs in both handlebodies, the manifold
has a smooth pointed diagram which is a band pair: in a smooth structure of the surface in which
the circles are smooth, the second family is moved to the graphs of small waves in bands round
the first.

## Main results

* `FloerAnalysis.BDC.exists_isBandPair_of_isHeegaardDiagram`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.BDC

/-- An open set of a space with plane charts contains any number of disjoint circles. -/
theorem exists_circles_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    (hX : Canon.HasPlaneCharts X) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) (n : ℕ) :
    ∃ B : Fin n → Circle → X, (∀ i, IsEmbedding (B i)) ∧
      (Pairwise fun i j => Disjoint (range (B i)) (range (B j))) ∧ ∀ i, range (B i) ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, he⟩ := hX x
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hU) (e x)
    ⟨e.map_source he, by rwa [mem_preimage, e.left_inv he]⟩
  set r : ℝ := R / (n + 1) with hr
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hr0 : 0 < r := div_pos hR hn
  let z : Fin n → Circle → ℂ := fun i u => e x + (r : ℂ) * ((i : ℕ) + (u : ℂ) / 4)
  have hz : ∀ i u, z i u ∈ ball (e x) R := fun i u => by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have h4 : ‖((i : ℕ) : ℂ) + (u : ℂ) / 4‖ ≤ (i : ℕ) + 1 / 4 := by
      refine (norm_add_le _ _).trans ?_
      simp [Circle.norm_coe]
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    calc r * ‖((i : ℕ) : ℂ) + (u : ℂ) / 4‖ ≤ r * ((i : ℕ) + 1 / 4) :=
          mul_le_mul_of_nonneg_left h4 hr0.le
      _ < r * (n + 1) := mul_lt_mul_of_pos_left (by linarith) hr0
      _ = R := by rw [hr]; field_simp
  have hzc : ∀ i, Continuous (z i) := fun i => by
    simp only [z]
    fun_prop
  have hzinj : ∀ i j u v, z i u = z j v → i = j ∧ u = v := by
    intro i j u v h
    have h' : ((i : ℕ) : ℂ) - (j : ℕ) = ((v : ℂ) - u) / 4 := by
      have := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') (add_left_cancel h)
      linear_combination this
    have hlt : ‖((i : ℕ) : ℂ) - (j : ℕ)‖ < 1 := by
      rw [h', norm_div]
      have := norm_sub_le (v : ℂ) u
      simp only [Circle.norm_coe] at this
      simp only [RCLike.norm_ofNat]
      linarith
    obtain rfl : i = j := by
      refine Fin.ext ?_
      rw [show ((i : ℕ) : ℂ) - (j : ℕ) = (((i : ℕ) : ℤ) - (j : ℕ) : ℤ) by push_cast; rfl,
        Complex.norm_intCast, ← Int.cast_abs] at hlt
      have : |((i : ℕ) : ℤ) - (j : ℕ)| < 1 := by exact_mod_cast hlt
      rw [Int.abs_lt_one_iff, sub_eq_zero] at this
      exact_mod_cast this
    refine ⟨rfl, Circle.ext ?_⟩
    rw [sub_self] at h'
    linear_combination (4 : ℂ) * h'
  refine ⟨fun i u => e.symm (z i u), fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · refine (Continuous.isClosedEmbedding
      (e.continuousOn_symm.comp_continuous (hzc i) fun u => (hball (hz i u)).1)
      fun u v h => ?_).isEmbedding
    exact (hzinj i i u v (e.symm.injOn (hball (hz i u)).1 (hball (hz i v)).1 h)).2
  · show Disjoint (range fun u => e.symm (z i u)) (range fun u => e.symm (z j u))
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact hij (hzinj j i v u (e.symm.injOn (hball (hz j v)).1 (hball (hz i u)).1 hv)).1.symm
  · rintro _ ⟨u, rfl⟩
    exact (hball (hz i u)).2

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A band pair from a doubled family.**  A closed oriented manifold with a topological
Heegaard diagram of positive genus `g` whose two families are equal has a pointed diagram with
one basepoint and `g` circles of each kind which is a band pair. -/
theorem exists_isBandPair_of_isHeegaardDiagram (o : Manifold.Orientation (𝓡 3) M) {g : ℕ}
    (hg : 0 < g) {H₁ H₂ : Set M} {a : Fin g → Circle → M}
    (h : Manifold3.IsHeegaardDiagram g H₁ H₂ a a) :
    ∃ (D : PointedDiagram) (G : Fin D.d → ℝ × ℝ → D.Surface),
      D.k = 1 ∧ D.IsDiagramOf o ∧ D.d = g ∧ Isotopy.IsBandPair D G := by
  -- the surface and its circles
  let X : Type := ↥(H₁ ∩ H₂)
  obtain ⟨eX⟩ := h.isHeegaardSplitting.nonempty_homeomorph_inter
  have hS : Canon.IsSurfaceOfType g 0 X :=
    (Manifold3.isOfType_frontier_handlebody g).isSurfaceOfType.of_homeomorph eX.symm
  have := hS.compactSpace
  have := hS.connectedSpace
  let A : Fin g → Circle → X := fun i u => ⟨a i u, h.lower_subset i (mem_range_self u)⟩
  have hAe : ∀ i, IsEmbedding (A i) := fun i =>
    (h.lower_isEmbedding i).codRestrict _ fun u => h.lower_subset i (mem_range_self u)
  have hAd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)) := fun i j hij =>
    disjoint_left.2 fun z ⟨u, hu⟩ ⟨v, hv⟩ => disjoint_left.1 (h.lower_disjoint hij)
      ⟨u, rfl⟩ ⟨v, congrArg Subtype.val (hv.trans hu.symm)⟩
  have hAc : IsConnected (⋃ i, range (A i))ᶜ := by
    have himg : (Subtype.val : X → M) '' (⋃ i, range (A i))ᶜ =
        (H₁ ∩ H₂) \ ⋃ i, range (a i) := by
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, image_iUnion]
      exact congrArg _ (iUnion_congr fun i => (range_comp _ _).symm)
    exact ⟨(himg ▸ h.lower_connected.nonempty).of_image,
      IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1
        (himg ▸ h.lower_connected.isPreconnected)⟩
  have hplane : Canon.HasPlaneCharts X := by
    refine Canon.hasPlaneCharts_of_manifoldInterior_eq_univ (compl_empty_iff.1 ?_)
    have := hS.boundaryComponents.some.isEmpty
    exact eq_empty_of_forall_notMem fun x hx => isEmptyElim (ConnectedComponents.mk
      (⟨x, hx⟩ : Canon.manifoldBoundary 2 X))
  -- a smooth structure of the surface in which the circles are smooth
  obtain ⟨B, hBe, hBd, hBA⟩ := exists_circles_subset hplane
    (isClosed_iUnion_of_finite fun i => (isCompact_range (hAe i).continuous).isClosed).isOpen_compl
    hAc.nonempty g
  obtain ⟨_, _, oT, hA, -, -⟩ := Bridge.exists_smooth_curveSystem hS A B
    (fun i : Fin 0 => i.elim0) hAe hBe hAd hBd fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp.2
      exact absurd hp.1 (hBA i hi)
  choose f hf hfr using hA
  -- a smooth collar
  obtain ⟨u, hu, hu0, hu₁, hu₂⟩ :=
    StableMappingClass.BirmanCraggs.exists_bicollar h.isHeegaardSplitting
  obtain ⟨e, -, hreg⟩ := DefectTQFT.RTDefect.exists_smoothing_bicollar (F := X) u hu
    isClosed_empty fun _ h => h.elim
  obtain ⟨q, hq, hqi, hq0, hqb, hqs⟩ :=
    Bridge.exists_squash (show (0 : ℝ) < 1 / 2 by norm_num)
  let C : X × ℝ → M := fun z => e (u (z.1, q z.2))
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C := by
    rintro ⟨x, t⟩
    have h1 : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
        (Prod.map id q : X × ℝ → X × ℝ) (x, t) :=
      ((Diffeomorph.refl (𝓡 2) X ∞).isLocalDiffeomorph x).prodMap (hq t)
    exact h1.comp (K := 𝓡 3) (P := M) (g := e ∘ u) (hreg x (q t) (abs_le.1 (hqb t).le))
  have hCi : Injective C := fun p p' hpp => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hu.injective (e.injective hpp))
    exact Prod.ext h₁ (hqi h₂)
  have hq₂ : ∀ t, 0 ≤ q t ↔ 0 ≤ t := fun t => by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact iff_of_false (not_le.2 (((hqs t).2 ht.le).lt_of_ne
        fun he => ht.ne (hqi (he.trans hq0.symm)))) (not_le.2 ht)
    · simp [hq0]
    · exact iff_of_true (not_le.1 fun hle => ((hqs t).1 hle).not_gt ht).le ht.le
  have h₁ : ∀ p t, C (p, t) ∈ e '' H₁ ↔ t ≤ 0 := fun p t =>
    e.injective.mem_set_image.trans ((hu₁ _ _).trans (hqs t))
  have h₂ : ∀ p t, C (p, t) ∈ e '' H₂ ↔ 0 ≤ t := fun p t =>
    e.injective.mem_set_image.trans ((hu₂ _ _).trans (hq₂ t))
  have hlev : ∀ p : X, Diag.level C p = e p := fun p => by
    show e (u (p, q 0)) = e p
    rw [hq0, hu0]
  have hr : range (Diag.level C) = e '' H₁ ∩ e '' H₂ := by
    rw [funext hlev, ← image_inter e.injective]
    exact (range_comp e Subtype.val).trans (congrArg (e '' ·) Subtype.range_coe)
  -- a Riemann surface with bands round the circles
  obtain ⟨oX, hoX⟩ :=
    Diag.exists_orientation_preserves_collar (Manifold.Orientation.ofOther oT) o hC
  have htype : Surface.IsOfType X g 0 0 := by
    obtain ⟨e₂⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard g
    exact Surface.isOfType_of_homeomorph_standard (eX.trans e₂)
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    Diag.exists_generic_complexStructure htype oX (P := ∅) finite_empty
  obtain ⟨x₀, hx₀⟩ := hAc.nonempty
  set w : S := Φ.symm x₀
  have hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Φ.symm ∘ f i) := fun i =>
    Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm (hf i)
  have hcK : ∀ i, Disjoint (range (Φ.symm ∘ f i)) {w} := fun i => by
    rw [disjoint_singleton_right, range_comp,
      (show Injective ⇑Φ.symm from Φ.symm.injective).mem_set_image, hfr]
    exact fun hm => hx₀ (mem_iUnion_of_mem i hm)
  have hsys : Isotopy.IsCircleSystem ({w} : Set S) fun i => (Φ.symm ∘ f i) ∘ Circle.exp :=
    Isotopy.isCircleSystem_comp_exp hc (fun i j hij => by
      simpa only [range_comp, hfr] using
        (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2 (hAd hij)) hcK
  obtain ⟨G, hGb, hG0, hGK, hGd⟩ := Isotopy.exists_isBand hsys.contMDiff hsys.periodic
    hsys.velocity_ne_zero hsys.injective hsys.disjoint isClosed_singleton
    fun i => disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hsys.notMem i θ
  have hG : Isotopy.IsBandFamily ({w} : Set S) G := ⟨hGb, hGd, hGK⟩
  -- the two families of waves
  set v : ℝ × ℝ := (1 / 2, 0)
  have h0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hv : |v.1| + |v.2| < 1 := by norm_num [v]
  have hne : (0 : ℝ × ℝ) ≠ v := fun he => by
    have := congrArg Prod.fst he
    norm_num [v] at this
  have hs0 := hG.isCircleSystem_waveGraph h0
  have hsv := hG.isCircleSystem_waveGraph hv
  let α : Fin g → Circle → X := fun i => Φ ∘ Isotopy.bandCurve G 0 i
  let β : Fin g → Circle → X := fun i => Φ ∘ Isotopy.bandCurve G v i
  have hexp : Surjective Circle.exp := fun z => ⟨_, Circle.exp_arg z⟩
  have hcore : ∀ i, range (Isotopy.bandCurve G 0 i) = Φ.symm '' range (A i) := fun i => by
    rw [hG.range_bandCurve_zero, ← hfr, ← range_comp]
    simp only [hG0]
    exact hexp.range_comp _
  have hα : ∀ i, range (α i) = range (A i) := fun i => by
    rw [range_comp, hcore, image_image]
    simp only [Φ.apply_symm_apply, image_id']
  obtain ⟨Dt, hDt, -, hDt0, -, hDr⟩ := BP.exists_diffeotopy_of_isSmoothCircleIsotopy
    (isClosed_singleton (x := w)) isCompact_univ (subset_univ _)
    (hG.isSmoothCircleIsotopy_bandCurve h0 hv)
  have hmoved : ∀ i, ∃ j, range (Isotopy.bandCurve G v i) =
      Dt 1 '' range (Isotopy.bandCurve G 0 j) := fun i => by
    obtain ⟨j, hj⟩ : range (Isotopy.bandCurve G v i) ∈
        range (fun j => Dt 1 '' range (Isotopy.bandCurve G 0 j)) := hDr ▸ ⟨i, rfl⟩
    exact ⟨j, hj.symm⟩
  have hunion : (⋃ i, range (β i)) = (Φ ∘ Dt 1 ∘ Φ.symm) '' ⋃ i, range (A i) := by
    have e1 : (⋃ i, range (Isotopy.bandCurve G v i)) =
        ⋃ j, Dt 1 '' range (Isotopy.bandCurve G 0 j) := by
      rw [← sUnion_range, ← sUnion_range, hDr]
      rfl
    simp only [β, range_comp, ← image_iUnion, e1]
    simp only [hcore, image_iUnion, image_image, comp_apply]
  have hβc : IsConnected (⋃ i, range (β i))ᶜ := by
    rw [hunion, ← image_compl_eq (show Bijective (⇑Φ ∘ ⇑(Dt 1) ∘ ⇑Φ.symm) from
      Φ.bijective.comp ((Dt 1).bijective.comp Φ.symm.bijective))]
    exact hAc.image _
      (Φ.continuous.comp ((Dt 1).continuous.comp Φ.symm.continuous)).continuousOn
  -- discs for the moved circles
  have hdisc : ∀ i, Bridge.BoundsSingularDisc (e '' H₂) (Diag.level C '' range (β i)) := fun i => by
    obtain ⟨j, hj⟩ := hmoved i
    obtain ⟨F, hF, hF₂, -, hFb⟩ := h.upper_bounds j
    have hι : IsEmbedding fun p : S => e (Φ p : M) :=
      e.isEmbedding.comp (IsEmbedding.subtypeVal.comp Φ.toHomeomorph.isEmbedding)
    have h0d : Bridge.BoundsSingularDisc (e '' H₂)
        ((fun p : S => e (Φ p : M)) '' range (Isotopy.bandCurve G 0 j)) := by
      refine Bridge.BoundsSingularDisc.of_disc (e := e ∘ a j)
        (e.isEmbedding.comp (h.upper_isEmbedding j)) ?_ (F := e ∘ F)
        (e.continuous.comp hF.continuous)
        (fun z => mem_image_of_mem e (hF₂ (mem_range_self z)))
        fun z s hzs => congrArg e (hFb z s hzs)
      rw [hcore, image_image, ← range_comp]
      simp only [Φ.apply_symm_apply]
      rfl
    have h1d := Bridge.BoundsSingularDisc.of_homotopy hι
      (fun p => mem_image_of_mem e (Φ p).2.2) (Φ := fun τ => Dt τ)
      hDt.continuous hDt0 (Dt 1).toHomeomorph.isEmbedding
      (hs0.isSmoothEmbedding_circleDescent j).isEmbedding rfl h0d
    have e2 : Diag.level C '' range (β i) =
        (fun p : S => e (Φ p : M)) '' (Dt 1 '' range (Isotopy.bandCurve G 0 j)) := by
      rw [← hj, range_comp, image_image]
      exact image_congr fun p _ => hlev (Φ p)
    exact e2 ▸ h1d
  -- the diagram
  have hβe : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (β i) := fun i =>
    Surgery.isSmoothEmbedding_symm_comp Φ (hsv.isSmoothEmbedding_circleDescent i)
  have hαe : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (α i) := fun i =>
    Surgery.isSmoothEmbedding_symm_comp Φ (hs0.isSmoothEmbedding_circleDescent i)
  have hw : Φ w ∉ (⋃ i, range (α i)) ∪ ⋃ i, range (β i) := by
    simp only [mem_union, mem_iUnion, α, β, range_comp,
      (show Injective ⇑Φ from Φ.injective).mem_set_image,
      hG.range_bandCurve, mem_range, not_or, not_exists]
    exact ⟨fun i θ he => hG.notMem i _ ((Isotopy.abs_wave_le _ θ).trans_lt h0) he,
      fun i θ he => hG.notMem i _ ((Isotopy.abs_wave_le _ θ).trans_lt hv) he⟩
  have hd : Diag.IsSmoothDiagram o g 1 oX C (e '' H₁) (e '' H₂) α β ![Φ w] := by
    refine Diag.isSmoothDiagram_one (h.isHeegaardSplitting.image e) hC hCi hoX h₁ h₂ hr hαe hβe
      (fun i j hij => by simpa only [hα] using hAd hij) ?_ (by simpa only [hα] using hAc) hβc
      (fun i => ?_) (fun i => ?_) ?_ hw
    · intro i j hij
      simpa only [β, range_comp, Isotopy.bandCurve, Manifold.range_circleDescent (hsv.periodic _)]
        using (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (hsv.disjoint hij)
    · obtain ⟨F, hF, hF₁, -, hFb⟩ := h.lower_bounds i
      have hd0 : Bridge.BoundsSingularDisc (e '' H₁) (Diag.level C '' range (α i)) := by
        refine Bridge.BoundsSingularDisc.of_disc (e := e ∘ a i)
          (e.isEmbedding.comp (h.lower_isEmbedding i)) ?_ (F := e ∘ F)
          (e.continuous.comp hF.continuous)
          (fun z => mem_image_of_mem e (hF₁ (mem_range_self z)))
          fun z s hzs => congrArg e (hFb z s hzs)
        rw [hα, funext hlev, ← range_comp]
        rfl
      have hle : IsEmbedding (Diag.level C ∘ α i) := by
        rw [funext hlev]
        exact e.isEmbedding.comp (IsEmbedding.subtypeVal.comp (hαe i).isEmbedding)
      obtain ⟨F', hF', hF'T, hF'e⟩ := hd0 _ hle (range_comp _ _)
      exact ⟨F', hF', range_subset_iff.2 hF'T, hF'e⟩
    · have hle : IsEmbedding (Diag.level C ∘ β i) := by
        rw [funext hlev]
        exact e.isEmbedding.comp (IsEmbedding.subtypeVal.comp (hβe i).isEmbedding)
      obtain ⟨F', hF', hF'T, hF'e⟩ := hdisc i _ hle (range_comp _ _)
      exact ⟨F', hF', range_subset_iff.2 hF'T, hF'e⟩
    · intro i j s t hst
      refine Surgery.exists_axesChart_of_velocity Φ (hαe i) (hβe j) hst ?_
      have hs : ∀ γ : Circle → S, Φ.symm ∘ Φ ∘ γ = γ := fun γ =>
        funext fun x => Φ.symm_apply_apply (γ x)
      simp only [α, β, hs]
      exact (hG.isTransverse_waveGraph h0 hv hne).velocity_circleDescent hs0 hsv i j s t
        (Φ.injective hst)
  let D := hd.toPointedDiagram (Φ := Φ) hoS hΦ (show 0 < g + 1 - 1 from hg)
  have hDw : range D.w = {w} := by
    rw [show range D.w = range (Φ.symm ∘ ![Φ w]) from rfl, range_comp, Matrix.range_cons,
      Matrix.range_empty, union_empty, image_singleton]
    exact congrArg _ (Φ.symm_apply_apply w)
  have hrange : ∀ (u : ℝ × ℝ) i, range (Φ.symm ∘ Φ ∘ Isotopy.bandCurve G u i) =
      range (Isotopy.bandCurve G u i) := fun u i =>
    congrArg range (funext fun x => Φ.symm_apply_apply _)
  obtain ⟨G', hG', -⟩ := Isotopy.exists_isBandPair_wave (D := D) (G := G) (hDw ▸ hG) h0 hv hne
    (fun i => hrange 0 i) fun i => hrange v i
  exact ⟨D, G', rfl, hd.isDiagramOf hoS hΦ _, rfl, hG'⟩

end FloerAnalysis.BDC

end
