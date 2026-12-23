/-
A composite of a cobordism of linked balls with a cylinder is the cobordism, up to isotopy.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.ChartEquivalence
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Proofs.Composites
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Proofs.StraightEnds
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.RegionDiffeomorph
import Canon.Lemmas.FloerLinks.Ball.Proofs.CompositeReading.Glue
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Unit laws for cobordisms of linked balls

A composite of a cobordism of linked balls with a cylinder, on either side, is equivalent to the
cobordism: in product coordinates the surface has a longer straight end and nothing else is changed.
If the surfaces are framed, then the framing is made straight at that end first.

## Main results

* `AdditionalLemmas.LinkedBalls.exists_isAnnulusChart_union`: product coordinates of a union.
* `AdditionalLemmas.LinkedBalls.equivalent_of_union`: composites are known by their surface and framing.
* `AdditionalLemmas.LinkedBalls.equivalent_of_cylinder_isComposite`,
  `AdditionalLemmas.LinkedBalls.equivalent_of_isComposite_cylinder`: the two laws.
-/

open scoped Manifold ContDiff
open Set Function Metric Manifold FoamCat FurtherNotions.LinkedBalls FloerLinks.Ball
  FloerLinks.LinkedBall

noncomputable section

namespace AdditionalLemmas.LinkedBalls

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {X Y Z : BallLink} {framed : Bool}

/-- **Coordinates of a union.**  Matched product coordinates of two cobordisms are the two halves of
those of some union, after a diffeomorphism of the middle ball that fixes its sphere and the inner
ball. -/
theorem exists_isAnnulusChart_union {f : BallCobordism X Y} {g : BallCobordism Y Z}
    {Θ : sphere (0 : E4) 1 × ℝ → Y.space} {Θ' : sphere (0 : E4) 1 × ℝ → Z.space}
    (hΘ : f.IsAnnulusChart Θ) (hΘ' : g.IsAnnulusChart Θ')
    (hm : ∀ p, g.embedding (Θ (p, 1)) = Θ' (p, 0)) :
    ∃ (h : BallCobordism X Z) (G : sphere (0 : E4) 1 × ℝ → Z.space)
      (φ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space), h.IsAnnulusChart G ∧
      (∀ p, ∀ t ∈ Icc (0 : ℝ) 1, G (p, t / 2) = g.embedding (φ (Θ (p, t))) ∧
        (G (p, t / 2) ∈ h.surface.carrier ↔ Θ (p, t) ∈ f.surface.carrier)) ∧
      (∀ p, ∀ t ∈ Icc (0 : ℝ) 1, G (p, (t + 1) / 2) = Θ' (p, t) ∧
        (G (p, (t + 1) / 2) ∈ h.surface.carrier ↔ Θ' (p, t) ∈ g.surface.carrier)) ∧
      (∀ x, h.embedding x = g.embedding (f.embedding x)) ∧
      (∀ y ∈ (𝓡∂ 4).boundary Y.space, φ y = y) ∧ (∀ x, φ (f.embedding x) = f.embedding x) ∧
      h.surface.frames = g.surface.frames ∪
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ y))
          (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ y)) '' f.surface.frames := by
  obtain ⟨h, φ, -, hemb, hcar, hfr, hbd, hfix, hagree, hG⟩ :=
    exists_isComposite_gluedCoordinates hΘ hΘ' hm
  refine ⟨h, _, φ, hG, fun p t ht => ?_, fun p t ht => ?_, hemb, hbd, hfix, hfr⟩
  · rw [gluedCoordinates_lower _ _ (show t / 2 ≤ 1 / 2 by linarith [ht.2])]
    simp only [show 2 * (t / 2) = t by ring, true_and]
    exact mem_composite_lower hbd hcar _
  · rw [gluedCoordinates_upper hagree (show 1 / 2 ≤ (t + 1) / 2 by linarith [ht.1])]
    simp only [show 2 * ((t + 1) / 2) - 1 = t by ring, true_and]
    exact mem_composite_upper hbd hcar (hΘ'.2.2.2.1.le (mem_image_of_mem Θ' ⟨mem_univ _, ht⟩))

/-- A framing in the union of the framings of two cobordisms along their union is that union. -/
theorem framing_eq_union {f : BallCobordism X Y framed} {g : BallCobordism Y Z framed}
    {k : BallCobordism X Z framed} (hfg : f.outer = g.inner)
    {φ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} (hφ : ∀ y ∈ (𝓡∂ 4).boundary Y.space, φ y = y)
    (hk : k.surface.frames = g.surface.frames ∪
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ y))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ y)) '' f.surface.frames)
    (hN : k.framing ⊆ g.framing ∪
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (fun y => g.embedding (φ y)) '' f.framing) :
    k.framing = g.framing ∪
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (fun y => g.embedding (φ y)) '' f.framing := by
  cases framed with
  | false => simp
  | true =>
    have hs := g.contMDiff_embedding'
    -- the two parts agree where they meet
    have hcross : ∀ v ∈ g.framing, ∀ u ∈ f.framing, g.embedding (φ u.proj) = v.proj →
        tangentMap (𝓡∂ 4) (𝓡∂ 4) (fun y => g.embedding (φ y)) u = v := fun v hv u hu huv => by
      have hb : φ u.proj ∈ (𝓡∂ 4).boundary Y.space := Y.link_subset_boundary'
        (g.mem_link_of_embedding_mem (huv ▸ g.proj_mem_carrier hv))
      have hu' : u.proj ∈ (𝓡∂ 4).boundary Y.space := φ.injective (hφ _ hb) ▸ hb
      have huo : u ∈ f.outer := f.outer_eq.ge ⟨hu, hu'⟩
      exact g.bijOn_framing.injOn (mem_of_eq_of_mem (tangentMap_eq_of_eqOn_boundary
        (hs.comp φ.contMDiff) hs (fun y hy => congrArg g.embedding (hφ y hy))
        (f.mem_boundaryTangentSpace_of_mem_outer huo).1 hu') (g.inner_eq.le (hfg.le huo))) hv huv
    refine hN.antisymm fun v hv => ?_
    obtain ⟨u, hu, huv⟩ := k.bijOn_framing.surjOn (show v.proj ∈ k.surface.carrier by
      rw [FurtherNotions.RadialUnits.carrier_eq_image_frames, hk, image_union,
        ← FurtherNotions.RadialUnits.carrier_eq_image_frames, image_image]
      rcases hv with hv | ⟨w, hw, rfl⟩
      · exact Or.inl (g.proj_mem_carrier hv)
      · obtain ⟨q, hq, hqw⟩ := (FurtherNotions.RadialUnits.carrier_eq_image_frames f.surface).le
          (f.proj_mem_carrier hw)
        exact Or.inr ⟨q, hq, congrArg (fun y => g.embedding (φ y)) hqw⟩)
    refine (?_ : u = v) ▸ hu
    rcases hN hu with hu' | ⟨u, hu', rfl⟩ <;> rcases hv with hv | ⟨v, hv, rfl⟩
    · exact g.bijOn_framing.injOn hu' hv huv
    · exact (hcross _ hu' v hv huv.symm).symm
    · exact hcross _ hv u hu' huv
    · exact congrArg _ (f.bijOn_framing.injOn hu' hv (φ.injective (g.injective_embedding' huv)))

/-- **Composites are known by their surface and framing.**  The union of two cobordisms, of which
one may first be moved by a diffeomorphism that fixes both its spheres, is equivalent to every
composite of equivalent ones. -/
theorem equivalent_of_union {f f' : BallCobordism X Y framed} {g g' : BallCobordism Y Z framed}
    {h k : BallCobordism X Z framed} (hh : h.IsComposite f g) (hf : f.Equivalent f')
    (hg : g.Equivalent g') {φ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}
    (hφ : ∀ y ∈ (𝓡∂ 4).boundary Y.space, φ y = y)
    (hφf : ∀ x, φ (f'.embedding x) = f'.embedding x)
    (he : ∀ x, k.embedding x = g'.embedding (f'.embedding x))
    (hk : k.surface.frames = g'.surface.frames ∪
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g'.embedding (φ y))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g'.embedding (φ y)) '' f'.surface.frames)
    (hN : k.framing ⊆ g'.framing ∪
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (fun y => g'.embedding (φ y)) '' f'.framing) : h.Equivalent k := by
  have hs := g'.contMDiff_embedding'
  let f₁ := carry f' f' φ hφ (fun x _ => hφf x)
    ((image_image _ _ _).trans (image_congr fun x _ => hφf x))
  have hf₁ : f'.Equivalent f₁ := equivalent_iff_exists_isRegionDiffeomorph.2 ⟨φ,
    isRegionDiffeomorph_of_diffeomorph hφ (fun x _ => hφf x) rfl rfl, image_congr fun v hv =>
      tangentMapWithin_eq_of_eqOn φ.contMDiff isOpen_univ (fun _ _ => rfl)
        ⟨mem_univ _, f'.surface_subset' (f'.proj_mem_carrier hv)⟩⟩
  refine equivalent_of_isComposite (Equivalent.trans hf hf₁) hg hh
    (FurtherNotions.RadialUnits.isComposite_of_frames_eq he (hk.trans ?_)
      ((framing_eq_union ?_ hφ hk hN).trans ?_))
  · exact congrArg (_ ∪ ·) (image_frames_comp hs φ.contMDiff _).symm
  · exact hf.framings_eq.2.symm.trans (hh.framings_eq.2.1.trans hg.framings_eq.1)
  · exact congrArg (_ ∪ ·) (image_framing_comp hs φ.contMDiff _).symm

/-- Product coordinates are smooth on every sphere. -/
theorem contMDiff_coordinates {f : BallCobordism X Y} {Θ : sphere (0 : E4) 1 × ℝ → Y.space}
    (hΘ : f.IsAnnulusChart Θ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun p => Θ (p, t) :=
  hΘ.1.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun _ => ⟨mem_univ _, ht⟩

/-- A diffeomorphism of regions that changes one product coordinates into others carries the framing
into a set of vectors, if it does so where it is the smooth map `Ξ` of the outer ball, and if
elsewhere the framing is tangent to the spheres of the first coordinates and the corresponding
vectors of the others are in the set. -/
theorem image_framing_subset {f : BallCobordism X Y framed}
    {Θ G : sphere (0 : E4) 1 × ℝ → Y.space} (hΘ : f.unframe.IsAnnulusChart Θ)
    {D Ξ : Y.space → Y.space} (hD : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ D (region f)) {l : ℝ → ℝ}
    (hDΘ : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, D (Θ (p, s)) = G (p, l s))
    (hΞ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ Ξ) {O : Set Y.space} (hO : IsOpen O)
    (hDΞ : ∀ y ∈ O ∩ region f, D y = Ξ y) {N : Set (TangentBundle (𝓡∂ 4) Y.space)}
    (hΞN : ∀ v ∈ f.framing, tangentMap (𝓡∂ 4) (𝓡∂ 4) Ξ v ∈ N)
    (hN : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, Θ (p, s) ∉ O → ∀ v ∈ f.framing, v.proj = Θ (p, s) →
      ∃ w, tangentMap (𝓡 3) (𝓡∂ 4) (fun q => Θ (q, s)) w = v ∧
        tangentMap (𝓡 3) (𝓡∂ 4) (fun q => G (q, l s)) w ∈ N) :
    tangentMapWithin (𝓡∂ 4) (𝓡∂ 4) D (region f) '' f.framing ⊆ N := by
  rintro _ ⟨v, hv, rfl⟩
  have hvr : v.proj ∈ region f := f.surface_subset' (f.proj_mem_carrier hv)
  by_cases hvO : v.proj ∈ O
  · rw [tangentMapWithin_eq_of_eqOn hΞ hO hDΞ ⟨hvO, hvr⟩]
    exact hΞN v hv
  obtain ⟨⟨p, s⟩, ⟨-, hs⟩, hp⟩ := hΘ.2.2.2.1.ge hvr
  obtain ⟨w, rfl, hw⟩ := hN p s hs (hp ▸ hvO) v hv hp.symm
  refine mem_of_eq_of_mem ?_ hw
  have hΘr : ∀ q, Θ (q, s) ∈ region f := fun q => hΘ.2.2.2.1.le
    (mem_image_of_mem Θ ⟨mem_univ _, hs⟩)
  have hd := ((hD _ (hΘr w.proj)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h := hasMFDerivWithinAt_univ.1 (HasMFDerivWithinAt.comp w.proj (u := region f) hd
    ((contMDiff_coordinates hΘ hs).mdifferentiable (by simp) _).hasMFDerivAt.hasMFDerivWithinAt
    fun q _ => hΘr q)
  rw [show (D ∘ fun q => Θ (q, s)) = fun q => G (q, l s) from funext fun q => hDΘ q s hs] at h
  exact Bundle.TotalSpace.ext (hDΘ _ s hs) (heq_of_eq (DFunLike.congr_fun h.mfderiv w.2).symm)

/-- **A cylinder inside changes nothing.** -/
theorem equivalent_of_cylinder_isComposite {f h : BallCobordism X Y framed}
    {c : BallCobordism X X framed} (hc : IsCylinder c) (hh : h.IsComposite c f) :
    h.Equivalent f := by
  obtain ⟨Θ, hΘ, hb, hcS, hcN⟩ := hc.exists_isAnnulusChart
  obtain ⟨Θ', hΘ', hm⟩ := exists_matched_chart f.unframe hΘ
  obtain ⟨f', δ, hδ, hff', hfu, hst⟩ := exists_equivalent_straight hΘ' (Or.inl rfl)
  rw [← hfu] at hΘ' hm
  replace hm : ∀ p, f'.embedding (Θ (p, 1)) = Θ' (p, 0) := hm
  obtain ⟨k₀, G, φ, hG, hlo, hup, he, hφ, hφc, hfr⟩ := exists_isAnnulusChart_union hΘ hΘ' hm
  obtain ⟨ε, hε, hprod⟩ := hΘ'.2.2.2.2.2.2
  obtain ⟨a, ha, ha1, haε, haδ⟩ : ∃ a : ℝ, 0 < a ∧ 2 * a < 1 ∧ 2 * a < ε ∧ 2 * a < δ :=
    ⟨min (min ε δ) 1 / 3, by positivity, by linarith [min_le_right (min ε δ) 1],
      by linarith [min_le_left (min ε δ) 1, min_le_left ε δ, lt_min hε hδ],
      by linarith [min_le_left (min ε δ) 1, min_le_right ε δ, lt_min hε hδ]⟩
  obtain ⟨l, hl, hl', hl0, hl1⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := id) (g := fun s => (s + 1) / 2) contDiff_id ((contDiff_id.add contDiff_const).div_const _)
    (by simp) (by simp) (a := 0) (b := a) ha (by simp; positivity)
  have hmono : StrictMono l := strictMono_of_deriv_pos hl'
  have hla : ∀ s ∈ Icc (0 : ℝ) a, 0 ≤ l s ∧ l s ≤ (a + 1) / 2 := fun s hs =>
    ⟨(hl0 0 le_rfl).ge.trans (hmono.monotone hs.1), (hmono.monotone hs.2).trans_eq (hl1 a le_rfl)⟩
  -- the straight end
  have hend : ∀ p, ∀ t ∈ Icc (0 : ℝ) (2 * a), Θ' (p, t) ∈ f'.surface.carrier ↔
      Θ (p, 1) ∈ X.link.carrier := fun p t ht =>
    ((hprod p t ⟨ht.1, by linarith [ht.2]⟩).1 (by linarith [ht.2])).trans (by
      rw [← hm]
      exact f'.injective_embedding'.mem_set_image)
  have hS : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, Θ' (p, s) ∈ f'.surface.carrier ↔
      G (p, l s) ∈ k₀.surface.carrier := fun p s hs => by
    rcases le_or_gt a s with h | h
    · rw [hl1 s h]
      exact (hup p s hs).2.symm
    · obtain ⟨h0, h1⟩ := hla s ⟨hs.1, h.le⟩
      rw [hend p s ⟨hs.1, by linarith⟩]
      rcases le_or_gt (l s) (1 / 2) with h2 | h2
      · have := (hlo p (2 * l s) ⟨by linarith, by linarith⟩).2
        rw [show 2 * l s / 2 = l s by ring] at this
        exact (this.trans (hcS p _ ⟨by linarith, by linarith⟩)).symm
      · have := (hup p (2 * l s - 1) ⟨by linarith, by linarith⟩).2
        rw [show (2 * l s - 1 + 1) / 2 = l s by ring] at this
        exact (this.trans (hend p _ ⟨by linarith, by linarith⟩)).symm
  obtain ⟨D, O, hD, hDΘ, hO, hJO, hDΞ⟩ := exists_isRegionDiffeomorph_of_isAnnulusChart (Ξ := id)
    (J := Ioi a) hΘ' hG (fun p => by simpa using (hup p 1 ⟨zero_le_one, le_rfl⟩).1)
    (fun p x hx e => by
      rw [← hm] at e
      have h := (hlo p 0 ⟨le_rfl, zero_le_one⟩).1
      rw [zero_div] at h
      rw [h, hb, f'.injective_embedding' e, he]
      exact congrArg f'.embedding (hφc x)) hl hl' (hl0 0 le_rfl)
    (by rw [hl1 1 (by linarith)]; norm_num) hS contMDiff_id
    (by simpa using hfr ▸ subset_union_left) isOpen_Ioi
    (fun p s hs => by rw [hl1 s hs.1.le, (hup p s hs.2).1, id]) fun p s hs hS => by
      rcases lt_or_ge a s with h | h
      · exact ⟨s, ⟨h, hs⟩, by simpa using hS⟩
      · refine ⟨2 * a, ⟨show a < 2 * a by linarith, by linarith, by linarith⟩, fun r hr => ?_⟩
        rw [uIcc_of_le (by linarith)] at hr
        exact (hend p r ⟨hs.1.trans hr.1, hr.2⟩).2 ((hend p s ⟨hs.1, by linarith⟩).1 hS)
  obtain ⟨k, hk, ke, -, kf, kn⟩ := exists_equivalent_of_isRegionDiffeomorph (f := f') (f' := k₀)
    (D := D) ⟨hD.1, hD.2, hD.3, hD.4, hD.5, hD.6, hD.7, hD.8⟩
  refine Equivalent.trans (equivalent_of_union hh (Equivalent.refl c false) hff' hφ hφc
    (fun x => ke ▸ he x) (kf.trans hfr) ?_) (Equivalent.trans (Equivalent.symm hk)
      (Equivalent.symm hff'))
  rw [kn]
  refine image_framing_subset hΘ' hD.1 hDΘ contMDiff_id hO hDΞ (fun v hv => Or.inl ?_)
    fun p s hs hsO v hv hvp => ?_
  · rwa [tangentMap_id]
  have hsa : s ≤ a := not_lt.1 fun h => hsO (hJO p s ⟨h, hs⟩)
  obtain ⟨w, hw, hwN⟩ := hst p s hs (by rw [sub_zero, abs_of_nonneg hs.1]; linarith) v hv hvp
  refine ⟨w, hw, ?_⟩
  obtain ⟨h0, h1⟩ := hla s ⟨hs.1, hsa⟩
  rcases le_total (1 / 2) (l s) with h2 | h2
  · have hr : 2 * l s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [show (fun q => G (q, l s)) = fun q => Θ' (q, 2 * l s - 1) from
      funext fun q => (congrArg (fun r => G (q, r)) (by ring)).trans (hup q _ hr).1]
    exact Or.inl (hwN _ hr (by rw [sub_zero, abs_of_nonneg hr.1]; linarith))
  · have hr : 2 * l s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hφs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun y => f'.embedding (φ y) :=
      f'.contMDiff_embedding'.comp φ.contMDiff
    rw [show (fun q => G (q, l s)) = (fun y => f'.embedding (φ y)) ∘ fun q => Θ (q, 2 * l s) from
      funext fun q => (congrArg (fun r => G (q, r)) (by ring)).trans (hlo q _ hr).1,
      tangentMap_comp (hφs.mdifferentiable (by simp))
        ((contMDiff_coordinates hΘ hr).mdifferentiable (by simp))]
    refine Or.inr (mem_image_of_mem _ (hcN w ?_ _ hr))
    rw [hh.framings_eq.2.1, hff'.framings_eq.1, f'.inner_eq, mem_preimage, ← comp_apply
      (f := tangentMap (𝓡∂ 4) (𝓡∂ 4) f'.embedding), ← tangentMap_comp
      (f'.contMDiff_embedding'.mdifferentiable (by simp))
      ((contMDiff_coordinates hΘ ⟨zero_le_one, le_rfl⟩).mdifferentiable (by simp)),
      show f'.embedding ∘ (fun q => Θ (q, 1)) = fun q => Θ' (q, 0) from funext hm]
    exact hwN 0 ⟨le_rfl, zero_le_one⟩ (by simpa)

/-- **A cylinder outside changes nothing.** -/
theorem equivalent_of_isComposite_cylinder {f h : BallCobordism X Y framed}
    {c : BallCobordism Y Y framed} (hc : IsCylinder c) (hh : h.IsComposite f c) :
    h.Equivalent f := by
  obtain ⟨Φ, hΦ, hb, hcS, hcN⟩ := hc.exists_isAnnulusChart
  obtain ⟨Θ, hΘ, hm⟩ : ∃ Θ, f.unframe.IsAnnulusChart Θ ∧ ∀ p, Θ (p, 1) = Φ (p, 1) := by
    obtain ⟨Θ, hΘ⟩ := exists_isAnnulusChart f.unframe
    obtain ⟨m, hms, hmb, hmp, hm⟩ := exists_preserves_comp_eq (contMDiff_top hΘ)
      hΘ.2.2.2.2.1 (contMDiff_top hΦ) hΦ.2.2.2.2.1
    exact ⟨_, isAnnulusChart_comp_prodMap hΘ hms hmb hmp, congrFun hm⟩
  obtain ⟨f', δ, hδ, hff', hfu, hst⟩ := exists_equivalent_straight hΘ (Or.inr rfl)
  rw [← hfu] at hΘ
  obtain ⟨k₀, G, φ, hG, hlo, hup, he, hφ, hφf, hfr⟩ := exists_isAnnulusChart_union hΘ hΦ
    fun p => (congrArg c.embedding (hm p)).trans (hb p).symm
  obtain ⟨ε, hε, hprod⟩ := hΘ.2.2.2.2.2.2
  obtain ⟨a, ha, ha1, haε, haδ⟩ : ∃ a : ℝ, 0 < a ∧ 2 * a < 1 ∧ 2 * a < ε ∧ 2 * a < δ :=
    ⟨min (min ε δ) 1 / 3, by positivity, by linarith [min_le_right (min ε δ) 1],
      by linarith [min_le_left (min ε δ) 1, min_le_left ε δ, lt_min hε hδ],
      by linarith [min_le_left (min ε δ) 1, min_le_right ε δ, lt_min hε hδ]⟩
  obtain ⟨l, hl, hl', hl0, hl1⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := fun s => s / 2) (g := id) (contDiff_id.div_const _) contDiff_id (by simp) (by simp)
    (a := 1 - a) (b := 1) (by linarith) (by simp; linarith)
  have hmono : StrictMono l := strictMono_of_deriv_pos hl'
  have hla : ∀ s ∈ Icc (1 - a) 1, (1 - a) / 2 ≤ l s ∧ l s ≤ 1 := fun s hs =>
    ⟨(hl0 _ le_rfl).ge.trans (hmono.monotone hs.1), (hmono.monotone hs.2).trans_eq (hl1 1 le_rfl)⟩
  -- the straight end
  have hend : ∀ p, ∀ t ∈ Icc (1 - 2 * a) 1, Θ (p, t) ∈ f'.surface.carrier ↔
      Θ (p, 1) ∈ Y.link.carrier := fun p t ht =>
    (hprod p t ⟨by linarith [ht.1], ht.2⟩).2 (by linarith [ht.1])
  have hS : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, Θ (p, s) ∈ f'.surface.carrier ↔
      G (p, l s) ∈ k₀.surface.carrier := fun p s hs => by
    rcases le_or_gt s (1 - a) with h | h
    · rw [hl0 s h]
      exact (hlo p s hs).2.symm
    · obtain ⟨h0, h1⟩ := hla s ⟨h.le, hs.2⟩
      rw [hend p s ⟨by linarith, hs.2⟩]
      rcases le_or_gt (l s) (1 / 2) with h2 | h2
      · have := (hlo p (2 * l s) ⟨by linarith, by linarith⟩).2
        rw [show 2 * l s / 2 = l s by ring] at this
        exact (this.trans (hend p _ ⟨by linarith, by linarith⟩)).symm
      · have := (hup p (2 * l s - 1) ⟨by linarith, by linarith⟩).2
        rw [show (2 * l s - 1 + 1) / 2 = l s by ring] at this
        rw [hm]
        exact (this.trans (hcS p _ ⟨by linarith, by linarith⟩)).symm
  have hφs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun y => c.embedding (φ y) :=
    c.contMDiff_embedding'.comp φ.contMDiff
  obtain ⟨D, O, hD, hDΘ, hO, hJO, hDΞ⟩ := exists_isRegionDiffeomorph_of_isAnnulusChart
    (J := Iio (1 - a)) hΘ hG
    (fun p => by simpa [hm] using (hup p 1 ⟨zero_le_one, le_rfl⟩).1)
    (fun p x hx e => by
      have h := (hlo p 0 ⟨le_rfl, zero_le_one⟩).1
      rw [zero_div] at h
      rw [h, e, he]
      exact congrArg c.embedding (hφf x)) hl hl' (by rw [hl0 0 (by linarith), zero_div])
    (hl1 1 le_rfl) hS hφs (hfr ▸ subset_union_right) isOpen_Iio
    (fun p s hs => by rw [hl0 s hs.1.le]; exact (hlo p s hs.2).1) fun p s hs hS => by
      rcases lt_or_ge s (1 - a) with h | h
      · exact ⟨s, ⟨h, hs⟩, by simpa using hS⟩
      · refine ⟨1 - 2 * a, ⟨show 1 - 2 * a < 1 - a by linarith, by linarith, by linarith⟩,
          fun r hr => ?_⟩
        rw [uIcc_of_ge (by linarith)] at hr
        exact (hend p r ⟨hr.1, hr.2.trans hs.2⟩).2 ((hend p s ⟨by linarith, hs.2⟩).1 hS)
  obtain ⟨k, hk, ke, -, kf, kn⟩ := exists_equivalent_of_isRegionDiffeomorph (f := f') (f' := k₀)
    (D := D) ⟨hD.1, hD.2, hD.3, hD.4, hD.5, hD.6, hD.7, hD.8⟩
  refine Equivalent.trans (equivalent_of_union hh hff' (Equivalent.refl c false) hφ hφf
    (fun x => ke ▸ he x) (kf.trans hfr) ?_) (Equivalent.trans (Equivalent.symm hk)
      (Equivalent.symm hff'))
  rw [kn]
  refine image_framing_subset hΘ hD.1 hDΘ hφs hO hDΞ
    (fun v hv => Or.inr (mem_image_of_mem _ hv)) fun p s hs hsO v hv hvp => ?_
  have hsa : 1 - a ≤ s := not_lt.1 fun h => hsO (hJO p s ⟨h, hs⟩)
  obtain ⟨w, hw, hwN⟩ := hst p s hs (by rw [abs_sub_comm, abs_of_nonneg] <;> linarith [hs.2]) v hv
    hvp
  refine ⟨w, hw, ?_⟩
  obtain ⟨h0, h1⟩ := hla s ⟨hsa, hs.2⟩
  rcases le_total (l s) (1 / 2) with h2 | h2
  · have hr : 2 * l s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [show (fun q => G (q, l s)) = (fun y => c.embedding (φ y)) ∘ fun q => Θ (q, 2 * l s) from
      funext fun q => (congrArg (fun r => G (q, r)) (by ring)).trans (hlo q _ hr).1,
      tangentMap_comp (hφs.mdifferentiable (by simp))
        ((contMDiff_coordinates hΘ hr).mdifferentiable (by simp))]
    exact Or.inr (mem_image_of_mem _ (hwN _ hr (by
      rw [abs_sub_comm, abs_of_nonneg] <;> linarith)))
  · have hr : 2 * l s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [show (fun q => G (q, l s)) = fun q => Φ (q, 2 * l s - 1) from
      funext fun q => (congrArg (fun r => G (q, r)) (by ring)).trans (hup q _ hr).1]
    refine Or.inl (hcN w ?_ _ hr)
    rw [← hc.inner_eq_outer, ← hh.framings_eq.2.1, hff'.framings_eq.2, f'.outer_eq,
      show (fun q => Φ (q, 1)) = fun q => Θ (q, 1) from funext fun q => (hm q).symm]
    exact ⟨hwN 1 ⟨zero_le_one, le_rfl⟩ (by simpa), hΘ.2.2.2.2.1.2.2.1.le (mem_range_self w.proj)⟩

end AdditionalLemmas.LinkedBalls

end
