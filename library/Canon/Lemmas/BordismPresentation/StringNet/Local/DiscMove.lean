/-
A move of the square, carried to a surface by an embedded disc, is an automorphism of the surface.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscInverse
import Canon.Lemmas.BordismPresentation.StringNet.Local.SquareMove
import Canon.Lemmas.BordismPresentation.StringNet.Setting.Map

/-!
# Moves of a disc

An embedded disc carries a move of the square to a map of the surface which fixes every point off
the image of the open square.  Read in positive charts this map is a selection among affine maps
of positive determinant, so it carries discs to discs and paths to paths.

## Main definitions

* `BordismPresentation.StringNets.IsPositivelyPL`: positively piecewise linear maps of a surface.
* `BordismPresentation.StringNets.discMap`: a map of the square carried to the surface by a disc.

## Main results

* `BordismPresentation.StringNets.exists_discMove`: the automorphism of a move.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function
open BordismPresentation.StringNet
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- The map `φ` of the surface is, read in positive charts, near every point a selection among
affine maps of positive determinant. -/
def IsPositivelyPL (σ : SurfaceOrientation S) (φ : S → S) : Prop :=
  ∀ e ∈ σ.charts, ∀ e' ∈ σ.charts, ∀ x ∈ e.source, φ x ∈ e'.source →
    ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧
      ∀ᶠ x' in 𝓝 x, ∃ a ∈ A, e' (φ x') = a (e x')

/-- A positively piecewise-linear map keeps piecewise-linear maps into the surface. -/
theorem IsPositivelyPL.isPLMap_comp {φ : S → S} (hφ : IsPositivelyPL σ φ) (hc : Continuous φ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V} {f : P → S}
    (hf : PL.IsPLMap 𝓘(ℝ, ℂ) f) : PL.IsPLMap 𝓘(ℝ, ℂ) (φ ∘ f) := by
  classical
  refine ⟨hc.comp hf.1, fun e he p hp => ?_⟩
  obtain ⟨e₁, he₁, h₁⟩ := σ.exists_chart (f p)
  obtain ⟨e₂, he₂, h₂⟩ := σ.exists_chart (φ (f p))
  obtain ⟨u₁, hu₁, A₁, hA₁⟩ := hf.2 e₁ (σ.subset_maximalAtlas he₁) p h₁
  obtain ⟨A₂, -, hA₂⟩ := hφ e₁ he₁ e₂ he₂ (f p) h₁ h₂
  obtain ⟨hm, -⟩ := (PL.mem_plGroupoid).1
    (StructureGroupoid.compatible_of_mem_maximalAtlas (σ.subset_maximalAtlas he₂) he)
  obtain ⟨u₃, hu₃, A₃, hA₃⟩ := hm (e₂ (φ (f p))) (by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e₂.map_source h₂, by simpa [e₂.left_inv h₂] using hp⟩)
  have hc₂ : ContinuousAt (fun q => e₂ (φ (f q))) p :=
    (e₂.continuousAt h₂).comp (f := φ ∘ f) (hc.comp hf.1).continuousAt
  refine ⟨u₁ ∩ {q | ∃ a ∈ A₂, e₂ (φ (f q)) = a (e₁ (f q))} ∩ (fun q => φ (f q)) ⁻¹' e₂.source ∩
      (fun q => e₂ (φ (f q))) ⁻¹' u₃, ?_,
    Finset.image₂ (fun c b => c.comp b) A₃ (Finset.image₂ (fun b a => b.comp a) A₂ A₁), ?_⟩
  · exact inter_mem (inter_mem (inter_mem hu₁ (hf.1.continuousAt.eventually hA₂))
      ((hc.comp hf.1).continuousAt.preimage_mem_nhds (e₂.open_source.mem_nhds h₂)))
      (hc₂.preimage_mem_nhds hu₃)
  rintro q ⟨⟨⟨h1, b, hb, eb⟩, hs⟩, h3⟩
  obtain ⟨a, ha, ea⟩ := hA₁ q h1
  obtain ⟨c, hc', ec⟩ := hA₃ _ h3
  refine ⟨c.comp (b.comp a),
    Finset.mem_image₂_of_mem hc' (Finset.mem_image₂_of_mem hb ha), ?_⟩
  simp only [modelWithCornersSelf_coe, id_eq, Function.comp_apply,
    OpenPartialHomeomorph.coe_trans, e₂.left_inv hs] at ea ec ⊢
  rw [AffineMap.comp_apply, AffineMap.comp_apply, ← ea, ← eb]
  exact ec

/-- A positively piecewise-linear injective map carries discs to discs. -/
theorem IsPositivelyPL.isEmbeddedDisc_comp {φ : S → S} (hφ : IsPositivelyPL σ φ)
    (hc : Continuous φ) (hi : Injective φ) (hd : IsEmbeddedDisc σ U h) :
    IsEmbeddedDisc σ (φ '' U) (φ ∘ h) where
  isPLMap := hφ.isPLMap_comp hc hd.isPLMap
  injOn := hi.comp_injOn hd.injOn
  mapsTo := (mapsTo_image φ U).comp hd.mapsTo
  positive z hz e he hze := by
    classical
    obtain ⟨e₁, he₁, h₁⟩ := σ.exists_chart (h z)
    obtain ⟨u, hu, A₁, hdet₁, hA₁⟩ := hd.positive z hz e₁ he₁ h₁
    obtain ⟨A₂, hdet₂, hA₂⟩ := hφ e₁ he₁ e he (h z) h₁ hze
    have hcz : ContinuousAt h z := (continuousOn_disc hd).continuousAt
      (mem_of_superset (isOpen_openUnitSquare.mem_nhds hz) openUnitSquare_subset)
    refine ⟨u ∩ {y | ∃ a ∈ A₂, e (φ (h y)) = a (e₁ (h y))},
      inter_mem hu (hcz.eventually hA₂), Finset.image₂ (fun b a => b.comp a) A₂ A₁, ?_, ?_⟩
    · intro c hc'
      obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hc'
      simpa [LinearMap.det_comp] using mul_pos (hdet₂ b hb) (by simpa using hdet₁ a ha)
    · rintro y ⟨hy, b, hb, eb⟩
      obtain ⟨a, ha, ea⟩ := hA₁ y hy
      refine ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, ?_⟩
      show e (φ (h y)) = b (a y)
      rw [eb]
      exact congrArg b ea

/-- A homeomorphism which, like its inverse, is positively piecewise linear is an automorphism of
the surface. -/
theorem isSurfaceAut_of_isPositivelyPL {φ : S ≃ₜ S} (hφ : IsPositivelyPL σ φ)
    (hφ' : IsPositivelyPL σ φ.symm) : IsSurfaceAut σ φ where
  disc hd := hφ.isEmbeddedDisc_comp φ.continuous φ.injective hd
  disc_symm hd := hφ'.isEmbeddedDisc_comp φ.symm.continuous φ.symm.injective hd
  path hγ := hφ.isPLMap_comp φ.continuous hγ
  path_symm hγ := hφ'.isPLMap_comp φ.symm.continuous hγ

/-- Read in a positive chart, an embedded disc is near each point of the square a selection among
affine maps of positive determinant. -/
theorem exists_positive_selection (hd : IsEmbeddedDisc σ U h) {z : ℂ} (hz : z ∈ unitSquare)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts) (hze : h z ∈ e.source) :
    ∃ r > (0 : ℝ), ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧
      ∀ w ∈ unitSquare ∩ Metric.ball z r, h w ∈ e.source ∧ ∃ a ∈ A, e (h w) = a w := by
  classical
  obtain ⟨u, hu, A, hA⟩ := hd.isPLMap.2 e (σ.subset_maximalAtlas he) ⟨z, hz⟩ hze
  obtain ⟨v, hv, hvu⟩ := (mem_nhds_subtype _ _ _).1 hu
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((eventually_nhdsWithin_of_eventually_nhds
    (Filter.eventually_of_mem hv fun w hw => hw : ∀ᶠ w in 𝓝 z, w ∈ v)).and
    ((continuousOn_disc hd z hz).eventually (e.open_source.mem_nhds hze)))
  have hin : ∀ w ∈ unitSquare ∩ Metric.ball z r, w ∈ v ∧ h w ∈ e.source := fun w hw =>
    hball ⟨hw.2, hw.1⟩
  have hsel : ∀ w ∈ unitSquare ∩ Metric.ball z r, ∃ a ∈ A, e (h w) = a w := fun w hw => by
    simpa [Set.domRestrict] using hA ⟨w, hw.1⟩ (hvu (hin w hw).1)
  refine ⟨r, hr, A.filter fun a => 0 < LinearMap.det a.linear,
    fun a ha => (Finset.mem_filter.1 ha).2, fun w hw => ⟨(hin w hw).2, ?_⟩⟩
  obtain ⟨a, ha, ea, V, hV, hVo, ⟨y, hy⟩, hVeq⟩ := exists_eq_of_selection A
    isPiece_unitSquare.convex ⟨⟨1 / 2, 1 / 2⟩, interior_unitSquare.symm ▸
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩ Metric.isOpen_ball
    (e.continuousOn.comp ((continuousOn_disc hd).mono inter_subset_left) fun w hw => (hin w hw).2)
    hsel hw
  refine ⟨a, Finset.mem_filter.2 ⟨ha, ?_⟩, ea⟩
  -- the map is used on an open set, where the disc is positive
  obtain ⟨hyi, hyb⟩ := hV hy
  obtain ⟨u', hu', A', hdet', hA'⟩ := hd.positive y (interior_unitSquare ▸ hyi) e he
    (hin y ⟨interior_subset hyi, hyb⟩).2
  have hmem : a ∈ A' := PL.affineMap_mem_of_forall_exists_eq a A' (W := V ∩ u')
    ⟨y, mem_interior_iff_mem_nhds.2 (inter_mem (hVo.mem_nhds hy) hu')⟩ fun x hx => by
      obtain ⟨a', ha', ea'⟩ := hA' x hx.2
      exact ⟨a', ha', (hVeq x hx.1).symm.trans ea'⟩
  simpa using hdet' a hmem

/-- The map `g` of the square carried to the surface by `h`, extended by the identity. -/
noncomputable def discMap (h : ℂ → S) (g : ℂ → ℂ) (x : S) : S :=
  open scoped Classical in if x ∈ h '' unitSquare then h (g (invFunOn h unitSquare x)) else x

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [TopologicalSpace S] in
theorem discMap_of_notMem {g : ℂ → ℂ} {x : S} (hx : x ∉ h '' unitSquare) :
    discMap h g x = x := by
  simp [discMap, hx]

theorem discMap_apply (hd : IsEmbeddedDisc σ U h) (g : ℂ → ℂ) {z : ℂ} (hz : z ∈ unitSquare) :
    discMap h g (h z) = h (g z) := by
  simp [discMap, mem_image_of_mem h hz, invFunOn_disc_eq hd hz]

/-- The map of a move fixes the points off the image of the open square. -/
theorem discMap_eq_self (hd : IsEmbeddedDisc σ U h) {g : ℂ → ℂ} (hg : IsSquareMove g) {x : S}
    (hx : x ∉ h '' openUnitSquare) : discMap h g x = x := by
  by_cases h1 : x ∈ h '' unitSquare
  · obtain ⟨z, hz, rfl⟩ := h1
    rw [discMap_apply hd g hz, hg.1 z fun h2 => hx (mem_image_of_mem h h2)]
  · exact discMap_of_notMem h1

variable [T2Space S]

/-- The map of a continuous move is continuous. -/
theorem continuous_discMap (hd : IsEmbeddedDisc σ U h) {g : ℂ → ℂ} (hg : IsSquareMove g)
    (hgc : Continuous g) (hgm : MapsTo g unitSquare unitSquare) : Continuous (discMap h g) := by
  have hcl : IsClosed (h '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed
  have h1 : ContinuousOn (discMap h g) (h '' openUnitSquare)ᶜ :=
    continuousOn_id.congr fun x hx => discMap_eq_self hd hg hx
  have h2 : ContinuousOn (discMap h g) (h '' unitSquare) := by
    rintro _ ⟨z, hz, rfl⟩ O hO
    rw [discMap_apply hd g hz] at hO
    have hc := ((continuousOn_disc hd).comp hgc.continuousOn hgm) z hz
    obtain ⟨O', hO', hO'O⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hc hO)
    refine mem_map.2 ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_mem_image_imp hd isPiece_unitSquare hz hO'),
      self_mem_nhdsWithin] with y hy hyS
    obtain ⟨w, hw, rfl⟩ := hy hyS
    rw [mem_preimage, discMap_apply hd g hw.1]
    exact hO'O ⟨hw.2, hw.1⟩
  have hu : (h '' openUnitSquare)ᶜ ∪ h '' unitSquare = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ h '' openUnitSquare
    · exact Or.inr (image_mono openUnitSquare_subset hx)
    · exact Or.inl hx
  rw [← continuousOn_univ, ← hu]
  exact h1.union_of_isClosed h2
    (isOpen_image_disc hd isOpen_openUnitSquare Subset.rfl).isClosed_compl hcl

/-- **The map of a move is positively piecewise linear.** -/
theorem isPositivelyPL_discMap (hd : IsEmbeddedDisc σ U h) {g : ℂ → ℂ} (hg : IsSquareMove g)
    (hgc : Continuous g) (hgm : MapsTo g unitSquare unitSquare) :
    IsPositivelyPL σ (discMap h g) := by
  classical
  intro e he e' he' x hx hx'
  by_cases hin : x ∈ h '' unitSquare
  case neg =>
    rw [discMap_of_notMem hin] at hx'
    obtain ⟨u, hu, A, hdet, hA⟩ := σ.compatible e he e' he' x ⟨hx, hx'⟩
    refine ⟨A, fun a ha => by simpa using hdet a ha, ?_⟩
    filter_upwards [(isCompact_unitSquare.image_of_continuousOn
      (continuousOn_disc hd)).isClosed.isOpen_compl.mem_nhds hin, e.open_source.mem_nhds hx,
      e.continuousAt hx hu] with y hy hys hyu
    obtain ⟨a, ha, ea⟩ := hA _ hyu
    refine ⟨a, ha, ?_⟩
    rw [discMap_of_notMem hy]
    simpa [e.left_inv hys] using ea
  obtain ⟨z, hz, rfl⟩ := hin
  rw [discMap_apply hd g hz] at hx'
  obtain ⟨r, hr, B, hBdet, hB⟩ := exists_positive_selection hd hz he hx
  obtain ⟨r₁, hr₁, G, hGdet, hG⟩ := hg.2 z hz
  obtain ⟨r', hr', A, hAdet, hA⟩ := exists_positive_selection hd (hgm hz) he' hx'
  choose! b hb using fun a (ha : a ∈ B) => exists_affine_inverse (hBdet a ha)
  obtain ⟨C, hCdet, hC⟩ : ∃ C : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ a ∈ C, 0 < LinearMap.det a.linear) ∧
      ∀ᶠ y in 𝓝 (h z), y ∈ h '' unitSquare → ∃ a ∈ C, e' (discMap h g y) = a (e y) := by
    refine ⟨(A ×ˢ G ×ˢ B).image fun p => p.1.comp (p.2.1.comp (b p.2.2)), fun c hc => ?_, ?_⟩
    · obtain ⟨⟨a, c', a₀⟩, hp, rfl⟩ := Finset.mem_image.1 hc
      simp only [Finset.mem_product] at hp
      simpa [LinearMap.det_comp] using
        mul_pos (hAdet a hp.1) (mul_pos (hGdet c' hp.2.1) (hb a₀ hp.2.2).2)
    have hO : Metric.ball z r ∩ Metric.ball z r₁ ∩ g ⁻¹' Metric.ball (g z) r' ∈ 𝓝 z :=
      inter_mem (inter_mem (Metric.ball_mem_nhds z hr) (Metric.ball_mem_nhds z hr₁))
        (hgc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr'))
    filter_upwards [eventually_mem_image_imp hd isPiece_unitSquare hz hO] with y hy hyS
    obtain ⟨w, ⟨hw, ⟨hwr, hwr₁⟩, hwr'⟩, rfl⟩ := hy hyS
    obtain ⟨-, a₀, ha₀, e₀⟩ := hB w ⟨hw, hwr⟩
    obtain ⟨c', hc', ec⟩ := hG w ⟨hw, hwr₁⟩
    obtain ⟨-, a, ha, ea⟩ := hA (g w) ⟨hgm hw, hwr'⟩
    refine ⟨_, Finset.mem_image_of_mem _
      (Finset.mk_mem_product ha (Finset.mk_mem_product hc' ha₀)), ?_⟩
    simp only [AffineMap.comp_apply]
    rw [discMap_apply hd g hw, ea, e₀, (hb a₀ ha₀).1, ec]
  by_cases hzo : z ∈ openUnitSquare
  · refine ⟨C, hCdet, ?_⟩
    filter_upwards [hC, (isOpen_image_disc hd isOpen_openUnitSquare Subset.rfl).mem_nhds
      (mem_image_of_mem h hzo)] with y hy hyo
    exact hy (image_mono openUnitSquare_subset hyo)
  rw [hg.1 z hzo] at hx'
  obtain ⟨u, hu, D, hDdet, hD⟩ := σ.compatible e he e' he' (h z) ⟨hx, hx'⟩
  refine ⟨C ∪ D, fun a ha => ?_, ?_⟩
  · rcases Finset.mem_union.1 ha with h1 | h1
    · exact hCdet a h1
    · simpa using hDdet a h1
  filter_upwards [hC, e.open_source.mem_nhds hx, e.continuousAt hx hu] with y hy hys hyu
  by_cases hyS : y ∈ h '' unitSquare
  · obtain ⟨a, ha, ea⟩ := hy hyS
    exact ⟨a, Finset.mem_union_left _ ha, ea⟩
  · obtain ⟨a, ha, ea⟩ := hD _ hyu
    refine ⟨a, Finset.mem_union_right _ ha, ?_⟩
    rw [discMap_of_notMem hyS]
    simpa [e.left_inv hys] using ea

/-- **The automorphism of a move**: a move of the square whose inverse is a move gives, through
any embedded disc, an automorphism of the surface which fixes the points off the open disc. -/
theorem exists_discMove (hd : IsEmbeddedDisc σ U h) {g : ℂ ≃ₜ ℂ} (hg : IsSquareMove g)
    (hg' : IsSquareMove g.symm) :
    ∃ φ : S ≃ₜ S, IsSurfaceAut σ φ ∧ (∀ z ∈ unitSquare, φ (h z) = h (g z)) ∧
      ∀ x ∉ h '' openUnitSquare, φ x = x := by
  have hm := (hg.mapsTo g.injective).2
  have hm' := (hg'.mapsTo g.symm.injective).2
  have hinv : ∀ {k k' : ℂ → ℂ}, (∀ z, k' (k z) = z) → MapsTo k unitSquare unitSquare →
      ∀ x, discMap h k' (discMap h k x) = x := by
    intro k k' hk hkm x
    by_cases hx : x ∈ h '' unitSquare
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [discMap_apply hd k hz, discMap_apply hd k' (hkm hz), hk]
    · rw [discMap_of_notMem hx, discMap_of_notMem hx]
  let φ : S ≃ₜ S :=
    { toFun := discMap h g
      invFun := discMap h g.symm
      left_inv := hinv g.symm_apply_apply hm
      right_inv := hinv g.apply_symm_apply hm'
      continuous_toFun := continuous_discMap hd hg g.continuous hm
      continuous_invFun := continuous_discMap hd hg' g.symm.continuous hm' }
  exact ⟨φ, isSurfaceAut_of_isPositivelyPL (isPositivelyPL_discMap hd hg g.continuous hm)
    (isPositivelyPL_discMap hd hg' g.symm.continuous hm'),
    fun z hz => discMap_apply hd g hz, fun x hx => discMap_eq_self hd hg hx⟩

end BordismPresentation.StringNets
