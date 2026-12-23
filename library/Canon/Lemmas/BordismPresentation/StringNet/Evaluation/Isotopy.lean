import Canon.BordismPresentation.StringNet.Evaluation
import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Piece
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reparam
import Canon.Lemmas.BordismPresentation.StringNet.Setting.Map
import Canon.Lemmas.Port.Topology.InverseOn

/-!
# Isotopy invariance of values

Two discs with the same image and the same boundary differ by a piecewise-linear change of the
square that fixes its sides.  So a homeomorphism that carries a disc to such a disc, and the part of
one graph in it to that of another, keeps the value.

## Main results

* `BordismPresentation.StringNets.exists_isSquareChange`: the change of the square.
* `BordismPresentation.StringNets.hasValue_of_carries`: the value of the other graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h h' : ℂ → S}

/-- A disc in the coordinates of a disc that contains it is continuous. -/
theorem continuousOn_invFunOn_comp (hd : IsEmbeddedDisc σ U h) (hd' : IsEmbeddedDisc σ U' h')
    (hsub : h' '' unitSquare ⊆ h '' unitSquare) :
    ContinuousOn (invFunOn h unitSquare ∘ h') unitSquare :=
  (Port.continuousOn_invFunOn isCompact_unitSquare (continuousOn_disc hd) hd.injOn).comp
    (continuousOn_disc hd') fun _ hz => hsub (mem_image_of_mem h' hz)

/-- **A disc in the coordinates of a disc that contains it** is near every point a selection among
affine maps of positive determinant. -/
theorem exists_selection_invFunOn (hd : IsEmbeddedDisc σ U h) (hd' : IsEmbeddedDisc σ U' h')
    (hsub : h' '' unitSquare ⊆ h '' unitSquare) {w : ℂ} (hw : w ∈ unitSquare) :
    ∃ r > (0 : ℝ), ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ a ∈ A, 0 < LinearMap.det a.linear) ∧
      ∀ z ∈ unitSquare ∩ Metric.ball w r, ∃ a ∈ A, invFunOn h unitSquare (h' z) = a z := by
  classical
  have hmem : ∀ z ∈ unitSquare, invFunOn h unitSquare (h' z) ∈ unitSquare := fun z hz =>
    invFunOn_mem (hsub (mem_image_of_mem h' hz))
  have heq : ∀ z ∈ unitSquare, h (invFunOn h unitSquare (h' z)) = h' z := fun z hz =>
    invFunOn_eq (hsub (mem_image_of_mem h' hz))
  obtain ⟨e, he, hme⟩ := σ.exists_chart (h' w)
  obtain ⟨r₁, hr₁, A₁, hA₁, h₁⟩ := exists_positive_selection hd' hw he hme
  obtain ⟨r₂, hr₂, A₂, hA₂, h₂⟩ := exists_positive_selection hd (hmem w hw) he
    (by rwa [heq w hw])
  obtain ⟨r₃, hr₃, h₃⟩ := Metric.continuousOn_iff.1 (continuousOn_invFunOn_comp hd hd' hsub) w hw r₂
    hr₂
  choose! inv hinv hdet using fun (b : ℂ →ᵃ[ℝ] ℂ) (hb : 0 < LinearMap.det b.linear) =>
    exists_affine_inverse hb
  refine ⟨min r₁ r₃, lt_min hr₁ hr₃, (A₁ ×ˢ A₂).image fun p => (inv p.2).comp p.1, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    rintro _ ⟨a, b, ⟨ha, hb⟩, rfl⟩
    rw [AffineMap.comp_linear, LinearMap.det_comp]
    exact mul_pos (hdet b (hA₂ b hb)) (hA₁ a ha)
  · rintro z ⟨hz, hzr⟩
    obtain ⟨-, a, ha, hae⟩ := h₁ z ⟨hz, Metric.ball_subset_ball (min_le_left _ _) hzr⟩
    obtain ⟨-, b, hb, hbe⟩ := h₂ _ ⟨hmem z hz, h₃ z hz (hzr.trans_le (min_le_right _ _))⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product ha hb), ?_⟩
    rw [heq z hz, hae] at hbe
    rw [AffineMap.comp_apply, hbe, hinv b (hA₂ b hb)]

/-- **Two discs with the same image and boundary** differ by a change of the square that fixes its
sides. -/
theorem exists_isSquareChange (hd : IsEmbeddedDisc σ U h) (hd' : IsEmbeddedDisc σ U' h')
    (himg : h' '' unitSquare = h '' unitSquare) (hfr : ∀ z ∈ frontier unitSquare, h' z = h z) :
    ∃ κ, IsSquareChange κ ∧ (∀ z ∈ frontier unitSquare, κ z = z) ∧
      ∀ z ∈ unitSquare, h (κ z) = h' z := by
  classical
  have hmem : ∀ z ∈ unitSquare, invFunOn h unitSquare (h' z) ∈ unitSquare := fun z hz =>
    invFunOn_mem (himg.subset (mem_image_of_mem h' hz))
  have heq : ∀ z ∈ unitSquare, h (invFunOn h unitSquare (h' z)) = h' z := fun z hz =>
    invFunOn_eq (himg.subset (mem_image_of_mem h' hz))
  have hside : ∀ z ∈ frontier unitSquare, invFunOn h unitSquare (h' z) = z := fun z hz => by
    rw [hfr z hz, invFunOn_disc_eq hd (isPiece_unitSquare.frontier_subset hz)]
  let κ : ℂ → ℂ := fun z => if z ∈ unitSquare then invFunOn h unitSquare (h' z) else z
  have hin : ∀ z ∈ unitSquare, κ z = invFunOn h unitSquare (h' z) := fun z hz => if_pos hz
  have hout : ∀ z ∉ unitSquare, κ z = z := fun z hz => if_neg hz
  have hfix : ∀ z ∈ frontier unitSquare, κ z = z := fun z hz =>
    (hin z (isPiece_unitSquare.frontier_subset hz)).trans (hside z hz)
  have hκh : ∀ z ∈ unitSquare, h (κ z) = h' z := fun z hz =>
    (congrArg h (hin z hz)).trans (heq z hz)
  have hκm : ∀ z ∈ unitSquare, κ z ∈ unitSquare := fun z hz => (hin z hz).symm ▸ hmem z hz
  have hinj : Injective κ := by
    intro y z hyz
    by_cases hy : y ∈ unitSquare <;> by_cases hz : z ∈ unitSquare
    · exact hd'.injOn hy hz ((hκh y hy).symm.trans ((congrArg h hyz).trans (hκh z hz)))
    · exact absurd (hout z hz ▸ hyz ▸ hκm y hy) hz
    · exact absurd (hout y hy ▸ hyz.symm ▸ hκm z hz) hy
    · exact (hout y hy).symm.trans (hyz.trans (hout z hz))
  have hsurj : ∀ y ∈ unitSquare, ∃ z ∈ unitSquare, κ z = y := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := himg.superset (mem_image_of_mem h hy)
    exact ⟨z, hz, hd.injOn (hκm z hz) hy ((hκh z hz).trans hzy)⟩
  refine ⟨κ, ⟨?_, hinj, fun w => ?_, ?_, ?_⟩, hfix, hκh⟩
  · refine continuous_if (p := fun z => z ∈ unitSquare) hside ?_ continuousOn_id
    exact isCompact_unitSquare.isClosed.closure_eq.symm ▸
      continuousOn_invFunOn_comp hd hd' himg.subset
  · by_cases hw : w ∈ unitSquare
    · obtain ⟨r, hr, A, hA, hAe⟩ := exists_selection_invFunOn hd hd' himg.subset hw
      refine ⟨Metric.ball w r, Metric.ball_mem_nhds w hr, insert (AffineMap.id ℝ ℂ) A, ?_,
        fun y hy => ?_⟩
      · simpa using hA
      · by_cases hys : y ∈ unitSquare
        · obtain ⟨a, ha, hay⟩ := hAe y ⟨hys, hy⟩
          exact ⟨a, Finset.mem_insert_of_mem ha, (hin y hys).trans hay⟩
        · exact ⟨_, Finset.mem_insert_self _ _, hout y hys⟩
    · exact ⟨unitSquareᶜ, isCompact_unitSquare.isClosed.isOpen_compl.mem_nhds hw,
        {AffineMap.id ℝ ℂ}, by simp, fun y hy => ⟨_, Finset.mem_singleton_self _, hout y hy⟩⟩
  · exact subset_antisymm (image_subset_iff.2 hκm) fun y hy => hsurj y hy
  · refine subset_antisymm (image_subset_iff.2 fun z hz => ?_) fun y hy => ?_
    · by_contra hκ
      have := hfix _ (mem_frontier_of_notMem (hκm z (openUnitSquare_subset hz)) hκ)
      exact hκ (by rwa [mem_preimage, hinj this])
    · obtain ⟨z, hz, rfl⟩ := hsurj y (openUnitSquare_subset hy)
      refine ⟨z, ?_, rfl⟩
      by_contra hzo
      exact hzo (hfix z (mem_frontier_of_notMem hz hzo) ▸ hy)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **Isotopy invariance**: a homeomorphism that fixes the outside of a disc, carries it to a disc
and the part of a graph in it to that of another keeps the value. -/
theorem hasValue_of_carries (hC : IsUnitCentral C) (G G' : ColouredGraph C σ univ)
    (hd : IsEmbeddedDisc σ univ h) {φ : S ≃ₜ S} (hφ : ∀ x ∉ h '' openUnitSquare, φ x = x)
    (hd' : IsEmbeddedDisc σ univ (φ ∘ h)) (hG : G.Carries φ (h '' unitSquare) G')
    (hG' : G'.Carries φ.symm (h '' unitSquare) G) {L : List (Leg C)}
    (H' : HasLegs G'.toGraphData h unitSquare L) {c : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G.toGraphData h unitSquare L c) :
    HasValue G'.toGraphData h unitSquare L c := by
  have hsq : h '' openUnitSquare ⊆ h '' unitSquare := image_mono openUnitSquare_subset
  have hmaps : ∀ x ∈ h '' unitSquare, φ x ∈ h '' unitSquare := fun x hx => by
    by_contra hn
    exact hn ((φ.injective (hφ _ fun h => hn (hsq h))).symm ▸ hx)
  have hback : ∀ x, φ x ∈ h '' unitSquare → x ∈ h '' unitSquare := fun x hx => by
    by_contra hn
    exact hn (hφ x (fun h => hn (hsq h)) ▸ hx)
  have hfr : ∀ z ∈ frontier unitSquare, φ (h z) = h z := fun z hz => hφ _ fun ⟨y, hy, e⟩ =>
    (frontier_unitSquare_subset hz).2
      (hd.injOn (openUnitSquare_subset hy) (isPiece_unitSquare.frontier_subset hz) e ▸ hy)
  have himg : (φ ∘ h) '' unitSquare = h '' unitSquare := by
    refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hmaps _ (mem_image_of_mem h hz)
    · obtain ⟨z, hz, e⟩ := hback (φ.symm x) (by rwa [φ.apply_symm_apply])
      exact ⟨z, hz, (congrArg φ e).trans (φ.apply_symm_apply x)⟩
  have H := hasLegs_of_hasValue G hd hv isPiece_unitSquare
  have ha : (mapData φ G.toGraphData).AgreeOutside G'.toGraphData (h '' unitSquare)ᶜ := by
    refine ⟨⟨fun e a ha b hb hab hK => hG.1 e a ha b hb hab fun t ht =>
      hback _ (not_not.1 (hK t ht)), fun v hv => hG.2 v (hback _ (not_not.1 hv))⟩,
      fun e a ha b hb hab hK => ?_, fun v hv => ?_⟩
    · obtain ⟨e', ψ, hc, hm, hψ, hI, he⟩ := hG'.1 e a ha b hb hab fun t ht => not_not.1 (hK t ht)
      exact ⟨e', ψ, hc, hm, hψ, hI, fun t ht => (congrArg φ (he t ht)).trans (φ.apply_symm_apply _)⟩
    · obtain ⟨v', hv', he, hc, hg⟩ := hG'.2 v (not_not.1 hv)
      refine ⟨v', (congrArg φ hv').trans (φ.apply_symm_apply _), he, hc, fun i a ha => ?_⟩
      obtain ⟨a', ha', ε, hε, ψ, h0, hm, hψ, hI, he⟩ := hg i a ha
      exact ⟨a', ha', ε, hε, ψ, h0, hm, hψ, hI, fun t ht =>
        (congrArg φ (he t ht)).trans (φ.apply_symm_apply _)⟩
  have hsub : G'.support \ (h '' unitSquare)ᶜ ⊆ (mapData φ G.toGraphData).support := by
    rintro x ⟨hx, hxs⟩
    obtain ⟨z, hz, rfl⟩ := not_not.1 hxs
    by_cases hzo : z ∈ openUnitSquare
    · have hO := isOpen_image_disc hd isOpen_openUnitSquare subset_rfl
      exact support_sdiff_subset hO.isClosed_compl
        (OccursOutside.of_support ha.2 (inter_subset_right.trans (compl_subset_compl.2 hsq)))
        ⟨hx, not_not.2 (mem_image_of_mem h hzo)⟩
    · have hzf := mem_frontier_of_notMem hz hzo
      obtain ⟨a, haL, rfl⟩ := H'.exists_leg z hzf hx
      rw [support_mapData]
      exact ⟨_, mem_support_of_isLegAt (H.isLegAt a haL), hfr _ hzf⟩
  obtain ⟨κ, hκ, hside, hκh⟩ := exists_isSquareChange hd hd' himg hfr
  have hm := hasValue_congr_map (hasValue_of_support hsub ha (HasValue.mapData φ.injective hv)
    isPiece_unitSquare (himg ▸ disjoint_compl_right)) isPiece_unitSquare (h' := h ∘ κ)
    fun z hz => (hκh z hz).symm
  refine hasValue_of_eq ?_ (hasValue_comp_reparam hC G' hd hκ hm) (by simp [castLine])
  exact (List.map_congr_left fun x hx => by
    simp [moveLeg, hside _ (H.mem_frontier x hx)]).trans (List.map_id L)

end BordismPresentation.StringNets
