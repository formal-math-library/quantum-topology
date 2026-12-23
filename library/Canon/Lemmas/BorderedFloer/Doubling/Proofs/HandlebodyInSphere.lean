/-
Compact manifolds in the three-sphere with null-homotopic cut curves are handlebodies.
-/
import Canon.Bridge.Proofs.Export.Surgery.SideExtension
import Canon.Bridge.Proofs.Heegaard.NodeSides
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.SmoothEnds
import Canon.Bridge.Proofs.Surface.CutSystem.CurvesTransitive
import Canon.Lemmas.Brouwer.ChartedDomain
import Canon.Lemmas.Manifold.InjectiveImage
import Canon.Lemmas.FurtherProofs.LensRecognition.Proofs.HandlebodyCurves
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.TopManifold.CollarRestriction

/-!
# Handlebodies in the three-sphere

A compact three-manifold in the three-sphere is a handlebody of genus `g` as soon as `g` disjoint
circles of its boundary, which has genus `g` and stays connected without them, are null-homotopic in
it.  The manifold is the closed side of a smooth surface with a collar, and a homeomorphism of this
surface with the surface of the standard splitting that respects the circles extends over the sides.

## Main results

* `BorderedFloer.Doubling.exists_isSideCollar`: the manifold as a closed side;
* `BorderedFloer.Doubling.nonempty_homeomorph_handlebody`.
-/

noncomputable section

open Set Function Metric Topology Canon
open scoped Manifold ContDiff Real

namespace BorderedFloer.Doubling

section Collar

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- **A smooth collar.**  A homeomorphism of the manifold makes a smaller collar of a closed smooth
surface a local diffeomorphism. -/
theorem exists_smooth_collar {c : S × ℝ → M} (hc : IsOpenEmbedding c) :
    ∃ G : M ≃ₜ M, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      fun q : S × ℝ => G (c (q.1, Real.arctan q.2)) := by
  obtain ⟨G, -, hreg⟩ := Manifold3.SeifertIsotopy.exists_isIsotopicToIdRel_regular_embedding
    (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (by simp) hc
    (C := univ ×ˢ Icc (-2 : ℝ) 2) (K := ∅) (U := univ ×ˢ Ioo (-3 : ℝ) 3)
    (D := univ ×ˢ Icc (-3 : ℝ) 3) (isCompact_univ.prod isCompact_Icc) isClosed_empty
    (fun x hx => hx.elim) (isOpen_univ.prod isOpen_Ioo)
    (prod_mono subset_rfl (Icc_subset_Ioo (by norm_num) (by norm_num)))
    (isCompact_univ.prod isCompact_Icc) (prod_mono subset_rfl Ioo_subset_Icc_self)
  refine ⟨G, fun q => ?_⟩
  have h1 := Manifold3.SeifertIsotopy.isLocalDiffeomorph_of_deriv_ne_zero (h := Real.arctan)
    Real.contDiff_arctan fun t => by rw [Real.deriv_arctan]; positivity
  have h2 : (q.1, Real.arctan q.2) ∈ (univ : Set S) ×ˢ Icc (-2 : ℝ) 2 :=
    ⟨trivial, by linarith [Real.neg_pi_div_two_lt_arctan q.2, Real.pi_le_four],
      by linarith [Real.arctan_lt_pi_div_two q.2, Real.pi_le_four]⟩
  exact (((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph q.1).prodMap (h1 q.2)).comp
    (K := 𝓡 3) (P := M) (hreg _ (Or.inl h2))

/-- A height in the collar, decreasing from one to zero. -/
def collarHeight (t : ℝ) : unitInterval :=
  ⟨1 / 2 - Real.arctan t / π, by
    have h1 := Real.arctan_lt_pi_div_two t
    have h2 := Real.neg_pi_div_two_lt_arctan t
    have h3 : Real.arctan t / π < 1 / 2 := (div_lt_iff₀ Real.pi_pos).2 (by linarith)
    have h4 : -(1 / 2) < Real.arctan t / π := (lt_div_iff₀ Real.pi_pos).2 (by linarith)
    exact ⟨by linarith, by linarith⟩⟩

/-- The height is continuous. -/
theorem continuous_collarHeight : Continuous collarHeight :=
  (continuous_const.sub (Real.continuous_arctan.div_const π)).subtype_mk _

/-- Different parameters have different heights. -/
theorem collarHeight_injective : Injective collarHeight := fun s t h => by
  have h1 : Real.arctan s / π = Real.arctan t / π := by
    have := congrArg Subtype.val h
    simp only [collarHeight] at this
    linarith
  exact Real.arctan_injective (by field_simp at h1; exact h1)

/-- The height is at most one half from the parameter zero on. -/
theorem collarHeight_le_half {t : ℝ} : (collarHeight t : ℝ) ≤ 1 / 2 ↔ 0 ≤ t := by
  have : (collarHeight t : ℝ) = 1 / 2 - Real.arctan t / π := rfl
  rw [this, sub_le_self_iff, le_div_iff₀ Real.pi_pos, zero_mul, Real.arctan_nonneg]

/-- **A side of the three-sphere.**  A compact three-manifold in the three-sphere is homeomorphic to
the closed side of a smooth surface with a collar. -/
theorem exists_isSideCollar {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) {i : X → SphereThree} (hi : IsEmbedding i)
    (φ : S ≃ₜ TopManifold.boundary 3 X) :
    ∃ (C : S × ℝ → SphereThree) (V : Set SphereThree) (E : X ≃ₜ closure V), IsSideCollar C V ∧
      ∀ p, (E (φ p) : SphereThree) = C (p, 0) := by
  have := hX.t2Space
  obtain ⟨k, hk, hk0, hkb, hko⟩ := TopManifold.exists_boundaryCollar hX
  -- the collar in the sphere, smoothed by a homeomorphism
  let b : S × ℝ → SphereThree := fun q => i (k (φ q.1, collarHeight q.2))
  have hb : Continuous b := hi.continuous.comp (k.continuous.comp
    ((φ.continuous.comp continuous_fst).prodMk (continuous_collarHeight.comp continuous_snd)))
  have hbi : Injective b := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (hk.injective (hi.injective h))
    exact Prod.ext (φ.injective h1) (collarHeight_injective h2)
  have hbo : IsOpenEmbedding b := .of_continuous_injective_isOpenMap hb hbi
    fun U hU => (Manifold.isOpen_image_and_isInteriorPoint (I := (𝓡 2).prod 𝓘(ℝ)) (I' := 𝓡 3)
      (by simp) hU (fun x _ => BoundarylessManifold.isInteriorPoint) hb.continuousOn
      hbi.injOn).1
  obtain ⟨G, hG⟩ := exists_smooth_collar hbo
  -- the inner part of the manifold
  let W : Set X := (k '' {p | (p.2 : ℝ) ≤ 1 / 2})ᶜ
  have hW : ∀ q τ, k (q, τ) ∈ W ↔ 1 / 2 < (τ : ℝ) := fun q τ => by
    rw [mem_compl_iff, hk.injective.mem_set_image]
    exact not_le (α := ℝ)
  have hWX : IsOpen W :=
    (hk.isClosedMap _ (isClosed_le (by fun_prop) continuous_const)).isOpen_compl
  have hWo : IsOpen (i '' W) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ Ψ.source := by
      by_contra h
      refine absurd ((hW ⟨x, (hX.mem_boundary_iff x).2 h⟩ 0).1 (by rwa [hk0])) (by norm_num)
    have ho : IsOpen ((i ∘ Ψ.symm) '' (Ψ.target ∩ Ψ.symm ⁻¹' W)) :=
      Brouwer.isOpen_image_of_charted (F := EuclideanSpace ℝ (Fin 3)) rfl
        (Ψ.isOpen_inter_preimage_symm hWX)
        (hi.continuous.comp_continuousOn (Ψ.continuousOn_symm.mono inter_subset_left))
        (hi.injective.comp_injOn (Ψ.symm.injOn.mono inter_subset_left))
    refine Filter.mem_of_superset (ho.mem_nhds ⟨Ψ x, ⟨Ψ.map_source hΨ, ?_⟩, ?_⟩) ?_
    · rwa [mem_preimage, Ψ.left_inv hΨ]
    · rw [comp_apply, Ψ.left_inv hΨ]
    · rw [image_comp]
      exact image_mono (image_subset_iff.2 inter_subset_right)
  have hWc : closure W = (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ := by
    refine subset_antisymm (closure_minimal (compl_subset_compl.2 (image_mono fun p hp =>
      show (p.2 : ℝ) ≤ 1 / 2 from le_of_lt hp))
      (TopManifold.isOpen_image_collar_lt hk hko (by norm_num)).isClosed_compl) fun x hx => ?_
    by_cases h : x ∈ W
    · exact subset_closure h
    obtain ⟨⟨q, τ⟩, hτ, rfl⟩ := not_not.1 h
    have hτ' : (τ : ℝ) = 1 / 2 := le_antisymm hτ (not_lt.1 fun h => hx ⟨_, h, rfl⟩)
    have hcl : τ ∈ closure (Ioi τ) := by
      have h1 : τ < 1 := show (τ : ℝ) < 1 by rw [hτ']; norm_num
      rw [closure_Ioi' (a := τ) ⟨1, h1⟩]
      exact self_mem_Ici
    refine closure_mono ?_ (image_closure_subset_closure_image
      (f := fun σ => k (q, σ)) (by fun_prop) ⟨τ, hcl, rfl⟩)
    rintro _ ⟨σ, hσ, rfl⟩
    exact (hW _ _).2 (hτ' ▸ Subtype.coe_lt_coe.2 hσ)
  have hGi : IsClosedEmbedding (G ∘ i) := (G.continuous.comp hi.continuous).isClosedEmbedding
    (G.injective.comp hi.injective)
  have hVc : closure (G '' (i '' W)) = (G ∘ i) '' (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ := by
    rw [← image_comp, hGi.closure_image_eq, hWc]
  -- the manifold is pushed into it
  obtain ⟨P, hP, hPo⟩ := TopManifold.exists_collarPush_map hk hko
    ⟨fun q => ⟨(1 + (q.1 : ℝ)) / 2, by linarith [q.1.2.1], by linarith [q.1.2.2]⟩, by fun_prop⟩
    fun s => Subtype.ext (by norm_num)
  let Q : X → X := fun x => P (x, 0)
  have hQr : range Q = (k '' {p | (p.2 : ℝ) < 1 / 2})ᶜ := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩ ⟨p, hp, hpx⟩
      by_cases hx : x ∈ range k
      · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
        rw [show Q (k (q, τ)) = _ from hP q τ 0] at hpx
        have h1 := hk.injective hpx
        have h2 : (p.2 : ℝ) = (1 + (τ : ℝ)) / 2 := by rw [h1]; rfl
        have h3 : (p.2 : ℝ) < 1 / 2 := hp
        linarith [τ.2.1]
      · rw [show Q x = _ from hPo x hx 0] at hpx
        exact hx ⟨p, hpx⟩
    · by_cases hyk : y ∈ range k
      · obtain ⟨⟨q, σ⟩, rfl⟩ := hyk
        have hσ : 1 / 2 ≤ (σ : ℝ) := not_lt.1 fun h => hy ⟨_, h, rfl⟩
        refine ⟨k (q, ⟨2 * σ - 1, by linarith, by linarith [σ.2.2]⟩), (hP _ _ _).trans ?_⟩
        exact congrArg (fun σ => k (q, σ)) (Subtype.ext (by simp))
      · exact ⟨y, hPo y hyk 0⟩
  have hQi : Injective Q := fun x y h => by
    by_cases hx : x ∈ range k <;> by_cases hy : y ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
      obtain ⟨⟨q', τ'⟩, rfl⟩ := hy
      have h1 := hk.injective ((hP q τ 0).symm.trans (h.trans (hP q' τ' 0)))
      obtain ⟨rfl, h2⟩ := Prod.mk_inj.1 h1
      have h3 : (1 + (τ : ℝ)) / 2 = (1 + (τ' : ℝ)) / 2 := congrArg Subtype.val h2
      rw [show τ = τ' from Subtype.ext (by linarith)]
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hx
      exact absurd ⟨_, (hP q τ 0).symm.trans (h.trans (hPo y hy 0))⟩ hy
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hy
      exact absurd ⟨_, (hP q τ 0).symm.trans (h.symm.trans (hPo x hx 0))⟩ hx
    · exact (hPo x hx 0).symm.trans (h.trans (hPo y hy 0))
  have hE : IsClosedEmbedding (G ∘ i ∘ Q) := (G.continuous.comp (hi.continuous.comp
    (P.continuous.comp (by fun_prop)))).isClosedEmbedding (G.injective.comp (hi.injective.comp hQi))
  have hEr : range (G ∘ i ∘ Q) = closure (G '' (i '' W)) := by
    rw [hVc, ← hQr, ← range_comp]
    rfl
  have hh : collarHeight (Real.arctan 0) = ⟨1 / 2, by norm_num, by norm_num⟩ :=
    Subtype.ext (by simp [collarHeight])
  refine ⟨fun q => G (b (q.1, Real.arctan q.2)), G '' (i '' W),
    hE.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hEr), ⟨hG, ?_, fun p t => ?_, ?_, ?_⟩,
    fun p => ?_⟩
  · rintro ⟨p, s⟩ ⟨q, t⟩ h
    obtain ⟨h0, h1⟩ := Prod.mk_inj.1 (hbi (G.injective h))
    exact Prod.ext h0 (Real.arctan_injective h1)
  · rw [G.injective.mem_set_image, hi.injective.mem_set_image, hW, ← not_le, collarHeight_le_half,
      Real.arctan_nonneg, not_le]
  · exact G.isOpenMap _ hWo
  · rw [(G.isOpenMap _ hWo).frontier_eq, hVc, ← image_comp, ← image_sdiff hGi.injective]
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxW⟩, rfl⟩
      obtain ⟨⟨q, τ⟩, hτ, rfl⟩ := not_not.1 hxW
      have hτ' : (τ : ℝ) = 1 / 2 := le_antisymm hτ (not_lt.1 fun h => hx ⟨_, h, rfl⟩)
      refine ⟨(φ.symm q, 0), ⟨trivial, rfl⟩, ?_⟩
      show G (i (k (φ (φ.symm q), collarHeight (Real.arctan 0)))) = _
      rw [φ.apply_symm_apply, hh, show τ = ⟨1 / 2, _⟩ from Subtype.ext hτ']
      rfl
    · rintro ⟨⟨p, t⟩, ⟨-, rfl⟩, rfl⟩
      refine ⟨k (φ p, collarHeight (Real.arctan 0)), ⟨?_, ?_⟩, rfl⟩
      · rintro ⟨q, hq, hqk⟩
        rw [hk.injective hqk, hh] at hq
        exact lt_irrefl _ (show (1 / 2 : ℝ) < 1 / 2 from hq)
      · rw [hW, hh]
        exact lt_irrefl _
  · show G (i (P ((φ p : X), 0))) = G (i (k (φ p, collarHeight (Real.arctan 0))))
    rw [← hk0, hP, hh]
    refine congrArg (fun σ => G (i (k (φ p, σ)))) (Subtype.ext ?_)
    norm_num

end Collar

/-- What embeds in a handlebody embeds in the three-sphere. -/
theorem exists_isEmbedding_sphereThree {X : Type*} [TopologicalSpace X] {g : ℕ}
    {i : X → Manifold3.handlebody g} (hi : IsEmbedding i) :
    ∃ i' : X → SphereThree, IsEmbedding i' := by
  obtain ⟨_, m, _, _, _, hs, -⟩ := FurtherProofs.exists_saddleBands g
  obtain ⟨f⟩ := Bridge.isHandlebody_iff_other.1 hs.isHandlebody_left
  have hf : IsEmbedding fun x => (f.symm (i x)).1 :=
    IsEmbedding.subtypeVal.comp (f.symm.isEmbedding.comp hi)
  exact ⟨_, hf⟩

/-- **Handlebodies in the three-sphere.**  A compact three-manifold in the three-sphere whose
boundary has genus `g` is a handlebody if `g` disjoint circles of its boundary, with connected
complement there, are null-homotopic in it. -/
theorem nonempty_homeomorph_handlebody {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) {i : X → SphereThree} (hi : IsEmbedding i) {g : ℕ}
    (hF : Surface.IsOfType (TopManifold.boundary 3 X) g 0 0) {f : Fin g → C(Circle, X)}
    (hf : ∀ a, IsEmbedding (f a)) (hfn : ∀ a, (f a).Nullhomotopic)
    (hfb : ∀ a, range (f a) ⊆ TopManifold.boundary 3 X)
    (hd : Pairwise fun a b => Disjoint (range (f a)) (range (f b)))
    (hk : IsConnected (TopManifold.boundary 3 X \ ⋃ a, range (f a))) :
    Nonempty (X ≃ₜ Manifold3.handlebody g) := by
  have := hX.t2Space
  obtain ⟨H, m, B, e, _, hs, hm⟩ := FurtherProofs.exists_saddleBands g
  let a : CutVertex g m.surface.carrier := B.cutVertex e
  -- the circles correspond to the cut system
  let r : Fin g → Set (TopManifold.boundary 3 X) := fun i => Subtype.val ⁻¹' range (f i)
  have hconn : IsConnected (⋃ i, r i)ᶜ := by
    have h : Subtype.val '' (⋃ i, r i)ᶜ = TopManifold.boundary 3 X \ ⋃ i, range (f i) := by
      rw [← preimage_iUnion, ← preimage_compl, Subtype.image_preimage_coe, sdiff_eq]
    exact ⟨(image_nonempty (f := Subtype.val)).1 (h ▸ hk.nonempty),
      IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 (h ▸ hk.isPreconnected)⟩
  obtain ⟨φ, hφ⟩ := hm.exists_homeomorph_image_eq_of_cutCurves hF (b := r)
    (fun i => Published3.Links.SmoothDiagram.isSimpleClosedCurve_range (a.curve i))
    a.isCutSystem.1 a.isCutSystem.2
    (fun i => ⟨fun z => ⟨f i z, hfb i (mem_range_self z)⟩, (hf i).codRestrict _ _,
      Set.ext fun y => exists_congr fun z => Subtype.ext_iff⟩)
    (fun i j hij => (hd hij).preimage _) hconn
  choose γ hγ hγa hγr using fun i =>
    Published3.Links.SmoothDiagram.exists_isEmbedding_circle (a.curve i)
  obtain ⟨C, V, E, hC, hE⟩ := exists_isSideCollar hX hi φ
  have hmem : ∀ q, m.collar (q, 0) ∈ closure m.lowSide := fun q =>
    (Bridge.collar_mem_closure_lowSide_iff m q 0).2 le_rfl
  have hmc : Continuous fun q => m.collar (q, 0) :=
    m.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hmi : Injective fun q => m.collar (q, 0) := fun q q' h => congrArg Prod.fst (m.injective h)
  have hball : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 u.norm_coe
  obtain ⟨Ψ, δ, hδ, hΨs, hΨ, -⟩ := Export.SideExtension.exists_extension m.isSideCollar hC
    (Diffeomorph.refl _ _ _) a (fun i => by
      obtain ⟨d, hd, -, hdi, hdS, hdB⟩ :=
        (B.boundDisjointDiscsIn_lowSide e.injective).boundsDiscIn i
      have hdm : ∀ w : closedBall (0 : ℂ) 1, d w ∈ closure m.lowSide := fun w => by
        rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with h | h
        · exact subset_closure (hdB ⟨w, mem_ball_zero_iff.2 h, rfl⟩)
        · obtain ⟨q, -, hq⟩ := hdS.subset ⟨w, mem_sphere_zero_iff_norm.2 h, rfl⟩
          exact hq ▸ hmem q
      let D : C(closedBall (0 : ℂ) 1, closure m.lowSide) :=
        ⟨fun w => ⟨d w, hdm w⟩, (hd.continuous.comp continuous_subtype_val).subtype_mk _⟩
      let k : C(Circle, closedBall (0 : ℂ) 1) := ⟨Circle.toClosedBall, by fun_prop⟩
      refine ⟨⟨fun z => ⟨m.collar (γ i z, 0), hmem _⟩, (hmc.comp (γ i).continuous).subtype_mk _⟩,
        Circle.nullhomotopic_of_range_eq (γ := D.comp k)
          ((D.comp k).continuous.isClosedEmbedding fun u v h => ?_).isEmbedding
          (Continuous.isClosedEmbedding (by fun_prop) fun u v h => ?_).isEmbedding ?_
          ((Circle.nullhomotopic_iff_exists_extension_closedBall _).2 ⟨D, fun _ => rfl⟩),
        fun t => congrArg (fun q => m.collar (q, 0)) (hγa i t)⟩
      · exact Subtype.ext (hdi (sphere_subset_closedBall (hball u))
          (sphere_subset_closedBall (hball v)) (congrArg Subtype.val h))
      · exact (hγ i).injective (hmi (congrArg Subtype.val h))
      · ext y
        constructor
        · rintro ⟨u, rfl⟩
          obtain ⟨q, hq, hqd⟩ := hdS.subset ⟨u, hball u, rfl⟩
          obtain ⟨z, rfl⟩ := (hγr i).superset hq
          exact ⟨z, Subtype.ext hqd⟩
        · rintro ⟨z, rfl⟩
          obtain ⟨w, hw, hwz⟩ := hdS.superset ⟨γ i z, (hγr i).subset (mem_range_self z), rfl⟩
          exact ⟨⟨w, hw⟩, Subtype.ext hwz⟩) fun i => by
      have hr : range (f i) = Subtype.val '' (φ '' range (γ i)) := by
        rw [hγr, hφ, Subtype.image_preimage_coe, inter_eq_right.2 (hfb i)]
      refine ⟨⟨fun z => E (φ (γ i z)), by fun_prop⟩,
        Circle.nullhomotopic_of_range_eq (γ := (E : C(X, closure V)).comp (f i))
          (E.isEmbedding.comp (hf i)) (E.isEmbedding.comp (IsEmbedding.subtypeVal.comp
            (φ.isEmbedding.comp (hγ i)))) ?_ ((hfn i).comp_right _), fun t => ?_⟩
      · rw [ContinuousMap.coe_comp, range_comp, hr, ← range_comp, ← range_comp, ← range_comp]
        rfl
      · exact (hE _).trans (congrArg (fun q => C (q, 0)) (hγa i t))
  -- the side is a handlebody
  have hΨc : CompactSpace (closure m.lowSide) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hΨe : IsClosedEmbedding fun x : closure m.lowSide => Ψ x.1 :=
    Continuous.isClosedEmbedding (Ψ.contMDiffOn.continuousOn.mono hΨs).domRestrict
      fun x y h => Subtype.ext (Ψ.toPartialEquiv.injOn (hΨs x.2) (hΨs y.2) h)
  have hΨr : (range fun x : closure m.lowSide => Ψ x.1) = closure V :=
    (image_eq_range _ _).symm.trans hΨ
  obtain ⟨h⟩ := Bridge.isHandlebody_iff_other.1 hs.isHandlebody_left
  exact ⟨(E.trans (hΨe.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hΨr)).symm).trans h⟩

end BorderedFloer.Doubling
