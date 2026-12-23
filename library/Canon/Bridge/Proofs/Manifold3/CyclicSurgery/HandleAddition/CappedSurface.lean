/-
The Euler characteristics of the pieces of a cut and capped surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CapRegion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSideDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.NonseparatingBand
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover

/-!
# Pieces of a cut and capped surface

A connected surface cut along a curve and capped is either connected, with Euler characteristic
larger by two, or has two pieces whose characteristics add up to that, and a spherical piece shows
that the curve bounds a disc.

## Main results

* `CyclicSurgery.simplyConnectedSpace_compl_point`
* `CyclicSurgery.exists_piece_hasEulerChar`
-/

noncomputable section

open Set Metric Function Topology Canon TopologicalSpace
open scoped Manifold ContDiff

namespace CyclicSurgery

/-- A closed connected surface of Euler characteristic two is simply connected without a point. -/
theorem simplyConnectedSpace_compl_point {K : ClosedOrientedManifold 2} [ConnectedSpace K.carrier]
    (h : HasEulerChar K.carrier 2) (p : K.carrier) :
    SimplyConnectedSpace ({p}ᶜ : Set K.carrier) := by
  obtain ⟨m, φ, -⟩ := StandardSurface.exists_diffeomorph_standardSurface K
  obtain rfl : m = 0 := by
    have := h.unique ((StandardSurface.hasEulerChar_surface m).of_homeomorph φ.toHomeomorph.symm)
    omega
  obtain ⟨ψ⟩ := nonempty_homeomorph_sphere_of_homTwoCard_eq_one
    (S := K.carrier)
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace)
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace)
    ((homTwoCard_congr φ.toHomeomorph).trans
      ((StandardSurface.homTwoCard_surface 0).trans (by norm_num)))
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let s := stereographic' 2 (ψ p)
  let f : ({p}ᶜ : Set K.carrier) ≃ₜ s.source :=
    (ψ.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr (by
      rw [range_comp, Subtype.range_coe, stereographic'_source,
        image_compl_eq ψ.bijective, image_singleton]))
  let g : ({p}ᶜ : Set K.carrier) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    f.trans (s.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (ψ p))).trans (Homeomorph.Set.univ _)))
  exact g.toHomotopyEquiv.simplyConnectedSpace

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
  {γ : SimpleClosedCurve (𝓡 2) S.carrier} (c : γ.CutAndCap)

omit [ConnectedSpace S.carrier] in
/-- The component of the capped surface of a point off the curve. -/
theorem image_connectedComponentIn_subset {y : S.carrier} (hy : y ∉ γ.range) :
    c.toFun '' connectedComponentIn γ.rangeᶜ y ⊆ connectedComponent (c.toFun y) :=
  (isPreconnected_connectedComponentIn.image _ (c.contMDiffOn_toFun.continuousOn.mono
    (connectedComponentIn_subset _ _))).subset_connectedComponent
    (mem_image_of_mem _ (mem_connectedComponentIn hy))

/-- **The pieces.**  The component of a point either is the whole capped surface, with
characteristic larger by two, or has beside it one other, of a side which, when that component is a
sphere, makes a disc with the curve. -/
theorem exists_piece_hasEulerChar {χ : ℤ} (hχ : HasEulerChar S.carrier χ) {y : S.carrier}
    (hy : y ∉ γ.range) :
    ∃ χ₁ : ℤ, HasEulerChar ↥(connectedComponent (c.toFun y)) χ₁ ∧ χ₁ ≤ 2 ∧
      (χ₁ = χ + 2 ∨ ∃ (χ₂ : ℤ) (V : Set S.carrier), χ₁ + χ₂ = χ + 2 ∧ χ₂ ≤ 2 ∧
        Disjoint (connectedComponentIn γ.rangeᶜ y) V ∧
        (χ₂ = 2 → ∃ f : closedBall (0 : ℂ) 1 → S.carrier, IsEmbedding f ∧
          range f = V ∪ γ.range)) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) c.surface.carrier
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hne : c.disc₁ 0 ≠ c.disc₂ 0 :=
    disjoint_left.1 c.disjoint_discs (mem_range_self 0) ∘ fun h => h ▸ mem_range_self 0
  have hS' : HasEulerChar c.surface.carrier (χ + 2) :=
    ClosedOrientedManifold.hasEulerChar_add_two_of_cut γ hne c.contMDiffOn_toFun.continuousOn
      c.contMDiffOn_invFun.continuousOn c.mapsTo_toFun c.mapsTo_invFun c.leftInvOn c.rightInvOn hχ
  let K : c.surface.carrier → Opens c.surface.carrier := fun z =>
    ⟨connectedComponent z, isOpen_connectedComponent⟩
  have hle : ∀ z, ∃ a : ℤ, HasEulerChar ↥(connectedComponent z) a ∧ a ≤ 2 := fun z => by
    let T := c.surface.part (K z) isClosed_connectedComponent
    have : ConnectedSpace T.carrier :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    exact T.exists_hasEulerChar_le_two
  obtain ⟨χ₁, h₁, h₁le⟩ := hle (c.toFun y)
  refine ⟨χ₁, h₁, h₁le, ?_⟩
  have hband : ∀ q : ℝ × ℝ, q.2 ≠ 0 → c.band q ∈ γ.rangeᶜ := fun q hq =>
    c.isAnnularBand_band.image_prod_subset_compl c.band_core (S := {0}ᶜ) (fun h => h rfl)
      ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
  -- the centres lie in components of points off the curve
  have hcentre : ∀ z, ∃ x ∉ γ.range, z ∈ connectedComponent (c.toFun x) := fun z => by
    by_cases hz : z ∈ ({c.disc₁ 0, c.disc₂ 0} : Set _)
    · rcases hz with rfl | rfl
      · refine ⟨_, hband (0, 1) one_ne_zero, ?_⟩
        rw [c.toFun_band_pos _ one_pos]
        exact (isConnected_range c.isLocalDiffeomorph_disc₁.contMDiff.continuous).isPreconnected
          |>.subset_connectedComponent (mem_range_self _) (mem_range_self _)
      · refine ⟨_, hband (0, -1) (neg_ne_zero.2 one_ne_zero), ?_⟩
        rw [c.toFun_band_neg _ (neg_neg_of_pos one_pos)]
        exact (isConnected_range c.isLocalDiffeomorph_disc₂.contMDiff.continuous).isPreconnected
          |>.subset_connectedComponent (mem_range_self _) (mem_range_self _)
    · exact ⟨c.invFun z, c.mapsTo_invFun hz,
        by rw [c.rightInvOn hz]; exact mem_connectedComponent⟩
  by_cases hall : ∀ x ∉ γ.range, c.toFun x ∈ connectedComponent (c.toFun y)
  · left
    have hK : connectedComponent (c.toFun y) = univ := eq_univ_of_forall fun z => by
      obtain ⟨x, hx, hzx⟩ := hcentre z
      rwa [connectedComponent_eq (hall x hx)]
    refine h₁.unique ?_
    rw [hK]
    exact hS'.of_homeomorph (Homeomorph.Set.univ _).symm
  right
  push Not at hall
  obtain ⟨v, hv, hvK⟩ := hall
  have hsep : ¬ IsPreconnected γ.rangeᶜ := fun hp => hvK <|
    (hp.image _ c.contMDiffOn_toFun.continuousOn).subset_connectedComponent
      (mem_image_of_mem _ hy) (mem_image_of_mem _ hv)
  obtain ⟨e, U, V, h, hyU⟩ : ∃ (e : ℝ × ℝ → S.carrier) (U V : Set S.carrier),
      γ.AreSides e U V ∧ y ∈ U := by
    obtain ⟨e, U, V, h⟩ := SimpleClosedCurve.exists_areSides S.orientation hsep
    rcases (h.union_eq.superset hy) with hU | hV
    exacts [⟨e, U, V, h, hU⟩, ⟨_, V, U, h.symm, hV⟩]
  have hvV : v ∈ V := (h.union_eq.superset hv).resolve_left fun hvU =>
    hvK (image_connectedComponentIn_subset c hy
      (mem_image_of_mem _ (h.eq_connectedComponentIn hyU ▸ hvU)))
  have hnot : ∀ {z w : S.carrier}, w ∉ γ.range → w ∉ connectedComponentIn γ.rangeᶜ z →
      ¬ connectedComponent z ⊆ connectedComponentIn γ.rangeᶜ z ∪ γ.range :=
    fun {z w} hw hwz hsub => by
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hsub
    exact (hsub (mem_univ w)).elim hwz hw
  have hVeq := h.symm.eq_connectedComponentIn hvV
  obtain ⟨pV, hpVn, hpV⟩ := c.exists_capped_component hv (hnot hy (hVeq ▸ fun hyV =>
    disjoint_left.1 h.disjoint hyU hyV))
  have hKV : connectedComponent (c.toFun v) = connectedComponent pV :=
    (connectedComponent_eq (hpV.symm ▸ mem_insert_of_mem _
      (mem_image_of_mem _ (mem_connectedComponentIn hv)))).symm
  obtain ⟨χ₂, h₂, h₂le⟩ := hle (c.toFun v)
  refine ⟨χ₂, V, ?_, h₂le, by rw [← h.eq_connectedComponentIn hyU]; exact h.disjoint, fun h2 => ?_⟩
  · -- the characteristics add up
    have hcov : connectedComponent (c.toFun y) ∪ connectedComponent (c.toFun v) = univ :=
      eq_univ_of_forall fun z => by
        obtain ⟨x, hx, hzx⟩ := hcentre z
        rcases h.union_eq.superset hx with hU | hV
        · left
          rwa [connectedComponent_eq (image_connectedComponentIn_subset c hy
            (mem_image_of_mem _ (h.eq_connectedComponentIn hyU ▸ hU)))]
        · right
          rwa [connectedComponent_eq (image_connectedComponentIn_subset c hv
            (mem_image_of_mem _ (hVeq ▸ hV)))]
    have hu := HasEulerChar.union isOpen_connectedComponent isOpen_connectedComponent
      (show Disjoint (connectedComponent (c.toFun y)) (connectedComponent (c.toFun v)) from
        connectedComponent_disjoint fun heq => hvK (heq ▸ mem_connectedComponent)) h₁ h₂
    rw [hcov] at hu
    exact (hu.of_homeomorph (Homeomorph.Set.univ _)).unique hS'
  · -- a spherical piece gives a disc
    let T := c.surface.part (K (c.toFun v)) isClosed_connectedComponent
    have : ConnectedSpace T.carrier :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have hsc := simplyConnectedSpace_compl_point (K := T) (h2 ▸ h₂)
      (⟨pV, hKV ▸ mem_connectedComponent⟩ : connectedComponent (c.toFun v))
    have hmem : ∀ x : V, c.toFun x ∈ connectedComponent (c.toFun v) := fun x =>
      image_connectedComponentIn_subset c hv (mem_image_of_mem _ (hVeq ▸ x.2))
    have hne' : ∀ x : V, c.toFun x ≠ pV := fun x hx =>
      hpVn (hx ▸ mem_image_of_mem _ (hVeq ▸ x.2))
    let j : C(V, ({(⟨pV, hKV ▸ mem_connectedComponent⟩ :
        connectedComponent (c.toFun v))}ᶜ : Set (connectedComponent (c.toFun v)))) :=
      ⟨fun x => ⟨⟨c.toFun x, hmem x⟩, fun heq => hne' x (congrArg Subtype.val heq)⟩,
        ((c.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
          fun x => h.symm.left_subset x.2).subtype_mk _).subtype_mk _⟩
    have hback : ∀ z : ({(⟨pV, hKV ▸ mem_connectedComponent⟩ :
        connectedComponent (c.toFun v))}ᶜ : Set (connectedComponent (c.toFun v))),
        ∃ x : V, c.toFun x = z.1.1 := fun z => by
      obtain ⟨x, hx, hxz⟩ := ((hKV.trans hpV).subset z.1.2).resolve_left fun heq =>
        z.2 (Subtype.ext heq)
      exact ⟨⟨x, hVeq.symm ▸ hx⟩, hxz⟩
    choose k hk using hback
    have hkc : Continuous k := IsEmbedding.subtypeVal.continuous_iff.2 <| by
      refine (c.contMDiffOn_invFun.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val)
        fun z => ?_).congr fun z => ?_
      · rw [comp_apply, ← hk z]
        exact c.mapsTo_toFun (h.symm.left_subset (k z).2)
      · simp only [comp_apply]
        rw [← hk z, c.leftInvOn (h.symm.left_subset (k z).2)]
    let ψ : V ≃ₜ ({(⟨pV, hKV ▸ mem_connectedComponent⟩ :
        connectedComponent (c.toFun v))}ᶜ : Set (connectedComponent (c.toFun v))) :=
      { toFun := j
        invFun := k
        left_inv := fun x => Subtype.ext
          (c.leftInvOn.injOn (h.symm.left_subset (k _).2) (h.symm.left_subset x.2) (hk _))
        right_inv := fun z => Subtype.ext (Subtype.ext (hk z))
        continuous_toFun := j.continuous
        continuous_invFun := hkc }
    have : SimplyConnectedSpace V := ψ.toHomotopyEquiv.simplyConnectedSpace
    obtain ⟨f, hf, -, hfr⟩ := h.symm.exists_closedDisc S.orientation fun x g => by
      rw [Subsingleton.elim g 1, map_one]; rfl
    exact ⟨f, hf, hfr⟩

end CyclicSurgery

end
