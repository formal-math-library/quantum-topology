/-
An equivariant homeomorphism of hyperbolic space preserves its orientation.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Independence
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.EquivariantHomotopy
import Canon.Lemmas.SingularHomology.RelativeHomotopy

/-!
# The degree of an equivariant homeomorphism

A homeomorphism of hyperbolic space commuting with the group of an oriented structure of finite
volume gives a homeomorphism of the cusp compactification homotopic to the identity, so it fixes
the class of the cycle of the tetrahedra of admissible data, and its degree is one.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.carries_of_equivariant`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree Filter CuspChains
  SingularSubdivision
  Finsupp
open scoped MatrixGroups

namespace Hyperbolic

/-- An injective map pushes a carried class to the class carried by the composite. -/
theorem map_eq_of_carries_comp {Y N : Type} [TopologicalSpace Y] [TopologicalSpace N]
    {μ : ClassFamily 3 E3} {ν : ClassFamily 3 Y} {κ : ClassFamily 3 N} {P : E3 → Y} (G : C(Y, N))
    (hG : Function.Injective G) {x : E3} (hP : Carries μ ν P x) (hGP : Carries μ κ (G ∘ P) x)
    {y : Y} (hy : P x = y) {z : N} (hz : G y = z) (hyz : MapsTo G ({y}ᶜ : Set Y) ({z}ᶜ : Set N)) :
    (relativeHomology.map ℤ G (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hyz 3).hom (ν y) =
      κ z := by
  subst hy hz
  obtain ⟨U, hU, p, rfl, hc, hi, α, hα, hfα⟩ := hP
  rw [show ν (P p) = _ from hfα.symm]
  exact (homologyAlong.map_map ℤ (U.domRestrict P) hc.domRestrict hi.injective G G.continuous hG p 3
    α).trans (hGP.map_eq hU.isOpenEmbedding_subtypeVal (G.continuous.comp hc.domRestrict)
      (hG.comp hi.injective) α hα)

namespace CompleteStructure.IsCuspCoordinates

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The points of hyperbolic space are dense in the compactification. -/
theorem denseRange_ofPoint (D : AdmissibleData S.Γ) :
    DenseRange fun p : UpperHalfSpace =>
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) p) := by
  refine D.dense_openCells.mono fun y hy => ?_
  obtain ⟨t, u, hu, rfl⟩ := mem_iUnion.1 hy
  exact ⟨_, D.idealization.lift_spec t _ (simplexRetract_ne_vertex hu)⟩

/-- **An equivariant homeomorphism has degree one.** -/
theorem carries_of_equivariant (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) (F : UpperHalfSpace ≃ₜ UpperHalfSpace)
    (hF : ∀ γ ∈ S.Γ, ∀ x, F (γ x) = γ (F x)) (p : UpperHalfSpace) :
    Carries stdClass stdClass (coordMap F) p.coordinates := by
  have := h.t2Space_cuspCompactification hΓ
  have hF' : ∀ γ ∈ S.Γ, ∀ x, F.symm (γ x) = γ (F.symm x) := fun γ hγ x => by
    apply F.injective
    rw [F.apply_symm_apply, hF γ hγ, F.apply_symm_apply]
  obtain ⟨Φ, hΦ, hhom⟩ := h.exists_homotopic_id hΓ F hF
  obtain ⟨Ψ, hΨ, -⟩ := h.exists_homotopic_id hΓ F.symm hF'
  have hinj : Function.Injective Φ := by
    refine Function.LeftInverse.injective (g := Ψ) fun z => congrFun
      (Continuous.ext_on (denseRange_ofPoint D) (Ψ.continuous.comp Φ.continuous) continuous_id
        ?_) z
    rintro _ ⟨q, rfl⟩
    simp only [Function.comp_apply, hΦ, hΨ, F.symm_apply_apply, id_eq]
  obtain ⟨hc, hi⟩ := continuousOn_injOn_coordMap F.continuous F.injective
  obtain ⟨d, hd, hdeg⟩ := exists_mapDegree isOpenEmbedding_coordinates.isOpen_range
    isPreconnected_range_coordinates hc hi
  suffices d = 1 by simpa [this] using hdeg _ ⟨p, rfl⟩
  -- a point in an open tetrahedron with its image
  have hA : IsOpen {q | CuspCompactification.mk (CuspidalHalfSpace.ofPoint q) ∈ D.openCells} :=
    D.isOpen_openCells.preimage
      (CuspCompactification.continuous_mk.comp CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous)
  have hAd : Dense {q | CuspCompactification.mk (CuspidalHalfSpace.ofPoint q) ∈ D.openCells} :=
    D.dense_openCells.preimage ((CuspCompactification.isOpenMap_mk hΓ).comp
      CuspidalHalfSpace.isOpenEmbedding_ofPoint.isOpenMap)
  obtain ⟨q, hq, hFq⟩ := (hAd.inter_of_isOpen_left (hAd.preimage F.isOpenMap) hA).nonempty
  set y := CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) q)
  set y' := CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) (F q))
  obtain ⟨c, hcu, hcl⟩ := exists_simplexClass
  obtain ⟨ν, hν, -⟩ := AdmissibleData.exists_class hΓ q
  obtain ⟨ν', hν', hne⟩ := AdmissibleData.exists_class hΓ (F q)
  obtain ⟨hb, hy⟩ := D.relativeClass_image hcl hq rfl hν
  obtain ⟨-, hy'⟩ := D.relativeClass_image hcl hFq rfl hν'
  have hz : sbdry _ 2 D.imageChain = 0 := OrderedGluing.sbdry_imageChain D.isOrientation_sign _
  -- the image of the cycle is homologous to it
  have hz0 : ∀ τ ∈ (sbdry (CuspCompactification S.Γ) 2 D.imageChain).support,
      range τ ⊆ (∅ : Set (CuspCompactification S.Γ)) := by simp [hz]
  have hhom' : relativeClass (∅ : Set (CuspCompactification S.Γ)) (push Φ 3 D.imageChain) =
      relativeClass ∅ D.imageChain := by
    obtain ⟨H⟩ := hhom
    conv_rhs => rw [← push_id D.imageChain]
    rw [← map_relativeClass Φ (mapsTo_empty _ ∅) D.imageChain hz0,
      ← map_relativeClass (ContinuousMap.id _) (mapsTo_empty _ ∅) D.imageChain hz0,
      relativeHomology.map_eq_of_homotopy ℤ (mapsTo_empty _ ∅) (mapsTo_empty _ ∅)
        (H.toContinuousMap.comp ContinuousMap.prodSwap) (fun x => H.apply_zero x)
        (fun x => H.apply_one x) (fun x hx => hx.elim)]
  have hΦy : Φ y = y' := hΦ q
  have hmaps : MapsTo Φ ({y}ᶜ : Set _) ({y'}ᶜ : Set _) := fun v hv hv' =>
    hv (hinj ((mem_singleton_iff.1 hv').trans hΦy.symm))
  have hzp : ∀ τ ∈ (sbdry (CuspCompactification S.Γ) 2 (push Φ 3 D.imageChain)).support,
      range τ ⊆ (∅ : Set (CuspCompactification S.Γ)) := by simp [← push_sbdry, hz]
  have h2 : relativeClass ({y'}ᶜ : Set _) (push Φ 3 D.imageChain) = c • ν' y' := by
    rw [← hy', ← map_id_relativeClass (empty_subset _) _ hzp, hhom',
      map_id_relativeClass (empty_subset _) _ hz0]
  rw [← map_relativeClass Φ hmaps D.imageChain hb, hy, map_zsmul] at h2
  -- the class carried by the map
  have hdv : Carries stdClass (d • ν') (Φ ∘ AdmissibleData.projCoord S) q.coordinates := by
    have := (hdeg _ ⟨q, rfl⟩).comp (g := AdmissibleData.projCoord S) (κ := d • ν')
      (Carries.zsmul (by simpa [coordMap_apply] using hν' 1 S.Γ.one_mem) d)
    refine this.congr ?_
    filter_upwards [isOpenEmbedding_coordinates.isOpen_range.mem_nhds ⟨q, rfl⟩]
    rintro _ ⟨r, rfl⟩
    rw [Function.comp_apply, Function.comp_apply, coordMap_apply,
      AdmissibleData.projCoord_apply, AdmissibleData.projCoord_apply, hΦ]
  have key := map_eq_of_carries_comp Φ hinj (hν 1 S.Γ.one_mem) (κ := d • ν') (by simpa using hdv)
    (y := y) (by rw [IsometryEquiv.coe_one, id_eq, AdmissibleData.projCoord_apply]) hΦy hmaps
  have h3 : c • d • ν' y' = c • ν' y' := by
    rw [← h2]
    exact congrArg (c • ·) key.symm
  rcases hd with rfl | rfl
  · rfl
  · exfalso
    rcases hcu with rfl | rfl <;> simp only [one_zsmul, neg_one_zsmul, neg_neg] at h3
    · exact hne h3.symm
    · exact hne h3

end CompleteStructure.IsCuspCoordinates

end Hyperbolic
