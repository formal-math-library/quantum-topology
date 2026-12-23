/-
Loops in the boundary of a connected sum.
-/
import Canon.Bridge.Proofs.KneserMilnor.Existence
import Canon.Bridge.Proofs.KneserMilnor.SphereSum
import Canon.Lemmas.Riemannian.Elliptisation.SumGroup
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Loops in the boundary of a connected sum

A class is peripheral when it is a loop in the boundary carried to the base point along a path.
The neck of a connected sum misses the boundary, so a peripheral class of the sum is conjugate
into the group of one copy, and is peripheral there.

## Main results

* `Manifold3.exists_coprod_of_isConnectedSum`: the free product and the peripheral classes in it.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology Metric TopManifold FundamentalGroup

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A loop in the boundary, carried to the base point along a path. -/
def IsPeripheralClass {X : Type*} [TopologicalSpace X] {z : X} (g : FundamentalGroup X z) : Prop :=
  ∃ (y : X) (l : Path y y) (p : Path y z), range l ⊆ TopManifold.boundary 3 X ∧
    g = fundamentalGroupMulEquivOfPath p (fromPath (Path.Homotopic.Quotient.mk l))

variable {X : Type*} [TopologicalSpace X]

/-- Two paths carry a class to conjugate classes. -/
theorem exists_conj_of_paths {y z : X} (p p' : Path y z) (f : FundamentalGroup X y) :
    ∃ h, fundamentalGroupMulEquivOfPath p f = h * fundamentalGroupMulEquivOfPath p' f * h⁻¹ := by
  have hp : p.Homotopic (p'.trans (p'.symm.trans p)) := Path.Homotopic.Quotient.exact (by
    simp [← Path.Homotopic.Quotient.trans_assoc])
  exact ⟨fromPath (Path.Homotopic.Quotient.mk (p'.symm.trans p)), by
    rw [fundamentalGroupMulEquivOfPath_congr hp, fundamentalGroupMulEquivOfPath_trans,
      fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply]⟩

/-- Conjugates of peripheral classes are peripheral. -/
theorem IsPeripheralClass.conj {z : X} {g : FundamentalGroup X z} (hg : IsPeripheralClass g)
    (h : FundamentalGroup X z) : IsPeripheralClass (h * g * h⁻¹) := by
  obtain ⟨y, l, p, hl, rfl⟩ := hg
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective h
  refine ⟨y, l, p.trans q, hl, ?_⟩
  rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply]

/-- **The group of a connected sum and its peripheral classes.** -/
theorem exists_coprod_of_isConnectedSum {P K M : OrientedManifold.{0} 3}
    [ConnectedSpace P.carrier] [ConnectedSpace K.carrier] (hsum : TopManifold.IsConnectedSum P K M)
    (z : M.carrier) :
    ∃ (A : Type) (_ : Group A) (y : K.carrier)
      (e : Monoid.Coprod A (FundamentalGroup K.carrier y) ≃* FundamentalGroup M.carrier z),
      (∃ (x : P.carrier) (f : A →* FundamentalGroup P.carrier x), Injective f) ∧
      ∀ g, IsPeripheralClass g → (∃ h a, g = h * e (Monoid.Coprod.inl a) * h⁻¹) ∨
        ∃ h b, IsPeripheralClass b ∧ g = h * e (Monoid.Coprod.inr b) * h⁻¹ := by
  have := P.isTopologicalManifold.t2Space
  have := K.isTopologicalManifold.t2Space
  have := P.isTopologicalManifold.pathConnectedSpace
  have := K.isTopologicalManifold.pathConnectedSpace
  obtain ⟨i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, -, -, hcov, hinter, -⟩ := hsum
  have hE : 2 < Module.finrank ℝ E3 := by simp
  set U : Set M.carrier := j₁ '' {i₁ 0}ᶜ with hUdef
  set V : Set M.carrier := j₂ '' {i₂ 0}ᶜ with hVdef
  have hUo : IsOpen U := by rw [hUdef, ← range_domRestrict j₁]; exact hj₁.isOpen_range
  have hVo : IsOpen V := by rw [hVdef, ← range_domRestrict j₂]; exact hj₂.isOpen_range
  have hU : IsPathConnected U := (isPathConnected_compl_centre hE hi₁).image'
    (continuousOn_iff_continuous_domRestrict.2 hj₁.continuous)
  have hV : IsPathConnected V := (isPathConnected_compl_centre hE hi₂).image'
    (continuousOn_iff_continuous_domRestrict.2 hj₂.continuous)
  have hne : ∀ v : E3, v ≠ 0 → i₁ v ∈ ({i₁ 0}ᶜ : Set P.carrier) := fun v hv h => hv (hi₁.injective h)
  have hint : IsSimplyConnected (U ∩ V) := by
    let c : ↥({0}ᶜ : Set E3) → M.carrier := fun v => j₁ (i₁ v)
    have hc : IsEmbedding c := hj₁.isEmbedding.comp
      ((hi₁.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ fun v => hne v v.2)
    have hrange : range c = j₁ '' (i₁ '' {0}ᶜ) := by
      rw [image_image]
      exact (image_eq_range (fun v => j₁ (i₁ v)) _).symm
    have : SimplyConnectedSpace ↥({0}ᶜ : Set E3) := by
      rw [compl_eq_univ_sdiff]
      exact convex_univ.isSimplyConnected_diff_singleton (by simp) isOpen_univ (mem_univ _)
    rw [hinter, ← hrange]
    exact hc.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨z₀, hz₀U, hz₀V⟩ := hint.isPathConnected.nonempty
  have hsub : Subsingleton (FundamentalGroup ↥(U ∩ V) ⟨z₀, hz₀U, hz₀V⟩) := by
    have : SimplyConnectedSpace ↥(U ∩ V) := hint
    infer_instance
  obtain ⟨e₀, he₀U, he₀V⟩ := exists_coprod_mulEquiv_of_isOpen_union hUo hVo hcov hU hV
    hint.isPathConnected hz₀U hz₀V hsub
  -- the copies as subspaces of the summands
  let hU' := hj₁.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict j₁ _))
  let hV' := hj₂.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict j₂ _))
  let qU : C(↥U, P.carrier) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({i₁ 0}ᶜ : Set P.carrier), P.carrier)).comp
      (hU'.symm : C(↥U, ↥({i₁ 0}ᶜ : Set P.carrier)))
  let qV : C(↥V, K.carrier) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({i₂ 0}ᶜ : Set K.carrier), K.carrier)).comp
      (hV'.symm : C(↥V, ↥({i₂ 0}ᶜ : Set K.carrier)))
  have hqU : Bijective (FundamentalGroup.map qU ⟨z₀, hz₀U⟩) := by
    have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_centre hE hi₁)
    have h : FundamentalGroup.map qU ⟨z₀, hz₀U⟩ = (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({i₁ 0}ᶜ : Set P.carrier), P.carrier)) _).comp
        (FundamentalGroup.map (hU'.symm : C(↥U, ↥({i₁ 0}ᶜ : Set P.carrier))) ⟨z₀, hz₀U⟩) :=
      MonoidHom.ext fun a => map_comp_apply _ _ _ a
    rw [h]
    exact (bijective_map_compl_centre hE hi₁ _).comp (map_homeomorph_bijective _ _)
  have hqV : Bijective (FundamentalGroup.map qV ⟨z₀, hz₀V⟩) := by
    have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_centre hE hi₂)
    have h : FundamentalGroup.map qV ⟨z₀, hz₀V⟩ = (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({i₂ 0}ᶜ : Set K.carrier), K.carrier)) _).comp
        (FundamentalGroup.map (hV'.symm : C(↥V, ↥({i₂ 0}ᶜ : Set K.carrier))) ⟨z₀, hz₀V⟩) :=
      MonoidHom.ext fun a => map_comp_apply _ _ _ a
    rw [h]
    exact (bijective_map_compl_centre hE hi₂ _).comp (map_homeomorph_bijective _ _)
  let eV := MulEquiv.ofBijective _ hqV
  have : PathConnectedSpace M.carrier := by
    rw [pathConnectedSpace_iff_univ, ← hcov]
    exact hU.union hV hint.isPathConnected.nonempty
  let w : Path z₀ z := PathConnectedSpace.somePath z₀ z
  let e := (((MulEquiv.refl (FundamentalGroup ↥U ⟨z₀, hz₀U⟩)).coprodCongr eV).symm.trans e₀).trans
    (fundamentalGroupMulEquivOfPath w)
  refine ⟨FundamentalGroup ↥U ⟨z₀, hz₀U⟩, inferInstance, qV ⟨z₀, hz₀V⟩, e,
    ⟨_, FundamentalGroup.map qU ⟨z₀, hz₀U⟩, hqU.1⟩, ?_⟩
  rintro g ⟨y, l, p, hl, rfl⟩
  -- the loop lies in one copy
  have hdisj : range l ∩ (U ∩ V) = ∅ := by
    refine eq_empty_of_forall_notMem fun m ⟨hm, hmUV⟩ => ?_
    rw [hinter] at hmUV
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hmUV
    have h := (mem_boundary_iff_of_isOpenEmbedding hj₁ ⟨i₁ v, hne v hv⟩).1 (hl hm)
    rw [← mem_boundary_iff_of_isOpenEmbedding isOpen_compl_singleton.isOpenEmbedding_subtypeVal,
      mem_boundary_iff_of_isOpenEmbedding hi₁, boundary_euclideanSpace] at h
    exact h
  rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_range l.continuous) U V hUo hVo
    (hcov.symm ▸ subset_univ _) hdisj with hlU | hlV
  · left
    have hy : y ∈ U := hlU ⟨0, l.source⟩
    obtain ⟨v, hv⟩ := hU.joinedIn y hy z₀ hz₀U
    let lU : Path (⟨y, hy⟩ : U) ⟨y, hy⟩ :=
      ⟨⟨fun t => ⟨l t, hlU (mem_range_self t)⟩, l.continuous.subtype_mk _⟩,
        Subtype.ext l.source, Subtype.ext l.target⟩
    let vU : Path (⟨y, hy⟩ : U) ⟨z₀, hz₀U⟩ :=
      ⟨⟨fun t => ⟨v t, hv t⟩, v.continuous.subtype_mk _⟩, Subtype.ext v.source, Subtype.ext v.target⟩
    obtain ⟨h, hh⟩ := exists_conj_of_paths p (v.trans w) (fromPath (Path.Homotopic.Quotient.mk l))
    refine ⟨h, fundamentalGroupMulEquivOfPath vU (fromPath (Path.Homotopic.Quotient.mk lU)), ?_⟩
    rw [hh, fundamentalGroupMulEquivOfPath_trans]
    congr 2
    simp only [e, MulEquiv.trans_apply]
    rw [show ((MulEquiv.refl (FundamentalGroup ↥U ⟨z₀, hz₀U⟩)).coprodCongr eV).symm
        (Monoid.Coprod.inl (fundamentalGroupMulEquivOfPath vU
          (fromPath (Path.Homotopic.Quotient.mk lU)))) = Monoid.Coprod.inl _ from
      (MulEquiv.symm_apply_eq _).2 (show _ = Monoid.Coprod.map _ _ (Monoid.Coprod.inl _) by
        rw [Monoid.Coprod.map_apply_inl]; rfl)]
    refine congrArg _ ?_
    show _ = e₀.toMonoidHom.comp Monoid.Coprod.inl (fundamentalGroupMulEquivOfPath vU
      (fromPath (Path.Homotopic.Quotient.mk lU)))
    rw [he₀U, map_fundamentalGroupMulEquivOfPath]
    rfl
  · right
    have hy : y ∈ V := hlV ⟨0, l.source⟩
    obtain ⟨v, hv⟩ := hV.joinedIn y hy z₀ hz₀V
    let lV : Path (⟨y, hy⟩ : V) ⟨y, hy⟩ :=
      ⟨⟨fun t => ⟨l t, hlV (mem_range_self t)⟩, l.continuous.subtype_mk _⟩,
        Subtype.ext l.source, Subtype.ext l.target⟩
    let vV : Path (⟨y, hy⟩ : V) ⟨z₀, hz₀V⟩ :=
      ⟨⟨fun t => ⟨v t, hv t⟩, v.continuous.subtype_mk _⟩, Subtype.ext v.source, Subtype.ext v.target⟩
    obtain ⟨h, hh⟩ := exists_conj_of_paths p (v.trans w) (fromPath (Path.Homotopic.Quotient.mk l))
    refine ⟨h, eV (fundamentalGroupMulEquivOfPath vV (fromPath (Path.Homotopic.Quotient.mk lV))),
      ⟨qV ⟨y, hy⟩, lV.map qV.continuous, vV.map qV.continuous, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨t, rfl⟩
      have hb : (lV t : M.carrier) ∈ TopManifold.boundary 3 M.carrier := hl (mem_range_self t)
      obtain ⟨u, hu⟩ : ∃ u : ↥({i₂ 0}ᶜ : Set K.carrier), hV' u = lV t := hV'.surjective _
      show (hV'.symm (lV t) : K.carrier) ∈ _
      rw [← hu, hV'.symm_apply_apply]
      rw [show (lV t : M.carrier) = ({i₂ 0}ᶜ : Set K.carrier).domRestrict j₂ u by
        rw [← hu]; rfl, mem_boundary_iff_of_isOpenEmbedding hj₂] at hb
      exact (mem_boundary_iff_of_isOpenEmbedding
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal u).2 hb
    · simp only [eV, MulEquiv.ofBijective_apply, map_fundamentalGroupMulEquivOfPath]
      rfl
    rw [hh, fundamentalGroupMulEquivOfPath_trans]
    congr 2
    simp only [e, MulEquiv.trans_apply]
    rw [show ((MulEquiv.refl (FundamentalGroup ↥U ⟨z₀, hz₀U⟩)).coprodCongr eV).symm
        (Monoid.Coprod.inr (eV (fundamentalGroupMulEquivOfPath vV
          (fromPath (Path.Homotopic.Quotient.mk lV))))) = Monoid.Coprod.inr _ from
      (MulEquiv.symm_apply_eq _).2 (show _ = Monoid.Coprod.map _ _ (Monoid.Coprod.inr _) by
        rw [Monoid.Coprod.map_apply_inr]; rfl)]
    refine congrArg _ ?_
    show _ = e₀.toMonoidHom.comp Monoid.Coprod.inr (fundamentalGroupMulEquivOfPath vV
      (fromPath (Path.Homotopic.Quotient.mk lV)))
    rw [he₀V, map_fundamentalGroupMulEquivOfPath]
    rfl

end Manifold3

end
