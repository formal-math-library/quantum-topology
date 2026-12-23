/-
The winding about a fibre surface in the complement of a link of space.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Knot.StateSurface.Proofs.FibreWinding
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereComplementGroup
import Canon.Other.Proofs.Lemmas.Knot.ComplementConnected

/-!
# The winding about a fibre surface, in space

A link of space and its surface are carried to the sphere by the inverse stereographic
projection, which is an isomorphism on the fundamental groups of the complements. So the winding
about a fibre surface can be read on loops of space, in the form of period one of the link.

## Main results

* `SkeinStructure.Fibre.exists_winding_hom_space`
-/

noncomputable section

open scoped Manifold unitInterval
open Set Knot

namespace SkeinStructure.Fibre

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **The winding about a fibre surface, in space.** At a point of the surface off the link the
fundamental group of the complement in space has a homomorphism to the integers whose kernel comes
from the surface off the link and which is trivial on the conjugate, by any path, of a loop that
misses the surface. -/
theorem exists_winding_hom_space (h : L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E)
    {p : C(E, Circle)}
    (hp : ∀ b, ∃ e : Bundle.Trivialization (p ⁻¹' {b}) p, b ∈ e.baseSet) {z : Circle}
    (hS : Knot.AmbientIsotopic (Subtype.val ⁻¹' (stereoInv '' F) : Set E) (p ⁻¹' {z}))
    (incl : C(↥(F \ L.carrier), L.toPeriodOne.complement))
    (hincl : ∀ y, (incl y : EuclideanSpace ℝ (Fin 3)) = y) (x : ↥(F \ L.carrier)) :
    ∃ f : FundamentalGroup L.toPeriodOne.complement (incl x) →* Multiplicative ℤ,
      f.ker ≤ (FundamentalGroup.map incl x).range ∧
      ∀ (y : L.toPeriodOne.complement) (δ : Path (incl x) y) (γ : Path y y),
        (∀ t, (γ t : EuclideanSpace ℝ (Fin 3)) ∉ F) →
          f (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((δ.trans γ).trans δ.symm))) = 1 := by
  have hcar : L.toSphere.carrier = stereoInv '' L.carrier := Knot.Link.carrier_toSphere L
  have hcompl : L.toPeriodOne.complement = L.carrierᶜ := by
    rw [Canon.Link.complement, Knot.Link.image_toPeriodOne]
  have hAC : ∀ z, stereoInv z ∈ L.toSphere.carrier ↔ z ∈ L.carrier := fun z => by
    rw [hcar]
    exact stereoInv_injective.mem_set_image
  have hpole : spherePole ∉ L.toSphere.carrier := by
    rw [hcar]
    rintro ⟨y, -, hy⟩
    have h1 : stereoInv y ∈ range stereoInv := mem_range_self y
    rw [range_stereoInv_eq_compl_pole] at h1
    exact h1 hy
  have hcompact : IsCompact L.carrier :=
    Knot.Link.image_toPeriodOne L ▸ L.toPeriodOne.isCompact_image
  have hclosed : IsClosed L.toSphere.carrier :=
    hcar ▸ (hcompact.image continuous_stereoInv).isClosed
  have : PathConnectedSpace ↥(L.toSphere.carrierᶜ) := by
    rw [hcar]
    exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_image_stereoInv
      hcompact
      (hcompl ▸ L.toPeriodOne.isPathConnected_complement))
  let ι : C(L.toPeriodOne.complement, ↥(L.toSphere.carrierᶜ)) :=
    ⟨fun y => ⟨stereoInv y, fun hy => y.2 ((Knot.Link.image_toPeriodOne L).symm ▸ (hAC y).1 hy)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hbij : Function.Bijective (FundamentalGroup.map ι (incl x)) :=
    map_bijective_of_coe_eq_stereoInv (C := L.toPeriodOne.image) hclosed hpole
      (fun w => (hAC w).trans (by rw [Knot.Link.image_toPeriodOne])) ι (fun _ => rfl) (incl x)
  let e : C(↥(F \ L.carrier), ↥((stereoInv '' F) \ L.toSphere.carrier)) :=
    ⟨fun y => ⟨stereoInv (incl y), ⟨y, y.2.1, by rw [hincl]⟩,
      fun hy => y.2.2 ((hAC y).1 (hincl y ▸ hy))⟩,
      (continuous_stereoInv.comp (continuous_subtype_val.comp incl.continuous)).subtype_mk _⟩
  have hebij : Function.Bijective e :=
    ⟨fun u v huv => Subtype.ext <| by
      rw [← hincl u, ← hincl v, stereoInv_injective (congrArg Subtype.val huv)],
    fun ⟨w, ⟨u, hu, huw⟩, hw⟩ =>
      ⟨⟨u, hu, fun hu' => hw (huw ▸ (hAC u).2 hu')⟩, Subtype.ext (by
        show stereoInv (incl _) = w
        rw [hincl]
        exact huw)⟩⟩
  let E' : ↥(F \ L.carrier) ≃ₜ ↥((stereoInv '' F) \ L.toSphere.carrier) :=
    Equiv.toHomeomorphOfIsInducing (Equiv.ofBijective e hebij) <| by
      refine Topology.IsInducing.of_comp e.continuous continuous_subtype_val ?_
      change Topology.IsInducing (fun y : ↥(F \ L.carrier) => stereoInv (incl y))
      simp only [hincl]
      exact (isOpenEmbedding_stereoInv.isEmbedding.comp Topology.IsEmbedding.subtypeVal).isInducing
  obtain ⟨f, hker, hconj⟩ := exists_winding_hom h hp hS (e x)
  refine ⟨f.comp (FundamentalGroup.map ι (incl x)), fun g hg => ?_, fun y δ γ hγ => ?_⟩
  · have hgm : FundamentalGroup.map ι (incl x) g ∈ f.ker := hg
    rw [hker] at hgm
    obtain ⟨s, hs⟩ := hgm
    obtain ⟨τ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath s)
    -- the loop of the surface in the sphere is the image of one in space
    let τ₀ : Path x x := (τ.map E'.symm.continuous).cast (E'.symm_apply_apply x).symm
      (E'.symm_apply_apply x).symm
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk τ₀), hbij.1 ?_⟩
    refine Eq.trans ?_ hs
    refine congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
      (Path.ext (funext fun t => Subtype.ext ?_))
    show stereoInv (incl (E'.symm (τ t))) = (τ t : Metric.sphere _ _)
    exact congrArg Subtype.val (E'.apply_symm_apply (τ t))
  · rw [MonoidHom.comp_apply]
    refine Eq.trans (congrArg f ?_) (hconj _ (δ.map ι.continuous) (γ.map ι.continuous) fun t ht =>
      hγ t (stereoInv_injective.mem_set_image.1 ht))
    refine congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) ?_
    show ((δ.trans γ).trans δ.symm).map ι.continuous = _
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]

end SkeinStructure.Fibre

end
