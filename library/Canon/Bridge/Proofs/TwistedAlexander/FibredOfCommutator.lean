/-
A knot whose group has finitely generated commutator subgroup is fibred.
-/
import Canon.Bridge.Proofs.Knot.LinkExteriorAtlas
import Canon.Knot.CrowellMurasugi.Proofs.InducedBundle
import Canon.Manifold3.Stallings.Proofs
import Canon.Lemmas.CircleFibration.SurfaceFibre
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.Irreducible
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.FibreCommutator
import Canon.Lemmas.Knot.KnotCarrier
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SpaceComplementGroup
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Fibred knots from the commutator subgroup

A knot of the 3-sphere whose group has a finitely generated commutator subgroup is fibred: the
exterior of a tube is irreducible, Stallings' theorem fibres it by a smooth bundle that turns
once around a meridian, and the bundle extends over the solid torus.

## Main results

* `Knot.isFibred_of_fg_commutator`: the criterion.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- **A knot of the 3-sphere whose group has finitely generated commutator subgroup is
fibred.** -/
theorem isFibred_of_fg_commutator
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (y : ↥K.complement)
    (h : (commutator (FundamentalGroup ↥K.complement y)).FG) : IsFibred K := by
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  rw [isFibred_iff_of_isotopic_sphere hk]
  obtain ⟨Ψ, hΨ⟩ := hk.exists_mapDiffeo_sphere
  have hcar : Ψ.toHomeomorph '' K.carrier = k.toSphere.carrier := by
    rw [← hΨ, Link.carrier_mapDiffeo]
    rfl
  let E : ↥K.complement ≃ₜ ↥k.toSphere.complement :=
    Ψ.toHomeomorph.subtype fun z => by
      show z ∉ K.carrier ↔ Ψ.toHomeomorph z ∉ k.toSphere.carrier
      rw [← hcar, Ψ.toHomeomorph.injective.mem_set_image]
  obtain ⟨x⟩ := (pathConnectedSpace_compl_range k).nonempty
  obtain ⟨f⟩ := nonempty_mulEquiv_fundamentalGroup_complement_toSphere k x (E y)
  have hx : (commutator (FundamentalGroup ↥(range (k 0))ᶜ x)).FG :=
    ((MulEquiv.ofBijective (FundamentalGroup.map E y)
      (FundamentalGroup.map_homeomorph_bijective E y)).trans f).fg_commutator h
  -- the total linking homomorphism
  let c : ↥k.complement ≃ₜ ↥(range (k 0))ᶜ :=
    Homeomorph.setCongr (congrArg (·ᶜ) (carrier_eq_range_of_knot k))
  let u : ↥k.complement := c.symm x
  have hu : (commutator (FundamentalGroup ↥k.complement u)).FG :=
    (MulEquiv.ofBijective (FundamentalGroup.map c.symm x)
      (FundamentalGroup.map_homeomorph_bijective c.symm x)).fg_commutator hx
  obtain ⟨μ, hμ, -⟩ := k.exists_forall_componentLinkingHom_eq u
  have hℓ : Function.Surjective (k.componentLinkingHom 0 u) := fun z => by
    rcases hμ 0 with h1 | h1
    · exact ⟨μ 0 ^ z.toAdd, by rw [map_zpow, h1]; exact Multiplicative.toAdd.injective (by simp)⟩
    · exact ⟨μ 0 ^ (-z.toAdd), by
        rw [map_zpow, h1]; exact Multiplicative.toAdd.injective (by simp)⟩
  have hcyc : IsCyclic (Abelianization (FundamentalGroup ↥k.complement u)) := by
    have := isCyclic_abelianization_fundamentalGroup_compl_range k (c u)
    let e : FundamentalGroup ↥k.complement u ≃* FundamentalGroup ↥(range (k 0))ᶜ (c u) :=
      MulEquiv.ofBijective (FundamentalGroup.map (c : C(↥k.complement, ↥(range (k 0))ᶜ)) u)
        (FundamentalGroup.map_homeomorph_bijective c u)
    exact isCyclic_of_surjective e.abelianizationCongr.symm e.abelianizationCongr.symm.surjective
  have hprod : (∏ i, k.componentLinkingHom i u).ker.FG := by
    rw [Fin.prod_univ_one, MonoidHom.ker_eq_commutator_of_isCyclic_abelianization _ hℓ]
    exact hu
  -- the fibration of the exterior
  obtain ⟨T, hT⟩ := Tube.exists_forall_coreFrameDet_pos k
  obtain ⟨hirr, x₁, φ, hsurj, hfg, h2, hmer⟩ := T.exists_exteriorHom one_pos u hprod
  have hmer' : ∀ (i : Fin 1) (z : ↥T.toSphere.exterior) (γ : Path z z),
      (∀ s : unitInterval, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T.toSphere i (0, Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I))) →
      ∀ δ : Path z x₁, φ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = Multiplicative.ofAdd 1 := by
    intro i z γ hγ δ
    have h1 := hmer i z γ hγ δ
    rw [Real.sign_of_pos (hT i)] at h1
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd]
    exact_mod_cast h1
  have := CrowellMurasugi.pathConnectedSpace_exterior_toSphere T
  have : CompactSpace ↥T.toSphere.exterior :=
    isCompact_iff_compactSpace.1 T.toSphere.isCompact_exterior
  obtain ⟨cs, hm, hval, hret⟩ := T.toSphere.exists_linkExteriorAtlas
  obtain ⟨p, hp, -, ⟨e, he⟩, -⟩ :=
    Manifold3.exists_smoothSurfaceBundle_fiber_fundamentalGroup_proved hirr x₁ φ hsurj hfg h2
  obtain ⟨q, hq⟩ :=
    CrowellMurasugi.isFibred_of_bundle_inducing one_pos T hT hval hret p hp x₁ φ e he hmer'
  exact ⟨q, hq.1, fun z => ⟨(hq.2 z).1, (hq.2 z).2.1, (hq.2 z).2.2.1⟩⟩

end Knot
