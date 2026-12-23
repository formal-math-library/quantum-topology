/-
The splitting by a regular neighbourhood of a planar wedge of circles.
-/
import Canon.Bridge.Proofs.Waldhausen.PuncturedPlane
import Canon.Bridge.Proofs.Waldhausen.SphereGenus
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Manifold3.PlanarWedgeComplement
import Canon.Lemmas.Manifold3.PlanarWedgeNeighbourhood
import Canon.Lemmas.Manifold3.PlanarWedgeTame
import Canon.Lemmas.Manifold3.StereoSublevel
import Canon.Manifold3.WaldhausenSphere
import Canon.Other.Proofs.Lemmas.Topology.Unicoherent

/-!
# The splitting by a regular neighbourhood of a planar wedge of circles

A regular neighbourhood of a wedge of `g` circles in a plane of three-space and the closure of its
complement in the three-sphere are the sides of a free splitting of genus `g`: the neighbourhood
maps into a punctured plane with a left inverse up to homotopy, and the outer side is homotopy
equivalent to the complement of the wedge, a plane with `g` punctures.

## Main results

* `WaldhausenSphere.exists_wedge_regularNeighbourhood`: wedges have regular neighbourhoods.
* `WaldhausenSphere.exists_splitting_of_regularNeighbourhood`: the free splitting.
* `WaldhausenSphere.exists_reference`: a free splitting of each genus that is invariant under
  the reflection and misses the pole.
-/

open Set Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- For every `g` a planar wedge of `g` circles is cut out by a function with a regular
neighbourhood as sublevel set, even in the coordinate normal to the plane. -/
theorem exists_wedge_symmetric_function (g : ℕ) :
    ∃ (Γ : Set (EuclideanSpace ℝ (Fin 3))) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ),
      Manifold3.IsPlanarCircleWedge g Γ ∧ 0 < ε ∧ ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      (∀ x, ρ x = 0 ↔ x ∈ Γ) ∧ IsCompact {x | ρ x ≤ ε} ∧
      (∀ x, ρ x ≤ ε → x ∉ Γ → fderiv ℝ ρ x ≠ 0) ∧ ∀ x, ρ (Knot.mirrorMap x) = ρ x := by
  let c : Fin g → (EuclideanSpace ℝ (Fin 3)) := fun i => EuclideanSpace.single 0 ((i : ℝ) + 1)
  have hc : ∀ i, c i 2 = 0 ∧ c i ≠ 0 := fun i => by
    refine ⟨by simp [c], fun h => ?_⟩
    have := congrArg (fun x : (EuclideanSpace ℝ (Fin 3)) => x 0) h
    simp [c] at this
    linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]
  have hcc : ∀ i j, i ≠ j →
      PlanarWedge.circle 0 (c i) ∩ PlanarWedge.circle 0 (c j) = {0} := fun i j hij => by
    refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
    have h1 := (PlanarWedge.mem_circle_iff (p := (0 : (EuclideanSpace ℝ (Fin 3)))) rfl).1 hx.1
    have h2 := (PlanarWedge.mem_circle_iff (p := (0 : (EuclideanSpace ℝ (Fin 3)))) rfl).1 hx.2
    simp [c, PlanarWedge.planeSq] at h1 h2
    have hne : ((i : ℕ) : ℝ) - (j : ℕ) ≠ 0 :=
      sub_ne_zero.2 fun h => hij (Fin.ext (Nat.cast_injective h))
    have hx0 : x 0 = 0 := by
      refine (mul_eq_zero.1 (show (((i : ℕ) : ℝ) - (j : ℕ)) * x 0 = 0 by
        linarith [h1.2, h2.2])).resolve_left hne
    have hx1 : x 1 = 0 := by
      have h := h1.2
      rw [hx0] at h
      simpa using h
    rw [mem_singleton_iff]
    ext k
    fin_cases k <;> simp [hx0, hx1, h1.1]
  obtain ⟨ρ, ε, hε, hρ, hnn, hzero, hN, hreg, hsymm⟩ := PlanarWedge.exists_function (rfl :
      (0 : (EuclideanSpace ℝ (Fin 3))) 2 = 0)
    hc hcc
  exact ⟨_, ρ, ε, ⟨0, c, rfl, hc, hcc, rfl⟩, hε, hρ, hnn, hzero, hN, hreg,
    fun x => hsymm _ _ (by simp [Knot.mirrorMap_apply]) (by simp [Knot.mirrorMap_apply])
      (by simp [Knot.mirrorMap_apply])⟩

/-- For every `g` a planar wedge of `g` circles has a regular neighbourhood. -/
theorem exists_wedge_regularNeighbourhood (g : ℕ) :
    ∃ Γ N, Manifold3.IsPlanarCircleWedge g Γ ∧ Manifold3.IsSmoothRegularNeighbourhood Γ N := by
  obtain ⟨_, ρ, ε, hΓ, hε, hρ, hnn, hzero, hN, hreg, -⟩ := exists_wedge_symmetric_function g
  obtain ⟨p, c, hp, hc, hcc, rfl⟩ := id hΓ
  exact ⟨_, {x | ρ x ≤ ε}, hΓ, PlanarWedge.exists_polyhedron hp hc hcc, hN, ρ, ε, hε, hρ, hnn,
    hzero, rfl, hreg⟩

/-- A regular function whose sides are the image of a regular neighbourhood of a planar wedge of
`g` circles and the closure of its complement is a free splitting of genus `g`. -/
theorem isFreeSplitting_of_sides {g : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} {ε : ℝ} (hΓ : Manifold3.IsPlanarCircleWedge g Γ)
    (hε : 0 < ε) (hρ : ContDiff ℝ ∞ ρ) (hnn : ∀ x, 0 ≤ ρ x) (hzero : ∀ x, ρ x = 0 ↔ x ∈ Γ)
    (hN : IsCompact {x | ρ x ≤ ε}) (hcrit : ∀ x, ρ x ≤ ε → x ∉ Γ → fderiv ℝ ρ x ≠ 0)
    {h : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hregh : ∀ y, h y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0)
    (hneg : {y | h y ≤ 0} = Knot.stereoInv '' {x | ρ x ≤ ε})
    (hpos : {y | 0 ≤ h y} = closure (Knot.stereoInv '' {x | ρ x ≤ ε})ᶜ) :
    IsFreeSplitting h ∧ HasGenus h g := by
  obtain ⟨p, c, hp, hc, hcc, rfl⟩ := hΓ
  change ∀ x, ρ x = 0 ↔ x ∈ insert p (⋃ i, PlanarWedge.circle p (c i)) at hzero
  have hreg : ∀ x, ρ x ≤ ε → 0 < ρ x → fderiv ℝ ρ x ≠ 0 := fun x hx hpos =>
    hcrit x hx fun hmem => hpos.ne' ((hzero x).2 hmem)
  -- the inner side
  obtain ⟨M, f, r, hfr⟩ :=
    PlanarWedge.exists_leftHomotopyInverse hp hc hcc hε hρ hnn hzero hN hreg
  have := pathConnectedSpace_puncturedPlane M
  let e₁ : ↥{y | h y ≤ 0} ≃ₜ ↥{x | ρ x ≤ ε} :=
    (Homeomorph.setCongr hneg).trans
      ((Knot.isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage _).symm)
  have hpc₁ : PathConnectedSpace ↥{y | h y ≤ 0} :=
    have := pathConnectedSpace_of_homotopic_id hfr
    e₁.symm.surjective.pathConnectedSpace e₁.symm.continuous
  have hfree₁ : ∀ y : ↥{y | h y ≤ 0}, IsFreeGroup (FundamentalGroup ↥{y | h y ≤ 0} y) :=
    fun y => by
      have : IsFreeGroup (FundamentalGroup _ (e₁.toHomotopyEquiv.toFun y)) :=
        FundamentalGroup.isFreeGroup_of_homotopic_id hfr (isFreeGroup_puncturedPlane M) _
      exact IsFreeGroup.ofMulEquiv
        (FundamentalGroup.mulEquivOfHomotopyEquiv e₁.toHomotopyEquiv y).symm
  -- the outer side
  obtain ⟨eW⟩ := RegularSublevel.nonempty_homotopyEquiv_outer hρ hnn hN hreg hε
  obtain ⟨eL⟩ := PlanarWedge.nonempty_homotopyEquiv_compl hp hc hcc
  have hzero' : {x | ρ x = 0} = insert p (⋃ i, PlanarWedge.circle p (c i)) := Set.ext hzero
  let e₂ : ContinuousMap.HomotopyEquiv ↥{y | 0 ≤ h y} ↥(Canon.AxisPunctures.complement g) :=
    (((Homeomorph.setCongr hpos).toHomotopyEquiv.trans eW).trans
      (Homeomorph.setCongr (by rw [hzero'])).toHomotopyEquiv).trans eL
  have := pathConnectedSpace_complement g
  have hpc₂ : PathConnectedSpace ↥{y | 0 ≤ h y} :=
    pathConnectedSpace_of_homotopic_id e₂.left_inv
  have hrank : ∀ y : ↥{y | 0 ≤ h y},
      Nonempty (FreeGroup (Fin g) ≃* FundamentalGroup ↥{y | 0 ≤ h y} y) := fun y => by
    obtain ⟨a⟩ := nonempty_mulEquiv_freeGroup_complement g (e₂ y)
    exact ⟨a.trans (FundamentalGroup.mulEquivOfHomotopyEquiv e₂ y).symm⟩
  have hPnn : IsPathConnected {y | 0 ≤ h y} := isPathConnected_iff_pathConnectedSpace.2 hpc₂
  have hPnp : IsPathConnected {y | h y ≤ 0} := isPathConnected_iff_pathConnectedSpace.2 hpc₁
  have hrk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Canon.simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) (sphere
        (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hzc : IsConnected {y | h y = 0} := by
    have hinter : {y | h y = 0} = {y | 0 ≤ h y} ∩ {y | h y ≤ 0} := by
      ext y; simp [le_antisymm_iff, and_comm]
    obtain ⟨a, ha⟩ := hPnn.nonempty
    obtain ⟨b, hb⟩ := hPnp.nonempty
    refine ⟨?_, hinter ▸ Canon.isPreconnected_inter_of_isClosed_of_union_eq_univ
      (isClosed_le continuous_const hh.continuous) (isClosed_le hh.continuous continuous_const)
      hPnn.isConnected.isPreconnected hPnp.isConnected.isPreconnected
      (eq_univ_of_forall fun y => le_total 0 (h y))⟩
    have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere hrk (0 : EuclideanSpace ℝ (Fin 4)) 1)
    exact (isPreconnected_univ.intermediate_value (mem_univ b) (mem_univ a)
      hh.continuous.continuousOn ⟨hb, ha⟩).imp fun y hy => hy.2
  have hsplit : IsFreeSplitting h := ⟨hh, hregh, hzc, hPnn, hPnp,
    fun y => by obtain ⟨a⟩ := hrank y; exact IsFreeGroup.ofMulEquiv a, hfree₁⟩
  obtain ⟨a, ha⟩ := hPnn.nonempty
  obtain ⟨e⟩ := hrank ⟨a, ha⟩
  exact ⟨hsplit, hasGenus_of_mulEquiv_freeGroup hsplit ⟨a, ha⟩ e⟩

/-- **The splitting by a regular neighbourhood.**  A regular neighbourhood of a planar wedge of
`g` circles and the closure of its complement in the three-sphere are the sides of a free
splitting of genus `g`, with surface the image of the boundary of the neighbourhood. -/
theorem exists_splitting_of_regularNeighbourhood {g : ℕ} {Γ N : Set (EuclideanSpace ℝ (Fin 3))}
    (hΓ : Manifold3.IsPlanarCircleWedge g Γ)
    (hΓN : Manifold3.IsSmoothRegularNeighbourhood Γ N) :
    ∃ h : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ, IsFreeSplitting h ∧ HasGenus h g ∧
      {y | h y ≤ 0} = Knot.stereoInv '' N ∧
      {y | 0 ≤ h y} = closure (Knot.stereoInv '' N)ᶜ ∧
      {y | h y = 0} = Knot.stereoInv '' frontier N := by
  obtain ⟨-, hN, ρ, ε, hε, hρ, hnn, hzero, rfl, hcrit⟩ := hΓN
  obtain ⟨h, hh, hregh, hneg, hpos, h0, -⟩ := RegularSublevel.exists_sideFunction hρ hN
    (fun x hx hp => hcrit x hx fun hmem => hp.ne' ((hzero x).2 hmem)) hε
  obtain ⟨hsplit, hgen⟩ :=
    isFreeSplitting_of_sides hΓ hε hρ hnn hzero hN hcrit hh hregh hneg hpos
  exact ⟨h, hsplit, hgen, hneg, hpos, h0⟩

/-- For every `g` there is a free splitting of genus `g` of the three-sphere whose function is
invariant under the reflection and does not vanish at the pole. -/
theorem exists_reference (g : ℕ) :
    ∃ k : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ, IsFreeSplitting k ∧ HasGenus k g ∧
      (∀ y, k (Braid.reflectDiffeomorph y) = k y) ∧
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y.1 3 = 1 → k y ≠ 0 := by
  obtain ⟨Γ, ρ, ε, hΓ, hε, hρ, hnn, hzero, hN, hcrit, hsymm⟩ :=
    exists_wedge_symmetric_function g
  obtain ⟨k, hk, hregk, hneg, hpos, -, hval, hpole⟩ := RegularSublevel.exists_sideFunction hρ hN
    (fun x hx hp => hcrit x hx fun hmem => hp.ne' ((hzero x).2 hmem)) hε
  obtain ⟨hsplit, hgen⟩ :=
    isFreeSplitting_of_sides hΓ hε hρ hnn hzero hN hcrit hk hregk hneg hpos
  refine ⟨k, hsplit, hgen, fun y => ?_, fun y hy => by rw [hpole y hy]; exact one_ne_zero⟩
  by_cases hy : y.1 3 = 1
  · rw [hpole y hy]
    refine hpole _ ?_
    show Knot.reflectFour y.1 3 = 1
    simpa [Knot.reflectFour_apply] using hy
  · obtain ⟨x, rfl⟩ := (Knot.range_stereoInv ▸ hy : y ∈ range Knot.stereoInv)
    rw [show Braid.reflectDiffeomorph (Knot.stereoInv x) = Knot.stereoInv (Knot.mirrorMap x) from
      Knot.sphereReflect_stereoInv x]
    refine hval _ _ ?_ (hsymm x)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, Knot.mirrorMap_apply]

end WaldhausenSphere
