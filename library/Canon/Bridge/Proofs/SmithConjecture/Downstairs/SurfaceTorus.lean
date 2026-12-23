/-
An injective surface with an essential loop in the orbit space of an exterior is a torus.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Compress
import Canon.Bridge.Proofs.SmithConjecture.Core.LiftedSurface
import Canon.Bridge.Proofs.SmithConjecture.Downstairs.Components
import Canon.Bridge.Proofs.SmithConjecture.Downstairs.TorusRecognition
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Knot.ExteriorDouble
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup

/-!
# The preimage of a surface of the orbit space

Let a connected two-sided surface of the orbit space of the exterior of an invariant tube avoid
the boundary, be injective on fundamental groups and carry an essential loop.  Its preimage is
connected: otherwise the symmetry of prime order moves every component, so the components have no
essential loops and each maps injectively to the surface, which then has none either.  The
preimage has an essential loop too, as the group of the surface is infinite and there are finitely
many sheets.  So it is modelled by an invariant surface of Euler characteristic zero, and the
surface is a torus.

## Main results

* `SmithConjecture.exists_torus_preimage`
-/

open Metric Set Function Topology Geometry NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff unitInterval

noncomputable section

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace SmithConjecture

/-- If an iterate, of order prime to the period `p`, of a point lies in the component of the point,
then so does its image. -/
theorem mem_connectedComponentIn_of_iterate {X : Type*} [TopologicalSpace X] {f : X → X}
    {S : Set X} (hf : Continuous f) (hfS : MapsTo f S S) {p : ℕ} (hp : p.Prime) {x : X}
    (hx : x ∈ S) (hper : ∀ k, f^[p * k] x = x) {r : ℕ} (hr : ¬ p ∣ r)
    (h : f^[r] x ∈ connectedComponentIn S x) : f x ∈ connectedComponentIn S x := by
  have hmul : ∀ k, f^[r * k] x ∈ connectedComponentIn S x := fun k ↦ by
    induction k with
    | zero => simpa using mem_connectedComponentIn hx
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, connectedComponentIn_eq h]
      have hsub : f^[r] '' connectedComponentIn S x ⊆ connectedComponentIn S (f^[r] x) :=
        (isPreconnected_connectedComponentIn.image _
          (hf.iterate r).continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn hx))
          (image_subset_iff.2 fun z hz ↦ hfS.iterate r (connectedComponentIn_subset S x hz))
      exact hsub (mem_image_of_mem _ ih)
  obtain ⟨j, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((hp.coprime_iff_not_dvd.2 hr).symm) hp.one_lt
  have h1 := hmul j
  rwa [← Nat.mod_add_div (r * j) p, iterate_add_apply, hper, hj.2, iterate_one] at h1

variable {K : Knot.Link (𝓡 3) S3 1} {g : S3 → S3} {p : ℕ} {ζ : ℂ}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **The preimage of a surface with an essential loop**: it is a connected invariant surface with
an essential loop, injective off the axis, and the surface is a torus. -/
theorem exists_torus_preimage (T : Knot.Tube K) (hp : p.Prime)
    (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hper : g^[p] = id) (hfix : fixedPoints g = K.carrier)
    (hζ : ζ ^ p = 1) (hT : ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w))
    (hgX : MapsTo g T.exterior T.exterior)
    [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior] [IsManifold (𝓡∂ 3) ∞ ↥T.exterior]
    (hvs : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : ↥T.exterior → S3))
    (hvb : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ↥T.exterior → S3) x))
    {π : C(↥T.exterior, M)} (hcov : IsCoveringMap π) (hsurj : Surjective π)
    (hfib : ∀ a b, π a = π b ↔ ∃ i, g^[i] (a : S3) = b)
    (hπ : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ π) (hM : IsToralPiece M) {S : Set M}
    (hS : Canon.IsSmoothTwoSidedSurface S) (hSc : _root_.IsConnected S)
    (hb : S ∩ Canon.manifoldBoundary 3 M = ∅) (hinj : Canon.IsPi1Injective S)
    (y : S) [Nontrivial (FundamentalGroup S y)] :
    Nonempty (S ≃ₜ Circle × Circle) ∧
    ∃ (m : ℕ) (K' : SimplicialComplex ℝ (Fin m → ℝ)) (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
      (Φ : S3 ≃ₜ K'.space) (P : (Fin m → ℝ) → ℝ) (S' : Set (Fin m → ℝ)),
      IsInvariantSurface K' L p P S' ∧ (∀ x, L (Φ x) = Φ (g x)) ∧
        (fun a : ↥T.exterior ↦ (Φ a : Fin m → ℝ)) '' (π ⁻¹' S) = S' ∧
        _root_.IsConnected S' ∧ IsInjectiveOffAxis K'.space L S' ∧
        ∃ (a : S') (q : Path a a), ¬ q.Homotopic (Path.refl a) := by
  classical
  have := hM.compactSpace
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hSb : ∀ a, π a ∈ S → (a : S3) ∉ T.closedTube := fun a ha h ↦ by
    have hab : a ∈ TopManifold.boundary 3 ↥T.exterior := by
      rw [T.boundary_exterior_knot, mem_preimage]
      obtain ⟨i, hi⟩ := mem_iUnion.1 (((T.closedTube_eq).subset h).resolve_left a.2)
      rwa [Subsingleton.elim i 0] at hi
    exact (eq_empty_iff_forall_notMem.1 hb (π a)) ⟨ha,
      TopManifold.boundary_eq_other_of_chartedSpace.subset
        ((TopManifold.mem_boundary_iff_of_isLocalHomeomorph hcov.isLocalHomeomorph a).2 hab)⟩
  obtain ⟨m, K', L, Φ, P, S', ρ, hIS, hΦ, himg, hoff, -, hρ, hρs, hρf⟩ :=
    exists_lifted_surface T hp hg hper hfix hζ hT hgX hvs hvb hcov hsurj hfib hπ hS hSb hinj
  have hpoly := hIS.polyhedron
  have hLS : MapsTo L S' S' := mapsTo_iff_image_subset.2 hIS.image_eq.subset
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hm := hS.isTopologicalManifoldWithBoundary
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1.isCompact
  have := hm.locallyPathConnectedSpace
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSc
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hρ.isLocalHomeomorph.locallyPathConnectedSpace
  -- ends of lifted paths stay in the component
  have hend : ∀ (γ : C(I, S)) (b : S') (h : γ 0 = ρ b),
      (hρ.liftPath γ b h 1 : Fin m → ℝ) ∈ connectedComponentIn S' b := fun γ b h ↦ by
    refine (isPreconnected_range (continuous_subtype_val.comp (hρ.liftPath γ b h).continuous)
      ).subset_connectedComponentIn ⟨0, ?_⟩ ?_ ⟨1, rfl⟩
    · exact congrArg Subtype.val (hρ.liftPath_zero γ b h)
    · rintro _ ⟨s, rfl⟩
      exact (hρ.liftPath γ b h s).2
  have hlift : ∀ (γ : C(I, S)) (b : S') (h : γ 0 = ρ b),
      ρ (hρ.liftPath γ b h 1) = γ 1 := fun γ b h ↦ congr_fun (hρ.liftPath_lifts γ b h) 1
  obtain ⟨a₀, rfl⟩ := hρs y
  -- some component is preserved
  have hfixc : ∃ x ∈ S', L x ∈ connectedComponentIn S' x := by
    by_contra! hno
    have hnull := hIS.homotopic_refl_of_forall_notMem hoff hno
    refine not_subsingleton (FundamentalGroup S (ρ a₀)) ⟨fun u v ↦ ?_⟩
    have h1 : ∀ γ : Path (ρ a₀) (ρ a₀), γ.Homotopic (Path.refl _) := fun γ ↦ by
      set e := hρ.liftPath γ.toContinuousMap a₀ γ.source with he
      have hloop : e 1 = a₀ := by
        obtain ⟨i, hi⟩ := (hρf a₀ (e 1)).1 ((hlift _ _ _).trans γ.target).symm
        by_contra hne
        have hir : ¬ p ∣ i := fun ⟨k, hk⟩ ↦ hne (Subtype.ext (by
          rw [← hi, hk, hpoly.iterate_mul]))
        exact hno a₀ a₀.2 (mem_connectedComponentIn_of_iterate L.continuous hLS hp a₀.2
          (fun k ↦ hpoly.iterate_mul k _) hir (hi ▸ hend _ _ _))
      let δ : Path a₀ a₀ := ⟨e, hρ.liftPath_zero _ _ _, hloop⟩
      have h2 := (hnull a₀ δ).map ρ
      rw [show δ.map ρ.continuous = γ from Path.ext (funext fun s ↦
        congr_fun (hρ.liftPath_lifts γ.toContinuousMap a₀ γ.source) s)] at h2
      exact h2
    induction u using Path.Homotopic.Quotient.ind with | mk γ =>
    induction v using Path.Homotopic.Quotient.ind with | mk δ =>
    exact Path.Homotopic.Quotient.eq.2 ((h1 γ).trans (h1 δ).symm)
  obtain ⟨x, hx, hLx⟩ := hfixc
  set C := connectedComponentIn S' x
  have hLC : MapsTo L C C := mapsTo_iff_image_subset.2 <| by
    have := (isPreconnected_connectedComponentIn.image _ L.continuous.continuousOn
      ).subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩
      (image_subset_iff.2 fun z hz ↦ hLS (connectedComponentIn_subset S' x hz))
    rwa [← connectedComponentIn_eq hLx] at this
  have hS'C : S' ⊆ C := fun z hz ↦ by
    obtain ⟨γ⟩ := PathConnectedSpace.joined (ρ ⟨x, hx⟩) (ρ ⟨z, hz⟩)
    obtain ⟨i, hi⟩ := (hρf (hρ.liftPath γ.toContinuousMap ⟨x, hx⟩ γ.source 1) ⟨z, hz⟩).1
      ((hlift _ _ _).trans γ.target)
    exact (show _ = z from hi) ▸ hLC.iterate i (hend γ.toContinuousMap ⟨x, hx⟩ γ.source)
  have hS'c : _root_.IsConnected S' := by
    rw [(connectedComponentIn_subset S' x).antisymm' hS'C]
    exact isConnected_connectedComponentIn_iff.2 hx
  have : ConnectedSpace S' := isConnected_iff_connectedSpace.1 hS'c
  have : PathConnectedSpace S' := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨c, hc, -⟩ := hS.isTwoSided
  have hor : Canon.IsOrientableManifold 2 S :=
    Canon.isOrientableManifold_two_of_prod_real hm (hM.isOrientableManifold.of_isOpenEmbedding
      (hc.comp ((Homeomorph.refl S).prodCongr
        (orderIsoIooNegOneOne ℝ).toHomeomorph).isOpenEmbedding))
  have hint : Canon.manifoldInterior 2 S = univ :=
    Canon.manifoldBoundary_eq_empty_iff.1 (image_eq_empty.1 (hS.boundary_eq.trans hb))
  have hess : ∃ (a : S') (q : Path a a), ¬ q.Homotopic (Path.refl a) := by
    by_contra! hnull
    have : SimplyConnectedSpace S' :=
      simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun a q ↦ hnull a q⟩
    have hinf : Infinite (FundamentalGroup S (ρ a₀)) :=
      hor.infinite_fundamentalGroup hint ⟨fun h ↦ by
        have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
          EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
        have := h.toHomotopyEquiv.simplyConnectedSpace
        exact not_subsingleton (FundamentalGroup S (ρ a₀)) inferInstance⟩ _
    have hfin : (ρ ⁻¹' {ρ a₀}).Finite := by
      refine ((Finset.range p).finite_toSet.image fun i ↦ L^[i] (a₀ : Fin m → ℝ)).preimage
        Subtype.val_injective.injOn |>.subset fun b hb' ↦ ?_
      obtain ⟨i, hi⟩ := (hρf a₀ b).1 hb'.symm
      refine ⟨i % p, Finset.mem_range.2 (Nat.mod_lt _ hp.pos), ?_⟩
      rw [← hi]
      conv_rhs => rw [← Nat.mod_add_div i p, iterate_add_apply, hpoly.iterate_mul]
    have := hfin.to_subtype
    let endOf : FundamentalGroup S (ρ a₀) → ρ ⁻¹' {ρ a₀} := fun u ↦ hρ.monodromy u ⟨a₀, rfl⟩
    refine not_finite_iff_infinite.2 hinf (Finite.of_injective endOf fun u v huv ↦ ?_)
    have hmap : ∀ (u : Path.Homotopic.Quotient (ρ a₀) (ρ a₀)) (b : ρ ⁻¹' {ρ a₀}),
        hρ.monodromy u ⟨a₀, rfl⟩ = b →
          ∃ Γ : Path.Homotopic.Quotient a₀ b.1, Γ.map ρ = u.cast rfl b.2 := fun u b h ↦ by
      subst h
      exact ⟨hρ.liftPathQuotient u ⟨a₀, rfl⟩, hρ.map_liftPathQuotient u ⟨a₀, rfl⟩⟩
    obtain ⟨Γ, hΓ⟩ := hmap u _ rfl
    obtain ⟨Δ, hΔ⟩ := hmap v _ huv.symm
    rw [Subsingleton.elim Δ Γ, hΓ] at hΔ
    exact eq_of_heq ((Path.Homotopic.Quotient.cast_heq ..).symm.trans
      ((heq_of_eq hΔ).trans (Path.Homotopic.Quotient.cast_heq ..)))
  obtain ⟨a, q, hq⟩ := hess
  exact ⟨nonempty_homeomorph_torus_of_covering hor hint hρ (Homeomorph.refl S')
      (hIS.exists_torus_disc hS'c hoff hq).1,
    m, K', L, Φ, P, S', hIS, hΦ, himg, hS'c, hoff, a, q, hq⟩

end SmithConjecture
