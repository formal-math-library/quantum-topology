/-
Diffeomorphisms of surfaces with boundary that are homotopic to the identity.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Links.Proofs.Knot.BoundarySlopes.BoundaryCircles
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Skein.AnnulusStandard
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.BoundaryLifts
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Isotopy
import Canon.Surface.MappingClassGroup

/-!
# Diffeomorphisms homotopic to the identity on surfaces with boundary

On a compact oriented surface with boundary, of negative Euler characteristic, a diffeomorphism
that fixes the boundary and is homotopic to the identity is isotopic to it, by an isotopy that may
turn the boundary circles.  The homotopy moves each boundary point along a loop which commutes with
the boundary circle through the point, so the loop is homotopic to one in the circle.

## Main result

* `Checks.NielsenThurston.smoothIsotopicThrough_one_of_homotopic`
-/

open Set Function Topology Manifold Metric Surface
open StatementNotions.OpenModuli StableMappingClass.EarleEells
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.NielsenThurston

/-- **Tracks of boundary points.**  A homotopy from the identity of a surface to a map that fixes a
boundary circle moves the points of the circle along it, up to homotopy. -/
theorem exists_map_homotopic_track {X : Type*} [TopologicalSpace X] {g n : ℕ}
    (hX : IsOfType X g n 0) {γ : C(Circle, X)} (hγ : Injective γ) (hb : ∀ z, ¬ IsPlanarAt (γ z))
    (G : C(I × X, X)) (h0 : ∀ x, G (0, x) = x) (h1 : ∀ z, G (1, γ z) = γ z)
    {τ : Path (γ 1) (γ 1)} (hτ : ∀ t, τ t = G (t, γ 1)) :
    ∃ p : Path (1 : Circle) 1, (p.map γ.continuous).Homotopic τ := by
  let g₀ := (Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1)
  have hu : FundamentalGroup.RepresentsLoop (FundamentalGroup.map γ 1 g₀) γ := by
    have h := ((Circle.representsLoop_iff (ContinuousMap.id Circle) g₀).2 (by
      rw [MulEquiv.apply_symm_apply, Circle.degree_id])).map γ
    simpa using h
  obtain ⟨c, hc⟩ := Quotient.exists_rep (FundamentalGroup.toPath g₀)
  have hsq := Path.Homotopic.of_square_edges ⟨fun w : I × I => G (w.1, γ (c w.2)), by fun_prop⟩
    (left := c.map γ.continuous) (top := τ) (bottom := τ) (right := c.map γ.continuous)
    (fun u => h0 _) (fun t => by rw [hτ]; simp) (fun t => by rw [hτ]; simp) fun u => h1 _
  have hcomm : Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk τ))
      (FundamentalGroup.map γ 1 g₀) := by
    rw [show g₀ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) from hc.symm]
    exact Quotient.sound hsq
  obtain ⟨m, hm⟩ := Published.Links.BoundarySlope.mem_zpowers_of_commute hX hγ hb hu hcomm
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath (g₀ ^ m))
  refine ⟨p, Path.Homotopic.Quotient.eq.1 ?_⟩
  have hm' : FundamentalGroup.map γ 1 (g₀ ^ m) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk τ) := (map_zpow _ _ _).trans hm
  rw [show g₀ ^ m = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) from hp.symm] at hm'
  exact hm'

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S] {g n : ℕ}

/-- A map homotopic to the identity that fixes the boundary ends a motion of the boundary. -/
theorem hasMotion_of_homotopic (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) {φ : C(S, S)} (hφ : (ContinuousMap.id S).Homotopic φ)
    (hb : ∀ x ∈ (𝓡∂ 2).boundary S, φ x = x) : HasMotion ∅ φ := by
  obtain ⟨G⟩ := hφ
  have := hS.pathConnectedSpace
  obtain ⟨x₀⟩ : Nonempty S := inferInstance
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2) S
  let _ := UniversalCover.mulAction x₀
  have hq : IsQuotientCoveringMap (UniversalCover.proj : UniversalCover S x₀ → S)
    (FundamentalGroup.Concat S x₀) := UniversalCover.isQuotientCoveringMap_proj hX
  have := UniversalCover.simplyConnectedSpace (x₀ := x₀) hX
  have hqc := hq.isCoveringMap
  have hdisc : IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1) := ⟨fun e => by
    have h := isOfType_closedBall_complex.of_homeomorph e.symm
    have h1 := hS.genus_unique h
    have h2 := hS.boundaryCount_unique h
    omega⟩
  -- the homotopy, lifted from the identity
  let K : C(I × UniversalCover S x₀, S) := ⟨fun w => G (w.1, w.2.proj),
    G.continuous.comp (continuous_fst.prodMk (hqc.continuous.comp continuous_snd))⟩
  have hK0 : ∀ z, K (0, z) = UniversalCover.proj (ContinuousMap.id _ z) := fun z => G.apply_zero _
  let L := hqc.liftHomotopy K (ContinuousMap.id _) hK0
  have hLK : ∀ w, UniversalCover.proj (L w) = K w := congrFun (hqc.liftHomotopy_lifts K _ hK0)
  have hL0 : ∀ z, L (0, z) = z := hqc.liftHomotopy_zero K _ hK0
  obtain ⟨κ, _, _, _, ⟨e⟩⟩ := exists_homeomorph_boundary o
  refine hasMotion_of_joinedIn o hdisc hq (Ψ := fun z => L (1, z)) (by fun_prop)
    (fun z => (hLK _).trans (G.apply_one _)) (fun a z => ?_) subset_rfl subset_union_left
    (fun x hx => hx.1.elim) (fun x hx => hx.1.elim) (fun z hz => ?_) fun x hx => hx.elim
  · have := hq.continuous_const_smul a
    refine congrFun (hqc.eq_of_comp_eq (g₁ := fun t : I => L (t, a • z))
      (g₂ := fun t : I => a • L (t, z)) (by fun_prop) (by fun_prop) (funext fun t => ?_) 0 ?_) 1
    · show UniversalCover.proj _ = UniversalCover.proj _
      rw [hq.map_smul, hLK, hLK]
      exact congrArg (fun y => G (t, y)) (hq.map_smul a)
    · show L (0, a • z) = a • L (0, z)
      rw [hL0, hL0]
  · -- the boundary circle through the point
    obtain ⟨⟨k, w⟩, hw⟩ := e.surjective ⟨z.proj, hz⟩
    let γ : C(Circle, S) := ⟨fun v => e (k, v * w), by fun_prop⟩
    have hγb : ∀ v, γ v ∈ (𝓡∂ 2).boundary S := fun v => (e (k, v * w)).2
    have hγ1 : γ 1 = z.proj := by
      show (e (k, 1 * w) : S) = _
      rw [one_mul, hw]
    have hγ : Injective γ := fun v v' h =>
      mul_right_cancel (Prod.mk.inj (e.injective (Subtype.ext h))).2
    let τ : Path (γ 1) (γ 1) := ⟨⟨fun t => G (t, γ 1), by fun_prop⟩, G.apply_zero _,
      (G.apply_one _).trans (hb _ (hγb 1))⟩
    obtain ⟨p, hp⟩ := exists_map_homotopic_track hS hγ (fun v => by
      have := hγb v
      rwa [boundary_eq] at this) G.toContinuousMap G.apply_zero
      (fun v => (G.apply_one _).trans (hb _ (hγb v))) (τ := τ) fun t => rfl
    obtain ⟨P, hP, hP0⟩ := hqc.exists_path_lifts (p.map γ.continuous).toContinuousMap z
      ((p.map γ.continuous).source.trans hγ1)
    have hP1 : P 1 = L (1, z) := by
      have h := hqc.liftPath_apply_one_eq_of_homotopicRel hp z
        ((p.map γ.continuous).source.trans hγ1) (τ.source.trans hγ1)
      rwa [← (hqc.eq_liftPath_iff' (Γ := P) _).2 ⟨hP, hP0⟩, ← (hqc.eq_liftPath_iff'
        (Γ := L.comp ⟨fun t => (t, z), by fun_prop⟩) _).2 ⟨funext fun t => ?_, hL0 z⟩] at h
      exact (hLK _).trans (congrArg (fun y => G (t, y)) hγ1.symm)
    refine ⟨⟨P, hP0, hP1⟩, fun t => ?_⟩
    show UniversalCover.proj (P t) ∈ (𝓡∂ 2).boundary S
    rw [show UniversalCover.proj (P t) = γ (p t) from congrFun hP t]
    exact hγb _

/-- **Homotopic to the identity implies isotopic to it.**  On a compact surface with boundary, of
negative Euler characteristic, a diffeomorphism that fixes the boundary and is homotopic to the
identity is isotopic to it by an isotopy that may turn the boundary circles. -/
theorem smoothIsotopicThrough_one_of_homotopic {o : Manifold.Orientation (𝓡∂ 2) S}
    (hS : IsOfType S g n 0) (hn : 0 < n) (hgn : 2 < 2 * g + n) {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup o (∅ : Set S)) (h : (ContinuousMap.id S).Homotopic (f : C(S, S))) :
    SmoothIsotopicThrough (𝓡∂ 2)
      (orientationPreserving o ⊓ Homeomorph.preserving (∅ : Set S)) f 1 := by
  have := hS.pathConnectedSpace
  let φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S :=
    ⟨f.toEquiv, contMDiff_of_mem_diffeoGroup hf, contMDiff_symm_of_mem_diffeoGroup hf⟩
  obtain ⟨m, hm, h0, h1, hmK, hpath⟩ := hasMotion_of_homotopic o hS hgn h fun x hx => hf.1.2 x hx
  have hb : ((𝓡∂ 2).boundary S).Nonempty := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨c, -, -, hc, -⟩ := exists_boundary_circles_basis hS
    exact ⟨c 0 1, boundary_eq.symm.subset (hc.subset (mem_iUnion.2 ⟨0, mem_range_self 1⟩))⟩
  obtain ⟨F, hF0, hF1, -⟩ := mem_isotopyGroup_of_motion o
    (fun y => by rwa [PreconnectedSpace.connectedComponent_eq_univ, univ_inter])
    (K := ∅) (X := ∅) ⟨fun x hx => hx.elim, fun U _ _ => ⟨Move.refl _ _ _, fun _ => rfl,
      fun _ _ _ hx => hx.elim, fun _ hx => hx.elim⟩⟩ (empty_subset _) (φ := φ)
    (fun x hx => hx.elim) hm h0 h1 hmK hpath
  let A : ℝ → S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S := fun t =>
    { toFun := fun x => F.toFun (t, x)
      invFun := fun x => F.invFun (t, x)
      left_inv := F.left_inv t
      right_inv := F.right_inv t
      contMDiff_toFun := F.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := F.contMDiff_invFun.comp (contMDiff_const.prodMk contMDiff_id) }
  have hA0 : A 0 = Diffeomorph.refl (𝓡∂ 2) S ∞ := Diffeomorph.ext hF0
  refine SmoothIsotopicThrough.symm ⟨fun t => (A t).toHomeomorph, fun t => ⟨⟨(A t).contMDiff,
    (A t).symm.contMDiff, o.preserves_of_diffeomorph_family A F.contMDiff_toFun hA0 t⟩,
    image_empty _⟩, F.contMDiff_toFun, Homeomorph.ext hF0, Homeomorph.ext hF1⟩

end Checks.NielsenThurston
