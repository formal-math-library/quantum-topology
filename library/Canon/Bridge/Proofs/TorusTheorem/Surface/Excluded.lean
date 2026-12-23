/-
An atoroidal piece has no action on a tree with cyclically normalised edge groups.
-/
import Canon.Bridge.Proofs.TorusTheorem.Surface.Centralized
import Canon.Bridge.Proofs.TorusTheorem.ToralPiece
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic

/-!
# No tree with cyclically normalised edge groups

Let the fundamental group of a geometrically atoroidal piece act on a tree without fixed vertex,
each group of a boundary plane fixing a vertex and each group of an edge normalising an infinite
cyclic group.  The reduced surface of the action has no sphere, its tori are parallel to the
boundary, and its other components normalise infinite cyclic groups; so there is no such action.

## Main results

* `TorusTheorem.false_of_tree`
-/

open Set Function Topology MulAction Canon
open NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (map fundamentalGroupMulEquivOfPath)

namespace TorusTheorem

/-- Points fixed by the stabilisers can be chosen equivariantly. -/
theorem exists_equivariant_map {G W V : Type*} [Group G] [MulAction G W] [MulAction G V]
    (h : ∀ w : W, ∃ v : V, ∀ g : G, g • w = w → g • v = v) :
    ∃ f : W → V, ∀ (g : G) (w : W), f (g • w) = g • f w := by
  let q : W → W := fun w => (Quotient.mk (orbitRel G W) w).out
  have hq : ∀ w, ∃ g : G, g • q w = w := fun w =>
    orbitRel_apply.1 ((orbitRel G W).symm (Quotient.mk_out (s := orbitRel G W) w))
  choose rep hrep using hq
  choose pt hpt using h
  refine ⟨fun w => rep w • pt (q w), fun g w => ?_⟩
  have hqe : q (g • w) = q w := congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
  have h' := hrep (g • w)
  rw [hqe] at h'
  have hfix := hpt (q w) ((rep w)⁻¹ * g⁻¹ * rep (g • w)) <| by
    rw [mul_smul, mul_smul, h', inv_smul_smul]
    exact inv_smul_eq_iff.2 (hrep w).symm
  rw [mul_smul, mul_smul, inv_smul_eq_iff, inv_smul_eq_iff] at hfix
  show rep (g • w) • pt (q (g • w)) = g • rep w • pt (q w)
  rw [hqe, hfix]

/-- **The tree excluded.**  The group of a geometrically atoroidal piece does not act on a tree
without fixed vertex so that each group of a boundary plane fixes a vertex and each group of an
edge normalises an infinite cyclic group. -/
theorem false_of_tree {Q : Type} [TopologicalSpace Q] (hQ : IsToralPiece Q)
    (hg : IsGeomAtoroidal Q) (x₀ : Q) {V : Type*} [MulAction (FundamentalGroup Q x₀) V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup Q x₀) T)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup Q x₀) T)
    (hbd : ∀ w : Piece x₀ (manifoldBoundary 3 Q), ∃ v : V,
      ∀ g : FundamentalGroup Q x₀, g • w = w → g • v = v)
    (hfix : ∀ v : V, ∃ g : FundamentalGroup Q x₀, g • v ≠ v)
    (hedge : ∀ u v, T.Adj u v → ∃ c : FundamentalGroup Q x₀, ¬ IsOfFinOrder c ∧
      ∀ g : FundamentalGroup Q x₀, g • u = u → g • v = v →
        g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹) : False := by
  classical
  have := hQ.compactSpace
  have := hQ.connectedSpace
  obtain ⟨X, _, _, _, ⟨e₀⟩⟩ := hQ.isIrreducible.exists_halfSpaceModel hQ.isOrientableManifold
  have hX := isToralPiece_of_homeomorph hQ e₀
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.t2Space
  have := hX.isOrientableManifold.1.secondCountable
  have hbX : ∀ z, e₀.symm z ∈ manifoldBoundary 3 Q ↔ z ∈ manifoldBoundary 3 X :=
    fun z => by rw [← image_manifoldBoundary e₀.symm, e₀.symm.injective.mem_set_image]
  obtain ⟨x', rfl⟩ := e₀.symm.surjective x₀
  let s : C(X, Q) := e₀.symm
  let φ := map s x'
  have hφ : Bijective φ := bijective_fundamentalGroup_map_homeomorph e₀.symm x'
  let _ : MulAction (FundamentalGroup X x') V := MulAction.compHom V φ
  have hadj' : TreeSplitting.PreservesAdj (FundamentalGroup X x') T := fun g => hadj (φ g)
  have hinv' : TreeSplitting.NoInversion (FundamentalGroup X x') T := fun g => hinv (φ g)
  have hfix' : ∀ v : V, ∃ g : FundamentalGroup X x', g • v ≠ v := fun v => by
    obtain ⟨g, hg⟩ := hfix v
    obtain ⟨g', rfl⟩ := hφ.2 g
    exact ⟨g', hg⟩
  -- the boundary is labelled
  obtain ⟨f, hf⟩ := exists_equivariant_map hbd
  let L₀ : Labelling (fun (g : FundamentalGroup X x') (v : V) => g • v) (manifoldBoundary 3 X) :=
    { toFun := fun z hz p => f (Piece.of ((hbX z).2 hz) (p.map s))
      map_loop := fun z hz g p => by
        have h : (g.toPath.trans p).map s = (φ g).toPath.trans (p.map s) := by
          induction g using Path.Homotopic.Quotient.ind with | mk a => ?_
          induction p using Path.Homotopic.Quotient.ind with | mk b => ?_
          exact congrArg qmk (Path.map_trans a b s.continuous)
        show f (Piece.of _ ((g.toPath.trans p).map s)) = φ g⁻¹ • f (Piece.of _ (p.map s))
        rw [h, ← hf, Piece.smul_of, map_inv, inv_inv]
      map_path := fun z w hz hw p η hη => by
        have h : (p.trans (qmk η)).map s = (p.map s).trans (qmk (η.map s.continuous)) := by
          induction p using Path.Homotopic.Quotient.ind with | mk b => ?_
          exact congrArg qmk (Path.map_trans b η s.continuous)
        rw [h, Piece.of_trans ((hbX z).2 hz) ((hbX w).2 hw) _ _ fun t => (hbX _).2 (hη t)] }
  obtain ⟨S, ⟨hSs, -, ⟨Ls⟩⟩, ⟨y, hy⟩, hSb, ⟨-, hSi⟩, hred⟩ :=
    exists_reduced_surface_of_action hT hadj' hinv' L₀ (Or.inr rfl) hfix'
  obtain ⟨hnosphere, hnopar⟩ := hred y hy
  -- a component
  set F := connectedComponentIn S y
  have hFs : IsSmoothTwoSidedSurface F := hSs.component y
  have hyF : y ∈ F := mem_connectedComponentIn hy
  have hFS : F ⊆ S := connectedComponentIn_subset S y
  have hFb : ∀ z ∈ F, z ∉ manifoldBoundary 3 X := fun z hz hb =>
    hSb.subset ⟨hFS hz, hb⟩
  have : ConnectedSpace F :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy)
  have : CompactSpace F := isCompact_iff_compactSpace.1 hFs.1.isCompact
  have hFint : manifoldInterior 2 F = univ := manifoldBoundary_eq_empty_iff.1 <|
    image_eq_empty.1 (hFs.boundary_eq.trans (eq_empty_of_forall_notMem fun z hz => hFb z hz.1 hz.2))
  have hFi : IsPi1Injective F := hSi.connectedComponentIn y
  obtain ⟨κ, hκ, hκi, hκ0⟩ : ∃ κ : F × ℝ → X, IsOpenEmbedding κ ∧
      range κ ⊆ manifoldInterior 3 X ∧ ∀ z : F, κ (z, 0) = z := by
    obtain ⟨hcl, U, u, hU, hu, hFu, hreg⟩ := id hFs
    obtain ⟨-, -, b, -, hb, -, -, -, -, hb0, hbb⟩ :=
      IsSmoothTwoSidedSurface.exists_productNeighbourhood hcl hU hu hFu hreg
    let ρ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
      Homeomorph.unitBall.trans (Homeomorph.setCongr (by simp [Real.ball_eq_Ioo]))
    have hρ : ρ 0 = ⟨0, by simp⟩ := Subtype.ext (by simp [ρ, Homeomorph.setCongr])
    refine ⟨fun p => b (p.1, ρ p.2), hb.comp (IsOpenEmbedding.id.prodMap ρ.isOpenEmbedding),
      range_subset_iff.2 fun p => not_not.1 fun (h : b (p.1, ρ p.2) ∈ manifoldBoundary 3 X) => ?_,
      fun z => by simp only [hρ]; exact hb0 z⟩
    rw [manifoldBoundary_eq_boundary (n := 3) (M := X), hbb,
      ← manifoldBoundary_eq_boundary (n := 3) (M := X)] at h
    exact hFb _ p.1.2 h
  have hFor : IsOrientableManifold 2 F := isOrientableManifold_two_of_prod_real
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hFint)
    (hX.isOrientableManifold.of_isOpenEmbedding hκ)
  let y' : F := ⟨y, hyF⟩
  have hsph : IsEmpty (F ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun e => hnosphere ⟨e⟩ (hX.isIrreducible.2 _ ⟨e⟩ hFs.isTwoSided)⟩
  have : Infinite (FundamentalGroup F y') := hFor.infinite_fundamentalGroup hFint hsph y'
  by_cases hab : ∀ a b : FundamentalGroup F y', Commute a b
  · -- a torus is parallel to the boundary
    obtain ⟨τ⟩ := nonempty_homeomorph_torus_of_commute hFor hFint hab
    let κ' : (Circle × Circle) × ℝ → Q := fun p => e₀.symm (κ (τ.symm p.1, p.2))
    have hrange : range (fun p => κ' (p, 0)) = e₀.symm '' F := by
      ext z
      simp only [κ', hκ0]
      exact ⟨fun ⟨p, hp⟩ => ⟨_, (τ.symm p).2, hp⟩,
        fun ⟨w, hw, hz⟩ => ⟨τ ⟨w, hw⟩, by simpa using hz⟩⟩
    obtain ⟨a, -, W, Φ, hΦ, -, hΦ0, hΦ1⟩ := hg _ ⟨⟨κ',
      e₀.symm.isOpenEmbedding.comp (hκ.comp (τ.symm.prodCongr (.refl ℝ)).isOpenEmbedding),
      range_subset_iff.2 fun p => (image_manifoldInterior e₀.symm).subset
        ⟨_, hκi (mem_range_self _), rfl⟩, hrange⟩, hFi.image e₀.symm⟩
    let θ : F → Circle × Circle := fun z =>
      (hΦ.comp (isEmbedding_prodMkLeft (0 : I))).toHomeomorph.symm
        ⟨e₀.symm z, hΦ0.symm.subset ⟨z, z.2, rfl⟩⟩
    have hθ : ∀ z : F, Φ (θ z, 0) = e₀.symm z := fun z => congrArg Subtype.val
      ((hΦ.comp (isEmbedding_prodMkLeft (0 : I))).toHomeomorph.apply_symm_apply
        ⟨e₀.symm z, hΦ0.symm.subset ⟨z, z.2, rfl⟩⟩)
    have hθi : Injective θ := fun z w h =>
      Subtype.ext (e₀.symm.injective (by rw [← hθ z, ← hθ w, h]))
    refine hnopar ⟨fun p => e₀ (Φ (θ p.1, p.2)), ?_, fun z => by
      show e₀ (Φ (θ z, 0)) = z
      rw [hθ, e₀.apply_symm_apply], fun z => ?_, ?_⟩
    · refine (e₀.continuous.comp (hΦ.continuous.comp ?_)).isClosedEmbedding ?_
      · have hθc : Continuous θ := (Homeomorph.continuous _).comp
          ((e₀.symm.continuous.comp continuous_subtype_val).subtype_mk _)
        exact (hθc.comp continuous_fst).prodMk continuous_snd
      · intro p q h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hΦ.injective (e₀.injective h))
        exact Prod.ext (hθi h1) h2
    · refine (hbX _).1 ?_
      rw [e₀.symm_apply_apply]
      exact connectedComponentIn_subset _ _ (hΦ1.subset ⟨θ z, rfl⟩)
    · rw [manifoldBoundary_eq_empty_iff.2 hFint]
      exact fun z hz => hz.elim
  · -- another surface normalises a cyclic group
    push Not at hab
    obtain ⟨γ⟩ : Nonempty (Path x' y) := by
      have := hX.isOrientableManifold.1.locallyPathConnectedSpace
      have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
      exact ⟨PathConnectedSpace.somePath x' y⟩
    obtain ⟨⟨u, v⟩, huv⟩ : ∃ e, Ls.toFun y hy (qmk γ) = e := ⟨_, rfl⟩
    obtain ⟨c, hc, hnorm⟩ := hedge u.1 u.2 v
    obtain ⟨c', rfl⟩ := hφ.2 c
    refine false_of_centralized_surface hX hFs.1.isCompact hκ hκi hκ0 hFi hFint hFor y' hab
      (fundamentalGroupMulEquivOfPath γ c') (fun h => hc (φ.isOfFinOrder
        (((fundamentalGroupMulEquivOfPath γ).injective.isOfFinOrder_iff
          (f := (fundamentalGroupMulEquivOfPath γ).toMonoidHom)).1 h))) fun g hgF => ?_
    have hmem : (fundamentalGroupMulEquivOfPath γ).symm g ∈
        CharacterVariety.pi1Image F ⟨y, hyF⟩ γ := by
      obtain ⟨l, rfl⟩ := hgF
      exact ⟨l, rfl⟩
    have hfixed := Ls.act_eq_of_mem_pi1Image hy hFS hyF γ hmem
    rw [huv] at hfixed
    have h := congrArg Subtype.val hfixed
    have key := hnorm (φ ((fundamentalGroupMulEquivOfPath γ).symm g))
      (congrArg Prod.fst h) (congrArg Prod.snd h)
    set k := (fundamentalGroupMulEquivOfPath γ).symm g
    have hk : fundamentalGroupMulEquivOfPath γ k = g := MulEquiv.apply_symm_apply _ g
    refine key.imp (fun h => ?_) (fun h => ?_)
    · have h' := congrArg (fundamentalGroupMulEquivOfPath γ)
        (hφ.1 (by rw [map_mul, map_mul, map_inv]; exact h : φ (k * c' * k⁻¹) = φ c'))
      rw [map_mul, map_mul, map_inv, hk] at h'
      exact h'
    · have h' := congrArg (fundamentalGroupMulEquivOfPath γ)
        (hφ.1 (by rw [map_mul, map_mul, map_inv, map_inv]; exact h :
          φ (k * c' * k⁻¹) = φ c'⁻¹))
      rw [map_mul, map_mul, map_inv, map_inv, hk] at h'
      exact h'

end TorusTheorem
