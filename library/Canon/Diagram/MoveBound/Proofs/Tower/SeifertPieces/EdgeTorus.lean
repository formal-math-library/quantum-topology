/-
The torus of an action on a tree with abelian edge groups.
-/
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction

/-!
# The torus of an action with abelian edge groups

An irreducible orientable compact 3-manifold whose group acts on a tree without a common fixed
vertex, the boundary labelled by vertices and the groups of edges commutative, has an injective
torus with a product neighbourhood off the boundary whose group fixes an edge and is not cyclic.

Route: the reduced surface of the action is closed and its components are injective, so their
groups are commutative, and they are no spheres, so tori.

## Main results

* `LowDimensionalTopology.Tower.exists_edgeTorus`
-/

noncomputable section

open Set Metric Topology MulAction
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsInnerTorus)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Tower

open Canon

/-- Two infinite cyclic groups have a product that is not cyclic. -/
private theorem not_isCyclic_int_prod :
    ¬ IsCyclic (Multiplicative ℤ × Multiplicative ℤ) := fun h => by
  obtain ⟨g, hg⟩ := h.exists_generator
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hg (.ofAdd 1, 1))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (1, .ofAdd 1))
  have h1 := congrArg (fun x => (Prod.fst x).toAdd) hm
  have h2 := congrArg (fun x => (Prod.snd x).toAdd) hm
  have h3 := congrArg (fun x => (Prod.snd x).toAdd) hn
  simp only [Prod.pow_fst, Prod.pow_snd, toAdd_zpow, toAdd_ofAdd, toAdd_one, smul_eq_mul]
    at h1 h2 h3
  rcases mul_eq_zero.1 h2 with h | h <;> simp [h] at h1 h3

/-- Points of the product of a torus and the line are interior. -/
private theorem range_subset_interior {M : Type} [TopologicalSpace M]
    {c : (Circle × Circle) × ℝ → M} (hc : IsOpenEmbedding c) :
    range c ⊆ manifoldInterior 3 M := by
  rintro _ ⟨q, rfl⟩
  have : Nonempty ((Circle × Circle) × ℝ) := ⟨q⟩
  have hsrc : c q ∈ ((hc.toOpenPartialHomeomorph c).symm).source := by simp
  refine (OpenPartialHomeomorph.mem_manifoldInterior_iff _ hsrc).2 ?_
  rw [hc.toOpenPartialHomeomorph_left_inv]
  let L : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨(((chartAt (EuclideanSpace ℝ (Fin 1)) q.1.1).prod
      (chartAt (EuclideanSpace ℝ (Fin 1)) q.1.2)).prod (OpenPartialHomeomorph.refl ℝ)).trans
    L.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The torus of an action with abelian edge groups.** -/
theorem exists_edgeTorus (hor : IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M) {x₀ : M}
    {V : Type} [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T)
    (hfix : ∀ v : V, ∃ g : FundamentalGroup M x₀, g • v ≠ v)
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (manifoldBoundary 3 M))
    (hab : ∀ ⦃u v⦄, T.Adj u v → ∀ a b : FundamentalGroup M x₀,
      a • u = u → a • v = v → b • u = u → b • v = v → Commute a b) :
    ∃ F : Set M, IsInnerTorus F ∧ ∃ (x : F) (p : Path (x : M) x₀) (u v : V), T.Adj u v ∧
      ¬ IsCyclic ((FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(F, M)) x).range.map
          (fundamentalGroupMulEquivOfPath p).toMonoidHom) ∧
      ∀ g ∈ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(F, M)) x).range.map
          (fundamentalGroupMulEquivOfPath p).toMonoidHom, g • u = u ∧ g • v = v := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨S, hS, ⟨z, hz⟩, hbd, ⟨-, hinj⟩, hred⟩ :=
    exists_reduced_surface_of_action hT hadj hinv L₀ (Or.inr rfl) hfix
  obtain ⟨Ls⟩ := hS.surface
  let C := connectedComponentIn S z
  have hC := hS.smooth.component z
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hCS : C ⊆ S := connectedComponentIn_subset S z
  have hCbd : manifoldBoundary 2 C = ∅ := image_eq_empty.1
    (hC.isProperlyEmbeddedSurface.boundary_eq.trans (eq_empty_of_forall_notMem fun x hx =>
      hbd.le ⟨hCS hx.1, hx.2⟩))
  have hsph : IsEmpty (C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun φ => (hred z hz).1 ⟨φ⟩ (hirr.2 _ ⟨φ⟩ hC.isTwoSided)⟩
  have hinjC : IsPi1Injective C := hinj.connectedComponentIn z
  have hCc : IsCompact C := hC.1.isCompact
  have hCconn : IsConnected C := ⟨⟨z, hzC⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨D, hD⟩ := hC.isTwoSided.exists_twoSidedCut hCc
  -- the edge of the component
  let q : Path z x₀ := PathConnectedSpace.somePath z x₀
  let ι : C(C, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let Ψ : FundamentalGroup C (⟨z, hzC⟩ : C) →* FundamentalGroup M x₀ :=
    (fundamentalGroupMulEquivOfPath q).toMonoidHom.comp (FundamentalGroup.map ι ⟨z, hzC⟩)
  have hΨinj : Function.Injective Ψ :=
    (fundamentalGroupMulEquivOfPath q).injective.comp (hinjC _)
  set d := Ls.toFun z hz (qmk q).symm
  have hΨfix : ∀ w, Ψ w • d.1.1 = d.1.1 ∧ Ψ w • d.1.2 = d.1.2 := fun w => by
    induction w using Path.Homotopic.Quotient.ind with
    | mk l =>
      have h := Ls.map_loop z hz (Ψ (FundamentalGroup.fromPath (qmk l))) (qmk q).symm
      have hg : (Ψ (FundamentalGroup.fromPath (qmk l))).toPath.trans (qmk q).symm =
          (qmk q).symm.trans (qmk (l.map continuous_subtype_val)) := by
        show ((qmk q).symm.trans ((qmk (l.map continuous_subtype_val)).trans (qmk q))).trans
          (qmk q).symm = _
        simp [Path.Homotopic.Quotient.trans_assoc]
      rw [hg, Ls.map_path z z hz hz _ _ fun t => hCS (l t).2] at h
      exact ⟨(eq_inv_smul_iff.1 (congrArg (fun e => e.1.1) h :)),
        (eq_inv_smul_iff.1 (congrArg (fun e => e.1.2) h :))⟩
  -- the component is a torus
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hCconn
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  have hint : manifoldInterior 2 C = univ := manifoldBoundary_eq_empty_iff.1 hCbd
  have horC : IsOrientableManifold 2 C := by
    have : Nonempty D.surface := by rw [hD]; exact ⟨⟨z, hzC⟩⟩
    have h := D.isOrientableManifold_surface hor
    rw [hD] at h
    exact h hint
  have : Infinite (FundamentalGroup C (⟨z, hzC⟩ : C)) :=
    horC.infinite_fundamentalGroup hint hsph _
  obtain ⟨t⟩ := TorusTheorem.nonempty_homeomorph_torus_of_commute horC hint
    (x := ⟨z, hzC⟩) fun a b => by
      refine hΨinj ?_
      rw [map_mul, map_mul]
      exact hab d.2 _ _ (hΨfix a).1 (hΨfix a).2 (hΨfix b).1 (hΨfix b).2
  -- the product neighbourhood
  let s : Circle × Circle ≃ₜ D.surface := t.symm.trans (Homeomorph.setCongr hD.symm)
  have hc : IsOpenEmbedding fun w : (Circle × Circle) × ℝ => D.collar (s w.1, w.2) :=
    D.isOpenEmbedding.comp (s.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  refine ⟨C, ⟨⟨_, hc, range_subset_interior hc, ?_⟩, hinjC⟩, ⟨z, hzC⟩, q, d.1.1, d.1.2, d.2, ?_,
    ?_⟩
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨w, rfl⟩
      exact hD.subset (by show D.collar (s w, 0) ∈ _; rw [D.collar_zero]; exact (s w).2)
    · obtain ⟨w, hw⟩ := s.surjective ⟨y, hD.symm.subset hy⟩
      exact ⟨w, by simp only [hw, D.collar_zero]⟩
  · intro hcyc
    rw [← MonoidHom.range_comp] at hcyc
    have e := (MonoidHom.ofInjective hΨinj).symm
    obtain ⟨A⟩ : Nonempty (FundamentalGroup C (⟨z, hzC⟩ : C) ≃*
        Multiplicative ℤ × Multiplicative ℤ) :=
      ⟨(MulEquiv.ofBijective _ (bijective_fundamentalGroup_map_homeomorph t ⟨z, hzC⟩)).trans
        (FundamentalGroup.torusEquiv _ _)⟩
    exact not_isCyclic_int_prod
      (isCyclic_of_surjective (e.trans A).toMonoidHom (e.trans A).surjective)
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact hΨfix w

end LowDimensionalTopology.Tower
