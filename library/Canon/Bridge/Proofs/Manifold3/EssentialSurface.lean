import Canon.Bridge.Proofs.Manifold3.TubularExists
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.TubularBoundaryCover
import Canon.Manifold3.EssentialSurface
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Compressing
import Canon.Other.Proofs.Manifold.ThreeManifold.BoundaryPi1Injective
import Canon.Other.Proofs.Manifold.ThreeManifold.EssentialSurface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Homotopy.Lifting

/-!
# Essential surfaces from injectivity on fundamental groups

A closed surface of a compact 3-manifold, with a side chart at each point, that is injective on
fundamental groups and boundary incompressible for paths with fixed ends is essential in the sense
of `Manifold3.IsEssentialSurface`, whether it is two-sided or not: both properties pass to the
boundary of its interval bundle, which covers it twice, and injectivity on fundamental groups
leaves no compressing disc.

## Main results

* `Manifold3.isEssentialSurface_of_isPi1Injective`
* `Manifold3.isBoundaryIncompressibleRel_of_isBoundaryPi1Injective`
* `Manifold3.IsEssentialSurface.of_other`: from an essential surface of the other part of the library.
-/

noncomputable section

open Set Filter Topology unitInterval Metric

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A surface that is injective on fundamental groups satisfies the loop condition. -/
theorem isLoopIncompressible_of_isPi1Injective (hS : TopManifold.IsTopologicalManifold 2 S)
    (hinj : Canon.IsPi1Injective S) : IsLoopIncompressible S := by
  intro d hd hpre
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  let c : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    e.symm.toHomeomorph.subtype fun v => by simp
  have hc : ∀ v, ‖((c v : closedBall (0 : ℂ) 1) : ℂ)‖ =
      ‖(v : EuclideanSpace ℝ (Fin 2))‖ := fun v => e.symm.norm_map _
  have hno := hinj.not_isCompressingDisc hS.toOther (d ∘ c)
  simp only [Canon.IsCompressingDisc, not_and, not_not] at hno
  obtain ⟨f, hf, hfS, hfb⟩ := hno (hd.comp c.isEmbedding) (by
    rw [preimage_comp, hpre]
    ext v
    simp [hc])
  have hrim : (d ∘ c) '' {v | ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1} =
      d '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [image_comp]
    congr 1
    ext z
    exact ⟨fun ⟨v, hv, h⟩ => h ▸ (hc v).trans hv,
      fun hz => ⟨c.symm z, by rw [mem_ofPred_eq, ← hc, c.apply_symm_apply]; exact hz,
        c.apply_symm_apply z⟩⟩
  rw [hrim] at hfb
  let g : closedBall (0 : ℂ) 1 → S := fun z => ⟨f (c.symm z), hfS (mem_range_self _)⟩
  refine ⟨g, (IsEmbedding.subtypeVal.of_comp_iff).1 (hf.comp c.symm.isEmbedding), ?_⟩
  ext x
  rw [mem_preimage, ← hfb]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨c.symm z, by rw [mem_ofPred_eq, ← hc, c.apply_symm_apply]; exact hz, rfl⟩
  · rintro ⟨v, hv, hvx⟩
    exact ⟨c v, (hc v).trans hv, Subtype.ext (by
      show f (c.symm (c v)) = _; rw [c.symm_apply_apply]; exact hvx)⟩

/-- Boundary π₁-injectivity in the sense of the other part of the library is boundary incompressibility for
paths, relative to the boundary of the manifold. -/
theorem isBoundaryIncompressibleRel_of_isBoundaryPi1Injective
    (hM : TopManifold.IsTopologicalManifold 3 M) (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (h : Canon.IsBoundaryPi1Injective S) :
    IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S := by
  have h2 : TopManifold.boundary 2 S = Canon.manifoldBoundary 2 S :=
    (hS.isTopologicalManifold hM).boundary_eq_other
  have h3 : TopManifold.boundary 3 M = Canon.manifoldBoundary 3 M := hM.boundary_eq_other
  intro x y α hx hy ⟨β, hβ, hαβ⟩
  obtain ⟨β', hβ', hαβ'⟩ := h x y (h2 ▸ (hS.mem_boundary_subtype_iff x).2 hx)
    (h2 ▸ (hS.mem_boundary_subtype_iff y).2 hy) α
    ⟨β, fun t => h3 ▸ hβ (mem_range_self t), hαβ⟩
  exact ⟨β', fun t => (hS.mem_boundary_subtype_iff _).1 (h2.symm ▸ hβ' t), hαβ'⟩

variable [T2Space M] [CompactSpace M]

/-- **Essential surfaces from fundamental groups.**  A non-empty closed surface of a compact
3-manifold with a side chart at each point which is injective on fundamental groups and boundary
incompressible for paths is essential, two-sided or not. -/
theorem isEssentialSurface_of_isPi1Injective (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : IsClosed S) (hne : S.Nonempty)
    (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) (hinj : Canon.IsPi1Injective S)
    (hbd : IsBoundaryIncompressibleRel (TopManifold.boundary 3 M) S) :
    IsEssentialSurface S := by
  have hSp := isProperSubmanifold_of_sideCharts hS hflat
  refine ⟨hSp, hne, fun _ => ⟨isLoopIncompressible_of_isPi1Injective
    (hSp.isTopologicalManifold hM) hinj,
    hbd.isBoundaryIncompressible_of_isProperSubmanifold hSp rfl⟩, fun _ => ?_, hM⟩
  obtain ⟨D, τ, h, hτ, hfix, hh, hcl, h1, hinjh, hS0, -, htub, hDp, -, hbdry⟩ :=
    exists_tubularBoundary hM hS hflat
  have hcov := TubularBoundary.isCoveringMap_proj hDp.2.1 hτ hfix hh hcl hinjh hS0
  set p : D → S := TubularBoundary.proj h hS0
  let pC : C(D, S) := ⟨p, hcov.continuous⟩
  let iD : C(D, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let iS : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the segments move the inclusion of `D` to the foot followed by the inclusion of `S`
  let F : ContinuousMap.Homotopy iD (iS.comp pC) :=
    { toFun := fun q => h (q.2, σ q.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp [iD, h1]
      map_one_left := fun x => by simp [iS, pC, p] }
  have key : ∀ {x y : D} (α : Path x y),
      Path.Homotopic.Quotient.mk (α.map iD.continuous) =
        Path.Homotopic.Quotient.mk
          (((F.evalAt x).trans ((α.map pC.continuous).map iS.continuous)).trans
            (F.evalAt y).symm) := by
    intro x y α
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
    have h' : Path.Homotopic.Quotient.mk ((α.map iD.continuous).trans (F.evalAt y)) =
        Path.Homotopic.Quotient.mk
          ((F.evalAt x).trans (α.map (iS.comp pC).continuous)) :=
      Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F α)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h'
    rw [show (α.map pC.continuous).map iS.continuous = α.map (iS.comp pC).continuous from rfl,
      ← h', Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  refine ⟨D, htub, hDp, isLoopIncompressible_of_isPi1Injective
    (hDp.isTopologicalManifold hM) ?_,
    IsBoundaryIncompressibleRel.isBoundaryIncompressible_of_isProperSubmanifold ?_ hDp rfl⟩
  · intro x a b hab
    induction a using Path.Homotopic.Quotient.ind with
    | mk α =>
    induction b using Path.Homotopic.Quotient.ind with
    | mk β =>
    refine hcov.injective_path_homotopic_map x x (@hinj (p x)
      (Path.Homotopic.Quotient.mk (α.map pC.continuous))
      (Path.Homotopic.Quotient.mk (β.map pC.continuous)) ?_)
    have e := (key α).symm.trans ((show Path.Homotopic.Quotient.mk (α.map iD.continuous) =
      Path.Homotopic.Quotient.mk (β.map iD.continuous) from hab).trans (key β))
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at e
    have e' := congrArg (fun u => (Path.Homotopic.Quotient.mk (F.evalAt x).symm).trans
      (u.trans (Path.Homotopic.Quotient.mk (F.evalAt x)))) e
    simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl] at e'
    simp only [← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at e'
    exact e'
  · intro x y α hx hy ⟨β, hβ, hαβ⟩
    have hseg : ∀ (z : D), (z : M) ∈ TopManifold.boundary 3 M → ∀ s,
        F.evalAt z s ∈ TopManifold.boundary 3 M := fun z hz s => (hbdry z (σ s)).2 hz
    let β₁ := ((F.evalAt x).symm.trans β).trans (F.evalAt y)
    have hβ₁ : range β₁ ⊆ TopManifold.boundary 3 M := by
      simp only [β₁, Path.trans_range, Path.symm_range, union_subset_iff, range_subset_iff]
      exact ⟨⟨hseg x hx, fun t => hβ (mem_range_self t)⟩, hseg y hy⟩
    obtain ⟨γ, hγ, hαγ⟩ := hbd (p x) (p y) (α.map pC.continuous)
      ((hbdry x 0).2 hx) ((hbdry y 0).2 hy) ⟨β₁, hβ₁, Path.Homotopic.Quotient.eq.1 (by
        have e : Path.Homotopic.Quotient.mk β = Path.Homotopic.Quotient.mk (α.map iD.continuous) :=
          (Path.Homotopic.Quotient.eq.2 hαβ).symm
        simp only [β₁, Path.Homotopic.Quotient.mk_trans, e, key, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
        rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans])⟩
    -- lift the path on the boundary
    have hrel : (⟨α.map pC.continuous, (α.map pC.continuous).continuous⟩ : C(I, S)).HomotopicRel
        ⟨γ, γ.continuous⟩ {0, 1} := hαγ
    have h₀ : (⟨γ, γ.continuous⟩ : C(I, S)) 0 = p x := γ.source
    set Γ := hcov.liftPath ⟨γ, γ.continuous⟩ x h₀ with hΓ
    have hΓp : ∀ t, p (Γ t) = γ t := fun t => congrFun (hcov.liftPath_lifts _ x h₀) t
    have h₁ : (⟨α.map pC.continuous, (α.map pC.continuous).continuous⟩ : C(I, S)) 0 = p x :=
      (α.map pC.continuous).source
    have hlift : hcov.liftPath ⟨α.map pC.continuous, (α.map pC.continuous).continuous⟩ x h₁ =
        α.toContinuousMap :=
      ((hcov.eq_liftPath_iff' h₁).2 ⟨rfl, α.source⟩).symm
    have hend : Γ 1 = y := by
      rw [hΓ, ← hcov.liftPath_apply_one_eq_of_homotopicRel hrel x h₁ h₀, hlift]
      exact α.target
    refine ⟨⟨Γ, hcov.liftPath_zero _ x h₀, hend⟩, fun t => ?_, ?_⟩
    · refine (hbdry (Γ t) 0).1 ?_
      have e : h (Γ t, 0) = γ t := congrArg Subtype.val (hΓp t)
      rw [e]
      exact hγ t
    · have hl := hcov.homotopicRel_liftPath hrel x h₁ h₀
      rw [hlift] at hl
      exact hl

/-- An essential surface of the other part of the library that is locally flat and boundary π₁-injective is
essential in the sense of this library. -/
theorem IsEssentialSurface.of_other (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : Canon.IsEssentialSurface S) (hb : Canon.IsBoundaryPi1Injective S)
    (hflat : ∀ p ∈ S, ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ (e x).1 2 = 0) :
    IsEssentialSurface S := by
  have hfl : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source := fun x hx => by
    obtain ⟨e, hxe, he⟩ := hflat x hx
    exact ⟨e, he, hxe⟩
  exact isEssentialSurface_of_isPi1Injective hM hS.properlyEmbedded.isClosed hS.nonempty hfl
    hS.isPi1Injective (isBoundaryIncompressibleRel_of_isBoundaryPi1Injective hM
      (isProperSubmanifold_of_sideCharts hS.properlyEmbedded.isClosed hfl) hb)

end Manifold3
