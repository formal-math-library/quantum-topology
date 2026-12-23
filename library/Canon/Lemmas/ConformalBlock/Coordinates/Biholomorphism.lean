/-
Conformal blocks are carried by biholomorphisms.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Transport
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Biholomorphisms and conformal blocks

A biholomorphism carries marked points with coordinates on one surface to marked points with
coordinates on the other, and the functions holomorphic off the points to one another without
changing their expansions, so it does not change the conformal blocks.  Together with the change
of coordinates, the blocks depend, up to isomorphism, only on the surface and its marked points
up to biholomorphism.

## Main definitions

* `CFT.InsertionData.pushforward`: the marked points and coordinates carried by a biholomorphism.

## Main results

* `CFT.conformalRelations_pushforward`: the relations are the same.
* `CFT.nonempty_equiv_conformalBlocks_of_diffeomorph`: blocks of biholomorphic pointed surfaces.
-/

open scoped TensorProduct Manifold ContDiff Topology
open LieAlgebra LaurentSeries

noncomputable section

namespace CFT

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- Marked points with coordinates carried by a biholomorphism. -/
def InsertionData.pushforward {ι : Type*} (P : InsertionData X ι)
    (e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Y ω) : InsertionData Y ι :=
  ⟨(P.1.1.trans e.toEquiv.toEmbedding,
      fun i => e.toHomeomorph.symm.transOpenPartialHomeomorph (P.coord i)), fun i => by
    refine ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, ?_⟩
    · exact (contMDiffOn_of_mem_maximalAtlas (P.2 i).1).comp
        e.symm.contMDiff.contMDiffOn fun y hy => hy
    · exact e.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (P.2 i).1)
    · show e.symm (e (P.point i)) ∈ (P.coord i).source
      rw [e.symm_apply_apply]
      exact (P.2 i).2.1
    · show P.coord i (e.symm (e (P.point i))) = 0
      rw [e.symm_apply_apply]
      exact (P.2 i).2.2⟩

/-- The carried points are the images. -/
theorem InsertionData.pushforward_point {ι : Type*} (P : InsertionData X ι)
    (e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Y ω) (i : ι) : (P.pushforward e).point i = e (P.point i) := rfl

/-- The inverse of a carried coordinate. -/
theorem InsertionData.pushforward_coord_symm {ι : Type*} (P : InsertionData X ι)
    (e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Y ω) (i : ι) (s : ℂ) :
    ((P.pushforward e).coord i).symm s = e ((P.coord i).symm s) := rfl

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i))

/-- **A biholomorphism keeps the relations of conformal blocks.** -/
theorem conformalRelations_pushforward (P : InsertionData X ι)
    (e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Y ω) :
    conformalRelations (P.pushforward e) ρ = conformalRelations P ρ := by
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine congrArg (Submodule.span ℂ) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨x, f, c, v, hf, hc, rfl⟩
    refine ⟨x, f ∘ e, c, v, fun p hp => (hf (e p) ?_).comp p (e.mdifferentiable hω p),
      fun i => hc i, rfl⟩
    rintro ⟨i, hi⟩
    exact hp ⟨i, e.injective hi⟩
  · rintro ⟨x, f, c, v, hf, hc, rfl⟩
    refine ⟨x, f ∘ e.symm, c, v, fun q hq => (hf (e.symm q) ?_).comp q
      (e.symm.mdifferentiable hω q), fun i => ?_, rfl⟩
    · rintro ⟨i, hi⟩
      exact hq ⟨i, by rw [P.pushforward_point, hi, e.apply_symm_apply]⟩
    · convert hc i using 1
      funext s
      simp [InsertionData.pushforward_coord_symm]

variable [CompactSpace X] [ConnectedSpace X] [CompactSpace Y] [ConnectedSpace Y] [Nonempty ι]

/-- A biholomorphism keeps the conformal blocks. -/
theorem conformalBlocks_pushforward (P : InsertionData X ι) (e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Y ω) :
    conformalBlocks (P.pushforward e) ρ = conformalBlocks P ρ :=
  congrArg Submodule.dualAnnihilator (conformalRelations_pushforward ρ P e)

/-- **Biholomorphic pointed surfaces have isomorphic conformal blocks**, whatever their
coordinates, when every change of variable has an intertwiner on each module. -/
theorem nonempty_equiv_conformalBlocks_of_diffeomorph (P : InsertionData X ι)
    (Q : InsertionData Y ι) (e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) X Y ω)
    (he : ∀ i, e (P.point i) = Q.point i)
    (hint : ∀ i, ∀ σ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ,
      (∀ N, ∀ f ∈ orderFrom ℂ N, σ f ∈ orderFrom ℂ N) →
      (σ (HahnSeries.single 1 1)).coeff 1 ≠ 0 →
      ∃ G : H i ≃ₗ[ℂ] H i, ∀ f x w,
        G (AffineLaurent.loopAction (ρ i) f x w) =
          AffineLaurent.loopAction (ρ i) (σ f) x (G w)) :
    Nonempty (conformalBlocks Q ρ ≃ₗ[ℂ] conformalBlocks P ρ) := by
  obtain ⟨E⟩ := nonempty_equiv_conformalBlocks_of_point_eq (P.pushforward e) Q ρ
    (fun i => (he i).symm) hint
  exact ⟨E.trans (LinearEquiv.ofEq _ _ (conformalBlocks_pushforward ρ P e))⟩

end CFT
