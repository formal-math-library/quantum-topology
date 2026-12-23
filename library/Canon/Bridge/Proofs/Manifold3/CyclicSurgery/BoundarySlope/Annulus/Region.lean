/-
The solid torus that a compressible torus of the interior bounds.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.SideRegion
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# The region of a compressible torus

In a compact irreducible manifold with boundary a bicollared torus of the interior on which some
essential curve is null-homotopic in the manifold, and some curve is not, bounds a solid torus in
the interior.

## Main results

* `CyclicSurgery.exists_solidTorus_region`
-/

open Set Metric Topology Function Manifold3
open scoped unitInterval

noncomputable section

namespace CyclicSurgery

open NormalSurfaces NormalSurfaces.AnnulusCut NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **A compressible torus with an essential curve bounds a solid torus.** -/
theorem exists_solidTorus_region (hirr : Canon.IsIrreducible X)
    {e : (Circle × Circle) × ℝ → X} (he : IsOpenEmbedding e)
    (hint : range e ⊆ Canon.manifoldInterior 3 X) (δ γ : C(Circle, Circle × Circle))
    (hδ : ¬ δ.Nullhomotopic)
    (hnull : ((⟨fun k => e (k, 0), he.continuous.comp (by fun_prop)⟩ :
      C(Circle × Circle, X)).comp δ).Nullhomotopic)
    (hγ : ¬ ((⟨fun k => e (k, 0), he.continuous.comp (by fun_prop)⟩ :
      C(Circle × Circle, X)).comp γ).Nullhomotopic) :
    ∃ V : Set X, IsCompact V ∧ V ⊆ Canon.manifoldInterior 3 X ∧ range (fun p => e (p, 0)) ⊆ V ∧
      IsOpen (V \ range fun p => e (p, 0)) ∧ IsPreconnected (V \ range fun p => e (p, 0)) ∧
      range (fun p => e (p, 0)) ⊆ closure (V \ range fun p => e (p, 0)) ∧
      ∃ φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ V,
        ∀ p, (φ p : X) ∈ range (fun q => e (q, 0)) ↔ ‖(p.1 : ℂ)‖ = 1 := by
  have hM := hirr.1
  have := hM.t2Space
  have := hM.secondCountable
  set F : Set X := range fun p => e (p, 0)
  obtain ⟨cs⟩ := TorusFamily.nonempty_chartedSpace_manifoldInterior (P := X)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Canon.manifoldInterior 3 X) := cs
  let ι : C(Canon.manifoldInterior 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  let e' : Canon.Torus × ℝ → Canon.manifoldInterior 3 X :=
    fun p => ⟨e p, hint (mem_range_self p)⟩
  have he' : IsOpenEmbedding e' := .of_comp _ hι he
  let f : C(Circle × Circle, Canon.manifoldInterior 3 X) :=
    ⟨fun k => e' (k, 0), he'.continuous.comp (by fun_prop)⟩
  have hf : (f.comp δ).Nullhomotopic :=
    Canon.nullhomotopic_of_injective ι (f.comp δ) (injective_map_manifoldInterior hM _) hnull
  have hinj : ¬ Injective (FundamentalGroup.map
      (⟨fun x => e' (x, 0), by fun_prop⟩ : C(Canon.Torus, Canon.manifoldInterior 3 X)) (δ 1)) :=
    fun h => hδ (Canon.nullhomotopic_of_injective f δ h hf)
  rcases CompressedTorus.exists_tube_or_ball hirr.isIrreducible_manifoldInterior.toManifold3 he'
    (δ 1) hinj with ⟨τ, hτ, hτb⟩ | ⟨b, hb, hbT⟩
  · obtain ⟨g, hg, hτg⟩ := id hτ
    obtain ⟨hV, ho, hp, hcl, hmodel⟩ := solidTorus_region (hι.comp hg)
    have hF : (ι ∘ g) '' (univ ×ˢ sphere 0 1) = F := by
      rw [show F = ι '' range fun p => e' (p, 0) from range_comp ι fun p => e' (p, 0), ← hτb,
        image_comp]
      refine congrArg (ι '' ·) (Subset.antisymm ?_ ?_)
      · rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
        exact ⟨(z, ⟨w, sphere_subset_closedBall hw⟩), ⟨(z, ⟨w, hw⟩), rfl⟩, hτg _⟩
      · rintro _ ⟨_, ⟨⟨z, w⟩, rfl⟩, rfl⟩
        exact ⟨(z, w), ⟨trivial, mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)⟩,
          (hτg (Canon.SolidTorus.boundaryMap (z, w))).symm⟩
    rw [hF] at ho hp hcl hmodel
    exact ⟨_, hV, fun _ ⟨p, _, hp⟩ => hp ▸ (g p).2,
      hF ▸ image_mono (prod_mono_right sphere_subset_closedBall), ho, hp, hcl, hmodel⟩
  · obtain ⟨y, hy⟩ := CompressedTorus.nullhomotopic_of_subset_ball hb (f.comp γ)
      (range_subset_iff.2 fun z => hbT (mem_range_self (γ z)))
    exact absurd ⟨y.1, (ContinuousMap.Homotopic.refl ι).comp hy⟩ hγ

end CyclicSurgery
