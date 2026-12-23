import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.Bordism.Higher.OrientedGrassmannian

/-!
# Orientations of a family of embedded bordisms

The tautological bundle over the oriented Grassmannian of
`Canon.Lemmas.Bordism.Higher.OrientedGrassmannian`, whose fibre over an oriented plane is the
plane, is the case of the rotation group: for a family of bordisms embedded in `ℝ^r × ℝ^d`, a
structure for this bundle whose isomorphisms are the identity of the vertical tangent planes is
the same thing as a continuous lift of the Gauss map to the oriented Grassmannian, that is, an
orientation of the vertical tangent planes that depends continuously on the point.

## Main definitions

* `HigherBord.PBordSimplex.orientedGaussStr σ g hg hlift`: the structure of a simplex of embedded
  bordisms given by a continuous lift `g` of its Gauss map.

## Main results

* `HigherBord.StrSimplex.plane_base_eq_gauss`: the map to the base of a structure for the
  tautological bundle over the oriented Grassmannian whose isomorphisms are the identity is a
  lift of the Gauss map.
-/

open Bundle Module

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The structure of a simplex of the space of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d`
given by an orientation of its vertical tangent planes, that is, by a continuous lift `g` of the
Gauss map to the oriented Grassmannian of `n`-planes of `ℝ^(r+d)`: a structure for the
tautological bundle over the oriented Grassmannian.  Its map to the base is `g`, and its
isomorphism at a point is the identity of the vertical tangent plane. -/
noncomputable def PBordSimplex.orientedGaussStr (σ : PBordSimplex r n d k l)
    (g : σ.M → RealGrassmannian.Oriented n (EuclideanSpace ℝ (Fin r ⊕ Fin d)))
    (hg : Continuous g) (hlift : ∀ x, (g x).plane = σ.gauss x) :
    StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Oriented.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l :=
  StrSimplex.ofContinuous σ g hg
    (fun x => ((euclid r d).toLinearEquiv.submoduleMap (verticalSpace σ.M x)).trans
      (LinearEquiv.ofEq _ _ (by rw [hlift, σ.toSubmodule_gauss]; rfl))) <| by
    rw [RealGrassmannian.Oriented.Tautological.continuous_iff]
    have h1 : Continuous fun p : verticalBundle σ.M => (⟨p.1.1, p.2.1⟩ : σ.M) :=
      Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    have h2 : Continuous fun p : verticalBundle σ.M => euclid r d p.1.2 :=
      (euclid r d).continuous.comp (continuous_snd.comp continuous_subtype_val)
    exact (hg.comp h1).prodMk h2

/-- The map to the base of a structure for the tautological bundle over the oriented
Grassmannian whose isomorphisms are the identity of the vertical tangent planes is a lift of the
Gauss map: the plane over a point is the vertical tangent plane at that point, so that the map
to the base is an orientation of the vertical tangent planes. -/
theorem StrSimplex.plane_base_eq_gauss
    (τ : StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Oriented.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l)
    (h : ∀ (x : τ.M) (v : verticalSpace τ.M x), (τ.triv x v).val = euclid r d v) (x : τ.M) :
    (τ.base x).plane = τ.toPBordSimplex.gauss x := by
  refine (RealGrassmannian.eq_of_toSubmodule_le ?_).symm
  rw [PBordSimplex.toSubmodule_gauss]
  rintro _ ⟨v, hv, rfl⟩
  have hmem := (τ.triv x ⟨v, hv⟩).val_mem
  rwa [h] at hmem

end HigherBord
