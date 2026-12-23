import Canon.Lemmas.AlgebraicGroup.SLTwoSplit
import Canon.AlgebraicGeometry.Group.Reductive.GeometricSplitting
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Corepresentable

/-!
# The splitting of `SL₂`

The fundamental group `π₁(SL₂)` is zero, so that Kottwitz's homomorphism of `SL₂` is zero.
-/

open CategoryTheory HopfAlgebra HopfAlgebra.SLTwo MatrixGroups

noncomputable section

namespace ComplementaryLemmas.Kottwitz.SLTwo

section Points

variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R]

/-- The points of `SL₂` are the matrices of determinant one. -/
def pointsEquiv : SL(2, R) ≃* Points k (Coord k) R :=
  MulEquiv.ofBijective (toHom k R) <| by
    constructor
    · intro g h e
      have := congrArg (ptMat R) e
      rw [ptMat_toHom, ptMat_toHom] at this
      exact Subtype.ext this
    · intro p
      have h : (ptMat R p).det = 1 :=
        ((AlgHom.map_det p.val.ofConv (M k)).symm.trans (congrArg _ (det_M k))).trans (map_one _)
      exact ⟨⟨ptMat R p, h⟩, ptMat_injective R (ptMat_toHom k R _)⟩

end Points

variable (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω]

/-- The group functor `SL₂` over `F`. -/
def group : CommAlgCat.{0} F ⥤ GrpCat.{0} where
  obj R := GrpCat.of SL(2, R)
  map f := GrpCat.ofHom (Matrix.SpecialLinearGroup.map f.hom.toRingHom)

/-- The generic matrix of determinant one is the universal point of `SL₂`. -/
def universalPoint : CommAlgCat.UniversalPoint (group F) (Coord F) where
  point := (⟨M F, det_M F⟩ : SL(2, Coord F))
  bijective C := by
    constructor
    · intro f g h
      refine CommAlgCat.hom_ext (algHom_ext fun i j => ?_)
      exact congrFun (congrFun (congrArg (fun g : SL(2, C) => g.1) h) i) j
    · intro g
      let g' : SL(2, C) := g
      refine ⟨CommAlgCat.ofHom (lift g'.1 g'.2), ?_⟩
      exact Subtype.ext (Matrix.ext fun i j => lift_gen g'.1 g'.2 i j)

/-- The splitting of `SL₂` by the diagonal torus. -/
def splitting : GeometricSplitting (group F) Ω (Fin 2) ℤ ℤ where
  isCorepresentable := isCorepresentable_of_universalPoint (universalPoint F)
  coord := Coord Ω
  split := G Ω
  points R _ _ _ _ := pointsEquiv Ω R
  points_map R S _ _ _ _ _ _ _ _ φ g := ptMat_injective S <| by
    refine (ptMat_toHom Ω S _).trans ?_
    refine Eq.trans ?_ (ptMat_pointsMap R φ _).symm
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M.map φ) (ptMat_toHom Ω R g).symm

/-- `π₁(SL₂) = 0`. -/
theorem eq_zero (a : (splitting F Ω).FundamentalCoinvariants) : a = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ a
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ?_)
  have h : y = y • (rootDatum).coroot 0 := (mul_one y).symm
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

end ComplementaryLemmas.Kottwitz.SLTwo
