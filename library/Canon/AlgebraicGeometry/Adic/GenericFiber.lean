import Canon.AlgebraicGeometry.FormalScheme.Spf
import Mathlib.Geometry.RingedSpace.Stalks

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace ValuedRingedSpace

variable (X : ValuedRingedSpace.{u})

/-- The open subspace `X|_U` of an object `X` of `(V)`: the restricted topologically ringed space,
the valuation at `x ∈ U` being that of `X` at `x` through `𝒪_{X|_U, x} ≅ 𝒪_{X, x}`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-con-adic-generic-fiber-2. -/
def restrict (U : Opens X.carrier) : ValuedRingedSpace.{u} where
  toSheafedSpace := X.toSheafedSpace.restrict U.isOpenEmbedding
  valuation x :=
    let v := X.valuation (U.inclusion' x)
    let φ : TopCat.Presheaf.stalk (C := CommRingCat)
        ((X.toSheafedSpace.restrict U.isOpenEmbedding).presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) x →+*
        TopCat.Presheaf.stalk (C := CommRingCat)
          (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) (U.inclusion' x) :=
      (PresheafedSpace.restrictStalkIso (C := CommRingCat)
      ((Functor.mapPresheaf (forget₂ TopCommRingCat CommRingCat)).obj X.toPresheafedSpace)
      U.isOpenEmbedding x).hom.hom
    { vle a b := v.vle (φ a) (φ b)
      vle_total a b := v.vle_total _ _
      vle_trans h h' := v.vle_trans h h'
      vle_add h h' := by
        have := v.vle_add h h'
        rwa [← map_add φ] at this
      mul_vle_mul_left h c := by
        have := v.mul_vle_mul_left h (φ c)
        rwa [← map_mul φ, ← map_mul φ] at this
      vle_mul_cancel {a b c} hc h := v.vle_mul_cancel (z := φ c)
        (by rw [← map_zero φ]; exact hc) (by rw [← map_mul φ, ← map_mul φ]; exact h)
      not_vle_one_zero := by
        have := v.not_vle_one_zero
        rwa [← map_one φ, ← map_zero φ] at this
      vle_mul_comm {a b} := by
        have := v.vle_mul_comm (x := φ a) (y := φ b)
        rwa [← map_mul φ, ← map_mul φ] at this }
  isOpen_vlt x V hx b := by
    have e := PresheafedSpace.restrictStalkIso_hom_eq_germ_apply (C := CommRingCat)
      ((Functor.mapPresheaf (forget₂ TopCommRingCat CommRingCat)).obj X.toPresheafedSpace)
      U.isOpenEmbedding V x hx
    have h := X.isOpen_vlt (U.inclusion' x) (U.isOpenEmbedding.functor.obj V) ⟨x, hx, rfl⟩ b
    refine (congrArg IsOpen (Set.ext fun a => ?_)).mpr h
    simp only [Set.mem_ofPred_eq]
    exact not_congr (Iff.of_eq (congrArg₂ (X.valuation (U.inclusion' x)).vle (e b) (e a)))

/-- The inclusion `X|_U → X` of an open subspace, as a morphism of `(V)`: Mathlib's
`SheafedSpace.ofRestrict` on the underlying spaces; the valuations match because those of `X|_U`
are those of `X` through `𝒪_{X|_U, x} ≅ 𝒪_{X, x}`, which sends the germ of `a|_U` to that of `a`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-con-adic-generic-fiber-2. -/
def ofRestrict (U : Opens X.carrier) : X.restrict U ⟶ X where
  hom := (X.toSheafedSpace.ofRestrict U.isOpenEmbedding).hom
  vle_germ_iff x V hx a b := by
    let P := X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat
    have e := PresheafedSpace.restrictStalkIso_hom_eq_germ_apply (C := CommRingCat)
      ((Functor.mapPresheaf (forget₂ TopCommRingCat CommRingCat)).obj X.toPresheafedSpace)
      U.isOpenEmbedding ((Opens.map U.inclusion').obj V) x hx
    have ea := (e _).trans (TopCat.Presheaf.germ_res_apply P
      (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V) _ _ a)
    have eb := (e _).trans (TopCat.Presheaf.germ_res_apply P
      (U.isOpenEmbedding.isOpenMap.adjunction.counit.app V) _ _ b)
    exact Iff.of_eq (congrArg₂ (X.valuation (U.inclusion' x)).vle ea eb)

/-- The locus of an object `X` of `(V)` where the natural number `n` is invertible, as an open:
the points at which `n` is a unit in the stalk. It is open: an inverse of the germ of `n` is the
germ of a section `s` with `n s = 1` near the point.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-con-adic-generic-fiber-2. -/
def unitLocus (n : ℕ) : Opens X.carrier where
  carrier := {y | IsUnit ((n : ℕ) : TopCat.Presheaf.stalk (C := CommRingCat)
    (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) y)}
  is_open' := by
    let P : TopCat.Presheaf CommRingCat X.carrier :=
      X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨g, hg⟩ := hy.exists_right_inv
    obtain ⟨V, hyV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq P g
    have h1 : TopCat.Presheaf.germ P V y hyV ((n : P.obj (op V)) * s) =
        TopCat.Presheaf.germ P V y hyV 1 := by
      rw [map_mul, map_natCast, map_one]
      exact hg
    obtain ⟨W, hyW, iU, iV, e⟩ := TopCat.Presheaf.germ_eq P y hyV hyV _ _ h1
    refine ⟨W, fun z hz => ?_, W.2, hyW⟩
    have h2 := congrArg (fun t => TopCat.Presheaf.germ P W z hz t) e
    rw [map_mul, map_mul, map_natCast, map_natCast, map_one, map_one] at h2
    exact IsUnit.of_mul_eq_one _ h2

end ValuedRingedSpace

variable (p : ℕ) [Fact p.Prime]

/-- The adic generic fibre `X_η^ad ⊆ X^ad` of a locally noetherian formal scheme `X` over
`Spf ℤ_p` (structure map `σ : ℤ_p → 𝒪_X(X)`, continuous), as an open of `X^ad`: the preimage of
the generic point `η` of `(Spf ℤ_p)^ad`, i.e. the points of `X^ad` at which `p` is invertible in
the stalk (`ValuedRingedSpace.unitLocus` of `p` on `X^ad`).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-con-adic-generic-fiber-2. -/
def FormalScheme.adicGenericFiberOpens (F : FormalScheme.AdicSpaceFunctor.{u})
    (X : ObjectProperty.FullSubcategory FormalScheme.IsLocallyNoetherian.{u})
    (_σ : ℤ_[p] →+* X.obj.presheaf.obj (op ⊤)) (_hσ : Continuous _σ) :
    Opens (F.functor.obj X).carrier :=
  (F.functor.obj X).unitLocus p

/-- The adic generic fibre `X_η^ad = X^ad ×_{(Spf ℤ_p)^ad} {η}` of a locally noetherian formal
scheme `X` over `Spf ℤ_p`: the open subspace `X^ad|_{X_η^ad}` of `X^ad` (an object of `(V)`) over
the open `FormalScheme.adicGenericFiberOpens` where `p` is invertible.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-con-adic-generic-fiber-2. -/
def FormalScheme.adicGenericFiber (F : FormalScheme.AdicSpaceFunctor.{u})
    (X : ObjectProperty.FullSubcategory FormalScheme.IsLocallyNoetherian.{u})
    (σ : ℤ_[p] →+* X.obj.presheaf.obj (op ⊤)) (hσ : Continuous σ) : ValuedRingedSpace.{u} :=
  (F.functor.obj X).restrict (FormalScheme.adicGenericFiberOpens p F X σ hσ)

/-- The inclusion `X_η^ad → X^ad` of the adic generic fibre, as a morphism of `(V)`: the
projection of the fibre product `X^ad ×_{(Spf ℤ_p)^ad} {η}` to `X^ad`
(`ValuedRingedSpace.ofRestrict` at `FormalScheme.adicGenericFiberOpens`).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §2.1, prose.
Catalogue: nt-con-adic-generic-fiber-2. -/
def FormalScheme.adicGenericFiberι (F : FormalScheme.AdicSpaceFunctor.{u})
    (X : ObjectProperty.FullSubcategory FormalScheme.IsLocallyNoetherian.{u})
    (σ : ℤ_[p] →+* X.obj.presheaf.obj (op ⊤)) (hσ : Continuous σ) :
    FormalScheme.adicGenericFiber p F X σ hσ ⟶ F.functor.obj X :=
  (F.functor.obj X).ofRestrict (FormalScheme.adicGenericFiberOpens p F X σ hσ)

end AlgebraicGeometry
