import Canon.AlgebraicTopology.GeneralizedCohomology.Basic

/-!
# Mayer–Vietoris boundary maps and products

Let `U ⊆ B ⊆ X` be such that the closure of `U` lies in the interior of `B`. Then `B` and the
complement of `U` cover `X`, their intersection is `B − U`, and a cohomology theory `E` has the
boundary maps `Eⁿ(B − U) ⟶ Eⁿ⁺¹(X)` of the sequence of Mayer and Vietoris. If `E` comes from a ring
spectrum, these are linear over the ring `E*(X)`. A `MultiplicativeCohomologyTheory` has products of
absolute classes only, and no law relates them to the connecting homomorphisms; the linearity of the
boundary maps is that law, in terms of absolute classes.

## Main definitions

* `ComplementaryLemmas.mayerVietorisBoundary`: the boundary map.
* `ComplementaryLemmas.IsBoundaryLinear E`: the boundary maps of `E` are linear.
-/

universe u

open CategoryTheory Opposite TopPair

namespace ComplementaryLemmas

/-- The boundary map `Eⁿ(B − U) ⟶ Eⁿ⁺¹(X)` of the sequence of Mayer and Vietoris for the cover of
`X` by `B` and the complement of `U`, where the closure of `U` lies in the interior of `B`: the
connecting homomorphism to `Eⁿ⁺¹(X − U, B − U)`, the inverse of the excision isomorphism, and the
restriction from `Eⁿ⁺¹(X, B)` to `Eⁿ⁺¹(X)`. -/
noncomputable def mayerVietorisBoundary (E : CohomologyTheory.{u}) {X : TopCat.{u}} {B U : Set X}
    (h : closure U ⊆ interior B) (n : ℤ) :
    (incl.op ⋙ E.A n).obj (op (ofSubset (X := TopCat.of ↥Uᶜ) (Subtype.val ⁻¹' B)).snd) →+
      (incl.op ⋙ E.A (n + 1)).obj (op X) :=
  haveI := E.excision (n + 1) X B U h
  ((E.δ n).app (op (ofSubset (X := TopCat.of ↥Uᶜ) (Subtype.val ⁻¹' B))) ≫
    inv ((E.A (n + 1)).map (GeneralizedCohomologyTheory.excisionMap X B U).op) ≫
      (E.A (n + 1)).map (j (ofSubset B)).op).hom

/-- The Mayer–Vietoris boundary maps `d : Eⁿ(B − U) ⟶ Eⁿ⁺¹(X)` of a multiplicative cohomology theory
are linear over the ring of the space: `d(u · v|) = d(u) · v` for `u` in `Eⁿ(B − U)` and `v` in
`Eᵐ(X)` with restriction `v|` to `B − U`. This holds for the theory of every ring spectrum, and for
the absolute classes of every `TopPair.MultiplicativeCohomologyTheory`. -/
def IsBoundaryLinear (E : MultiplicativeCohomologyTheory.{u}) : Prop :=
  ∀ ⦃X : TopCat.{u}⦄ ⦃B U : Set X⦄ (h : closure U ⊆ interior B) ⦃n m k : ℤ⦄ (e : n + m = k)
    (e' : n + 1 + m = k + 1)
    (u : (incl.op ⋙ E.A n).obj (op (ofSubset (X := TopCat.of ↥Uᶜ) (Subtype.val ⁻¹' B)).snd))
    (v : (incl.op ⋙ E.A m).obj (op X)),
    mayerVietorisBoundary E.toCohomologyTheory h k
        (E.mul _ e u (((incl.op ⋙ E.A m).map
          (Hom.snd (GeneralizedCohomologyTheory.excisionMap X B U) ≫ (ofSubset B).map).op).hom v)) =
      E.mul X e' (mayerVietorisBoundary E.toCohomologyTheory h n u) v

end ComplementaryLemmas
