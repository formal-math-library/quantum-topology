import Canon.Lemmas.ComplementaryLemmas.TorsorDegree
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PointsHom
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.Lemmas.StatementNotions.InducedBundle.AssociatedBundle

/-!
# Bundles of a torus of each degree

A cocharacter of a group induces a principal bundle from a line bundle of degree one. Its degree at
a character is the number by which the character acts through the cocharacter. So for a torus each
linear form on the characters is the degree of a bundle.

## Main results

* `ComplementaryLemmas.TorsorDegree.exists_hasLineDegree_cocharacter`: the bundle of a cocharacter.
* `ComplementaryLemmas.TorsorDegree.exists_hasLineDegree_torus`: each linear form is a degree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsTheory.BunPicard

namespace ComplementaryLemmas.TorsorDegree

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k]

/-- The line bundle of a character for an induced torsor is that of its restriction. -/
theorem nonempty_line_inducedAlong {H H' : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')
    {Y : Over (Spec (CommRingCat.of k))}
    (P : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y)
    (χ : GroupLike k H) : Nonempty (line (inducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) P) χ ≅
      line P ⟨π χ, χ.isGroupLikeElem_val.map π⟩) :=
  StatementNotions.nonempty_associatedBundle_inducedAlong π P (characterLine χ)

variable [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **A cocharacter gives a torsor** whose degree at a character is the number by which the
character acts through the cocharacter. -/
theorem exists_hasLineDegree_cocharacter (π : H →ₐc[k] LaurentPolynomial k)
    (u : GroupLike k H → ℤ) (hu : ∀ χ : GroupLike k H, π χ = .single (u χ) 1) :
    ∃ P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X,
      ∀ χ, (line P χ).HasLineDegree X.hom (u χ) := by
  obtain ⟨P, hP⟩ := exists_hasLineDegree_line X 1
  obtain ⟨d, hd, -⟩ := existsUnique_degree P
  let c : ℤ →+ Additive (GroupLike k (LaurentPolynomial k)) := AddMonoidHom.mk'
    (fun n => .ofMul ⟨.single n 1, AddMonoidAlgebra.isGroupLikeElem_single_one n⟩)
    fun m n => congrArg Additive.ofMul (GroupLike.val_injective
      ((AddMonoidAlgebra.single_mul_single m n 1 1).trans (by rw [one_mul])).symm)
  have h : d.comp c = .id ℤ := AddMonoidHom.ext_int
    (Scheme.Modules.HasLineDegree.eq (isInvertible_line P _) (hd (coordinate k)) hP)
  refine ⟨inducedAlong (algHomEquivSpec (π : _ →ₐ[k] _)) P, fun χ => ?_⟩
  obtain ⟨i⟩ := nonempty_line_inducedAlong π P χ
  have h' := hd ⟨π χ, χ.isGroupLikeElem_val.map π⟩
  have e : .ofMul ⟨π χ, χ.isGroupLikeElem_val.map π⟩ = c (u χ) :=
    congrArg Additive.ofMul (GroupLike.val_injective (hu χ))
  rw [e, ← AddMonoidHom.comp_apply, h] at h'
  exact h'.of_iso i.symm

/-- **Each linear form on the characters of a torus is the degree of a torsor** on a curve. -/
theorem exists_hasLineDegree_torus {Λ : Type*} [AddCommGroup Λ]
    (e : H ≃ₐc[k] AddMonoidAlgebra k Λ) (u : Additive (GroupLike k H) →+ ℤ) :
    ∃ P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X,
      ∀ χ, (line P χ).HasLineDegree X.hom (u (.ofMul χ)) := by
  let c : Λ →+ Additive (GroupLike k H) := AddMonoidHom.mk'
    (fun l => .ofMul
      ⟨e.symm (.single l 1), (AddMonoidAlgebra.isGroupLikeElem_single_one l).map e.symm⟩)
    fun l m => congrArg Additive.ofMul (GroupLike.val_injective
      ((congrArg e.symm ((AddMonoidAlgebra.single_mul_single l m 1 1).trans
        (by rw [one_mul])).symm).trans (map_mul e.symm _ _)))
  refine exists_hasLineDegree_cocharacter X
    ((AddMonoidAlgebra.mapDomainBialgHom k (u.comp c)).comp e) _ fun χ => ?_
  obtain ⟨l, hl⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1
    (χ.isGroupLikeElem_val.map e)
  obtain rfl : (c l).toMul = χ := GroupLike.val_injective ((e.symm_apply_eq).2 hl)
  refine (congrArg (AddMonoidAlgebra.mapDomainBialgHom k (u.comp c)) hl.symm).trans ?_
  exact AddMonoidAlgebra.mapDomainBialgHom_single (u.comp c) l 1

end ComplementaryLemmas.TorsorDegree
