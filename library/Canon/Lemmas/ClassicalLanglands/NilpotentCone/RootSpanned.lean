/-
The Lie algebra of a torus with a root decomposition is root-spanned.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.TorusRestriction
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition

/-!
# Root-spanned tori

The tangent vectors of a torus `T = Spec k[X]` at the unit are the additive maps `X → k`.  A root
decomposition of `Lie G` for `T` makes the image of `Lie T` a root-spanned subspace, with the
differentials of the roots as roots.

## Main results

* `HopfAlgebra.exists_torusVector_eq`: the Lie algebra of the torus itself.
* `HopfAlgebra.RootDecomposition.isRootSpanned`: the root-spanned subspace.
-/

noncomputable section

open Module

universe u v w

namespace HopfAlgebra

section Torus

variable {k : Type u} [Field k] {X : Type w} [AddCommGroup X]

variable (k X) in
/-- The tangent vector at the unit of the torus given by an additive map on its characters. -/
def torusVector : (X →+ k) →ₗ[k] PointDerivation k (AddMonoidAlgebra k X) :=
  torusLieHom (BialgHom.id k (AddMonoidAlgebra k X))

/-- The differential of a character at a tangent vector of the torus. -/
@[simp]
theorem characterDifferential_torusVector (χ : X) (l : X →+ k) :
    characterDifferential χ (torusVector k X l) = l χ := by
  rw [characterDifferential_apply, torusVector, torusLieHom_apply, toForm_torusLie]
  simp [characterForm_single]

/-- The differential of a closed embedding sends the vector of `l` to its vector in the group. -/
theorem map_torusVector {H : Type v} [CommRing H] [HopfAlgebra k H]
    (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ k) :
    PointDerivation.map φ (torusVector k X l) = torusLie φ l :=
  PointDerivation.ext fun _ => rfl

/-- Every tangent vector at the unit of the torus comes from an additive map. -/
theorem exists_torusVector_eq (x : PointDerivation k (AddMonoidAlgebra k X)) :
    ∃ l, torusVector k X l = x := by
  have hmap : ∀ y, PointDerivation.map (BialgHom.id k (AddMonoidAlgebra k X)) y = y := fun y =>
    PointDerivation.ext fun _ => rfl
  have h : x ∈ LinearMap.range (torusLieHom (BialgHom.id k (AddMonoidAlgebra k X))) := by
    rw [range_torusLieHom]
    exact ⟨x, hmap x⟩
  exact h

/-- Tangent vectors of the torus with equal differentials of all characters are equal. -/
theorem eq_of_forall_characterDifferential {x y : PointDerivation k (AddMonoidAlgebra k X)}
    (h : ∀ χ, characterDifferential χ x = characterDifferential χ y) : x = y := by
  obtain ⟨l, rfl⟩ := exists_torusVector_eq x
  obtain ⟨l', rfl⟩ := exists_torusVector_eq y
  exact congrArg _ (AddMonoidHom.ext fun χ => by simpa using h χ)

end Torus

namespace RootDecomposition

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] {ι Y : Type*} [AddCommGroup Y] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {R : RootDatum ι X Y} (F : RootDecomposition φ R)

/-- The bracket of a vector of the torus with a root vector. -/
theorem lie_map_rootVec (x : PointDerivation k (AddMonoidAlgebra k X)) (i : ι) :
    ⁅PointDerivation.map φ x, F.rootVec i⁆ = characterDifferential (R.root i) x • F.rootVec i := by
  obtain ⟨l, rfl⟩ := exists_torusVector_eq x
  rw [map_torusVector, characterDifferential_torusVector, F.lie_torus]

/-- The root as a linear form on the image of the Lie algebra of the torus. -/
def rootForm (i : ι) : Dual k (LinearMap.range (PointDerivation.map φ).toLinearMap) :=
  characterDifferential (R.root i) ∘ₗ (LinearEquiv.ofInjective (PointDerivation.map φ).toLinearMap
    (map_injective_of_surjective F.surjective)).symm.toLinearMap

/-- The root form at the image of a vector of the torus. -/
theorem rootForm_map (i : ι) (x : PointDerivation k (AddMonoidAlgebra k X)) :
    F.rootForm i ⟨PointDerivation.map φ x, x, rfl⟩ = characterDifferential (R.root i) x :=
  congrArg (characterDifferential (R.root i)) ((LinearEquiv.ofInjective
    (PointDerivation.map φ).toLinearMap (map_injective_of_surjective F.surjective)).symm_apply_apply x)

/-- **A root decomposition spans.** -/
theorem isRootSpanned [CharZero k] [Finite ι] :
    LieAlgebra.IsRootSpanned (LinearMap.range (PointDerivation.map φ).toLinearMap)
      (F.rootVec ∘ (Finite.equivFin ι).symm) (F.rootForm ∘ (Finite.equivFin ι).symm) where
  lie_eq := by
    rintro ⟨_, x, rfl⟩ l
    exact (F.lie_map_rootVec x _).trans
      (congrArg (· • F.rootVec _) (F.rootForm_map _ x).symm)
  lie_eq_zero := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    obtain ⟨l', rfl⟩ := exists_torusVector_eq y
    change ⁅PointDerivation.map φ (torusVector k X l),
      PointDerivation.map φ (torusVector k X l')⁆ = 0
    rw [map_torusVector, map_torusVector, lie_torusLie_torusLie]
  ne_zero l h := by
    have h' : characterDifferential (R.root ((Finite.equivFin ι).symm l))
        (torusVector k X (corootMap k R ((Finite.equivFin ι).symm l))) = 0 :=
      (F.rootForm_map _ _).symm.trans (LinearMap.congr_fun h _)
    rw [characterDifferential_torusVector, corootMap_apply, RootPairing.root_coroot'_eq_pairing,
      RootPairing.pairing_same] at h'
    norm_num at h'
  sup_eq_top := by
    rw [Set.range_comp, (Finite.equivFin ι).symm.range_eq_univ, Set.image_univ, sup_comm,
      ← range_torusLieHom, F.span_eq_top]

end RootDecomposition

end HopfAlgebra
