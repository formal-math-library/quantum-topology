import Canon.Lemmas.Bordism.Classification
import Canon.Lemmas.Bordism.CircleMorphisms
import Canon.Lemmas.Bordism.Generation
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.StateSumCircle
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.Handle

/-!
# Two-dimensional theories with isomorphic algebras on the circle

A two-dimensional topological quantum field theory is determined up to isomorphism by its value
on the circle with the product, the unit and the counit that it induces there: the coproduct of
a Frobenius algebra is determined by its product and its counit.

## Main results

* `BordismB.TQFT.isHom_of_linearEquiv`: a linear isomorphism between the values on the circle of
  two theories which preserves the unit, the product and the counit preserves the coproduct.
* `BordismB.TQFT.nonempty_iso_of_linearEquiv`: two theories with such an isomorphism between
  their values on the circle are isomorphic.
* `BordismB.TQFT.exists_linearEquiv_of_iso`: conversely an isomorphism of theories gives such an
  isomorphism between the values on the circle.
* `BordismB.TQFT.isHom_of_linearEquiv_algebra`: a linear isomorphism from the value of a theory
  on the circle onto a Frobenius algebra which preserves the unit, the product and the counit
  preserves the coproduct.
* `BordismB.TQFT.circleCounit_handle_pow`: in a theory whose value on the circle is the
  Frobenius algebra `A`, the closed surface glued from a disc, `g` handles and a reversed disc
  has the counit of the `g`-th power of the handle element of `A` as its number.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

namespace TQFT

variable {k : Type u} [CommRing k]

/-- A linear isomorphism between the values on the circle of two theories which preserves the
unit, the product and the counit preserves the coproduct: it is an isomorphism of Frobenius
algebras. -/
theorem isHom_of_linearEquiv {F G : TQFT 1 (ModuleCat.{u} k)}
    (ψ : F.obj circle ≃ₗ[k] G.obj circle) (hunit : ψ (F.circleUnit 1) = G.circleUnit 1)
    (hmul : ∀ x y, ψ (F.circleMul (x ⊗ₜ y)) = G.circleMul (ψ x ⊗ₜ ψ y))
    (hcounit : ∀ x, G.circleCounit (ψ x) = F.circleCounit x) :
    FrobeniusAlgebra.IsHom F.circleMul F.circleUnit F.circleComul F.circleCounit
      G.circleMul G.circleUnit G.circleComul G.circleCounit ψ.toLinearMap := by
  let ψ' : circleAlgebra F ≃ₗ[k] circleAlgebra G := ψ
  let e : circleAlgebra F ≃ₐ[k] circleAlgebra G := AlgEquiv.ofLinearEquiv ψ' hunit hmul
  refine ⟨isStructure_circle F, isStructure_circle G, ?_, ?_, ?_, ?_⟩
  · ext x y
    exact hmul x y
  · ext
    exact hunit
  · ext x
    exact FrobeniusAlgebra.comul_algEquiv e hcounit x
  · ext x
    exact hcounit x

/-- Two theories are isomorphic as soon as there is a linear isomorphism between their values on
the circle which preserves the unit, the product and the counit: a two-dimensional theory is
determined by the algebra on its value on the circle, with its trace. -/
theorem nonempty_iso_of_linearEquiv {k : Type u} [Field k] {F G : TQFT 1 (ModuleCat.{u} k)}
    (ψ : F.obj circle ≃ₗ[k] G.obj circle) (hunit : ψ (F.circleUnit 1) = G.circleUnit 1)
    (hmul : ∀ x y, ψ (F.circleMul (x ⊗ₜ y)) = G.circleMul (ψ x ⊗ₜ ψ y))
    (hcounit : ∀ x, G.circleCounit (ψ x) = F.circleCounit x) : Nonempty (F ≅ G) := by
  have hh := isHom_of_linearEquiv ψ hunit hmul hcounit
  obtain ⟨η, -⟩ := exists_hom_of_compatible fun W => compatible_of_generated hh (generated W)
  have hG : IsGroupoid (TQFT 1 (ModuleCat.{u} k)) :=
    (exists_equivalence_of
      (fun _ _ _ hh => (exists_hom_of_compatible fun W =>
        compatible_of_generated hh (generated W)).imp fun _ hη => hη.1)
      (fun A _ _ _ _ => ⟨stateSumTQFT genusData k A, exists_isHom_stateSumTQFT genusData k A⟩)).1
  exact ⟨asIso η⟩

/-- An isomorphism of theories gives a linear isomorphism between their values on the circle
which preserves the unit, the product and the counit. -/
theorem exists_linearEquiv_of_iso {F G : TQFT 1 (ModuleCat.{u} k)} (i : F ≅ G) :
    ∃ ψ : F.obj circle ≃ₗ[k] G.obj circle, ψ (F.circleUnit 1) = G.circleUnit 1 ∧
      (∀ x y, ψ (F.circleMul (x ⊗ₜ y)) = G.circleMul (ψ x ⊗ₜ ψ y)) ∧
      ∀ x, G.circleCounit (ψ x) = F.circleCounit x := by
  let j : circleAlgebra F ≅ circleAlgebra G := (circleAlgebraFunctor (k := k)).mapIso i
  let f : circleAlgebra F →ₐc[k] circleAlgebra G := j.hom
  let g : circleAlgebra G →ₐc[k] circleAlgebra F := j.inv
  have hgf : ∀ x, g (f x) = x := fun x =>
    congrArg (fun t : circleAlgebra F →ₐc[k] circleAlgebra F => t x) j.hom_inv_id
  have hfg : ∀ y, f (g y) = y := fun y =>
    congrArg (fun t : circleAlgebra G →ₐc[k] circleAlgebra G => t y) j.inv_hom_id
  let ψ : F.obj circle ≃ₗ[k] G.obj circle :=
    { toFun := f
      map_add' := map_add f
      map_smul' := map_smul f
      invFun := g
      left_inv := hgf
      right_inv := hfg }
  refine ⟨ψ, map_one f, fun x y => ?_, fun x => ?_⟩
  · exact map_mul f (show circleAlgebra F from x) (show circleAlgebra F from y)
  · exact CoalgHomClass.counit_comp_apply f (show circleAlgebra F from x)

section Algebra

variable {A : Type u} [CommRing A] [Algebra k A] [Coalgebra k A]
  {R : TQFT 1 (ModuleCat.{u} k)} {ψ : R.obj circle ≃ₗ[k] A}

/-- A linear isomorphism from the value of a theory on the circle onto a Frobenius algebra `A`
which preserves the unit, the product and the counit preserves the coproduct: it identifies the
value on the circle, with the four maps that the theory induces, with `A`. -/
theorem isHom_of_linearEquiv_algebra [FrobeniusAlgebra k A] (ψ : R.obj circle ≃ₗ[k] A)
    (hunit : ψ (R.circleUnit 1) = 1)
    (hmul : ∀ x y, ψ (R.circleMul (x ⊗ₜ y)) = ψ x * ψ y)
    (hcounit : ∀ x, Coalgebra.counit (ψ x) = R.circleCounit x) :
    FrobeniusAlgebra.IsHom R.circleMul R.circleUnit R.circleComul R.circleCounit
      (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit
      ψ.toLinearMap := by
  let ψ' : circleAlgebra R ≃ₗ[k] A := ψ
  let e : circleAlgebra R ≃ₐ[k] A := AlgEquiv.ofLinearEquiv ψ' hunit hmul
  refine ⟨isStructure_circle R, FrobeniusAlgebra.isStructure k A, ?_, ?_, ?_, ?_⟩
  · ext x y
    exact hmul x y
  · ext
    exact hunit.trans (map_one (algebraMap k A)).symm
  · ext x
    exact FrobeniusAlgebra.comul_algEquiv e hcounit x
  · ext x
    exact hcounit x

/-- An identification of the value of a theory on the circle with a Frobenius algebra `A` sends
the unit of `A` to the vector of the disc. -/
theorem symm_apply_one
    (hψ : FrobeniusAlgebra.IsHom R.circleMul R.circleUnit R.circleComul R.circleCounit
      (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit
      ψ.toLinearMap) : ψ.symm 1 = R.circleUnit 1 := by
  rw [LinearEquiv.symm_apply_eq]
  exact ((LinearMap.congr_fun hψ.map_unit 1).trans (map_one (algebraMap k A))).symm

/-- An identification of the value of a theory on the circle with a Frobenius algebra `A` sends
the product of `A` to the product given by the pair of pants. -/
theorem symm_apply_mul
    (hψ : FrobeniusAlgebra.IsHom R.circleMul R.circleUnit R.circleComul R.circleCounit
      (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit
      ψ.toLinearMap) (a b : A) :
    ψ.symm (a * b) = R.circleMul (ψ.symm a ⊗ₜ ψ.symm b) := by
  rw [LinearEquiv.symm_apply_eq]
  have h := LinearMap.congr_fun hψ.map_mul (ψ.symm a ⊗ₜ ψ.symm b)
  simpa using h.symm

/-- An identification of the value of a theory on the circle with a Frobenius algebra `A` sends
the counit of `A` to the counit given by the reversed disc. -/
theorem circleCounit_symm_apply
    (hψ : FrobeniusAlgebra.IsHom R.circleMul R.circleUnit R.circleComul R.circleCounit
      (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit
      ψ.toLinearMap) (a : A) :
    R.circleCounit (ψ.symm a) = Coalgebra.counit a := by
  have h := LinearMap.congr_fun hψ.map_counit (ψ.symm a)
  simpa using h.symm

/-- The number of the closed surface of genus `g`, glued from a disc, `g` handles and a reversed
disc, in a theory whose value on the circle is the Frobenius algebra `A`: the counit of the
`g`-th power of the handle element of `A`.  A handle is a reversed pair of pants followed by a
pair of pants. -/
theorem circleCounit_handle_pow [FrobeniusAlgebra k A]
    (hψ : FrobeniusAlgebra.IsHom R.circleMul R.circleUnit R.circleComul R.circleCounit
      (LinearMap.mul' k A) (Algebra.linearMap k A) Coalgebra.comul Coalgebra.counit
      ψ.toLinearMap) (g : ℕ) :
    R.circleCounit (((R.circleMul ∘ₗ R.circleComul) ^ g) (R.circleUnit 1)) =
      Coalgebra.counit (FrobeniusAlgebra.handleElement k A ^ g) := by
  have h1 : ∀ x, ψ ((R.circleMul ∘ₗ R.circleComul) x) =
      FrobeniusAlgebra.handleElement k A * ψ x := by
    intro x
    have hm := LinearMap.congr_fun hψ.map_mul (R.circleComul x)
    have hc := LinearMap.congr_fun hψ.map_comul x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hm hc ⊢
    rw [hm, ← hc, FrobeniusAlgebra.mul'_comul_eq_mul_right]
    rfl
  have h2 : ∀ g : ℕ, ψ (((R.circleMul ∘ₗ R.circleComul) ^ g) (R.circleUnit 1)) =
      FrobeniusAlgebra.handleElement k A ^ g := by
    intro g
    induction g with
    | zero =>
      rw [pow_zero, pow_zero, Module.End.one_apply, ← symm_apply_one hψ, ψ.apply_symm_apply]
    | succ n ih => rw [pow_succ', Module.End.mul_apply, h1, ih, pow_succ']
  have h := LinearMap.congr_fun hψ.map_counit
    (((R.circleMul ∘ₗ R.circleComul) ^ g) (R.circleUnit 1))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [← h, h2]

end Algebra

end TQFT

end BordismB
