/-
Products of complexes that are quasi-isomorphisms.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Transfer

/-!
# Split products

A map `C ⊗ C' ⟶ C''` that commutes with the differentials is a *split product* when it is an
isomorphism on homology.  Over a field this passes along quasi-isomorphisms that are compatible with
the products, in both directions.

* `ChainFactorization.DerivedExtension.IsSplitProduct`: the property.
* `ChainFactorization.DerivedExtension.isSplitProduct_iff`: its invariance.
-/

universe u v v'

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory GComplex
open scoped TensorProduct

section

variable {R : Type u} [CommRing R] {C C' C'' : GComplex.{u, v} R}

/-- A product of elements of two complexes commutes with the differentials, those of the tensor
product and of the target. Nothing is said of the degrees: the product may shift or mix them. -/
def IsChainProduct (C C' C'' : GComplex.{u, v} R)
    (μ : C.carrier →ₗ[R] C'.carrier →ₗ[R] C''.carrier) : Prop :=
  TensorProduct.lift μ ∘ₗ tensorDiff C C' = C''.d ∘ₗ TensorProduct.lift μ

/-- A product of elements of two complexes is an isomorphism from the homology of the tensor product
to that of the target, the degrees left aside. -/
def IsSplitProduct (C C' C'' : GComplex.{u, v} R)
    (μ : C.carrier →ₗ[R] C'.carrier →ₗ[R] C''.carrier) : Prop :=
  IsHomologyIso (tensorDiff C C') C''.d (TensorProduct.lift μ)

/-- The Leibniz rule makes a product a chain map. -/
theorem isChainProduct_of_leibniz {μ : C.carrier →ₗ[R] C'.carrier →ₗ[R] C''.carrier}
    (h : ∀ {p : ℤ} {x : C.carrier} (y : C'.carrier), x ∈ C.deg p →
      C''.d (μ x y) = μ (C.d x) y + koszul R p • μ x (C'.d y)) : IsChainProduct C C' C'' μ := by
  refine LinearMap.ext fun t => tensor_induction C C' (P := fun t =>
    (TensorProduct.lift μ ∘ₗ tensorDiff C C') t = (C''.d ∘ₗ TensorProduct.lift μ) t) (by simp)
    (fun {p q x y} hx _ => ?_) (fun s t hs ht => by simp only [map_add, hs, ht]) t
  simp only [LinearMap.comp_apply, tensorDiff_tmul C C' hx, map_add, map_smul,
    TensorProduct.lift.tmul, h y hx]

end

variable {K : Type u} [Field K] {C C' C'' : GComplex.{u, v} K} {D D' D'' : GComplex.{u, v} K}

/-- **Split products pass along quasi-isomorphisms.** -/
theorem isSplitProduct_iff {μ : C.carrier →ₗ[K] C'.carrier →ₗ[K] C''.carrier}
    (hμ : IsChainProduct C C' C'' μ) {ν : D.carrier →ₗ[K] D'.carrier →ₗ[K] D''.carrier}
    (hν : IsChainProduct D D' D'' ν) {T : C.carrier →ₗ[K] D.carrier}
    {T' : C'.carrier →ₗ[K] D'.carrier} {T'' : C''.carrier →ₗ[K] D''.carrier}
    (hT : IsHomologyIso C.d D.d T) (hdeg : ∀ {n x}, x ∈ C.deg n → T x ∈ D.deg n)
    (hT' : IsHomologyIso C'.d D'.d T') (hT'' : IsHomologyIso C''.d D''.d T'')
    (h : ∀ x y, T'' (μ x y) = ν (T x) (T' y)) :
    IsSplitProduct C C' C'' μ ↔ IsSplitProduct D D' D'' ν := by
  have hanti : ∀ E : GComplex.{u, v} K, E.d ∘ₗ E.sign + E.sign ∘ₗ E.d = 0 := fun E =>
    LinearMap.ext fun x => add_eq_zero_iff_eq_neg.2 (E.d_sign x)
  have hten : IsHomologyIso (tensorDiff C C') (tensorDiff D D') (TensorProduct.map T T') :=
    IsHomologyIso.tensorMap (LinearMap.ext C.d_d) (LinearMap.ext D.d_d) (LinearMap.ext C'.d_d)
      (LinearMap.ext D'.d_d) (hanti C) (hanti D) (LinearMap.ext D.sign_sign)
      (C.hom_ext fun n x hx => by
        simp only [LinearMap.comp_apply, C.sign_apply hx, D.sign_apply (hdeg hx), map_smul]) hT hT'
  have hsq : TensorProduct.lift ν ∘ₗ TensorProduct.map T T' = T'' ∘ₗ TensorProduct.lift μ :=
    TensorProduct.ext' fun x y => by simp [h]
  constructor
  · intro hs
    refine IsHomologyIso.of_comp_right hν hten ?_
    rw [hsq]
    exact hs.comp hT''
  · intro hs
    refine IsHomologyIso.of_comp_left hμ hT'' ?_
    rw [← hsq]
    exact hten.comp hs

end ChainFactorization.DerivedExtension
