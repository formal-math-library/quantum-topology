import Canon.AlgebraicTopology.KTheory.Reduced
import Canon.Lemmas.ComplementaryLemmas.BundlePowers.Sections
import Mathlib.Algebra.Ring.Ext
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The semiring of complex vector bundles

Over every space the tensor product of complex vector bundles exists, with its algebraic laws, and
any two of them give the same semiring of classes of bundles.

## Main definitions

* `ComplementaryLemmas.BundlePowers.tensorProductData X`: the tensor product of bundles over `X`.

## Main results

* `ComplementaryLemmas.BundlePowers.vectCommSemiring_eq`: the semiring does not depend on the choice.
-/

noncomputable section

open Bundle Topology TensorProduct Supplements.AlgebraClasses ComplexVectorBundle

namespace ComplementaryLemmas.BundlePowers

variable {X : Type} [TopologicalSpace X] {ξ ξ' η η' ζ : ComplexVectorBundle X}

/-- The tensor product of two bundles, with the tensor products of the fibres as fibres. -/
abbrev tensor (ξ η : ComplexVectorBundle X) : ComplexVectorBundle X := (tensorFamily ξ η).toBundle

/-- The product of continuous sections. -/
theorem IsSectionAt.tmul {x : X} {s : ∀ y, ξ.E y} {t : ∀ y, η.E y} (hs : IsSectionAt ξ x s)
    (ht : IsSectionAt η x t) : IsSectionAt (tensor ξ η) x fun y => s y ⊗ₜ[ℂ] t y :=
  (continuous_tensorFamily_tmul ξ η).continuousAt.comp (continuousAt_whitneySum hs ht)

/-- A pair of continuous sections. -/
theorem IsSectionAt.prodMk {x : X} {s : ∀ y, ξ.E y} {t : ∀ y, η.E y} (hs : IsSectionAt ξ x s)
    (ht : IsSectionAt η x t) : IsSectionAt (ξ.whitneySum η) x fun y => (s y, t y) :=
  continuousAt_whitneySum hs ht

/-- A constant section of a trivial bundle is continuous. -/
theorem isSectionAt_trivial {n : ℕ} (x : X) (v : Fin n → ℂ) :
    IsSectionAt (trivial n : ComplexVectorBundle X) x fun _ => v := by
  have h : IsInducing fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle X).E =>
      (p.proj, (p.snd : Fin n → ℂ)) :=
    (Trivial.isInducing_toProd X (Fin n → ℂ)).comp (IsInducing.induced
      fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle X).E =>
        (⟨p.1, p.2⟩ : TotalSpace (Fin n → ℂ) (Trivial X (Fin n → ℂ))))
  exact h.continuousAt_iff.2 (continuousAt_id.prodMk continuousAt_const)

/-- Isomorphisms carry continuous sections to continuous sections. -/
theorem IsSectionAt.map {x : X} {s : ∀ y, ξ.E y} (hs : IsSectionAt ξ x s)
    {h : ∀ x, ξ.E x →ₗ[ℂ] η.E x}
    (hh : Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.proj, h p.proj p.snd⟩ : TotalSpace ℂ η.E)) :
    IsSectionAt η x fun y => h y (s y) :=
  hh.continuousAt.comp (f := fun y => (⟨y, s y⟩ : TotalSpace ℂ ξ.E)) hs

/-- **Maps out of a tensor product** are isomorphisms of bundles if they are so on the fibres and
carry products of continuous sections to continuous sections. -/
theorem tensor_isomorphic (h : ∀ x, ξ.E x ⊗[ℂ] η.E x ≃ₗ[ℂ] ζ.E x)
    (hh : ∀ x (v : ξ.E x) (w : η.E x), ∃ s t, IsSectionAt ξ x s ∧ IsSectionAt η x t ∧
      s x = v ∧ t x = w ∧ IsSectionAt ζ x fun y => h y (s y ⊗ₜ t y)) :
    (tensor ξ η).Isomorphic ζ :=
  isomorphic_of_continuous h (continuous_of_sections (ξ := tensor ξ η)
    (fun x => (h x).toLinearMap) fun x u => by
      induction u using TensorProduct.induction_on with
      | zero => exact .zero (ξ := tensor ξ η) _ x
      | tmul v w =>
        obtain ⟨s, t, hs, ht, rfl, rfl, hst⟩ := hh x v w
        exact ⟨_, hs.tmul ht, rfl, hst⟩
      | add _ _ hv hw => exact hv.add hw)

/-- The tensor product of isomorphic bundles. -/
theorem tensor_congr (h : ξ.Isomorphic ξ') (k : η.Isomorphic η') :
    (tensor ξ η).Isomorphic (tensor ξ' η') := by
  obtain ⟨h, hh, -⟩ := h
  obtain ⟨k, hk, -⟩ := k
  refine tensor_isomorphic (ζ := tensor ξ' η') (fun x => TensorProduct.congr (h x) (k x))
    fun x v w => ?_
  obtain ⟨s, hs, rfl⟩ := exists_isSectionAt v
  obtain ⟨t, ht, rfl⟩ := exists_isSectionAt w
  exact ⟨s, t, hs, ht, rfl, rfl, (hs.map (h := fun x => (h x).toLinearMap) hh).tmul
    (ht.map (h := fun x => (k x).toLinearMap) hk)⟩

/-- A closed condition on threefold tensors that holds for products holds for all of them. -/
theorem threefold_induction {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] {p : (A ⊗[ℂ] B) ⊗[ℂ] C → Prop} (h₀ : p 0)
    (hadd : ∀ u v, p u → p v → p (u + v)) (ht : ∀ a b c, p ((a ⊗ₜ b) ⊗ₜ c)) (u) : p u := by
  induction u using TensorProduct.induction_on with
  | zero => exact h₀
  | tmul v w =>
    induction v using TensorProduct.induction_on with
    | zero => rwa [TensorProduct.zero_tmul]
    | tmul u v => exact ht u v w
    | add _ _ hv hw => rw [TensorProduct.add_tmul]; exact hadd _ _ hv hw
  | add _ _ hv hw => exact hadd _ _ hv hw

/-- The tensor product is associative. -/
theorem tensor_assoc (ξ η ζ : ComplexVectorBundle X) :
    (tensor (tensor ξ η) ζ).Isomorphic (tensor ξ (tensor η ζ)) :=
  isomorphic_of_continuous (ξ := tensor (tensor ξ η) ζ) (η := tensor ξ (tensor η ζ))
    (fun x => TensorProduct.assoc ℂ (ξ.E x) (η.E x) (ζ.E x))
    (continuous_of_sections (ξ := tensor (tensor ξ η) ζ) (η := tensor ξ (tensor η ζ))
      (fun x => (TensorProduct.assoc ℂ (ξ.E x) (η.E x) (ζ.E x)).toLinearMap) fun x =>
        threefold_induction (.zero _ x) (fun _ _ hu hv => hu.add hv) fun u v w => by
          obtain ⟨r, hr, rfl⟩ := exists_isSectionAt u
          obtain ⟨s, hs, rfl⟩ := exists_isSectionAt v
          obtain ⟨t, ht, rfl⟩ := exists_isSectionAt w
          exact ⟨_, (hr.tmul hs).tmul ht, rfl, hr.tmul (hs.tmul ht)⟩)

/-- The tensor product is commutative. -/
theorem tensor_comm (ξ η : ComplexVectorBundle X) : (tensor ξ η).Isomorphic (tensor η ξ) := by
  refine tensor_isomorphic (ζ := tensor η ξ) (fun x => TensorProduct.comm ℂ (ξ.E x) (η.E x))
    fun x v w => ?_
  obtain ⟨s, hs, rfl⟩ := exists_isSectionAt v
  obtain ⟨t, ht, rfl⟩ := exists_isSectionAt w
  exact ⟨s, t, hs, ht, rfl, rfl, ht.tmul hs⟩

/-- The trivial line bundle is neutral. -/
theorem one_tensor (ξ : ComplexVectorBundle X) : (tensor (trivial 1) ξ).Isomorphic ξ := by
  let e (x : X) : (Fin 1 → ℂ) ⊗[ℂ] ξ.E x ≃ₗ[ℂ] ξ.E x :=
    (TensorProduct.congr (LinearEquiv.funUnique (Fin 1) ℂ ℂ) (.refl ℂ _)).trans
      (TensorProduct.lid ℂ (ξ.E x))
  refine tensor_isomorphic (ξ := trivial 1) e fun x v w => ?_
  obtain ⟨t, ht, rfl⟩ := exists_isSectionAt w
  refine ⟨fun _ => v, t, isSectionAt_trivial x v, ht, rfl, rfl, ?_⟩
  exact ht.smul ((v : Fin 1 → ℂ) 0)

/-- The product with the zero bundle is zero. -/
theorem zero_tensor (ξ : ComplexVectorBundle X) :
    (tensor (trivial 0) ξ).Isomorphic (trivial 0) := by
  have h (x : X) (u : (Fin 0 → ℂ) ⊗[ℂ] ξ.E x) : u = 0 := by
    induction u using TensorProduct.induction_on with
    | zero => rfl
    | tmul v w => rw [Subsingleton.elim v 0, TensorProduct.zero_tmul]
    | add u v hu hv => rw [hu, hv, add_zero]
  have h' (x : X) : Subsingleton ((Fin 0 → ℂ) ⊗[ℂ] ξ.E x) := subsingleton_of_forall_eq 0 (h x)
  refine tensor_isomorphic (ξ := trivial 0) (ζ := trivial 0)
    (fun x => (0 : (Fin 0 → ℂ) ⊗[ℂ] ξ.E x ≃ₗ[ℂ] (Fin 0 → ℂ))) fun x v w => ?_
  obtain ⟨t, ht, rfl⟩ := exists_isSectionAt w
  exact ⟨fun _ => v, t, isSectionAt_trivial x v, ht, rfl, rfl, isSectionAt_trivial x 0⟩

/-- The tensor product distributes over the sum. -/
theorem tensor_whitneySum (ξ η ζ : ComplexVectorBundle X) :
    (tensor ξ (η.whitneySum ζ)).Isomorphic ((tensor ξ η).whitneySum (tensor ξ ζ)) := by
  refine tensor_isomorphic (η := η.whitneySum ζ) (ζ := (tensor ξ η).whitneySum (tensor ξ ζ))
    (fun x => TensorProduct.prodRight ℂ ℂ (ξ.E x) (η.E x) (ζ.E x)) fun x v w => ?_
  obtain ⟨s, hs, rfl⟩ := exists_isSectionAt v
  obtain ⟨t, ht, ht'⟩ := exists_isSectionAt (ξ := η) w.1
  obtain ⟨u, hu, hu'⟩ := exists_isSectionAt (ξ := ζ) w.2
  exact ⟨s, fun y => (t y, u y), hs, ht.prodMk hu, rfl, Prod.ext ht' hu',
    (hs.tmul ht).prodMk (hs.tmul hu)⟩

variable (X) in
/-- **The tensor product of complex vector bundles**, over every space. -/
def tensorProductData : TensorProductData X where
  tensor := tensor
  fiberEquiv _ _ _ := .refl ℂ _
  continuous_tmul := continuous_tensorFamily_tmul
  congr := tensor_congr
  assoc := tensor_assoc
  comm := tensor_comm
  one_tensor := one_tensor
  zero_tensor := zero_tensor
  tensor_whitneySum := tensor_whitneySum

/-- Every tensor product of bundles is isomorphic to the one constructed here. -/
theorem tensor_isomorphic_tensor (T : TensorProductData X) (ξ η : ComplexVectorBundle X) :
    (tensor ξ η).Isomorphic (T.tensor ξ η) := by
  refine tensor_isomorphic (fun x => (T.fiberEquiv ξ η x).symm) fun x v w => ?_
  obtain ⟨s, hs, rfl⟩ := exists_isSectionAt v
  obtain ⟨t, ht, rfl⟩ := exists_isSectionAt w
  exact ⟨s, t, hs, ht, rfl, rfl, (T.continuous_tmul ξ η).continuousAt.comp (hs.prodMk ht)⟩

/-- **The semiring of classes of bundles does not depend on the choice of the tensor product.** -/
theorem vectCommSemiring_eq (T T' : TensorProductData X) :
    T.vectCommSemiring = T'.vectCommSemiring := by
  refine CommSemiring.ext rfl ?_
  funext a b
  exact Quotient.inductionOn₂ a b fun ξ η => Quotient.sound ((isoSetoid X).trans
    ((isoSetoid X).symm (tensor_isomorphic_tensor T ξ η)) (tensor_isomorphic_tensor T' ξ η))

end ComplementaryLemmas.BundlePowers
