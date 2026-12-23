/-
The Frobenius algebra of a pair of pants, and its semisimplicity from the moments of its handle.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveAlgebra
import Canon.Lemmas.RefinedNotions.SphereAlgebra.TraceForm

/-!
# The Frobenius algebra of a pair of pants

In a field theory the space of a closed manifold with a pair of pants is a commutative Frobenius
algebra, whose handle element is the value of the reversed pair of pants followed by the pair of
pants.  The algebra is semisimple when this element is invertible, which follows from its moments
when they come from the idempotents of a second, semisimple product.

## Main definitions

* `RefinedNotions.handleChain w p a`: the unit followed by `a` handles.

## Main results

* `RefinedNotions.exists_frobeniusAlgebra`: the Frobenius algebra.
* `RefinedNotions.exists_semisimpleAlgebra_of_moments`: its semisimplicity from the moments.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal BordismB
  BordismB.HandleCalculus.RoundAlgebra
open scoped TensorProduct

noncomputable section

universe u

namespace RefinedNotions

variable {k : Type u} [CommRing k] (Z : TQFT 3 (ModuleCat.{u} k)) {Y : ClosedOrientedManifold 3}
  {w : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y} {p : Y ⊗ Y ⟶ Y}

/-- **The Frobenius algebra of a pair of pants.** -/
theorem exists_frobeniusAlgebra (hunit : w ▷ Y ≫ p = (λ_ Y).hom) (hcomm : (β_ Y Y).hom ≫ p = p)
    (hrot : ((β_ (Y ⊗ Y) Y).hom ≫ (α_ Y Y Y).inv) ≫ p ▷ Y ≫ p = p ▷ Y ≫ p)
    (hfrob : ((ρ_ Y).inv ≫ Y ◁ (w ≫ Hom.reverse p)) ≫ ((α_ Y Y Y).inv ≫ p ▷ Y) =
      Hom.reverse p) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : R ≃ₗ[k] Z.obj Y) (c : R ⊗[k] R)
      (ε' : R →ₗ[k] k),
      φ 1 = vector Z w ∧ (∀ x y, φ (x * y) = product Z p (φ x) (φ y)) ∧
      (∀ a : R, (a ⊗ₜ[k] 1) * c = (1 ⊗ₜ[k] a) * c) ∧
      TensorProduct.lid k R (ε'.rTensor R c) = 1 ∧
      (∀ x, (Z.map (Hom.reverse p ≫ p : Y ⟶ Y)).hom (φ x) =
        φ (x * Algebra.TensorProduct.lmul' k c)) ∧
      ∀ x, (Z.map (Hom.reverse w : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom (φ x) =
        (ε Z.toFunctor).hom (ε' x) := by
  have hone : ∀ b : Z.obj Y, product Z p (vector Z w) b = b := product_vector_left Z w p hunit
  have hcm : ∀ a b : Z.obj Y, product Z p a b = product Z p b a := product_comm Z p hcomm
  let iR : CommRing (Z.obj Y) :=
    { (inferInstance : AddCommGroup (Z.obj Y)) with
      mul := fun a b => product Z p a b
      one := vector Z w
      left_distrib := fun a b c => map_add (product Z p a) b c
      right_distrib := fun a b c => LinearMap.map_add₂ (product Z p) a b c
      zero_mul := fun a => LinearMap.map_zero₂ (product Z p) a
      mul_zero := fun a => map_zero (product Z p a)
      mul_assoc := fun a b c =>
        (product_rotate Z p hrot b c a).trans (hcm (product Z p b c) a)
      one_mul := hone
      mul_one := fun a => (hcm a _).trans (hone a)
      mul_comm := hcm }
  let iA : Algebra k (Z.obj Y) :=
    Algebra.ofModule (fun r a b => LinearMap.map_smul₂ (product Z p) r a b)
      fun r a b => map_smul (product Z p a) r b
  obtain ⟨c, hc⟩ := (bijective_pair Z (Y := Y)).2
    ((Z.map (Hom.reverse p : Y ⟶ Y ⊗ Y)).hom (vector Z w))
  let εi := Functor.Monoidal.εIso Z.toFunctor
  have hεi : ∀ x, (ε Z.toFunctor).hom (εi.inv.hom x) = x := fun x =>
    congrArg (fun f : Z.obj (𝟙_ (ClosedOrientedManifold 3)) ⟶
      Z.obj (𝟙_ (ClosedOrientedManifold 3)) => f.hom x) εi.inv_hom_id
  let ε' : Z.obj Y →ₗ[k] k :=
    εi.inv.hom ∘ₗ (Z.map (Hom.reverse w : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom
  have hε' : ∀ x, (Z.map (Hom.reverse w : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom x =
      (ε Z.toFunctor).hom (ε' x) := fun x => (hεi _).symm
  have hrev := map_reverse_apply Z w p hfrob hc
  have hmul : ∀ (a : Z.obj Y) (t : Z.obj Y ⊗[k] Z.obj Y),
      (product Z p a).rTensor (Z.obj Y) t = (a ⊗ₜ[k] (1 : Z.obj Y)) * t := fun a t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | add u v hu hv => rw [map_add, hu, hv, mul_add]
  have hswap : ∀ t : Z.obj Y ⊗[k] Z.obj Y,
      pair Z (Algebra.TensorProduct.comm k (Z.obj Y) (Z.obj Y) t) =
        (Z.map (β_ Y Y).hom).hom (pair Z t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.comm_tmul]
      exact (TQFT.map_braiding_μ_apply Z x y).symm
    | add u v hu hv => simp only [map_add, hu, hv]
  have hsym : ∀ a : Z.obj Y, Algebra.TensorProduct.comm k (Z.obj Y) (Z.obj Y)
      ((a ⊗ₜ[k] (1 : Z.obj Y)) * c) = (a ⊗ₜ[k] (1 : Z.obj Y)) * c := fun a => by
    refine (bijective_pair Z (Y := Y)).1 ?_
    rw [hswap, ← hmul, ← hrev, ← map_comp_apply, Hom.reverse_comp_braiding hcomm]
  have hcent : ∀ a : Z.obj Y,
      (a ⊗ₜ[k] (1 : Z.obj Y)) * c = ((1 : Z.obj Y) ⊗ₜ[k] a) * c := fun a => by
    have h1 := hsym 1
    rw [← Algebra.TensorProduct.one_def, one_mul] at h1
    rw [← hsym a, map_mul, h1, Algebra.TensorProduct.comm_tmul]
  have hlm : ∀ t : Z.obj Y ⊗[k] Z.obj Y,
      Algebra.TensorProduct.lmul' k t = (Z.map p).hom (pair Z t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [Algebra.TensorProduct.lmul'_apply_tmul]
      rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  refine ⟨Z.obj Y, iR, iA, LinearEquiv.refl k _, c, ε', rfl, fun x y => rfl, hcent, ?_,
    fun x => ?_, hε'⟩
  · have h1 : ∀ t : Z.obj Y ⊗[k] Z.obj Y, (Z.map (Hom.reverse w ▷ Y :
        Y ⊗ Y ⟶ 𝟙_ (ClosedOrientedManifold 3) ⊗ Y)).hom (pair Z t) =
        (Z.map (λ_ Y).inv).hom (TensorProduct.lid k (Z.obj Y) (ε'.rTensor (Z.obj Y) t)) :=
      fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, TQFT.map_leftUnitor_inv_apply]
        refine (map_whiskerRight_pair Z _ x y).trans ?_
        rw [hε', ← mul_one (ε' x), ← smul_eq_mul, map_smul, ← TensorProduct.smul_tmul', map_smul,
          smul_eq_mul, mul_one]
      | add u v hu hv => simp only [map_add, hu, hv]
    have h2 := h1 c
    rw [hc, ← map_comp_apply, Hom.reverse_comp_reverse_whiskerRight hunit] at h2
    have h3 : ∀ x : Z.obj Y, (Z.map (λ_ Y).hom).hom ((Z.map (λ_ Y).inv).hom x) = x := fun x => by
      rw [← map_comp_apply, Iso.inv_hom_id]
      exact congrArg (fun f : Z.obj Y ⟶ Z.obj Y => f.hom x) (Z.toFunctor.map_id Y)
    exact ((h3 _).symm.trans ((congrArg (Z.map (λ_ Y).hom).hom h2.symm).trans (h3 _)))
  · show (Z.map (Hom.reverse p ≫ p : Y ⟶ Y)).hom x = x * _
    rw [map_comp_apply, hrev, ← hlm, hmul, map_mul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

/-- The unit followed by a number of handles, each the reversed product followed by the product. -/
def handleChain (w : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y) (p : Y ⊗ Y ⟶ Y) :
    ℕ → (𝟙_ (ClosedOrientedManifold 3) ⟶ Y)
  | 0 => w
  | a + 1 => handleChain w p a ≫ Hom.reverse p ≫ p

/-- **An algebra of a pair of pants is semisimple when the idempotents of a second, semisimple
product have natural numbers as moments** between chains of handles, in characteristic zero. -/
theorem exists_semisimpleAlgebra_of_moments {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    (Z : TQFT 3 (ModuleCat.{u} k)) {w : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y} {p : Y ⊗ Y ⟶ Y}
    (hunit : w ▷ Y ≫ p = (λ_ Y).hom) (hcomm : (β_ Y Y).hom ≫ p = p)
    (hrot : ((β_ (Y ⊗ Y) Y).hom ≫ (α_ Y Y Y).inv) ≫ p ▷ Y ≫ p = p ▷ Y ≫ p)
    (hfrob : ((ρ_ Y).inv ≫ Y ◁ (w ≫ Hom.reverse p)) ≫ ((α_ Y Y Y).inv ≫ p ▷ Y) =
      Hom.reverse p)
    {S : Type*} [CommRing S] [Algebra k S] [IsReduced S] (ψ : Z.obj Y ≃ₗ[k] S)
    (hn : ∀ s : S, IsIdempotentElem s → ∀ a b : ℕ, ∃ n : ℕ,
      (Z.map (Hom.reverse (handleChain w p b) : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom
        (ψ.symm (s * ψ (vector Z (handleChain w p a)))) = (ε Z.toFunctor).hom (n : k))
    (hs : ∀ (s : S) (a b : ℕ),
      (Z.map (Hom.reverse (handleChain w p b) : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom
        (ψ.symm (s * ψ (vector Z (handleChain w p a)))) =
      (Z.map (Hom.reverse (handleChain w p a) : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom
        (ψ.symm (s * ψ (vector Z (handleChain w p b))))) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : Z.obj Y ≃ₗ[k] R),
      φ ((ε Z.toFunctor ≫ Z.map w).hom (1 : k)) = 1 ∧
        (∀ x y : Z.obj Y, φ ((μ Z.toFunctor Y Y ≫ Z.map p).hom (x ⊗ₜ[k] y)) = φ x * φ y) ∧
        IsSemisimpleRing R := by
  obtain ⟨R, _, _, φ, c, ε', h1, hmul, hc, hε, hr, hw⟩ :=
    exists_frobeniusAlgebra Z hunit hcomm hrot hfrob
  have : Module.Finite k (Z.obj Y) := TQFT.finite_obj Z Y
  have : Module.Finite k R := Module.Finite.equiv φ.symm
  set h := Algebra.TensorProduct.lmul' k c
  have hv : ∀ a, vector Z (handleChain w p a) = φ (h ^ a) := fun a => by
    induction a with
    | zero => rw [pow_zero, h1]; rfl
    | succ a ih =>
      rw [pow_succ, ← hr, ← ih]
      exact map_comp_apply Z _ _ _
  have hrev : Hom.reverse (Hom.reverse p ≫ p : Y ⟶ Y) = (Hom.reverse p ≫ p : Y ⟶ Y) := by
    rw [Hom.reverse_comp_eq, Hom.reverse_reverse]
  have hf : ∀ b x, (Z.map (Hom.reverse (handleChain w p b) :
      Y ⟶ 𝟙_ (ClosedOrientedManifold 3))).hom (φ x) = (ε Z.toFunctor).hom (ε' (h ^ b * x)) :=
    fun b => by
      induction b with
      | zero => exact fun x => by rw [pow_zero, one_mul]; exact hw x
      | succ b ih =>
        intro x
        have e : (Hom.reverse (handleChain w p (b + 1)) : Y ⟶ 𝟙_ (ClosedOrientedManifold 3)) =
            (Hom.reverse p ≫ p : Y ⟶ Y) ≫ Hom.reverse (handleChain w p b) :=
          (Hom.reverse_comp_eq _ _).trans (congrArg (fun t : Y ⟶ Y =>
            t ≫ (Hom.reverse (handleChain w p b) : Y ⟶ 𝟙_ (ClosedOrientedManifold 3))) hrev)
        rw [e, map_comp_apply, hr, ih, pow_succ, mul_assoc, mul_comm h x]
  have hεi : Function.Injective (ε Z.toFunctor).hom :=
    (ConcreteCategory.bijective_of_isIso (ε Z.toFunctor)).1
  have hψ : ∀ z, φ ((φ.trans ψ).symm z) = ψ.symm z := fun z => φ.apply_symm_apply _
  have hu : IsUnit h := SphereAlgebra.isUnit_of_idempotents hc hε (φ.trans ψ)
    (fun s hs' a b => by
      obtain ⟨n, hn⟩ := hn s hs' a b
      refine ⟨n, hεi ?_⟩
      rw [← hn, ← hf, hv, hψ]
      rfl)
    (fun s a b => hεi (by
      have h2 := hs s a b
      rw [hv, hv] at h2
      rw [← hf, ← hf, hψ, hψ]
      exact h2))
  refine ⟨R, _, _, φ.symm, (φ.symm_apply_eq).2 h1.symm, fun x y => (φ.symm_apply_eq).2 ?_,
    isSemisimpleRing_of_separating c hc fun a ha => ?_⟩
  · rw [hmul, φ.apply_symm_apply, φ.apply_symm_apply]
    rfl
  · exact (hu.mul_left_eq_zero).1 ha

end RefinedNotions
