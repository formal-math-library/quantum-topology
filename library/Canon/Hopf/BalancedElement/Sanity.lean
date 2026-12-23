/-
Tests for the balanced element of a ribbon Hopf algebra.
-/
import Canon.Hopf.BalancedElement
import Canon.Hopf.Ribbon.Sanity
import Canon.Lemmas.Hadic.RibbonLaws
import Canon.Lemmas.Hadic.NicholsTwo
import Canon.Lemmas.Hopf.NicholsTwoRibbon

/-!
# Tests for the balanced element of a ribbon Hopf algebra

For every ideal `I`:

* values on the tensors of `A ⊗ A`: `S(β) α r⁻¹` for `α ⊗ β` (`of_tmul`), additivity in `R`;
* the element is determined by `g r = u` when `r` is invertible (`mul_eq`), where `u` is the
  value at `r = 1`; it is `0` when `r` is not invertible;
* continuity, which makes the sum `u = ∑ S(β) α` converge: two elements of the completed square
  that agree modulo `Iⁿ` have elements `u` that agree modulo `Iⁿ` (`sub_mem`).

The algebraic case, `I = 0`:

* the completed square is `A ⊗ A` (`bijective_of_bot`) and the element is `Hopf.balancingElement`
  of the Hopf algebra (`bot_eq_balancingElement`);
* the properties listed by the source, for a ribbon element `r`: the balanced element is
  group-like, its antipode is its inverse, and conjugation by it is the square of the antipode;
  also `g² S(u) = u`, and `g = 1` exactly when `r = u`;
* values: `g` for Sweedler's Hopf algebra with ribbon element `1`; `g` and `1` for the two
  ribbon elements of the group algebra of the group of order two; `1` and `a` for the two
  ribbon elements of the quantum double of the group of order two; `1` for the group algebra of
  `ℤ/3` and for the quantum double of a finite group; the group-like `c` of the
  eight-dimensional Hopf algebra `E(2)`, where the square of the antipode is not the identity;
* the balanced element is not always `1`.

The topological case, `k⟦X⟧` with `I = (X)`:

* the element is `u r⁻¹` for the Drinfeld element `u` of the `h`-adic theory, computed on the
  completed tensor square of `Canon.Hadic.Completion` (`hadic_eq`);
* for a universal R-matrix of a topological Hopf algebra and a central invertible `r`,
  `g x = S²(x) g` (`hadic_mul_eq`);
* value: `c` for `E(2)` over `ℚ⟦X⟧` with the R-matrix `R_X`, which depends on `h = X`, and the
  ribbon element `1 - X xy`.
-/

namespace Hopf

namespace BalancedElementSanity

open TensorProduct HopfAlgebra PowerSeries

section General

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (I : Ideal k) [IsAdicComplete I A]

/-- Value on the image of a pure tensor: for `R = α ⊗ β` the element is `S(β) α r⁻¹`. -/
theorem of_tmul (S : A →ₗ[k] A) (a b r : A) :
    balancedElement I S (AdicCompletion.of I (A ⊗[k] A) (a ⊗ₜ[k] b)) r =
      S b * a * Ring.inverse r := by
  rw [balancedElement, AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of,
    TensorProduct.lift.tmul]
  rfl

/-- The element is additive in `R`. -/
theorem add_left (S : A →ₗ[k] A) (R R' : AdicCompletion I (A ⊗[k] A)) (r : A) :
    balancedElement I S (R + R') r = balancedElement I S R r + balancedElement I S R' r := by
  rw [balancedElement, balancedElement, balancedElement, map_add, map_add, add_mul]

/-- The defining relation `g r = u`, for an invertible `r`; here `u` is the value at `r = 1`. -/
theorem mul_eq (S : A →ₗ[k] A) (R : AdicCompletion I (A ⊗[k] A)) {r : A} (hr : IsUnit r) :
    balancedElement I S R r * r = balancedElement I S R 1 := by
  rw [balancedElement, balancedElement, Ring.inverse_one, mul_one, mul_assoc,
    Ring.inverse_mul_cancel r hr, mul_one]

/-- Outside the domain: the balanced element of a non-invertible `r` is `0`. -/
theorem eq_zero_of_not_isUnit (S : A →ₗ[k] A) (R : AdicCompletion I (A ⊗[k] A)) {r : A}
    (hr : ¬ IsUnit r) : balancedElement I S R r = 0 := by
  rw [balancedElement, Ring.inverse_non_unit r hr, mul_zero]

/-- Continuity: the sum `u = ∑ S(β) α` converges. If two elements of the completed square agree
modulo `Iⁿ`, so do their elements `u`. -/
theorem sub_mem (S : A →ₗ[k] A) {R R' : AdicCompletion I (A ⊗[k] A)} {n : ℕ}
    (h : AdicCompletion.eval I (A ⊗[k] A) n R = AdicCompletion.eval I (A ⊗[k] A) n R') :
    balancedElement I S R 1 - balancedElement I S R' 1 ∈ (I ^ n • ⊤ : Submodule k A) := by
  rw [balancedElement, balancedElement, Ring.inverse_one, mul_one, mul_one, ← map_sub,
    ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← AdicCompletion.eval_of,
    AdicCompletion.of_ofLinearEquiv_symm, map_sub, sub_eq_zero]
  rw [AdicCompletion.eval_apply, AdicCompletion.eval_apply] at h ⊢
  rw [AdicCompletion.map_val_apply, AdicCompletion.map_val_apply, h]

end General

section Algebraic

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- For the ideal `0` the completed tensor square is the tensor square. -/
theorem bijective_of_bot :
    Function.Bijective (AdicCompletion.of (⊥ : Ideal k) (A ⊗[k] A)) :=
  AdicCompletion.of_bijective ⊥ (A ⊗[k] A)

/-- The link, algebraic case. For the ideal `0` and the antipode of a Hopf algebra, the
balanced element is the element `Hopf.balancingElement`. -/
theorem bot_eq_balancingElement (R : A ⊗[k] A) (r : A) :
    balancedElement (⊥ : Ideal k) (antipode k) (AdicCompletion.of ⊥ (A ⊗[k] A) R) r =
      balancingElement k R r := by
  rw [balancedElement, AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of,
    balancingElement]
  congr 1
  induction R using TensorProduct.induction_on with
  | zero => simp [drinfeldElement]
  | tmul a b => simp [drinfeldElement]
  | add x y hx hy => rw [map_add, hx, hy]; simp [drinfeldElement]

/-- Property of the source. The balanced element of a ribbon Hopf algebra is group-like:
`Δ(g) = g ⊗ g`. -/
theorem isGroupLikeElem {R : A ⊗[k] A} {r : A} (hr : IsRibbonElement k R r) :
    IsGroupLikeElem k
      (balancedElement (⊥ : Ideal k) (antipode k) (AdicCompletion.of ⊥ (A ⊗[k] A) R) r) := by
  rw [bot_eq_balancingElement]
  exact isGroupLikeElem_balancingElement hr

/-- Property of the source. The antipode of the balanced element of a ribbon Hopf algebra is
its inverse: `S(g) = g⁻¹`; in particular the balanced element is invertible. -/
theorem antipode_eq_inverse {R : A ⊗[k] A} {r : A} (hr : IsRibbonElement k R r) :
    antipode k
          (balancedElement (⊥ : Ideal k) (antipode k) (AdicCompletion.of ⊥ (A ⊗[k] A) R) r) =
        Ring.inverse
          (balancedElement (⊥ : Ideal k) (antipode k) (AdicCompletion.of ⊥ (A ⊗[k] A) R) r) ∧
      IsUnit (balancedElement (⊥ : Ideal k) (antipode k) (AdicCompletion.of ⊥ (A ⊗[k] A) R) r) := by
  rw [bot_eq_balancingElement]
  exact ⟨antipode_balancingElement hr, (isGroupLikeElem_balancingElement hr).isUnit⟩

/-- Property of the source. Conjugation by the balanced element of a ribbon Hopf algebra is
the square of the antipode: `g x g⁻¹ = S²(x)`. -/
theorem conj_eq_antipode_antipode {R : A ⊗[k] A} {r : A} (hr : IsRibbonElement k R r) (x : A) :
    balancedElement (⊥ : Ideal k) (antipode k) (AdicCompletion.of ⊥ (A ⊗[k] A) R) r * x *
        Ring.inverse
          (balancedElement (⊥ : Ideal k) (antipode k) (AdicCompletion.of ⊥ (A ⊗[k] A) R) r) =
      antipode k (antipode k x) := by
  rw [bot_eq_balancingElement]
  exact (antipode_antipode_eq_balancingElement_conj hr x).symm

/-- Property. The square of the balanced element of a ribbon Hopf algebra is `u S(u)⁻¹`, in
the form `g² S(u) = u`. -/
theorem sq_mul_antipode {R : A ⊗[k] A} {r : A} (hr : IsRibbonElement k R r) :
    balancedElement (⊥ : Ideal k) (antipode k) (AdicCompletion.of ⊥ (A ⊗[k] A) R) r *
        balancedElement (⊥ : Ideal k) (antipode k) (AdicCompletion.of ⊥ (A ⊗[k] A) R) r *
        antipode k (drinfeldElement k R) = drinfeldElement k R := by
  rw [bot_eq_balancingElement]
  exact balancingElement_sq_mul_antipode hr

/-- Property. The balanced element of an invertible `r` is `1` exactly when `r` is the
Drinfeld element. -/
theorem eq_one_iff {R : A ⊗[k] A} {r : A} (hr : IsUnit r) :
    balancedElement (⊥ : Ideal k) (antipode k) (AdicCompletion.of ⊥ (A ⊗[k] A) R) r = 1 ↔
      r = drinfeldElement k R := by
  rw [bot_eq_balancingElement]
  exact balancingElement_eq_one_iff hr

end Algebraic

section Values

variable {k : Type*} [CommRing k]

/-- Value. The balanced element of Sweedler's Hopf algebra with the triangular structure `R_α`
and the ribbon element `1` is the group-like `g`. -/
theorem sweedler {h : k} (hh : 2 * h = 1) (a : k) :
    balancedElement (⊥ : Ideal k) (antipode k)
      (AdicCompletion.of ⊥ (Sweedler k ⊗[k] Sweedler k) (Sweedler.rMatrix h a)) 1 =
        Sweedler.g := by
  rw [bot_eq_balancingElement]
  exact balancingElement_sweedler hh a

/-- The balanced element is not always `1`: in Sweedler's Hopf algebra with the ribbon element
`1` it is not. -/
theorem sweedler_ne_one [Nontrivial k] {h : k} (hh : 2 * h = 1) (a : k) :
    balancedElement (⊥ : Ideal k) (antipode k)
      (AdicCompletion.of ⊥ (Sweedler k ⊗[k] Sweedler k) (Sweedler.rMatrix h a)) 1 ≠ 1 := by
  rw [sweedler hh a]
  exact (Sweedler.one_ne_g one_ne_zero).symm

/-- Value. In the group algebra of the group of order two with the triangular structure
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)`, the balanced element for the ribbon element `1` is `g`
and the balanced element for the ribbon element `g` is `1`. -/
theorem cyclicTwo [Invertible (2 : k)] :
    balancedElement (⊥ : Ideal k) (antipode k)
        (AdicCompletion.of ⊥ (MonoidAlgebra k ℤˣ ⊗[k] MonoidAlgebra k ℤˣ)
          (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1)) (MonoidAlgebra.of k ℤˣ (-1))))
        1 = MonoidAlgebra.of k ℤˣ (-1) ∧
      balancedElement (⊥ : Ideal k) (antipode k)
        (AdicCompletion.of ⊥ (MonoidAlgebra k ℤˣ ⊗[k] MonoidAlgebra k ℤˣ)
          (Bicharacter.rMatrix k (MonoidAlgebra.of k ℤˣ (-1)) (MonoidAlgebra.of k ℤˣ (-1))))
        (MonoidAlgebra.of k ℤˣ (-1)) = 1 := by
  rw [bot_eq_balancingElement, bot_eq_balancingElement]
  exact balancingElement_cyclicTwo

/-- Value. The balanced element for the ribbon element `½ (1 + b + a - b a)` of the quantum
double of the group of order two is `1`, and the balanced element for its second ribbon element
`a v` is the group element `a`. -/
theorem toric [Invertible (2 : k)] :
    balancedElement (⊥ : Ideal k) (antipode k)
        (AdicCompletion.of ⊥ _ (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k)))
        ((⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
          KleinFour.genB k * KleinFour.genA k)) = 1 ∧
      balancedElement (⊥ : Ideal k) (antipode k)
        (AdicCompletion.of ⊥ _ (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k)))
        (KleinFour.genA k * (⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
          KleinFour.genB k * KleinFour.genA k)) = KleinFour.genA k := by
  rw [bot_eq_balancingElement, bot_eq_balancingElement]
  exact ⟨balancingElement_toric, balancingElement_toric_genA_mul⟩

/-- Value. The balanced element for the ribbon element of the group algebra of `ℤ/3` with the
R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is `1`. -/
theorem cyclicThree [Invertible (3 : k)] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    balancedElement (⊥ : Ideal k) (antipode k)
      (AdicCompletion.of ⊥ _ (CyclicThree.rMatrix k ζ (CyclicThree.gen k)))
      ((⅟3 : k) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
        (2 + ζ) • (CyclicThree.gen k + CyclicThree.gen k ^ 2))) = 1 := by
  rw [bot_eq_balancingElement]
  exact balancingElement_cyclicThree hζ

/-- Value. The balanced element of the quantum double of a finite group, whose ribbon element
is the Drinfeld element, is `1`. -/
theorem groupDouble (k : Type*) [Field k] (G : Type*) [Group G] [Fintype G] :
    balancedElement (⊥ : Ideal k) (antipode k)
      (AdicCompletion.of ⊥ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)))
      (drinfeldElement k (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) = 1 := by
  rw [bot_eq_balancingElement]
  exact balancingElement_groupDouble k G

/-- Value. The balanced element of the eight-dimensional ribbon Hopf algebra
`(E(2), R_s, 1 - s xy)` is the group-like element `c`; conjugation by it sends the generator
`x` to `-x`, which is the square of the antipode and not the identity. -/
theorem nicholsTwo {k : Type*} [Field k] {h : k} (hh : 2 * h = 1) (s : k) :
    balancedElement (⊥ : Ideal k) (antipode k)
        (AdicCompletion.of ⊥ _ (NicholsTwo.rMatrix h s))
        ((1 : NicholsTwo k) - s • NicholsTwo.xy) = NicholsTwo.c ∧
      balancedElement (⊥ : Ideal k) (antipode k)
          (AdicCompletion.of ⊥ _ (NicholsTwo.rMatrix h s))
          ((1 : NicholsTwo k) - s • NicholsTwo.xy) * NicholsTwo.x *
          Ring.inverse (balancedElement (⊥ : Ideal k) (antipode k)
            (AdicCompletion.of ⊥ _ (NicholsTwo.rMatrix h s))
            ((1 : NicholsTwo k) - s • NicholsTwo.xy)) = -NicholsTwo.x ∧
      -NicholsTwo.x ≠ (NicholsTwo.x : NicholsTwo k) := by
  rw [bot_eq_balancingElement]
  obtain ⟨h1, h2, h3⟩ := antipode_antipode_nicholsTwo hh s
  exact ⟨balancingElement_nicholsTwo hh s, h1.symm.trans h2, fun h4 => h3 (h2.trans h4)⟩

end Values

section Topological

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The link, topological case. Over `k⟦X⟧` with the ideal `(X)`, the balanced element is
`u r⁻¹` for the Drinfeld element `u` of an element `R` of the `h`-adically completed tensor
square, under the identification of that square with the adic completion of `A ⊗ A`. -/
theorem hadic_eq (S : A →ₗ[k⟦X⟧] A) (R : Hadic.completedTensor k A A) (r : A) :
    balancedElement (Ideal.span {(X : k⟦X⟧)}) S
        (Hadic.completionEquivAdicCompletion k (A ⊗[k⟦X⟧] A) R) r =
      Hadic.drinfeldElement k S R * Ring.inverse r :=
  rfl

/-- Property of the source, topological case. For a universal R-matrix `R` of a topological
Hopf algebra with antipode `S` and a central invertible `r`, the balanced element `g` satisfies
`g x = S²(x) g`. -/
theorem hadic_mul_eq {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}
    {S : A →ₗ[k⟦X⟧] A} {R : Hadic.completedTensor k A A} {r : A} (h : Hadic.IsAntipode k Δ ε S)
    (hR : Hadic.IsUniversalRMatrix k Δ R) (hr : IsUnit r) (hc : ∀ x : A, r * x = x * r) (x : A) :
    balancedElement (Ideal.span {(X : k⟦X⟧)}) S
        (Hadic.completionEquivAdicCompletion k (A ⊗[k⟦X⟧] A) R) r * x =
      S (S x) * balancedElement (Ideal.span {(X : k⟦X⟧)}) S
        (Hadic.completionEquivAdicCompletion k (A ⊗[k⟦X⟧] A) R) r :=
  hR.mul_eq_antipode_antipode_mul k h hr hc
    (by rw [hadic_eq, mul_assoc, Ring.inverse_mul_cancel r hr, mul_one]) x

attribute [local instance] Hadic.isAdicComplete_nicholsTwo

/-- Value, topological case. For `E(2)` over `ℚ⟦X⟧` with the R-matrix `R_X`, whose parameter is
`h = X`, and the ribbon element `1 - X xy`, the balanced element is the group-like `c`. -/
theorem hadic_nicholsTwo :
    balancedElement (Ideal.span {(X : ℚ⟦X⟧)}) (antipode ℚ⟦X⟧)
      (AdicCompletion.of _ _ (NicholsTwo.rMatrix (C (2⁻¹ : ℚ)) (X : ℚ⟦X⟧)))
      ((1 : NicholsTwo ℚ⟦X⟧) - (X : ℚ⟦X⟧) • NicholsTwo.xy) = NicholsTwo.c := by
  rw [← NicholsTwo.balancingElement_rMatrix Hadic.two_mul_C_half (X : ℚ⟦X⟧), balancedElement,
    AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of, balancingElement]
  congr 1

end Topological

end BalancedElementSanity

end Hopf
