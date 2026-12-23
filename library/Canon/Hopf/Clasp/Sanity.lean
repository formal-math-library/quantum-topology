/-
Tests for the clasp element, full twist forms and clasp forms.
-/
import Canon.Hopf.Clasp
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.Clasp
import Canon.Lemmas.Hopf.TwistForm
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Hopf.KleinFour
import Canon.Lemmas.Hopf.CyclicThreeFactorizable
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.GroupSum
import Canon.Lemmas.Hopf.AdInvariantBilinear
import Canon.Lemmas.Hopf.TaftAdInvariant
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.NicholsTwo
import Canon.Lemmas.ComplementaryLemmas.ClaspExamples

/-!
# Tests for the clasp element, full twist forms and clasp forms

* the clasp element: its value on pure tensors, in Sweedler's algebra, for triangular structures;
  its two counits; its invariance under the adjoint action; the square of the antipode on the
  second leg exchanges its legs; it is the universal invariant of the clasp bottom tangle;
* full twist forms: they belong to a ribbon structure, so that for `R = 1 ⊗ 1` on Sweedler's
  algebra there are none; triangular structures, with Sweedler's algebra as an example; they
  take the value `1` at `1`; on a finite-dimensional
  factorizable ribbon Hopf algebra the normalised translates `λ(v⁻¹)⁻¹ λ(v⁻¹ ·)` and
  `λ(v)⁻¹ λ(v ·)` of a left integral are full twist forms, and there are no others; the quantum
  double of the group of order two as an example; the group algebra of `ℤ/3` with the R-matrix
  of a primitive cube root of unity, where `v ≠ v⁻¹`, the full twist forms are the two Gauss
  sums `T₊(g^a) = ζ^(-a²)`, `T₋(g^a) = ζ^(a²)` and may not be exchanged; forms that are not full
  twist forms;
* ad-invariant bilinear forms: `(a, b) ↦ ε(a) f(b)` is ad-invariant exactly when `f` is, which
  gives examples and, in Sweedler's algebra, a form that is not ad-invariant; commutative Hopf
  algebras; evaluated at `1` or at any ad-invariant element, such a form is an ad-invariant
  linear form; `(a, b) ↦ T(a b)` is ad-invariant exactly when `T` is; products of ad-invariant
  linear forms; the quantum traces `(a, b) ↦ tr_V(g a b)` and `(a, b) ↦ tr_V(g a) tr_W(g b)` at a
  pivotal element, in particular at the balancing element of a ribbon Hopf algebra; on a group
  algebra they are the forms invariant under simultaneous conjugation, with the pairing of `g`
  and `g⁻¹` as an example and, on the group algebra of the symmetric group on three letters, a
  form that is not ad-invariant; on Sweedler's algebra, neither commutative nor cocommutative,
  they are the span of five forms, one of which is a product of two linear forms that are not
  ad-invariant; on the Taft algebra of dimension nine, a form that is not ad-invariant with its
  arguments exchanged; the clasp form of the Drinfeld double of any finite-dimensional Hopf
  algebra;
* clasp forms: the multiplication of the ground ring; a clasp form makes the clasp element
  non-degenerate and is unique, and it makes the two legs of the clasp element dual to each
  other; it is symmetric up to the square of the antipode; there is none for `R = 1 ⊗ 1` unless
  the algebra is spanned by `1`; existence and uniqueness for finite-dimensional factorizable
  ribbon Hopf algebras; the bicharacter `ζ^(a b)` of the group algebra of `ℤ/3`; a clasp form
  whose two arguments may not be exchanged.
-/

namespace Hopf.ClaspSanity

open Coalgebra HopfAlgebra TensorProduct

section General

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### The clasp element -/

/-- For `R = a ⊗ b` the clasp element is `S(a) S(b) ⊗ a b`: the second factor of `R₂₁ R` is
`a b`, and the antipode is applied to the first factor `b a`. -/
theorem claspElement_tmul (a b : A) :
    claspElement k (a ⊗ₜ[k] b) = (antipode k a * antipode k b) ⊗ₜ[k] (a * b) :=
  Hopf.claspElement_tmul a b

/-- The clasp element of `R = 1 ⊗ 1` is `1 ⊗ 1`. -/
theorem claspElement_one : claspElement k (1 : A ⊗[k] A) = 1 :=
  Hopf.claspElement_one

/-- For a triangular structure, where `R₂₁ R = 1`, the clasp element is `1 ⊗ 1`. -/
theorem claspElement_of_isTriangular {R : A ⊗[k] A} (hR : IsTriangular k R) :
    claspElement k R = 1 :=
  hR.claspElement_eq_one

/-- Both counits of the clasp element of a universal R-matrix are `1`:
`(ε ⊗ id)(c) = 1 = (id ⊗ ε)(c)`. -/
theorem counit_claspElement {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    TensorProduct.lid k A ((counit (R := k) (A := A)).rTensor A (claspElement k R)) = 1 ∧
      TensorProduct.rid k A ((counit (R := k) (A := A)).lTensor A (claspElement k R)) = 1 :=
  ⟨hR.lid_counit_rTensor_claspElement, hR.rid_counit_lTensor_claspElement⟩

/-- The clasp element of a universal R-matrix is invariant under the adjoint action, in the form
`(id ⊗ (y ▷ ·))(c) = ((S y ▷ ·) ⊗ id)(c)`. -/
theorem adjoint_claspElement {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (y : A) :
    (adjoint k y).lTensor A (claspElement k R) =
      (adjoint k (antipode k y)).rTensor A (claspElement k R) :=
  hR.lTensor_adjoint_claspElement y

/-- The square of the antipode on the second leg flips the clasp element of a universal
R-matrix: `(id ⊗ S²)(c) = c₂₁`. -/
theorem lTensor_antipode_antipode_claspElement {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    (antipode k ∘ₗ antipode k).lTensor A (claspElement k R) =
      TensorProduct.comm k A A (claspElement k R) := by
  have hτmul : ∀ X Y : A ⊗[k] A, TensorProduct.comm k A A (X * Y) =
      TensorProduct.comm k A A X * TensorProduct.comm k A A Y := by
    intro X Y
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]
      | tmul c d => simp
  have hττ : ∀ X : A ⊗[k] A, TensorProduct.comm k A A (TensorProduct.comm k A A X) = X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have hτS : ∀ X : A ⊗[k] A, TensorProduct.map (antipode k) (antipode k)
      (TensorProduct.comm k A A X) =
        TensorProduct.comm k A A (TensorProduct.map (antipode k) (antipode k) X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have h1 : ∀ X : A ⊗[k] A, (antipode k ∘ₗ antipode k).lTensor A ((antipode k).rTensor A X) =
      (antipode k).lTensor A (TensorProduct.map (antipode k) (antipode k) X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have h2 : ∀ X : A ⊗[k] A, TensorProduct.comm k A A ((antipode k).rTensor A X) =
      (antipode k).lTensor A (TensorProduct.comm k A A X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  unfold claspElement
  rw [h1, h2, map_antipode_mul, hR.map_antipode, hτS, hR.map_antipode, hτmul, hττ]

/-- In Sweedler's algebra, where `S x = g x`, `x g = - g x` and `S (1 + g) = 1 + g`, the clasp
element of `x ⊗ (1 + g)` is `(g x - x) ⊗ (x - g x)`. -/
theorem claspElement_sweedler :
    claspElement ℚ ((Sweedler.x : Sweedler ℚ) ⊗ₜ[ℚ] (1 + Sweedler.g)) =
      (Sweedler.gx - Sweedler.x) ⊗ₜ[ℚ] (Sweedler.x - Sweedler.gx) := by
  rw [Hopf.claspElement_tmul]
  congr 1
  · rw [map_add, antipode_one, Sweedler.antipode_x, Sweedler.antipode_g]
    ext <;> simp
  · ext <;> simp

/-- The clasp element is the universal invariant of the clasp bottom tangle: for every `R` and
`v`, the universal invariant of the word `Diagram.Sliced.BottomWord.clasp`, whose two arcs are
hooked into each other, is `c = (S ⊗ id)(R₂₁ R)`, with the first factor of `c` on the component
`0` of the tangle and the second factor on the component `1`. -/
theorem universalInvariant_clasp_eq_claspElement (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v Diagram.Sliced.BottomWord.clasp 2 =
      pairTensor k A (claspElement k R) :=
  Hopf.universalInvariant_clasp R v

/-! ### Full twist forms -/

/-- For `R = 1 ⊗ 1`, where the clasp element is `1 ⊗ 1`, two linear forms are full twist forms
for `v` exactly when `v` is a ribbon element for `1 ⊗ 1`, the forms are ad-invariant,
`T₊(1) 1 = v` and `T₋(1) 1 = v⁻¹`. -/
theorem isFullTwistForms_one_iff (v : A) (Tp Tm : A →ₗ[k] k) :
    IsFullTwistForms k (1 : A ⊗[k] A) v Tp Tm ↔
      IsRibbonElement k (1 : A ⊗[k] A) v ∧ IsAdInvariant k Tp ∧ IsAdInvariant k Tm ∧
        Tp 1 • (1 : A) = v ∧ Tm 1 • (1 : A) = Ring.inverse v :=
  Hopf.isFullTwistForms_one_iff v Tp Tm

/-- For a triangular structure `R`, where the clasp element is `1 ⊗ 1` and `1` is a ribbon
element, the counit, taken twice, is a pair of full twist forms for `v = 1`. -/
theorem isFullTwistForms_counit_of_isTriangular {R : A ⊗[k] A} (hR : IsTriangular k R) :
    IsFullTwistForms k R (1 : A) (counit (R := k) (A := A)) (counit (R := k) (A := A)) :=
  hR.isFullTwistForms_counit

/-- Sweedler's algebra, which is neither commutative nor cocommutative, with its triangular
structure `R_a` and the ribbon element `1`: the counit, taken twice, is a pair of full twist
forms. -/
theorem isFullTwistForms_sweedler (a : ℚ) :
    IsFullTwistForms ℚ (Sweedler.rMatrix (1 / 2 : ℚ) a) (1 : Sweedler ℚ) (counit (R := ℚ))
      (counit (R := ℚ)) :=
  (Sweedler.isTriangular_rMatrix (by norm_num) a).isFullTwistForms_counit

/-- Full twist forms belong to a ribbon Hopf algebra: `v` is a ribbon element for the universal
R-matrix `R`. -/
theorem isRibbonElement_of_isFullTwistForms {R : A ⊗[k] A} {v : A} {Tp Tm : A →ₗ[k] k}
    (h : IsFullTwistForms k R v Tp Tm) : IsRibbonElement k R v ∧ IsUniversalRMatrix k R :=
  ⟨h.isRibbonElement, h.isRibbonElement.toIsUniversalRMatrix⟩

/-- The ribbon structure is part of the notion. On Sweedler's algebra, whose coproduct is not
cocommutative, `1 ⊗ 1` is not a universal R-matrix: the counit, taken twice, is ad-invariant and
sends the clasp element `1 ⊗ 1` of `1 ⊗ 1` to `1`, and yet it is not a pair of full twist forms
for `R = 1 ⊗ 1` and `v = 1`. -/
theorem not_isFullTwistForms_sweedler_one :
    (IsAdInvariant ℚ (counit (R := ℚ) (A := Sweedler ℚ)) ∧
        TensorProduct.lid ℚ (Sweedler ℚ) ((counit (R := ℚ) (A := Sweedler ℚ)).rTensor (Sweedler ℚ)
          (claspElement ℚ (1 : Sweedler ℚ ⊗[ℚ] Sweedler ℚ))) = 1) ∧
      ¬ IsFullTwistForms ℚ (1 : Sweedler ℚ ⊗[ℚ] Sweedler ℚ) 1 (counit (R := ℚ))
        (counit (R := ℚ)) := by
  refine ⟨⟨isAdInvariant_counit, ?_⟩, fun h => ?_⟩
  · rw [Hopf.claspElement_one, Algebra.TensorProduct.one_def]
    simp
  · exact Sweedler.comm_comul_x_ne one_ne_zero
      (isUniversalRMatrix_one_iff.mp h.isRibbonElement.toIsUniversalRMatrix Sweedler.x)

/-- Full twist forms take the value `1` at `1`. -/
theorem apply_one_of_isFullTwistForms {R : A ⊗[k] A} {v : A} {Tp Tm : A →ₗ[k] k}
    (h : IsFullTwistForms k R v Tp Tm) : Tp 1 = 1 ∧ Tm 1 = 1 :=
  h.apply_one

/-- The zero form is not a full twist form over a non-zero ring. -/
theorem not_isFullTwistForms_zero [Nontrivial k] {R : A ⊗[k] A} {v : A} (Tm : A →ₗ[k] k) :
    ¬ IsFullTwistForms k R v 0 Tm := by
  intro h
  have h1 := h.apply_one.1
  rw [LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- In Sweedler's algebra with its triangular structure `R_a` and `v = 1`, the form
`ε + coeffX` sends the clasp element, which is `1 ⊗ 1`, to `1`, as the counit does, but it is not
ad-invariant, since `x ▷ g = 2 x`: it is not a full twist form, neither as `T₊` nor as `T₋`. -/
theorem not_isFullTwistForms_sweedler (a : ℚ) :
    TensorProduct.lid ℚ (Sweedler ℚ)
        ((counit (R := ℚ) (A := Sweedler ℚ) + Sweedler.coeffXLin).rTensor (Sweedler ℚ)
          (claspElement ℚ (Sweedler.rMatrix (1 / 2 : ℚ) a))) = 1 ∧
      ¬ IsFullTwistForms ℚ (Sweedler.rMatrix (1 / 2 : ℚ) a) 1
        (counit (R := ℚ) (A := Sweedler ℚ) + Sweedler.coeffXLin) (counit (R := ℚ)) ∧
      ¬ IsFullTwistForms ℚ (Sweedler.rMatrix (1 / 2 : ℚ) a) 1 (counit (R := ℚ))
        (counit (R := ℚ) (A := Sweedler ℚ) + Sweedler.coeffXLin) := by
  have key : ¬ IsAdInvariant ℚ (counit (R := ℚ) (A := Sweedler ℚ) + Sweedler.coeffXLin) := by
    intro h
    have h1 := h Sweedler.x Sweedler.g
    rw [adjoint_apply, Sweedler.comul_x, map_add, adjointAux_tmul, adjointAux_tmul,
      Sweedler.antipode_g, Sweedler.antipode_x] at h1
    simp at h1
  refine ⟨?_, fun h => key h.isAdInvariant_pos, fun h => key h.isAdInvariant_neg⟩
  rw [(Sweedler.isTriangular_rMatrix (by norm_num) a).claspElement_eq_one,
    Algebra.TensorProduct.one_def]
  simp

/-- In a ribbon Hopf algebra with a left integral `λ`, the translate `λ(v⁻¹ ·)` sends the clasp
element to `λ(v⁻¹) v`. -/
theorem integral_claspElement_pos {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    {lam : A →ₗ[k] k} (hlam : IsLeftIntegralOn k lam) :
    TensorProduct.lid k A ((lam ∘ₗ LinearMap.mulLeft k (Ring.inverse v)).rTensor A
        (claspElement k R)) = lam (Ring.inverse v) • v :=
  hv.lid_rTensor_claspElement_inverse hlam

/-- In a ribbon Hopf algebra with a left integral `λ`, the translate `λ(v ·)` sends the clasp
element to `λ(v) v⁻¹`. -/
theorem integral_claspElement_neg {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    {lam : A →ₗ[k] k} (hlam : IsLeftIntegralOn k lam) :
    TensorProduct.lid k A ((lam ∘ₗ LinearMap.mulLeft k v).rTensor A (claspElement k R)) =
      lam v • Ring.inverse v :=
  hv.lid_rTensor_claspElement hlam

/-! ### Ad-invariant bilinear forms -/

/-- The bilinear form `(a, b) ↦ ε(a) f(b)` is ad-invariant exactly when the linear form `f`
is. -/
theorem isAdInvariant₂_counit_mul_iff (f : A →ₗ[k] k) :
    IsAdInvariant₂ k ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A)) f) ↔
      IsAdInvariant k f :=
  Hopf.isAdInvariant₂_counit_mul_iff f

/-- The bilinear form `(a, b) ↦ ε(a) ε(b)` is ad-invariant. -/
theorem isAdInvariant₂_counit :
    IsAdInvariant₂ k ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A))
      (counit (R := k) (A := A))) :=
  (Hopf.isAdInvariant₂_counit_mul_iff _).mpr isAdInvariant_counit

/-- If `L` is an ad-invariant bilinear form, then `L(·, 1)` is an ad-invariant linear form. -/
theorem isAdInvariant_flip_one {L : A →ₗ[k] A →ₗ[k] k} (hL : IsAdInvariant₂ k L) :
    IsAdInvariant k (L.flip 1) :=
  hL.isAdInvariant_flip_one

/-- An ad-invariant bilinear form, evaluated in its first argument at an ad-invariant element
`x` (one with `y ▷ x = ε(y) x` for all `y`, such as a central element), is an ad-invariant
linear form: `L(x, y ▷ b) = ε(y) L(x, b)`. -/
theorem isAdInvariant_apply_of_adjoint_eq {L : A →ₗ[k] A →ₗ[k] k} (hL : IsAdInvariant₂ k L)
    {x : A} (hx : ∀ y : A, adjoint k y x = counit (R := k) y • x) :
    IsAdInvariant k (L x) := by
  intro y b
  have h := hL y x b
  have hflip : (adjoint k).flip x = (counit (R := k) (A := A)).smulRight x := by
    ext z
    rw [LinearMap.flip_apply, hx, LinearMap.smulRight_apply]
  have hmap : ∀ t : A ⊗[k] A,
      TensorProduct.map ((counit (R := k) (A := A)).smulRight x) ((adjoint k).flip b) t =
        x ⊗ₜ[k] (adjoint k).flip b
          (TensorProduct.lid k A ((counit (R := k) (A := A)).rTensor A t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      rw [TensorProduct.map_tmul, LinearMap.smulRight_apply, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, map_smul, TensorProduct.smul_tmul]
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, h₁, h₂, map_add, map_add, map_add, TensorProduct.tmul_add]
  rw [hflip, hmap, rTensor_counit_comul, TensorProduct.lid_tmul, one_smul,
    TensorProduct.lift.tmul, LinearMap.flip_apply] at h
  exact h

/-- On a commutative Hopf algebra, where the adjoint action is trivial, every bilinear form is
ad-invariant. -/
theorem isAdInvariant₂_of_commutative {B : Type*} [CommRing B] [HopfAlgebra k B]
    (L : B →ₗ[k] B →ₗ[k] k) : IsAdInvariant₂ k L :=
  Hopf.isAdInvariant₂_of_commutative L

/-- In Sweedler's algebra the coordinate along `x` is not ad-invariant, as `x ▷ g = 2 x`, and
so the bilinear form `(a, b) ↦ ε(a) coeffX(b)` is not ad-invariant. -/
theorem not_isAdInvariant₂_sweedler :
    ¬ IsAdInvariant₂ ℚ ((LinearMap.mul ℚ ℚ).compl₁₂ (counit (R := ℚ) (A := Sweedler ℚ))
      Sweedler.coeffXLin) := by
  rw [Hopf.isAdInvariant₂_counit_mul_iff]
  intro h
  have h1 := h Sweedler.x Sweedler.g
  rw [adjoint_apply, Sweedler.comul_x, map_add, adjointAux_tmul, adjointAux_tmul,
    Sweedler.antipode_g, Sweedler.antipode_x] at h1
  simp at h1

/-- The bilinear form `(a, b) ↦ T(a b)` is ad-invariant exactly when the linear form `T` is:
the adjoint action respects products, `∑ (x₁ ▷ a) (x₂ ▷ b) = x ▷ (a b)`. -/
theorem isAdInvariant₂_compr₂_mul_iff (T : A →ₗ[k] k) :
    IsAdInvariant₂ k ((LinearMap.mul k A).compr₂ T) ↔ IsAdInvariant k T :=
  Hopf.isAdInvariant₂_compr₂_mul_iff T

/-- The product `(a, b) ↦ f(a) f'(b)` of two ad-invariant linear forms is an ad-invariant
bilinear form. -/
theorem isAdInvariant₂_mul_of_isAdInvariant {f f' : A →ₗ[k] k} (hf : IsAdInvariant k f)
    (hf' : IsAdInvariant k f') : IsAdInvariant₂ k ((LinearMap.mul k k).compl₁₂ f f') :=
  hf.isAdInvariant₂_mul hf'

/-- Quantum traces give ad-invariant bilinear forms. For a pivotal element `g`, one with
`S² = g · g⁻¹`, and representations of `A` on finite free modules `V` and `W`, the forms
`(a, b) ↦ tr_V(g a b)` and `(a, b) ↦ tr_V(g a) tr_W(g b)` are ad-invariant. -/
theorem isAdInvariant₂_quantumCharacter {g : A} (hg : IsPivotalElem k g) {V W : Type*}
    [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V] [AddCommGroup W]
    [Module k W] [Module.Free k W] [Module.Finite k W] (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) :
    IsAdInvariant₂ k ((LinearMap.mul k A).compr₂ (quantumCharacter ρ g)) ∧
      IsAdInvariant₂ k
        ((LinearMap.mul k k).compl₁₂ (quantumCharacter ρ g) (quantumCharacter σ g)) :=
  ⟨(Hopf.isAdInvariant₂_compr₂_mul_iff _).mpr (hg.isAdInvariant_quantumCharacter ρ),
    (hg.isAdInvariant_quantumCharacter ρ).isAdInvariant₂_mul
      (hg.isAdInvariant_quantumCharacter σ)⟩

/-- In a ribbon Hopf algebra, with universal R-matrix `R`, ribbon element `v` and balancing
element `g = u v⁻¹`, the quantum traces `(a, b) ↦ tr_V(g a b)` and
`(a, b) ↦ tr_V(g a) tr_W(g b)` of finite free representations are ad-invariant bilinear forms. -/
theorem isAdInvariant₂_quantumCharacter_balancingElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) {V W : Type*} [AddCommGroup V] [Module k V] [Module.Free k V]
    [Module.Finite k V] [AddCommGroup W] [Module k W] [Module.Free k W] [Module.Finite k W]
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    IsAdInvariant₂ k
        ((LinearMap.mul k A).compr₂ (quantumCharacter ρ (balancingElement k R v))) ∧
      IsAdInvariant₂ k
        ((LinearMap.mul k k).compl₁₂ (quantumCharacter ρ (balancingElement k R v))
          (quantumCharacter σ (balancingElement k R v))) :=
  isAdInvariant₂_quantumCharacter hv.isPivotalElem_balancingElement ρ σ

/-- On a group algebra the ad-invariant bilinear forms are the forms that are invariant under
simultaneous conjugation: `L(g h g⁻¹, g h' g⁻¹) = L(h, h')` for all group elements. -/
theorem isAdInvariant₂_monoidAlgebra_iff {G : Type*} [Group G]
    (L : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G →ₗ[k] k) :
    IsAdInvariant₂ k L ↔ ∀ g h h' : G,
      L (MonoidAlgebra.of k G (g * h * g⁻¹)) (MonoidAlgebra.of k G (g * h' * g⁻¹)) =
        L (MonoidAlgebra.of k G h) (MonoidAlgebra.of k G h') :=
  Hopf.isAdInvariant₂_monoidAlgebra_iff L

/-- On the group algebra of any group, commutative or not, the form `(a, b) ↦ (a b)₁`, the
coefficient of the unit in the product, is ad-invariant; on group elements it is `1` at
`(g, g⁻¹)` and `0` at `(g, h)` for `h ≠ g⁻¹`. -/
theorem isAdInvariant₂_coeffOne_mul {G : Type*} [Group G] [DecidableEq G] :
    IsAdInvariant₂ k ((LinearMap.mul k (MonoidAlgebra k G)).compr₂ (coeffOne k G)) ∧
      ∀ g h : G, (LinearMap.mul k (MonoidAlgebra k G)).compr₂ (coeffOne k G)
        (MonoidAlgebra.of k G g) (MonoidAlgebra.of k G h) = if h = g⁻¹ then 1 else 0 := by
  have hval : ∀ g h : G, (LinearMap.mul k (MonoidAlgebra k G)).compr₂ (coeffOne k G)
      (MonoidAlgebra.of k G g) (MonoidAlgebra.of k G h) = if h = g⁻¹ then 1 else 0 := by
    intro g h
    rw [LinearMap.compr₂_apply, LinearMap.mul_apply', ← map_mul, MonoidAlgebra.of_apply,
      coeffOne_single]
    exact if_congr (by rw [mul_eq_one_iff_eq_inv', eq_comm]) rfl rfl
  refine ⟨(Hopf.isAdInvariant₂_monoidAlgebra_iff _).mpr fun g h h' => ?_, hval⟩
  rw [hval, hval]
  exact if_congr (by rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, mul_right_inj,
    mul_left_inj]) rfl rfl

/-- On the group algebra of the symmetric group on three letters the form
`(a, b) ↦ (a b)_τ`, the coefficient of the transposition `τ = (0 1)` in the product, is not
ad-invariant: `τ` is conjugate to `(0 2)`. -/
theorem not_isAdInvariant₂_coeff_swap_mul :
    ¬ IsAdInvariant₂ ℚ ((LinearMap.mul ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).compr₂
      (Finsupp.lapply (Equiv.swap (0 : Fin 3) 1) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)) := by
  intro h
  have h1 := (Hopf.isAdInvariant₂_monoidAlgebra_iff _).mp h (Equiv.swap (1 : Fin 3) 2)
    (Equiv.swap (0 : Fin 3) 1) 1
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', MonoidAlgebra.of_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply] at h1
  have e1 : ¬ Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 =
      Equiv.swap (0 : Fin 3) 1 := by
    decide
  simp [MonoidAlgebra.coeffLinearEquiv, MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1
  exact e1 h1

/-- The ad-invariant bilinear forms on Sweedler's algebra, which is neither commutative nor
cocommutative: a bilinear form `L` is ad-invariant exactly when `x` lies in both of its kernels
and `L(g x, 1) = L(g x, g) = L(1, g x) = L(g, g x) = 0`. They are the combinations of the four
forms `(a, b) ↦ a_i b_j` with `i, j ∈ {1, g}` and of `(a, b) ↦ a_gx b_gx`, for the coordinates
along the basis `1`, `g`, `x`, `g x`. -/
theorem isAdInvariant₂_sweedler_iff (L : Sweedler ℚ →ₗ[ℚ] Sweedler ℚ →ₗ[ℚ] ℚ) :
    IsAdInvariant₂ ℚ L ↔
      (∀ a : Sweedler ℚ, L Sweedler.x a = 0 ∧ L a Sweedler.x = 0) ∧
        L Sweedler.gx 1 = 0 ∧ L Sweedler.gx Sweedler.g = 0 ∧ L 1 Sweedler.gx = 0 ∧
          L Sweedler.g Sweedler.gx = 0 :=
  Sweedler.isAdInvariant₂_iff (by norm_num) L

/-- In Sweedler's algebra the form `(a, b) ↦ a_gx b_gx` is ad-invariant, although the coordinate
along `g x` is not an ad-invariant linear form and the form is not invariant in its first
argument alone, `g ▷ (g x) = -(g x)`: the two signs cancel. The comultiplication of the acting
element is what makes it invariant. -/
theorem isAdInvariant₂_sweedler_coeffGX :
    IsAdInvariant₂ ℚ ((LinearMap.mul ℚ ℚ).compl₁₂ (Sweedler.coeffGXLin (R := ℚ))
        Sweedler.coeffGXLin) ∧
      ¬ IsAdInvariant ℚ (Sweedler.coeffGXLin (R := ℚ)) ∧
      (LinearMap.mul ℚ ℚ).compl₁₂ (Sweedler.coeffGXLin (R := ℚ)) Sweedler.coeffGXLin
          (adjoint ℚ Sweedler.g Sweedler.gx) Sweedler.gx ≠
        counit (R := ℚ) (Sweedler.g : Sweedler ℚ) *
          (LinearMap.mul ℚ ℚ).compl₁₂ (Sweedler.coeffGXLin (R := ℚ)) Sweedler.coeffGXLin
            Sweedler.gx Sweedler.gx := by
  refine ⟨(isAdInvariant₂_sweedler_iff _).mpr (by simp), fun h => ?_, ?_⟩
  · have h1 := h Sweedler.g Sweedler.gx
    rw [Sweedler.adjoint_g] at h1
    norm_num at h1
  · rw [Sweedler.adjoint_g]
    norm_num

/-- In Sweedler's algebra the form `(a, b) ↦ a_x b_x` is not ad-invariant, and neither is the
multiplication form `(a, b) ↦ (a b)_x`. -/
theorem not_isAdInvariant₂_sweedler_coeffX :
    ¬ IsAdInvariant₂ ℚ ((LinearMap.mul ℚ ℚ).compl₁₂ (Sweedler.coeffXLin (R := ℚ))
        Sweedler.coeffXLin) ∧
      ¬ IsAdInvariant₂ ℚ ((LinearMap.mul ℚ (Sweedler ℚ)).compr₂ Sweedler.coeffXLin) := by
  constructor
  · intro h
    have h1 := ((isAdInvariant₂_sweedler_iff _).mp h).1 Sweedler.x
    simp at h1
  · intro h
    have h1 := ((isAdInvariant₂_sweedler_iff _).mp h).1 1
    simp at h1

/-- In Sweedler's algebra the multiplication form `(a, b) ↦ (a b)_g` is ad-invariant; it takes
the value `1` at `(g, 1)` and at `(1, g)` and vanishes at `(1, 1)` and at `(g, g)`. -/
theorem isAdInvariant₂_sweedler_coeffG_mul :
    IsAdInvariant₂ ℚ ((LinearMap.mul ℚ (Sweedler ℚ)).compr₂ Sweedler.coeffGLin) ∧
      (LinearMap.mul ℚ (Sweedler ℚ)).compr₂ Sweedler.coeffGLin Sweedler.g 1 = 1 ∧
      (LinearMap.mul ℚ (Sweedler ℚ)).compr₂ Sweedler.coeffGLin 1 Sweedler.g = 1 ∧
      (LinearMap.mul ℚ (Sweedler ℚ)).compr₂ Sweedler.coeffGLin 1 1 = 0 ∧
      (LinearMap.mul ℚ (Sweedler ℚ)).compr₂ Sweedler.coeffGLin Sweedler.g Sweedler.g = 0 := by
  refine ⟨(isAdInvariant₂_sweedler_iff _).mpr (by simp), ?_, ?_, ?_, ?_⟩ <;> simp

/-- The first factor of the coproduct acts on the first argument and the second factor on the
second. On the Taft algebra of dimension nine, with `x g = ζ g x`, the form
`(a, b) ↦ aₓₓ bₓ - ζ aₓ bₓₓ`, for the coordinates along `x` and `x²`, is ad-invariant; with its two
arguments exchanged it is not, unless `3 = 0`. -/
theorem isAdInvariant₂_taft (h : (3 : k) ≠ 0) (ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0}) :
    ∃ L : Taft ζ →ₗ[k] Taft ζ →ₗ[k] k,
      (∀ a b : Taft ζ, L a b = a.c2.c0 * b.c1.c0 - ζ * (a.c1.c0 * b.c2.c0)) ∧
        IsAdInvariant₂ k L ∧ ¬ IsAdInvariant₂ k L.flip :=
  ⟨Taft.skewForm ζ, Taft.skewForm_apply ζ, Taft.isAdInvariant₂_skewForm ζ,
    Taft.not_isAdInvariant₂_flip_skewForm ζ h⟩

/-! ### Clasp forms -/

/-- On the ground ring, with `R = 1 ⊗ 1`, the multiplication is a clasp form. -/
theorem isClaspForm_self : IsClaspForm k (1 : k ⊗[k] k) (LinearMap.mul k k) :=
  Hopf.isClaspForm_self

/-- A clasp form makes the clasp element non-degenerate: the contraction `f ↦ (f ⊗ id)(c)` is
bijective. -/
theorem bijective_of_isClaspForm {R : A ⊗[k] A} {L : A →ₗ[k] A →ₗ[k] k}
    (hL : IsClaspForm k R L) :
    Function.Bijective (fun f : Module.Dual k A =>
      TensorProduct.lid k A (f.rTensor A (claspElement k R))) :=
  hL.bijective

/-- There is at most one clasp form. -/
theorem isClaspForm_unique {R : A ⊗[k] A} {L L' : A →ₗ[k] A →ₗ[k] k} (hL : IsClaspForm k R L)
    (hL' : IsClaspForm k R L') : L = L' :=
  hL.unique hL'

/-- A clasp form makes the two legs of the clasp element dual to each other: if
`c = ∑ i, c' i ⊗ c'' i` with the `c'' i` linearly independent, then `L (c'' j, c' i) = δ_ij`. -/
theorem apply_eq_ite_of_isClaspForm {R : A ⊗[k] A} {L : A →ₗ[k] A →ₗ[k] k}
    (hL : IsClaspForm k R L) {ι : Type*} [Fintype ι] [DecidableEq ι] (c' c'' : ι → A)
    (hc : claspElement k R = ∑ i, c' i ⊗ₜ[k] c'' i) (hli : LinearIndependent k c'') (i j : ι) :
    L (c'' j) (c' i) = if i = j then 1 else 0 := by
  have h := (hL (c'' j)).1
  rw [hc, map_sum, map_sum] at h
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h
  have h0 : ∑ i, (L (c'' j) (c' i) - if i = j then 1 else 0) • c'' i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 i)

/-- The clasp form `L` of a universal R-matrix is symmetric up to the square of the antipode:
`L(x, y) = L(y, S² x)`. -/
theorem apply_comm_of_isClaspForm {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    {L : A →ₗ[k] A →ₗ[k] k} (hL : IsClaspForm k R L) (x y : A) :
    L x y = L y (antipode k (antipode k x)) := by
  have h1 : ∀ t : A ⊗[k] A, TensorProduct.lid k A ((L x).rTensor A
      ((antipode k ∘ₗ antipode k).lTensor A t)) =
      antipode k (antipode k (TensorProduct.lid k A ((L x).rTensor A t))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp
  have h2 : ∀ t : A ⊗[k] A, L y (TensorProduct.lid k A ((L x).rTensor A
      (TensorProduct.comm k A A t))) = L x (TensorProduct.lid k A ((L y).rTensor A t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b => simp [mul_comm]
  rw [← (hL x).1, ← h1, lTensor_antipode_antipode_claspElement hR, h2, (hL y).1, (hL x).1]

/-- For `R = 1 ⊗ 1` a clasp form exists only if the algebra is spanned by `1`. -/
theorem eq_smul_one_of_isClaspForm_one {L : A →ₗ[k] A →ₗ[k] k}
    (hL : IsClaspForm k (1 : A ⊗[k] A) L) (x : A) : x = L x 1 • (1 : A) := by
  have h := (hL x).1
  rw [Hopf.claspElement_one, Algebra.TensorProduct.one_def] at h
  simpa using h.symm

/-- Sweedler's algebra with `R = 1 ⊗ 1` has no clasp form. -/
theorem not_isClaspForm_sweedler (L : Sweedler ℚ →ₗ[ℚ] Sweedler ℚ →ₗ[ℚ] ℚ) :
    ¬ IsClaspForm ℚ (1 : Sweedler ℚ ⊗[ℚ] Sweedler ℚ) L := by
  intro hL
  have h := congrArg Sweedler.coeffG (eq_smul_one_of_isClaspForm_one hL Sweedler.g)
  simp at h

end General

section Field

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- On a finite-dimensional factorizable ribbon Hopf algebra with a non-zero left integral `λ`,
the normalised translates `λ(v⁻¹)⁻¹ λ(v⁻¹ ·)` and `λ(v)⁻¹ λ(v ·)` are full twist forms. -/
theorem isFullTwistForms_integral {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (hF : IsFactorizable k R) {lam : A →ₗ[k] k} (hlam : IsLeftIntegralOn k lam)
    (hlam0 : lam ≠ 0) :
    IsFullTwistForms k R v
      ((lam (Ring.inverse v))⁻¹ • (lam ∘ₗ LinearMap.mulLeft k (Ring.inverse v)))
      ((lam v)⁻¹ • (lam ∘ₗ LinearMap.mulLeft k v)) := by
  obtain ⟨-, -, -, L, -, -, hT, -, -, hLv, hLu⟩ := hv.exists_claspForm hF hlam hlam0
  rwa [hLv, hLu] at hT

/-- On a finite-dimensional factorizable ribbon Hopf algebra with a non-zero left integral, full
twist forms are unique. -/
theorem isFullTwistForms_unique {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (hF : IsFactorizable k R) {lam : A →ₗ[k] k} (hlam : IsLeftIntegralOn k lam)
    (hlam0 : lam ≠ 0) {Tp Tm Tp' Tm' : A →ₗ[k] k} (h : IsFullTwistForms k R v Tp Tm)
    (h' : IsFullTwistForms k R v Tp' Tm') : Tp = Tp' ∧ Tm = Tm' := by
  obtain ⟨-, -, -, L, -, -, -, hp, hm, -, -⟩ := hv.exists_claspForm hF hlam hlam0
  exact ⟨((hp Tp).mp h.apply_pos).trans ((hp Tp').mp h'.apply_pos).symm,
    ((hm Tm).mp h.apply_neg).trans ((hm Tm').mp h'.apply_neg).symm⟩

/-- A finite-dimensional factorizable ribbon Hopf algebra with a non-zero left integral has
exactly one clasp form `L`; it is ad-invariant, and `L(v, ·)`, `L(v⁻¹, ·)` are full twist
forms. -/
theorem exists_unique_isClaspForm {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (hF : IsFactorizable k R) {lam : A →ₗ[k] k} (hlam : IsLeftIntegralOn k lam)
    (hlam0 : lam ≠ 0) :
    ∃ L : A →ₗ[k] A →ₗ[k] k, (∀ L' : A →ₗ[k] A →ₗ[k] k, IsClaspForm k R L' ↔ L' = L) ∧
      IsAdInvariant₂ k L ∧ IsFullTwistForms k R v (L v) (L (Ring.inverse v)) := by
  obtain ⟨-, -, -, L, hL, hLad, hT, -, -, -, -⟩ := hv.exists_claspForm hF hlam hlam0
  exact ⟨L, hL, hLad, hT⟩

/-- A finite-dimensional Hopf algebra with a factorizable universal R-matrix has a clasp form,
and every clasp form of it is ad-invariant; no ribbon element is needed. -/
theorem exists_isClaspForm_of_isFactorizable {R : A ⊗[k] A} (hF : IsFactorizable k R) :
    (∃ L : A →ₗ[k] A →ₗ[k] k, IsClaspForm k R L) ∧
      ∀ L : A →ₗ[k] A →ₗ[k] k, IsClaspForm k R L → IsAdInvariant₂ k L := by
  obtain ⟨L, hL, hLad⟩ := hF.exists_isClaspForm
  exact ⟨⟨L, hL⟩, fun L' hL' => hL'.unique hL ▸ hLad⟩

/-- The Drinfeld double of a finite-dimensional Hopf algebra `H`, which is not commutative as
soon as `H` is not or is not cocommutative, with its canonical R-matrix: it has a clasp form,
and the clasp form is ad-invariant. -/
theorem exists_isClaspForm_drinfeldDouble (H : Type*) [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] :
    ∃ L : DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H →ₗ[k] k,
      IsClaspForm k (DrinfeldDouble.rMatrix k H) L ∧ IsAdInvariant₂ k L :=
  (DrinfeldDouble.isFactorizable_rMatrix k H).exists_isClaspForm

end Field

section Toric

variable {k : Type*} [Field k] [Invertible (2 : k)]

/-- The quantum double of the group of order two, the group algebra of `ℤ/2 × ℤ/2` with the
R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` and the ribbon element `v = ½ (1 + b + a - b a)`,
has a clasp form, which is ad-invariant and gives full twist forms. -/
theorem exists_isClaspForm_toric :
    ∃ L : MonoidAlgebra k (ℤˣ × ℤˣ) →ₗ[k] MonoidAlgebra k (ℤˣ × ℤˣ) →ₗ[k] k,
      IsClaspForm k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k)) L ∧
      IsAdInvariant₂ k L ∧
      IsFullTwistForms k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
        ((⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
          KleinFour.genB k * KleinFour.genA k))
        (L ((⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
          KleinFour.genB k * KleinFour.genA k)))
        (L (Ring.inverse ((⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
          KleinFour.genB k * KleinFour.genA k)))) := by
  have hv : IsRibbonElement k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k))
      ((⅟2 : k) • (1 + KleinFour.genB k + KleinFour.genA k -
        KleinFour.genB k * KleinFour.genA k)) := by
    rw [← Bicharacter.drinfeldElement_rMatrix (KleinFour.genA k)
      (KleinFour.isGroupLikeElem_genB k) (KleinFour.genB_mul_self k)]
    exact (Bicharacter.isUniversalRMatrix_rMatrix (KleinFour.isGroupLikeElem_genA k)
      (KleinFour.isGroupLikeElem_genB k) (KleinFour.genA_mul_self k)
      (KleinFour.genB_mul_self k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
      (Bicharacter.antipode_drinfeldElement_rMatrix (KleinFour.isGroupLikeElem_genA k)
        (KleinFour.genA_mul_self k) (KleinFour.isGroupLikeElem_genB k)
        (KleinFour.genB_mul_self k))
  have hF : IsFactorizable k (Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k)) :=
    ⟨hv.toIsUniversalRMatrix, KleinFour.bijective_contractSnd_comm_rMatrix_mul_rMatrix k⟩
  have hlam0 : coeffOne k (ℤˣ × ℤˣ) ≠ 0 := by
    intro h
    have h1 := LinearMap.congr_fun h 1
    rw [coeffOne_apply] at h1
    simp at h1
  obtain ⟨L, hL, hLad, hT⟩ := exists_unique_isClaspForm hv hF isLeftIntegralOn_coeffOne hlam0
  exact ⟨L, (hL L).mpr rfl, hLad, hT⟩

end Toric

section CyclicThree

variable {k : Type*} [Field k] [Invertible (3 : k)]

/-- In the group algebra of `ℤ/3` with the R-matrix `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a primitive
cube root of unity `ζ`, the clasp element `(S ⊗ id)(R₂₁ R)` is `R` itself: the monodromy is the
same tensor for `ζ²`, and the antipode `g ↦ g²` on the first factor undoes the change. -/
theorem claspElement_cyclicThree {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    claspElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) =
      CyclicThree.rMatrix k ζ (CyclicThree.gen k) :=
  CyclicThree.rTensor_antipode_comm_rMatrix_mul_rMatrix hζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k)

/-- The Drinfeld element `u = ⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))` of this R-matrix is a ribbon
element, with inverse `⅓ ((1 + 2 ζ) + (2 + ζ²) (g + g²))`: here `v = u` is not its own inverse,
unlike the ribbon elements of the group algebras of groups of exponent two. -/
theorem isRibbonElement_cyclicThree {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsRibbonElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
        (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) ∧
      Ring.inverse (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) =
        (⅟3 : k) • ((1 + 2 * ζ) • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
          (2 + ζ ^ 2) • (CyclicThree.gen k + CyclicThree.gen k ^ 2)) ∧
      drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) ≠
        Ring.inverse (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) :=
  ⟨(CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen k)
      (CyclicThree.gen_pow_three k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
      (CyclicThree.antipode_drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
        (CyclicThree.gen_pow_three k)),
    CyclicThree.inverse_drinfeldElement_rMatrix hζ (CyclicThree.isGroupLikeElem_gen k)
      (CyclicThree.gen_pow_three k),
    CyclicThree.drinfeldElement_rMatrix_gen_ne_inverse hζ⟩

/-- Full twist forms where the ribbon element is not its own inverse. In the group algebra of
`ℤ/3` with the R-matrix of a primitive cube root of unity `ζ` and the ribbon element `v = u`,
two linear forms are full twist forms exactly when `T₊` takes the values `1`, `ζ²`, `ζ²` and
`T₋` the values `1`, `ζ`, `ζ` at `1`, `g`, `g²`: `T₊(g^a) = ζ^(-a²)` and `T₋(g^a) = ζ^(a²)`. -/
theorem isFullTwistForms_cyclicThree_iff {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (Tp Tm : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k) :
    IsFullTwistForms k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
        (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) Tp Tm ↔
      (Tp 1 = 1 ∧ Tp (CyclicThree.gen k) = ζ ^ 2 ∧ Tp (CyclicThree.gen k ^ 2) = ζ ^ 2) ∧
        Tm 1 = 1 ∧ Tm (CyclicThree.gen k) = ζ ∧ Tm (CyclicThree.gen k ^ 2) = ζ := by
  constructor
  · intro h
    have hp := h.apply_pos
    have hm := h.apply_neg
    rw [claspElement_cyclicThree hζ] at hp hm
    exact ⟨(CyclicThree.lid_rTensor_rMatrix_gen_eq_drinfeldElement_iff hζ Tp).mp hp,
      (CyclicThree.lid_rTensor_rMatrix_gen_eq_inverse_drinfeldElement_iff hζ Tm).mp hm⟩
  · rintro ⟨hp, hm⟩
    refine ⟨(isRibbonElement_cyclicThree hζ).1, isAdInvariant_of_commutative Tp,
      isAdInvariant_of_commutative Tm, ?_, ?_⟩
    · rw [claspElement_cyclicThree hζ]
      exact (CyclicThree.lid_rTensor_rMatrix_gen_eq_drinfeldElement_iff hζ Tp).mpr hp
    · rw [claspElement_cyclicThree hζ]
      exact (CyclicThree.lid_rTensor_rMatrix_gen_eq_inverse_drinfeldElement_iff hζ Tm).mpr hm

/-- The full twist forms of the group algebra of `ℤ/3` exist, and they may not be exchanged:
the pair `(T₋, T₊)` is not a pair of full twist forms, as `ζ ≠ ζ²`. -/
theorem exists_isFullTwistForms_cyclicThree {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ Tp Tm : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k,
      IsFullTwistForms k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
        (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) Tp Tm ∧
      ¬ IsFullTwistForms k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
        (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) Tm Tp := by
  obtain ⟨Tp, p0, p1, p2⟩ := CyclicThree.exists_linearMap_gen k 1 (ζ ^ 2) (ζ ^ 2)
  obtain ⟨Tm, m0, m1, m2⟩ := CyclicThree.exists_linearMap_gen k 1 ζ ζ
  refine ⟨Tp, Tm, (isFullTwistForms_cyclicThree_iff hζ Tp Tm).mpr ⟨⟨p0, p1, p2⟩, m0, m1, m2⟩,
    fun h => ?_⟩
  have e : ζ ^ 2 = ζ := p1.symm.trans ((isFullTwistForms_cyclicThree_iff hζ Tm Tp).mp h).2.2.1
  have h30 : (3 : k) = 0 := by linear_combination (3 - 2 * ζ) * hζ + (2 * ζ + 1) * e
  exact (Invertible.ne_zero (3 : k)) h30

/-- The values of a clasp form. In the group algebra of `ℤ/3` with the R-matrix
`⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a primitive cube root of unity `ζ`, there is a clasp form, and it is
the bicharacter `L(g^a, g^b) = ζ^(a b)`. -/
theorem exists_isClaspForm_cyclicThree {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ L : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k]
        MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k,
      IsClaspForm k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) L ∧
        ∀ a b : ℕ, L (CyclicThree.gen k ^ a) (CyclicThree.gen k ^ b) = ζ ^ (a * b) := by
  have h3 : (⅟3 : k) * 3 = 1 := invOf_mul_self (3 : k)
  have hz3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  obtain ⟨L, hL⟩ := (CyclicThree.isFactorizable_rMatrix_gen hζ).exists_isClaspForm
  refine ⟨L, hL.1, ?_⟩
  -- the first equation of a clasp form at `x = p + q g + r g²`, solved for the values of `L x`
  have val : ∀ (p q r : k) (x : MonoidAlgebra k (Multiplicative (ZMod 3))),
      x = p • 1 + q • CyclicThree.gen k + r • CyclicThree.gen k ^ 2 →
      L x 1 = p + q + r ∧ L x (CyclicThree.gen k) = p + ζ * q + ζ ^ 2 * r ∧
        L x (CyclicThree.gen k ^ 2) = p + ζ ^ 2 * q + ζ * r := by
    intro p q r x hx
    have h := (hL.1 x).1
    rw [claspElement_cyclicThree hζ, CyclicThree.lid_rTensor_rMatrix, smul_add, smul_add,
      smul_smul, smul_smul, smul_smul] at h
    obtain ⟨e0, e1, e2⟩ := CyclicThree.coeff_eq_of_smul_add_eq k (h.trans hx)
    generalize L x 1 = u at *
    generalize L x (CyclicThree.gen k) = v at *
    generalize L x (CyclicThree.gen k ^ 2) = w at *
    refine ⟨?_, ?_, ?_⟩
    · linear_combination e0 + e1 + e2 - u * h3 - (⅟3 : k) * (v + w) * hζ
    · linear_combination e0 + ζ * e1 + ζ ^ 2 * e2 - v * h3 -
        (⅟3 : k) * (u + 2 * (ζ - 1) * v + (1 - ζ + ζ ^ 2) * w) * hζ
    · linear_combination e0 + ζ ^ 2 * e1 + ζ * e2 - w * h3 -
        (⅟3 : k) * (u + (1 - ζ + ζ ^ 2) * v + 2 * (ζ - 1) * w) * hζ
  intro a b
  rw [pow_eq_pow_mod a (CyclicThree.gen_pow_three k),
    pow_eq_pow_mod b (CyclicThree.gen_pow_three k), pow_eq_pow_mod (a * b) hz3, Nat.mul_mod,
    ← pow_eq_pow_mod _ hz3]
  have ha := Nat.mod_lt a three_pos
  have hb := Nat.mod_lt b three_pos
  generalize a % 3 = i at *
  generalize b % 3 = j at *
  interval_cases i
  · have := val 1 0 0 1 (by simp)
    interval_cases j <;> simp [this]
  · have := val 0 1 0 (CyclicThree.gen k) (by simp)
    interval_cases j <;> simp [this]
  · have := val 0 0 1 (CyclicThree.gen k ^ 2) (by simp)
    interval_cases j <;> simp [this]
    linear_combination -ζ * hz3

/-- The two arguments of a clasp form may not be exchanged. In the group algebra of `ℤ/3` the
clasp element of the two-tensor `1 ⊗ 1 + g ⊗ g` is `1 ⊗ 1 + 2 g² ⊗ g + g ⊗ g²`, and it has a clasp
form with the value `1/2` at `(g, g²)` and the value `1` at `(g², g)`. -/
theorem exists_isClaspForm_ne_flip :
    ∃ L : MonoidAlgebra ℚ (Multiplicative (ZMod 3)) →ₗ[ℚ]
        MonoidAlgebra ℚ (Multiplicative (ZMod 3)) →ₗ[ℚ] ℚ,
      IsClaspForm ℚ (1 + CyclicThree.gen ℚ ⊗ₜ[ℚ] CyclicThree.gen ℚ) L ∧
        L (CyclicThree.gen ℚ) (CyclicThree.gen ℚ ^ 2) = 1 / 2 ∧
        L (CyclicThree.gen ℚ ^ 2) (CyclicThree.gen ℚ) = 1 := by
  have hS := CyclicThree.antipode_eq_sq (CyclicThree.isGroupLikeElem_gen ℚ)
    (CyclicThree.gen_pow_three ℚ)
  have hS2 : antipode ℚ (CyclicThree.gen ℚ * CyclicThree.gen ℚ) = CyclicThree.gen ℚ := by
    rw [antipode_mul_distrib, hS, ← pow_add, pow_succ, CyclicThree.gen_pow_three, one_mul]
  obtain ⟨f₀, a0, a1, a2⟩ := CyclicThree.exists_linearMap_gen ℚ 1 0 0
  obtain ⟨f₁, b0, b1, b2⟩ := CyclicThree.exists_linearMap_gen ℚ 0 1 0
  obtain ⟨f₂, c0, c1, c2⟩ := CyclicThree.exists_linearMap_gen ℚ 0 0 1
  -- the three forms are the coordinates along `1`, `g`, `g²`
  have hx : f₀.smulRight 1 + f₁.smulRight (CyclicThree.gen ℚ) +
      f₂.smulRight (CyclicThree.gen ℚ ^ 2) = LinearMap.id := by
    refine (MonoidAlgebra.basis (Multiplicative (ZMod 3)) ℚ).ext fun i => ?_
    have hi : i = 1 ∨ i = Multiplicative.ofAdd 1 ∨ i = Multiplicative.ofAdd 2 := by
      revert i; decide
    rcases hi with rfl | rfl | rfl
    · rw [CyclicThree.basis_one_eq_one]
      simp [a0, b0, c0]
    · rw [CyclicThree.basis_ofAdd_one]
      simp [a1, b1, c1]
    · rw [CyclicThree.basis_ofAdd_two]
      simp [a2, b2, c2]
  have hc : claspElement ℚ (1 + CyclicThree.gen ℚ ⊗ₜ[ℚ] CyclicThree.gen ℚ) =
      1 ⊗ₜ 1 + (2 : ℚ) • (CyclicThree.gen ℚ ^ 2) ⊗ₜ CyclicThree.gen ℚ +
        CyclicThree.gen ℚ ⊗ₜ (CyclicThree.gen ℚ ^ 2) := by
    simp only [claspElement, Algebra.TensorProduct.one_def, map_add, TensorProduct.comm_tmul,
      add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      LinearMap.rTensor_tmul, antipode_one, hS, hS2, sq]
    module
  refine ⟨f₀.smulRight f₀ + f₁.smulRight ((1 / 2 : ℚ) • f₂) + f₂.smulRight f₁, fun x => ?_, ?_, ?_⟩
  · have h := LinearMap.congr_fun hx x
    rw [hc]
    constructor
    · refine .trans ?_ h
      simp [a0, a1, a2, b0, b1, b2, c0, c1, c2]
    · refine .trans ?_ h
      simp [a0, a1, a2, b0, b1, b2, c0, c1, c2]
      module
  · simp [a2, b1, c1, c2]
  · simp [a2, b1, b2, c2]

end CyclicThree

/-! ### The legs of the comultiplication in an ad-invariant form -/

/-- The order of the two legs of the comultiplication. On Nichols' algebra of dimension eight, with
`λ` the coefficient of `x y`, the form `(a, b) ↦ λ(a b)` is ad-invariant, and `(a, b) ↦ λ(b a)` is
not. -/
theorem isAdInvariant₂_nicholsTwo :
    IsAdInvariant₂ ℚ ((LinearMap.mul ℚ (NicholsTwo ℚ)).compr₂ NicholsTwo.coeffXYLin) ∧
      ¬ IsAdInvariant₂ ℚ
        ((LinearMap.mul ℚ (NicholsTwo ℚ)).flip.compr₂ NicholsTwo.coeffXYLin) := by
  refine ⟨(isAdInvariant₂_compr₂_mul_iff _).2
    ComplementaryLemmas.ClaspExamples.isAdInvariant_coeffXYLin, fun h => ?_⟩
  have h1 := h NicholsTwo.x NicholsTwo.c NicholsTwo.y
  simp [adjoint, NicholsTwo.comul_apply, NicholsTwo.antipode_apply] at h1

end Hopf.ClaspSanity
