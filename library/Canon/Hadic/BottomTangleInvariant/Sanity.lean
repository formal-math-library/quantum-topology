/-
Tests of the universal invariant of a bottom tangle for a ribbon Hopf algebra.
-/
import Canon.Hadic.BottomTangleInvariant
import Canon.Hadic.UniversalInvariant.Sanity
import Canon.Lemmas.Hadic.BottomTangleInvariant
import Canon.Lemmas.Hadic.OrdinaryInvariant
import Canon.Lemmas.Hopf.TangleBeads
import Canon.Lemmas.Hopf.UniversalInvariantMoves

/-!
# Tests for `Canon.Hadic.BottomTangleInvariant`

* On a diagram of a bottom tangle the invariant is also the product of the beads met when each
  component is read in the other direction, from its left end point.
* The trivial bottom tangles have the invariant `1`.
* For `R = a ⊗̂ b` the arc with a positive curl has the invariant `S(a) κ⁻¹ S(b)` and the arc with
  a curl through a minimum `S(a) κ b`: these show which factor sits on which strand, where `S`
  is applied, which power of `κ` is put where, and the order of the product.
* A word that draws no bottom tangle with the given number of components has the value `0`.
* The zigzag, another diagram of the trivial arc, has the invariant `κ κ⁻¹`, which is that of the
  trivial arc when `κ` is invertible.
* When `S` reverses products the clasp has the invariant `(S ⊗̂ id)(R₂₁ R)`.
* For a Hopf algebra over `k⟦X⟧` and an invertible two-tensor of the algebraic tensor square the
  invariant is the image of the algebraic one, `Hopf.universalInvariant` over `k⟦X⟧`.
* The ordinary case: a Hopf algebra `H` over `k` is an algebra over `k⟦X⟧` on which `X` acts as
  zero, and no Hopf algebra over `k⟦X⟧`.  Its tensor square and its tensor powers of positive
  order over `k` are the completed ones, and the invariant is the image of the algebraic one,
  `Hopf.universalInvariant` over `k`; for a ribbon Hopf algebra over `k` the arc with a positive
  curl has the invariant `v⁻¹`.
* In a ribbon Hopf algebra the arcs with a positive and a negative curl have the invariants `v⁻¹`
  and `v`, whichever diagram is used for either curl, and two crossings that cancel may be
  removed.
* The invariants `v⁻¹` of the arc with a positive curl and `(S ⊗ id)(R₂₁ R)` of the clasp are
  invariant under the adjoint action.
* The functions on `ℤ/2 × ℤ/2`: the arc with a positive curl has the invariant `a ↦ (-1)^(a₁ a₂)`
  and the clasp `∑ δ_a ⊗̂ χ_a`.
-/

namespace Hadic.BottomTangleInvariantSanity

open PowerSeries TensorProduct Diagram.Sliced BottomWord UniversalInvariantSanity

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-! ### The other reading of a diagram -/

/-- On a diagram of a bottom tangle the universal invariant, which follows each component along
its direction from its right end point and multiplies the labels backwards, is the product of
the beads met when each component is followed against its direction from its left end point. -/
theorem bottomTangleInvariant_eq_beadProduct (S : A →ₗ[k⟦X⟧] A)
    (R : completedTensor k A A) (κ : A) {w : List (List Diagram.Elementary)} {n : ℕ}
    (hw : IsBottomTangle w n) :
    bottomTangleInvariant k S R κ w n = beadProduct k S R κ n (bottomBeads w n) :=
  Hadic.bottomTangleInvariant_eq_beadProduct k S R κ hw

/-! ### Values read off diagrams -/

/-- A diagram of a bottom tangle with one component is none with two, and the value there is the
default `0`. -/
theorem bottomTangleInvariant_trivial_one_two (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (κ : A) : bottomTangleInvariant k S R κ (trivial 1) 2 = 0 :=
  if_neg (by decide)

/-- The diagram of two trivial arcs is none of a bottom tangle with one component: read with one,
it has the value `0`, and not that of its first arc. -/
theorem bottomTangleInvariant_trivial_two_one (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (κ : A) : bottomTangleInvariant k S R κ (trivial 2) 1 = 0 :=
  if_neg (by decide)

/-- Every word that draws no bottom tangle with the given number of components has the value
`0`. -/
theorem bottomTangleInvariant_of_not_isBottomTangle (S : A →ₗ[k⟦X⟧] A)
    (R : completedTensor k A A) (κ : A) {w : List (List Diagram.Elementary)} {n : ℕ}
    (hw : ¬ IsBottomTangle w n) : bottomTangleInvariant k S R κ w n = 0 :=
  if_neg hw

/-- The trivial bottom tangle with one component has the invariant `1`. -/
theorem bottomTangleInvariant_trivial_one (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (κ : A) : bottomTangleInvariant k S R κ (trivial 1) 1 = 1 :=
  (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
    (universalInvariant_trivial_one k S R κ)

/-- The trivial bottom tangle with two components has the invariant `1`. -/
theorem bottomTangleInvariant_trivial_two (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (κ : A) : bottomTangleInvariant k S R κ (trivial 2) 2 = 1 :=
  (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
    (universalInvariant_trivial_two k S R κ)

/-- For `R = a ⊗̂ b` the arc with a positive curl has the invariant `S(a) κ⁻¹ S(b)`.  Along the
component the factor `b` is met first, then the maximum, then `a`, and the product is written
from right to left; both strands of the crossing are directed upwards, so `S` is applied to both
factors; the maximum, passed from left to right, carries `κ⁻¹`. -/
theorem bottomTangleInvariant_kink_tmul (S : A →ₗ[k⟦X⟧] A) (a b κ : A) :
    bottomTangleInvariant k S (tmul k a b) κ kink 1 =
      toCompletion k _
        (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S a * Ring.inverse κ * S b) :=
  (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
    (universalInvariant_kink_tmul k S a b κ)

/-- For `R = a ⊗̂ b` the arc with a curl through a minimum has the invariant `S(a) κ b`: `S` is
applied only on the strand directed upwards, and a minimum passed from left to right carries
`κ`, not its inverse. -/
theorem bottomTangleInvariant_curl_tmul (S : A →ₗ[k⟦X⟧] A) (a b κ : A) :
    bottomTangleInvariant k S (tmul k a b) κ curl 1 =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S a * κ * b) :=
  (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
    (universalInvariant_curl_tmul k S a b κ)

/-- The arc with a zigzag has the invariant `κ κ⁻¹`, whatever `S` and `R` are: no element is put
on a maximum passed from right to left. -/
theorem bottomTangleInvariant_zigzag (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (κ : A) :
    bottomTangleInvariant k S R κ zigzag 1 =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => κ * Ring.inverse κ) :=
  (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
    (universalInvariant_zigzag k S R κ)

/-- Two diagrams of one tangle.  For an invertible `κ` the zigzag and the diagram without
crossings, minima or second maximum, both of which draw the trivial arc, have the same
invariant. -/
theorem bottomTangleInvariant_zigzag_eq_trivial (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    {κ : A} (hκ : IsUnit κ) :
    bottomTangleInvariant k S R κ zigzag 1 = bottomTangleInvariant k S R κ (trivial 1) 1 := by
  rw [bottomTangleInvariant_trivial_one]
  exact (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
    (universalInvariant_zigzag_of_isUnit k S R hκ)

/-- When `S` reverses products, as an antipode does, the clasp has the invariant
`(S ⊗̂ id)(R₂₁ R) = ∑ S(α) S(β') ⊗̂ α' β`, the clasp element of the sources, for every two-tensor
`R = ∑ α ⊗ β = ∑ α' ⊗ β'` of the completed tensor square. -/
theorem bottomTangleInvariant_clasp (S : A →ₗ[k⟦X⟧] A) (hS : ∀ x y : A, S (x * y) = S y * S x)
    (R : completedTensor k A A) (κ : A) :
    bottomTangleInvariant k S R κ clasp 2 = pairPower k (claspElement k S R) :=
  (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
    (universalInvariant_clasp k S hS R κ)

/-- The clasp for a pure tensor `R = a ⊗̂ b`, when `S` reverses products: the value is the image
of `S a * S b ⊗ a * b`.  Each component carries one factor from each of the two crossings, the
first factor `a` of one and the second factor `b` of the other; on the first component `S` is
applied to both, on the second to neither. -/
theorem bottomTangleInvariant_clasp_tmul (S : A →ₗ[k⟦X⟧] A)
    (hS : ∀ x y : A, S (x * y) = S y * S x) (a b κ : A) :
    bottomTangleInvariant k S (tmul k a b) κ clasp 2 =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ ![S a * S b, a * b]) := by
  rw [bottomTangleInvariant_clasp k S hS, CoreSanity.claspElement_tmul_of_map_mul k S hS,
    pairPower_tmul]

/-! ### The ordinary case -/

section Ordinary

/-- The hypotheses of the ordinary case can be met.  Every algebra `H` over `k` is an algebra
over `k⟦X⟧`, compatibly with its structure over `k`, on which `X` acts as zero: a power series
acts through its constant coefficient.  Every `k`-linear map of `H`, such as an antipode, is
then linear over `k⟦X⟧`. -/
theorem exists_algebra_X_eq_zero (H : Type*) [Ring H] [Algebra k H] :
    ∃ _ : Algebra k⟦X⟧ H, IsScalarTower k k⟦X⟧ H ∧ algebraMap k⟦X⟧ H X = 0 ∧
      ∀ f : H →ₗ[k] H, ∃ f' : H →ₗ[k⟦X⟧] H, ∀ x, f' x = f x := by
  obtain ⟨i, h1, h2⟩ := exists_algebra_powerSeries_X_eq_zero k H
  exact ⟨i, h1, h2, exists_linearMap_powerSeries_eq k h2⟩

/-- There is no Hopf algebra over `k⟦X⟧` on which `X` acts as zero, unless `k` is the zero ring:
the counit, which is a homomorphism of `k⟦X⟧`-algebras to `k⟦X⟧`, sends the image of `X` to
`X`.  This is why the ordinary case takes a Hopf algebra over `k`. -/
theorem algebraMap_X_ne_zero_of_hopfAlgebra [Nontrivial k] {H : Type*} [Ring H]
    [HopfAlgebra k⟦X⟧ H] : algebraMap k⟦X⟧ H X ≠ 0 := fun hX => by
  have h := Bialgebra.counit_algebraMap (R := k⟦X⟧) (A := H) (X : k⟦X⟧)
  rw [hX, map_zero] at h
  exact X_ne_zero h.symm

variable {H : Type*} [Ring H] [HopfAlgebra k H] [Algebra k⟦X⟧ H] [IsScalarTower k k⟦X⟧ H]

/-- The ordinary case.  Let `H` be a Hopf algebra over `k`, seen as an algebra over `k⟦X⟧` on
which `X` acts as zero, and `S'` its antipode, seen as a `k⟦X⟧`-linear map.  Then the tensor
square of `H` over `k` is its completed tensor square, its tensor powers of positive order over
`k` are its completed tensor powers, so that all sums are finite, and for an invertible
two-tensor `R` of `H ⊗ H` the invariant of a diagram of a bottom tangle is the algebraic
universal invariant `Hopf.universalInvariant` of the Hopf algebra `H` over `k`. -/
theorem bottomTangleInvariant_ordinary (hX : algebraMap k⟦X⟧ H X = 0) (S' : H →ₗ[k⟦X⟧] H)
    (hS : ∀ x, S' x = HopfAlgebra.antipode k x) {R : H ⊗[k] H} (hR : IsUnit R) (v : H)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hw : IsBottomTangle w n) :
    (Function.Bijective fun x : H ⊗[k] H =>
        toCompletion k (H ⊗[k⟦X⟧] H) (Hopf.squareBaseChange k k⟦X⟧ x)) ∧
      (n ≠ 0 → Function.Bijective fun x : ⨂[k] _ : Fin n, H =>
        toCompletion k (⨂[k⟦X⟧] _ : Fin n, H) (Hopf.powerBaseChange k k⟦X⟧ n x)) ∧
      bottomTangleInvariant k S' (toCompletion k (H ⊗[k⟦X⟧] H) (Hopf.squareBaseChange k k⟦X⟧ R))
          (Hopf.balancingElement k R v) w n =
        toCompletion k _ (Hopf.powerBaseChange k k⟦X⟧ n (Hopf.universalInvariant k R v w n)) :=
  ⟨toCompletion_squareBaseChange_bijective k hX,
    fun hn => toCompletion_powerBaseChange_bijective k hX hn,
    (bottomTangleInvariant_eq_beadProduct k _ _ _ hw).trans
      (universalInvariant_squareBaseChange k S' hS hR v hw)⟩

/-- A value in the ordinary case.  In a ribbon Hopf algebra `H` over `k` with universal R-matrix
`R` and ribbon element `v`, seen as an algebra over `k⟦X⟧`, the arc with a positive curl has the
invariant `v⁻¹`. -/
theorem bottomTangleInvariant_kink_ordinary (S' : H →ₗ[k⟦X⟧] H)
    (hS : ∀ x, S' x = HopfAlgebra.antipode k x) {R : H ⊗[k] H} {v : H}
    (hv : Hopf.IsRibbonElement k R v) :
    bottomTangleInvariant k S' (toCompletion k (H ⊗[k⟦X⟧] H) (Hopf.squareBaseChange k k⟦X⟧ R))
        (Hopf.balancingElement k R v) kink 1 =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => Ring.inverse v) := by
  rw [bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide : IsBottomTangle kink 1),
    universalInvariant_squareBaseChange k S' hS (isUnit_iff_exists.mpr
      ⟨_, hv.toIsUniversalRMatrix.mul_antipode_rTensor,
        hv.toIsUniversalRMatrix.antipode_rTensor_mul⟩) v (by decide : IsBottomTangle kink 1),
    Hopf.universalInvariant_kink hv, Hopf.powerBaseChange_tprod]

end Ordinary

/-! ### Hopf algebras over the power series ring -/

section Ribbon

variable {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]

/-- For a Hopf algebra over `k⟦X⟧`, an invertible two-tensor `R` of the algebraic tensor square,
where all sums are finite, and the balancing element of `R` and `v`, the invariant of a diagram
of a bottom tangle is the image in the completed tensor power of the algebraic universal
invariant `Hopf.universalInvariant`, an element of the tensor power. -/
theorem bottomTangleInvariant_toCompletion {R : H ⊗[k⟦X⟧] H} (hR : IsUnit R) (v : H)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hw : IsBottomTangle w n) :
    bottomTangleInvariant k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (Hopf.balancingElement k⟦X⟧ R v) w n =
      toCompletion k _ (Hopf.universalInvariant k⟦X⟧ R v w n) :=
  (bottomTangleInvariant_eq_beadProduct k _ _ _ hw).trans
    (universalInvariant_toCompletion k hR v hw)

/-! ### Ribbon Hopf algebras -/

/-- In a ribbon Hopf algebra over `k⟦X⟧` with ribbon element `v` the arc with a positive curl
has the invariant `v⁻¹`. -/
theorem bottomTangleInvariant_kink_of_isRibbonElement {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) :
    bottomTangleInvariant k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (Hopf.balancingElement k⟦X⟧ R v) kink 1 =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => Ring.inverse v) :=
  (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
    (universalInvariant_kink_of_isRibbonElement k hv)

/-- The invariant does not depend on the diagram.  In a ribbon Hopf algebra over `k⟦X⟧` with
ribbon element `v` the two diagrams of the arc with a negative curl, through a maximum and
through a minimum, both have the invariant `v`. -/
theorem bottomTangleInvariant_kinkNeg_eq_curl {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) :
    bottomTangleInvariant k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
          (Hopf.balancingElement k⟦X⟧ R v) kinkNeg 1 =
        toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => v) ∧
      bottomTangleInvariant k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
          (Hopf.balancingElement k⟦X⟧ R v) curl 1 =
        toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => v) :=
  ⟨(bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
      (universalInvariant_kinkNeg_of_isRibbonElement k hv),
    (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
      (universalInvariant_curl_of_isRibbonElement k hv)⟩

/-- The invariant does not depend on the diagram, again.  In a ribbon Hopf algebra over `k⟦X⟧`
with ribbon element `v` the arc with a positive curl drawn on the other side, where both strands
are directed downwards at the crossing and `S` is applied to neither factor, has the invariant
`v⁻¹` of the arc with a positive curl. -/
theorem bottomTangleInvariant_kinkLeft_of_isRibbonElement {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) :
    bottomTangleInvariant k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (Hopf.balancingElement k⟦X⟧ R v) kinkLeft 1 =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => Ring.inverse v) := by
  rw [bottomTangleInvariant_toCompletion k (isUnit_iff_exists.mpr
      ⟨_, hv.toIsUniversalRMatrix.mul_antipode_rTensor,
        hv.toIsUniversalRMatrix.antipode_rTensor_mul⟩) v (by decide : IsBottomTangle kinkLeft 1),
    Hopf.universalInvariant_kinkLeft hv]

/-- A move of the diagram.  For a Hopf algebra over `k⟦X⟧` and an invertible two-tensor `R` of
the algebraic tensor square, the two arcs with two crossings that cancel have the invariant of
the two arcs without crossings: the factors of `R⁻¹` at the `crossNeg` cancel those of `R` at
the `crossPos`. -/
theorem bottomTangleInvariant_reidemeisterTwo {R : H ⊗[k⟦X⟧] H} (hR : IsUnit R) (v : H) :
    bottomTangleInvariant k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (Hopf.balancingElement k⟦X⟧ R v) reidemeisterTwo 2 =
      bottomTangleInvariant k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (Hopf.balancingElement k⟦X⟧ R v) (trivial 2) 2 := by
  rw [bottomTangleInvariant_trivial_two,
    bottomTangleInvariant_toCompletion k hR v (by decide : IsBottomTangle reidemeisterTwo 2),
    Hopf.universalInvariant_reidemeisterTwo hR, map_one]

/-- The invariant lies in the invariant part.  In a ribbon Hopf algebra over `k⟦X⟧` the
invariant `v⁻¹` of the arc with a positive curl is invariant under the left adjoint action:
`y ▷ v⁻¹ = ε(y) v⁻¹` for all `y`. -/
theorem adjoint_bottomTangleInvariant_kink {R : H ⊗[k⟦X⟧] H} {v : H}
    (hv : Hopf.IsRibbonElement k⟦X⟧ R v) (y : H) :
    bottomTangleInvariant k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
          (Hopf.balancingElement k⟦X⟧ R v) kink 1 =
        toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => Ring.inverse v) ∧
      Hopf.adjoint k⟦X⟧ y (Ring.inverse v) = Coalgebra.counit (R := k⟦X⟧) y • Ring.inverse v :=
  ⟨(bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
      (universalInvariant_kink_of_isRibbonElement k hv),
    hv.adjoint_inverse y⟩

/-- The invariant lies in the invariant part, for two components.  In a Hopf algebra over
`k⟦X⟧` with universal R-matrix `R` the clasp has the invariant `c = (S ⊗ id)(R₂₁ R)`, an element
of the tensor square, and `c` is invariant under the action of `H` on `H ⊗ H` through the
coproduct and the left adjoint action: `∑ (y₁ ▷ c') ⊗ (y₂ ▷ c'') = ε(y) c` for `c = ∑ c' ⊗ c''`
and `Δ y = ∑ y₁ ⊗ y₂`. -/
theorem adjoint_bottomTangleInvariant_clasp {R : H ⊗[k⟦X⟧] H}
    (hR : Hopf.IsUniversalRMatrix k⟦X⟧ R) (v y : H) :
    bottomTangleInvariant k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R)
          (Hopf.balancingElement k⟦X⟧ R v) clasp 2 =
        toCompletion k _ (Hopf.pairTensor k⟦X⟧ H (Hopf.claspElement k⟦X⟧ R)) ∧
      TensorProduct.map₂ (Hopf.adjoint k⟦X⟧) (Hopf.adjoint k⟦X⟧)
          (Coalgebra.comul (R := k⟦X⟧) y) (Hopf.claspElement k⟦X⟧ R) =
        Coalgebra.counit (R := k⟦X⟧) y • Hopf.claspElement k⟦X⟧ R := by
  refine ⟨?_, hR.map₂_adjoint_claspElement y⟩
  rw [bottomTangleInvariant_toCompletion k (isUnit_iff_exists.mpr
      ⟨_, hR.mul_antipode_rTensor, hR.antipode_rTensor_mul⟩) v
      (by decide : IsBottomTangle clasp 2),
    Hopf.universalInvariant_clasp]

end Ribbon

/-! ### The functions on `ℤ/2 × ℤ/2` -/

section Quad

open QuadFun

variable (k : Type) [CommRing k]

attribute [local instance] QuadFun.isAdicComplete

/-- In the algebra of functions on `ℤ/2 × ℤ/2`, with its universal R-matrix, the identity as
antipode and the balancing element `1`, the arc with a positive curl has the invariant
`a ↦ (-1)^(a₁ a₂)`, the ribbon element. -/
theorem bottomTangleInvariant_kink_quadFun :
    bottomTangleInvariant k LinearMap.id (QuadFun.rMatrix k) (1 : QuadFun k) kink 1 =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => ribbon k) :=
  (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
    (universalInvariant_kink_quadFun k)

/-- In the algebra of functions on `ℤ/2 × ℤ/2` the clasp has the invariant `∑ δ_a ⊗̂ χ_a`. -/
theorem bottomTangleInvariant_clasp_quadFun :
    bottomTangleInvariant k LinearMap.id (QuadFun.rMatrix k) (1 : QuadFun k) clasp 2 =
      pairPower k (∑ a, tmul k (dirac k a) (chi k a)) :=
  (bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide)).trans
    (universalInvariant_clasp_quadFun k)

end Quad

end Hadic.BottomTangleInvariantSanity
