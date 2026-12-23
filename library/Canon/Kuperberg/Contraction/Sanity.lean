import Canon.Kuperberg.Contraction
import Canon.Lemmas.Kuperberg.BasisContraction
import Canon.Lemmas.Kuperberg.Contraction
import Canon.Lemmas.Kuperberg.DisjointUnion
import Canon.Lemmas.Kuperberg.GroupAlgebra
import Canon.Lemmas.Kuperberg.ThreeCrossings
import Canon.Lemmas.Kuperberg.TwoCrossings
import Canon.Lemmas.Hopf.GroupSum
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for Kuperberg's contraction

* Values of `Kuperberg.contraction` on the smallest diagrams, for an arbitrary Hopf algebra and
  an arbitrary basis: no circle; circles without crossings; one crossing; two crossings in every
  arrangement. They show which circle carries the coproduct and which the product, and in which
  order the factors are taken. The contraction of a code in which every crossing lies once on a
  lower and once on an upper circle does not depend on the basis.
* `Kuperberg.contraction` with the data of the source: a crossing with a power of the antipode;
  the normalisation `μ e = 1`; a cancelling pair of crossings, identity and antipode; a right
  integral on a lower circle absorbs a second lower circle; with integrals of an involutory
  Hopf algebra, two crossings give `Tr(S)`; for a group algebra the contraction counts
  colourings, for the lens space `L(p, 1)` the elements with `g ^ p = 1`, and for the cyclic
  group of order three the pair of crossings gives `1` without and `3` with the antipode.
* Three crossings met in opposite orders by the two circles, for arbitrary endomorphisms.
* The contraction of a disjoint union of codes is the product of the contractions.

The scalar of a code, `Kuperberg.IsValue.codeValue`, is tested with `Kuperberg.IsValue`.
-/

namespace Kuperberg

open WithConv Module Coalgebra TensorProduct

section General

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι : Type*} [Fintype ι]

/-- Value. The diagram without circles and without crossings has the value `1`. -/
theorem contraction_empty (b : Basis ι k H) (f : Fin 0 → H →ₗ[k] H) :
    contraction b [] [] f = 1 := by
  simp [contraction, circleWeight]

/-- Value. One lower circle and one upper circle without crossings: the counit of the vector of
the lower circle times the value at `1` of the form of the upper circle. -/
theorem contraction_no_crossing (b : Basis ι k H) (v : H) (φ : H →ₗ[k] k)
    (f : Fin 0 → H →ₗ[k] H) :
    contraction b [(v, [])] [(φ, [])] f = counit v * φ 1 := by
  simp [contraction, circleWeight]

/-- Value. One lower circle with vector `v` and one upper circle with form `φ`, crossing once:
the form applied to the image of the vector under the endomorphism of the crossing. -/
theorem contraction_one_crossing (b : Basis ι k H) (v : H) (φ : H →ₗ[k] k)
    (f : Fin 1 → H →ₗ[k] H) :
    contraction b [(v, [0])] [(φ, [0])] f = φ (f 0 v) := by
  simp only [contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [sum_fin_one_arrow (fun i => (toConv (b.coord i)) v * φ (f 0 (b i)))]
  exact sum_coord_mul_apply b v (φ ∘ₗ f 0)

/-- Value. Two lower circles with vectors `v` and `w`, each crossing the one upper circle once:
the form of the upper circle applied to the product of the two images, in the order in which
the upper circle meets the crossings. -/
theorem contraction_two_lower_one_upper (b : Basis ι k H) (v w : H) (φ : H →ₗ[k] k)
    (f : Fin 2 → H →ₗ[k] H) :
    contraction b [(v, [0]), (w, [1])] [(φ, [0, 1])] f = φ (f 0 v * f 1 w) := by
  simp only [contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [sum_fin_two_arrow (fun i j => (toConv (b.coord i)) v * (toConv (b.coord j)) w *
    φ (f 0 (b i) * f 1 (b j)))]
  exact sum_coord_mul_coord_mul_apply b v w
    ((LinearMap.mul k H).compl₁₂ (f 0) (f 1) |>.compr₂ φ)

/-- Value. The same two lower circles, met by the upper circle in the other order: the product is
taken in the other order. -/
theorem contraction_two_lower_one_upper_swap (b : Basis ι k H) (v w : H) (φ : H →ₗ[k] k)
    (f : Fin 2 → H →ₗ[k] H) :
    contraction b [(v, [0]), (w, [1])] [(φ, [1, 0])] f = φ (f 1 w * f 0 v) := by
  simp only [contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [sum_fin_two_arrow (fun i j => (toConv (b.coord i)) v * (toConv (b.coord j)) w *
    φ (f 1 (b j) * f 0 (b i)))]
  exact sum_coord_mul_coord_mul_apply b v w
    (((LinearMap.mul k H).compl₁₂ (f 1) (f 0) |>.compr₂ φ).flip)

/-- Value. One lower circle with vector `v` crossing two upper circles with forms `φ` and `ψ`:
in Sweedler notation `∑ φ (f₀ v₁) * ψ (f₁ v₂)`, the first factor of the coproduct of `v` going
to the first crossing on the lower circle. -/
theorem contraction_one_lower_two_upper (b : Basis ι k H) (v : H) (φ ψ : H →ₗ[k] k)
    (f : Fin 2 → H →ₗ[k] H) :
    contraction b [(v, [0, 1])] [(φ, [0]), (ψ, [1])] f =
      LinearMap.mul' k k (TensorProduct.map (φ ∘ₗ f 0) (ψ ∘ₗ f 1) (comul v)) := by
  simp only [contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [sum_fin_two_arrow (fun i j => (toConv (b.coord i) * toConv (b.coord j)) v *
    (φ (f 0 (b i)) * ψ (f 1 (b j))))]
  have h := sum_coord_coord_mul_apply b (comul (R := k) v)
    ((LinearMap.mul k k).compl₁₂ (φ ∘ₗ f 0) (ψ ∘ₗ f 1))
  rw [show TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (φ ∘ₗ f 0) (ψ ∘ₗ f 1)) =
    LinearMap.mul' k k ∘ₗ TensorProduct.map (φ ∘ₗ f 0) (ψ ∘ₗ f 1) from
      TensorProduct.ext' fun x y => by simp] at h
  exact h

/-- Value. One lower circle with vector `v` and one upper circle with form `φ`, crossing twice,
the upper circle meeting the two crossings in the same order as the lower circle: in Sweedler
notation `∑ φ (f₀ v₁ * f₁ v₂)`. -/
theorem contraction_two_crossings (b : Basis ι k H) (v : H) (φ : H →ₗ[k] k)
    (f : Fin 2 → H →ₗ[k] H) :
    contraction b [(v, [0, 1])] [(φ, [0, 1])] f =
      φ (LinearMap.mul' k H (TensorProduct.map (f 0) (f 1) (comul v))) := by
  simp only [contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [sum_fin_two_arrow (fun i j => (toConv (b.coord i) * toConv (b.coord j)) v *
    φ (f 0 (b i) * f 1 (b j)))]
  have h := sum_coord_coord_mul_apply b (comul (R := k) v)
    ((LinearMap.mul k H).compl₁₂ (f 0) (f 1) |>.compr₂ φ)
  rw [show TensorProduct.lift ((LinearMap.mul k H).compl₁₂ (f 0) (f 1) |>.compr₂ φ) =
    φ ∘ₗ LinearMap.mul' k H ∘ₗ TensorProduct.map (f 0) (f 1) from
      TensorProduct.ext' fun x y => by simp] at h
  exact h

/-- Property. The contraction of a decorated code in which every crossing occurs exactly once
on the lower circles and exactly once on the upper circles does not depend on the basis. -/
theorem contraction_basis_independent {ι' X : Type*} [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] [Fintype X] [DecidableEq X] (b : Basis ι k H) (b' : Basis ι' k H)
    (lower : List (H × List X)) (upper : List ((H →ₗ[k] k) × List X)) (f : X → H →ₗ[k] H)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) :
    contraction b lower upper f = contraction b' lower upper f :=
  contraction_eq_of_basis b b' lower upper f hl hu

end General

/-! ### The source's data: integrals, the antipode at the crossings, group algebras -/

section SourceAntipode

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι : Type*} [Fintype ι]

/-- Value (a crossing with a power of the antipode). One lower circle with vector `e` and one
upper circle with form `μ`, crossing once, the crossing carrying the power `S ^ n` of the
antipode: the value is `μ (S ^ n e)`. For a co-integral `e` and an integral `μ` this is the
source's rule at a single crossing. -/
theorem contraction_one_crossing_antipode_pow (b : Basis ι k H) (e : H) (μ : H →ₗ[k] k) (n : ℕ) :
    contraction b [(e, [0])] [(μ, [0])] (fun _ : Fin 1 => HopfAlgebra.antipode k ^ n) =
      μ ((HopfAlgebra.antipode k ^ n) e) :=
  contraction_one_crossing b e μ _

/-- Value (the genus one diagram of the 3-sphere with the source's normalisation). When
`μ e = 1`, one lower circle with `e` and one upper circle with `μ`, crossing once with the
identity at the crossing, have the value `1`. -/
theorem contraction_one_crossing_of_apply_eq_one (b : Basis ι k H) {e : H} {μ : H →ₗ[k] k}
    (h : μ e = 1) :
    contraction b [(e, [0])] [(μ, [0])] (fun _ : Fin 1 => LinearMap.id) = 1 := by
  rw [contraction_one_crossing]
  simpa using h

/-- Value (a cancelling pair of crossings, identity then antipode). One lower circle with vector
`e` and one upper circle with form `μ`, crossing twice in the same order, the first crossing
carrying the identity and the second the antipode: the value is `ε(e) * μ(1)`, that of the two
circles pulled apart, by the antipode law `∑ e₁ * S(e₂) = ε(e)`. -/
theorem contraction_id_antipode (b : Basis ι k H) (e : H) (μ : H →ₗ[k] k) :
    contraction b [(e, [0, 1])] [(μ, [0, 1])] ![LinearMap.id, HopfAlgebra.antipode k] =
      counit e * μ 1 := by
  rw [contraction_two_crossings]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← LinearMap.lTensor_def, HopfAlgebra.mul_antipode_lTensor_comul_apply,
    Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]

/-- Value (a cancelling pair of crossings, antipode then identity). With the antipode at the
first crossing and the identity at the second the value is again `ε(e) * μ(1)`, by the antipode
law `∑ S(e₁) * e₂ = ε(e)`. -/
theorem contraction_antipode_id (b : Basis ι k H) (e : H) (μ : H →ₗ[k] k) :
    contraction b [(e, [0, 1])] [(μ, [0, 1])] ![HopfAlgebra.antipode k, LinearMap.id] =
      counit e * μ 1 := by
  rw [contraction_two_crossings]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← LinearMap.rTensor_def, HopfAlgebra.mul_antipode_rTensor_comul_apply,
    Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]

/-- Property (a co-integral absorbs). Two lower circles with vectors `Λ` and `w`, each crossing
the one upper circle once with the identity, `Λ` first: if `Λ` is a right integral in `H`, the
value is `ε(w) * φ(Λ)`, that of the diagram in which the second lower circle is pulled off. -/
theorem contraction_two_lower_of_isRightIntegral (b : Basis ι k H) {Λ : H}
    (hΛ : Hopf.IsRightIntegral k Λ) (w : H) (φ : H →ₗ[k] k) :
    contraction b [(Λ, [0]), (w, [1])] [(φ, [0, 1])] (fun _ : Fin 2 => LinearMap.id) =
      counit w * φ Λ := by
  rw [contraction_two_lower_one_upper]
  simp [hΛ w]

end SourceAntipode

section SourceIntegral

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
variable {ι : Type*} [Fintype ι]

/-- Value (real projective three-space, with integrals). For a left integral `Λ` in a
finite-dimensional involutory Hopf algebra whose dimension is not zero in the field and a left
integral `μ` on it with `μ Λ = 1`, one lower circle with `Λ` and one upper circle with `μ`,
crossing twice in the same order, have the value `Tr(S)`, the trace of the antipode, when both
crossings carry the identity and also when both carry the antipode. -/
theorem contraction_two_crossings_eq_trace_antipode (hS : Hopf.IsInvolutory k A)
    (hd : (finrank k A : k) ≠ 0) (b : Basis ι k A) {Λ : A} {μ : A →ₗ[k] k}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1) :
    contraction b [(Λ, [0, 1])] [(μ, [0, 1])] (fun _ : Fin 2 => LinearMap.id) =
        LinearMap.trace k A (HopfAlgebra.antipode k) ∧
      contraction b [(Λ, [0, 1])] [(μ, [0, 1])] (fun _ : Fin 2 => HopfAlgebra.antipode k) =
        LinearMap.trace k A (HopfAlgebra.antipode k) := by
  constructor
  · have h := codeValue_pair_eq_trace_antipode hS hd b hΛ hμ h1 1
    simpa [IsValue.codeValue] using h
  · have h := codeValue_pair_eq_trace_antipode hS hd b hΛ hμ h1 (-1)
    have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
    simpa [IsValue.codeValue, hne] using h

end SourceIntegral

section SourceGroupAlgebra

variable {k G : Type*} [CommSemiring k] [Group G] [DecidableEq G] [Fintype G]

/-- Example (group algebras). For the group algebra of a finite group `G`, with the sum of the
group on every lower circle, the coefficient of the unit on every upper circle, and the identity
or the antipode at a crossing according to a sign, the contraction of a code whose lower circles
all have a crossing is the number of ways of attaching an element of `G` to every crossing so
that the element is constant along every lower circle and the product along every upper
circle, of the elements or their inverses according to the signs, is `1`. -/
theorem contraction_groupAlgebra {X : Type*} [Fintype X] [DecidableEq X]
    (lower upper : List (List X)) (ε : X → ℤˣ) (hl : ∀ c ∈ lower, c ≠ []) :
    contraction (MonoidAlgebra.basis G k) (lower.map fun c => (Hopf.groupSum k G, c))
        (upper.map fun c => (Hopf.coeffOne k G, c))
        (fun x => if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k) =
      ((Finset.univ.filter fun a : X → G =>
          (∀ c ∈ lower, ∀ x ∈ c, ∀ y ∈ c, a x = a y) ∧
            ∀ c ∈ upper, (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod = 1).card : k) :=
  codeValue_groupAlgebra_eq_card lower upper ε hl

/-- Example (group algebras, lens spaces). For the group algebra of a finite group `G`, with the
sum of the group on the lower circle, the coefficient of the unit on the upper circle and the
identity at the `p ≥ 1` crossings of the genus one diagram of the lens space `L(p, 1)`, the
value is the number of `g` in `G` with `g ^ p = 1`: the number of homomorphisms from the
fundamental group, cyclic of order `p`, to `G`. -/
theorem contraction_groupAlgebra_lens (p : ℕ) (hp : p ≠ 0) :
    contraction (MonoidAlgebra.basis G k) [(Hopf.groupSum k G, List.finRange p)]
        [(Hopf.coeffOne k G, List.finRange p)] (fun _ : Fin p => LinearMap.id) =
      ((Finset.univ.filter fun g : G => g ^ p = 1).card : k) := by
  have h := codeValue_groupAlgebra_finRange_eq_card (k := k) (G := G) p hp
  simpa [IsValue.codeValue] using h

/-- Value (group algebras, the antipode decides). With the identity at the first and the
antipode at the second of two crossings of one lower and one upper circle, the value for the
group algebra of `G` is the order of `G`: every `g` contributes `g * g⁻¹ = 1`. -/
theorem contraction_groupAlgebra_id_antipode :
    contraction (MonoidAlgebra.basis G k) [(Hopf.groupSum k G, [0, 1])]
        [(Hopf.coeffOne k G, [0, 1])] ![LinearMap.id, HopfAlgebra.antipode k] =
      (Fintype.card G : k) := by
  rw [contraction_id_antipode, Hopf.counit_groupSum, MonoidAlgebra.one_def,
    Hopf.coeffOne_single]
  simp

end SourceGroupAlgebra

/-- Value (the cyclic group of order three). For its rational group algebra, two crossings of
one lower and one upper circle give `1` when both carry the identity, the number of `g` with
`g ^ 2 = 1`, and `3` when the second carries the antipode: a rule without the antipode at
crossings gives another number. -/
theorem contraction_groupAlgebra_zmod_three :
    contraction (MonoidAlgebra.basis (Multiplicative (ZMod 3)) ℚ)
        [(Hopf.groupSum ℚ (Multiplicative (ZMod 3)), [0, 1])]
        [(Hopf.coeffOne ℚ (Multiplicative (ZMod 3)), [0, 1])]
        (fun _ : Fin 2 => LinearMap.id) = 1 ∧
      contraction (MonoidAlgebra.basis (Multiplicative (ZMod 3)) ℚ)
        [(Hopf.groupSum ℚ (Multiplicative (ZMod 3)), [0, 1])]
        [(Hopf.coeffOne ℚ (Multiplicative (ZMod 3)), [0, 1])]
        ![LinearMap.id, HopfAlgebra.antipode ℚ] = 3 := by
  constructor
  · have h := contraction_groupAlgebra_lens (k := ℚ) (G := Multiplicative (ZMod 3)) 2 two_ne_zero
    have hc : (Finset.univ.filter fun g : Multiplicative (ZMod 3) => g ^ 2 = 1).card = 1 := by
      decide
    have e : List.finRange 2 = [(0 : Fin 2), 1] := rfl
    rw [hc, e] at h
    simpa using h
  · rw [contraction_groupAlgebra_id_antipode]
    simp

/-! ### Three crossings met in opposite orders, and disjoint unions -/

section ThreeCrossings

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι : Type*} [Fintype ι]

/-- Value (three crossings met in opposite orders). One lower circle with vector `v` and one
upper circle with form `φ`, crossing three times, the upper circle meeting the crossings in the
order opposite to the lower circle: in Sweedler notation `∑ φ (f₂ v₃ * f₁ v₂ * f₀ v₁)`, the
coproduct along the lower circle and the product along the upper circle, each in the order of
its own circle. -/
theorem contraction_three_crossings_opposite (b : Basis ι k H) (v : H) (φ : H →ₗ[k] k)
    (f : Fin 3 → H →ₗ[k] H) :
    contraction b [(v, [0, 1, 2])] [(φ, [2, 1, 0])] f =
      φ (TensorProduct.lift (LinearMap.mul k H).flip
        (TensorProduct.map (f 0)
          (TensorProduct.lift (LinearMap.mul k H).flip ∘ₗ TensorProduct.map (f 1) (f 2) ∘ₗ
            Coalgebra.comul)
          (Coalgebra.comul v))) :=
  contraction_three_crossings_reversed b v φ f

end ThreeCrossings

section ConnectedSum

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι : Type*} [Fintype ι]

/-- Property (disjoint union). The contraction of the disjoint union of two decorated codes,
with crossings `X ⊕ Y`, the circles of both and no crossing between them, is the product of the
two contractions, whatever the vectors, the forms and the endomorphisms of the crossings. -/
theorem contraction_disjoint_union {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (b : Basis ι k H)
    (lower₁ : List (H × List X)) (upper₁ : List ((H →ₗ[k] k) × List X)) (f₁ : X → H →ₗ[k] H)
    (lower₂ : List (H × List Y)) (upper₂ : List ((H →ₗ[k] k) × List Y)) (f₂ : Y → H →ₗ[k] H) :
    contraction b
        ((lower₁.map fun c => (c.1, c.2.map Sum.inl)) ++
          lower₂.map fun c => (c.1, c.2.map Sum.inr))
        ((upper₁.map fun c => (c.1, c.2.map Sum.inl)) ++
          upper₂.map fun c => (c.1, c.2.map Sum.inr))
        (Sum.elim f₁ f₂) =
      contraction b lower₁ upper₁ f₁ * contraction b lower₂ upper₂ f₂ :=
  contraction_sum b lower₁ upper₁ f₁ lower₂ upper₂ f₂

end ConnectedSum

end Kuperberg
