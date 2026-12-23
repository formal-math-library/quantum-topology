import Canon.KLR.DividedModule
import Canon.KLR.DividedProjective
import Canon.Lemmas.KLR.DividedPowerFactorial
import Canon.Lemmas.KLR.DividedSequenceIdempotent
import Canon.Lemmas.KLR.IndecomposableProjective
import Canon.Lemmas.KLR.K0.Bar
import Canon.Lemmas.KLR.K0.DivClass
import Canon.Lemmas.KLR.K0.PairingDivided
import Canon.Lemmas.KLR.NilHeckeClass

/-!
# Tests for the projective module of a divided power sequence

The module `P_i = R(ν) ψ(1_i) {-⟨i⟩}` of `KLRAlgebra.divModule`, for every commutative ring `k`
and every homogeneous datum with `i · i = 2`, and for the algebras of a graph over a field.

* Its elements and its grading: the elements `y` of `R(ν)` with `y ψ(1_i) = y`, an element of
  degree `n + ⟨i⟩` of `R(ν)` having degree `n`; the generator `ψ(1_i)` has degree `-⟨i⟩`.
* Values: the weight of `i^(2) j` is `2i + j`; `P_∅` gives the unit of `K₀(R)` and `P_i = R(i)`
  for a vertex `i`; on the representation `k²` of the nilHecke algebra `R(2i)` the graded trace
  of `P_{i^(2)}` is `q⁻¹`; `P_{ii} ≅ P_{i^(2)}{1} ⊕ P_{i^(2)}{-1}` and
  `[a]! [P_{i^(a)}] = [P_i]^a` in `K₀(R)`; `(1 - q²)(1 - q⁴) ([P_{i^(2)}], [P_{i^(2)}]) = 1`.
* Properties: the class of `P_{ij}` is the product of the classes of `P_i` and `P_j`; the class
  of `P_i` is fixed by the bar involution; the shifts of `P_i` have pairwise different classes.
* The module is isomorphic to the left ideal `KLRAlgebra.dividedProjective`, and its class is
  `KLRAlgebra.K0.divClass`.
-/

namespace KLRAlgebra.DividedModuleSanity

universe u v

open CategoryTheory GradedModuleCatB KTheory.GradedK0 IdemModule LaurentPolynomial

open scoped DirectSum

section General

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [hc : Fact (∀ i j, c i j = c j i)] [hd : Fact (∀ i, c i i = 2)]

/-- Value. The weight of the module of the sequence `i^(2) j` is `2i + j`. -/
theorem fst_divModule_two_one (i j : I) : (divModule c Q [(i, 2), (j, 1)]).1 = {i, i, j} := by
  change divContent [(i, 2), (j, 1)] = _
  simp [divContent, two_nsmul]

/-- The elements of `P_i` are the elements `y` of `R(ν)` with `y ψ(1_i) = y`. -/
theorem exists_apply_eq_iff (w : List (I × ℕ)) (y : KLRAlgebra Q (divContent w)) :
    (∃ x : (divModule c Q w).2.obj, x.1 () = y) ↔
      y * psi Q (divContent w) (divIdem Q w) = y := by
  constructor
  · rintro ⟨x, rfl⟩
    have h := congrFun x.2 ()
    simpa [Matrix.vecMul, dotProduct] using h
  · intro h
    exact ⟨⟨fun _ => y, funext fun _ => by simpa [Matrix.vecMul, dotProduct] using h⟩, rfl⟩

/-- The grading of `P_i` is that of `R(ν)` shifted by `-⟨i⟩`: an element has degree `n` in `P_i`
exactly when it has degree `n + ⟨i⟩` in `R(ν)`. -/
theorem mem_deg_iff (w : List (I × ℕ)) (n : ℤ) (x : (divModule c Q w).2.obj) :
    x ∈ (divModule c Q w).2.obj.deg n ↔ x.1 () ∈ grading c Q (divContent w) (n + divShift w) := by
  rw [← sub_neg_eq_add]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- The generator `ψ(1_i)` is an element of degree `-⟨i⟩` of `P_i`. -/
theorem exists_apply_eq_psi (w : List (I × ℕ)) :
    ∃ e : (divModule c Q w).2.obj, e.1 () = psi Q (divContent w) (divIdem Q w) ∧
      e ∈ (divModule c Q w).2.obj.deg (-divShift w) :=
  ⟨row (divMatrix_mul_self Q w) (), coe_row _ _ _,
    row_mem_piece _ (divMatrix_mul_self Q w) (divMatrix_isHomog c Q w (-divShift w)) ()⟩

/-- The module `P_i` is isomorphic to the left ideal `R(ν) ψ(1_i)` with its grading shifted by
`-⟨i⟩`, the module `KLRAlgebra.dividedProjective` of the sequence. -/
theorem nonempty_iso_dividedProjective (w : List (I × ℕ)) :
    Nonempty (dividedProjective c Q w ≅ (divModule c Q w).2.obj) := by
  have hpsi : psi Q (divContent w) (divIdem Q w) = psi Q (divContent w) (dividedSeqIdem Q w) := by
    rw [dividedSeqIdem_eq_divIdem]
  let N := IdemModule.gradedModule (grading c Q (divContent w)) (fun _ : Unit => -divShift w)
    (Matrix.of fun _ _ : Unit => psi Q (divContent w) (divIdem Q w))
    (divMatrix_isHomog c Q w (-divShift w))
  have hvec : ∀ v : Unit → KLRAlgebra Q (divContent w),
      Matrix.vecMul v (Matrix.of fun _ _ : Unit => psi Q (divContent w) (divIdem Q w)) =
        fun _ => v () * psi Q (divContent w) (dividedSeqIdem Q w) := fun v => by
    funext u
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.univ_unique,
      Finset.sum_singleton]
    rw [hpsi]
  let e : dividedProjective c Q w ≃ₗ[KLRAlgebra Q (divContent w)] N :=
    { toFun := fun x => ⟨fun _ => x.1, by
        show Matrix.vecMul (fun _ => x.1) _ = fun _ => x.1
        rw [hvec]
        exact funext fun _ => x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => ⟨v.1 (), by
        have h := congrFun ((hvec v.1).symm.trans v.2) ()
        exact h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨isoOfLinearEquiv (M := dividedProjective c Q w) (N := N) e
    fun n x => ⟨fun h _ => h, fun h => h ()⟩⟩

/-- Value. On the representation `k²` of the nilHecke algebra `R(2i)`, whose basis vectors have
the degrees `0` and `2`, the graded trace of the class of `P_{i^(2)}` is `q⁻¹`: the idempotent
`ψ(e_{i,2})` acts as the projection to the vector of degree `0`, and the grading is shifted
down by `⟨i^(2)⟩ = 1`. -/
theorem nilTrace_of_divModule_two (i : I) (h : (divModule c Q [(i, 2)]).1 = {i, i}) :
    K0.nilTrace c Q i h (KTheory.SplitK0.of (divModule c Q [(i, 2)]).2) = T (-1) := by
  have h' : divContent [(i, 2)] = ({i, i} : Multiset I) := h
  let a₀ : Fin (Multiset.card (divContent [(i, 2)]) - 1) :=
    ⟨0, by rw [K0.card_divContent_two]; decide⟩
  have hψ : psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]) =
      crossSum Q a₀ * dotSum Q (lo a₀) := by
    rw [K0.divIdem_two]
    exact psi_congr_nilIdem_two Q i _ a₀
  have h5 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k) 0 0 = 1 := rfl
  have h6 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k) 1 1 = 0 := rfl
  have key : K0.nilTrace c Q i h' (ofMatrix (fun _ : Unit => -divShift [(i, 2)])
      (Matrix.of fun _ _ : Unit => psi Q (divContent [(i, 2)]) (divIdem Q [(i, 2)]))
      (divMatrix_mul_self Q [(i, 2)]) (divMatrix_isHomog c Q [(i, 2)] (-divShift [(i, 2)]))) =
      T (-1) := by
    rw [K0.nilTrace_ofMatrix_single, hψ, nilRep_congr_crossSum_mul_dotSum, h5, h6,
      K0.divShift_two, map_one, map_zero, one_mul, zero_mul, add_zero]
  exact key

variable [DecidableEq I]

/-- The class of `P_i` in `K₀(R) = ⨁_ν K₀(R(ν))` is `KLRAlgebra.K0.divClass`. -/
theorem of_divModule_eq_divClass (w : List (I × ℕ)) :
    DirectSum.of (K₀ c Q) (divModule c Q w).1 (KTheory.SplitK0.of (divModule c Q w).2) =
      K0.divClass c Q w :=
  rfl

/-- Value. The module of the empty sequence gives the unit of `K₀(R)`, the class of
`R(0) = k`. -/
theorem of_divModule_nil :
    DirectSum.of (K₀ c Q) (divModule c Q ([] : List (I × ℕ))).1
      (KTheory.SplitK0.of (divModule c Q ([] : List (I × ℕ))).2) = 1 :=
  K0.divClass_nil c Q

/-- Value. For a single vertex `i` the module `P_i` has the class of `R(i)` as a module over
itself. -/
theorem of_divModule_single (i : I) :
    DirectSum.of (K₀ c Q) (divModule c Q [(i, 1)]).1
        (KTheory.SplitK0.of (divModule c Q [(i, 1)]).2) =
      DirectSum.of (K₀ c Q) {i}
        (KTheory.GradedK0.of (regular (grading c Q ({i} : Multiset I))) isFGProjective_regular) :=
  K0.divClass_single_eq_of_regular c Q i

/-- Value. `P_{ii} ≅ P_{i^(2)}{1} ⊕ P_{i^(2)}{-1}`, the example of Khovanov and Lauda, in
`K₀(R)`: the class of `P_{ii}` is `q + q⁻¹` times the class of `P_{i^(2)}`. -/
theorem of_divModule_single_single (i : I) :
    DirectSum.of (K₀ c Q) (divModule c Q [(i, 1), (i, 1)]).1
        (KTheory.SplitK0.of (divModule c Q [(i, 1), (i, 1)]).2) =
      (T 1 + T (-1) : ℤ[T;T⁻¹]) • DirectSum.of (K₀ c Q) (divModule c Q [(i, 2)]).1
        (KTheory.SplitK0.of (divModule c Q [(i, 2)]).2) :=
  K0.divClass_single_single c Q i

/-- Value. `[a]! [P_{i^(a)}] = [P_i]^a` in the ring `K₀(R)`: the module `P_{i ⋯ i} = R(a i)` is
the direct sum of `a!` shifted copies of `P_{i^(a)}`, whose shifts have the balanced quantum
factorial as generating function. -/
theorem qFactorial_smul_of_divModule (i : I) (a : ℕ) :
    (QuantumGroup.qFactorial (isUnit_T (R := ℤ) 1).unit a : ℤ[T;T⁻¹]) •
        DirectSum.of (K₀ c Q) (divModule c Q [(i, a)]).1
          (KTheory.SplitK0.of (divModule c Q [(i, a)]).2) =
      DirectSum.of (K₀ c Q) (divModule c Q [(i, 1)]).1
        (KTheory.SplitK0.of (divModule c Q [(i, 1)]).2) ^ a :=
  K0.qFactorial_smul_divClass c Q i a

/-- Property. The class of `P_{ij}`, for the concatenation of two sequences, is the product of
the classes of `P_i` and `P_j`: the module `P_{ij}` is induced from their outer tensor
product. -/
theorem of_divModule_append (w w' : List (I × ℕ)) :
    DirectSum.of (K₀ c Q) (divModule c Q (w ++ w')).1
        (KTheory.SplitK0.of (divModule c Q (w ++ w')).2) =
      DirectSum.of (K₀ c Q) (divModule c Q w).1 (KTheory.SplitK0.of (divModule c Q w).2) *
        DirectSum.of (K₀ c Q) (divModule c Q w').1 (KTheory.SplitK0.of (divModule c Q w').2) :=
  K0.divClass_append c Q w w'

/-- Property. The class of `P_i` is fixed by the bar involution of `K₀(R)`: the module `P_i`
is isomorphic to its dual `Hom(P_i, R(ν))^ψ`, which is what the shift by `-⟨i⟩` is for. -/
theorem bar_of_divModule (w : List (I × ℕ)) :
    K0.bar c Q (DirectSum.of (K₀ c Q) (divModule c Q w).1
        (KTheory.SplitK0.of (divModule c Q w).2)) =
      DirectSum.of (K₀ c Q) (divModule c Q w).1 (KTheory.SplitK0.of (divModule c Q w).2) :=
  K0.bar_divClass c Q w

end General

section Graph

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

/-- Non-example. For a graph, the classes of the shifts `P_i{a}` of the module of a sequence are
pairwise different: `P_i` is not isomorphic to a shift of itself. -/
theorem T_smul_of_divModule_injective_graph (w : List (I × ℕ)) :
    Function.Injective fun a : ℤ => (T a : ℤ[T;T⁻¹]) •
      DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G))
        (divModule (graphForm G) (graphDatum (k := k) G) w).1
        (KTheory.SplitK0.of (divModule (graphForm G) (graphDatum (k := k) G) w).2) :=
  K0.T_smul_divClass_injective_graph G k w

/-- Value. `(1 - q²)(1 - q⁴) ([P_{i^(2)}], [P_{i^(2)}]) = 1` for a vertex `i` of a graph: the
pairing of the class of `P_{i^(2)}` with itself is the graded dimension of the symmetric
polynomials in two variables of degree `2`. -/
theorem isGdimPairing_apply_of_divModule_two
    {B : (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+
      (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) →+ LaurentSeries ℤ}
    (hB : K0.IsGdimPairing (graphForm G) (graphDatum (k := k) G) B) (i : I) :
    (1 - HahnSeries.single 2 (1 : ℤ)) * (1 - HahnSeries.single 4 1) *
        B (DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G))
            (divModule (graphForm G) (graphDatum (k := k) G) [(i, 2)]).1
            (KTheory.SplitK0.of (divModule (graphForm G) (graphDatum (k := k) G) [(i, 2)]).2))
          (DirectSum.of (K₀ (graphForm G) (graphDatum (k := k) G))
            (divModule (graphForm G) (graphDatum (k := k) G) [(i, 2)]).1
            (KTheory.SplitK0.of (divModule (graphForm G) (graphDatum (k := k) G) [(i, 2)]).2)) =
      1 :=
  K0.IsGdimPairing.apply_divClass_two_graph G hB i

end Graph

end KLRAlgebra.DividedModuleSanity
