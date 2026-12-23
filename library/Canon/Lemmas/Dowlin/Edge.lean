/-
From a cube of circle algebras to the reduced Khovanov complex.
-/
import Canon.Khovanov.Reduced
import Canon.Lemmas.Dowlin.EdgeGauge
import Canon.Lemmas.Khovanov.Incidence

/-!
# The cube of circle algebras with a marked arc killed is the reduced Khovanov complex

Let `D` be a diagram code and let polynomials `z s c` in the arcs act along the edges of the cube
between the algebras of the circles, with Khovanov's degrees, anticommuting around every square
and nonzero on the edges whose later crossings take prescribed values.  Then, with the variable
of a marked arc killed and the vertices rescaled, the cube is the reduced Khovanov complex
of `D`.

## Main declarations

* `Dowlin.circleChain`: families of polynomials as chains of the reduced Khovanov complex.
* `Dowlin.circleChain_eq_zero_iff`, `Dowlin.circleChain_surjective`,
  `Dowlin.delta_of_circleChain_ne_zero`: its kernel, its image and its gradings.
* `Dowlin.exists_scale_circleChain`: it carries the edge maps to the reduced differential.
-/

open MvPolynomial Function KhovanovB Diagram

namespace Dowlin

variable {D : PD}

/-- The chain of the reduced complex given by a polynomial in the arcs at every state and a
scalar at every state: the scaled coefficients of the square-free monomials of the labels. -/
noncomputable def circleChain (pt : D.Edge) (η : D.State → ℚ) :
    (D.State → MvPolynomial D.Edge ℚ) →ₗ[ℚ] (ReducedState D pt → ℚ) where
  toFun r x := η x.1.state * coeff (labelExp x.1.label) (rename (D.circleOf x.1.state) (r x.1.state))
  map_add' r r' := funext fun x => by simp [mul_add]
  map_smul' a r := funext fun x => by simp [mul_left_comm]

/-- The kernel of `circleChain`: at every state, the squares and the marked circle. -/
theorem circleChain_eq_zero_iff (pt : D.Edge) {η : D.State → ℚ} (hη : ∀ s, η s ≠ 0)
    (r : D.State → MvPolynomial D.Edge ℚ) :
    circleChain pt η r = 0 ↔ ∀ s, rename (D.circleOf s) (r s) ∈
      squareIdeal ℚ (D.Circle s) ⊔ Ideal.span {X (D.circleOf s pt)} := by
  refine ⟨fun h s => (mem_sup_span_X_iff _ _).2 fun ℓ hℓ => ?_, fun h => funext fun x => ?_⟩
  · have h' := congrFun h ⟨⟨s, ℓ⟩, hℓ⟩
    exact (mul_eq_zero.1 h').resolve_left (hη s)
  · exact mul_eq_zero_of_right _ ((mem_sup_span_X_iff _ _).1 (h x.1.state) x.1.label x.2)

/-- Every chain of the reduced complex comes from a family of polynomials. -/
theorem circleChain_surjective (pt : D.Edge) {η : D.State → ℚ} (hη : ∀ s, η s ≠ 0) :
    Surjective (circleChain pt η) := by
  classical
  intro f
  choose r hr using fun s => rename_surjective (R := ℚ) (D.circleOf s) (D.circleOf_surjective s)
    (∑ ℓ : {ℓ : D.Circle s → Bool // ℓ (D.circleOf s pt) = false},
      monomial (labelExp ℓ.1) ((η s)⁻¹ * f ⟨⟨s, ℓ.1⟩, ℓ.2⟩))
  refine ⟨r, funext fun x => ?_⟩
  obtain ⟨⟨s, ℓ⟩, hℓ⟩ := x
  show η s * coeff (labelExp ℓ) (rename (D.circleOf s) (r s)) = _
  rw [hr, coeff_sum, Fintype.sum_eq_single ⟨ℓ, hℓ⟩]
  · rw [coeff_monomial, if_pos rfl, mul_inv_cancel_left₀ (hη s)]
  · intro ℓ₂ hne
    rw [coeff_monomial, if_neg fun h => hne (Subtype.ext (labelExp_injective h))]

/-- A homogeneous polynomial of degree `k` at a state gives chains of the `δ`-grading `q - 2 h`
equal to the number of circles, less twice `k`, less the height. -/
theorem delta_of_circleChain_ne_zero (pt : D.Edge) (η : D.State → ℚ)
    (r : D.State → MvPolynomial D.Edge ℚ) (x : ReducedState D pt) {k : ℕ}
    (hk : (rename (D.circleOf x.1.state) (r x.1.state)).IsHomogeneous k)
    (hx : circleChain pt η r x ≠ 0) :
    x.1.qDegree - 2 * x.1.height =
      (Fintype.card (D.Circle x.1.state) : ℤ) - 2 * k - x.1.height := by
  have hsum : ∑ C, (x.1.label C).toNat = k := by
    by_contra h
    exact hx (mul_eq_zero_of_right _ (coeff_labelExp_eq_zero hk h))
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset _))
    (fun C => x.1.label C = true)
  have htrue : (Finset.univ.filter fun C => x.1.label C = true).card = k := by
    rw [Finset.card_filter, ← hsum]
    exact Finset.sum_congr rfl fun C _ => by cases x.1.label C <;> rfl
  simp only [Bool.not_eq_true, Finset.card_univ] at hsplit
  unfold EnhancedState.qDegree
  omega

/-- **The cube of circle algebras is the reduced Khovanov complex.** -/
theorem exists_scale_circleChain (z : D.State → D.Crossing → MvPolynomial D.Edge ℚ)
    (hhom : ∀ s c, s c = false → (rename (D.circleOf (update s c true)) (z s c)).IsHomogeneous
      (if D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2)) then 1 else 0))
    (hwd : ∀ s c, s c = false → ∀ r : MvPolynomial D.Edge ℚ,
      rename (D.circleOf s) r ∈ squareIdeal ℚ (D.Circle s) →
        rename (D.circleOf (update s c true)) (r * z s c) ∈
          squareIdeal ℚ (D.Circle (update s c true)))
    (hsq : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      rename (D.circleOf (update (update s c true) c' true))
          (z s c * z (update s c true) c' + z s c' * z (update s c' true) c) ∈
        squareIdeal ℚ (D.Circle (update (update s c true) c' true)))
    (o : D.State)
    (hne : ∀ s c, s c = false → (∀ j, c < j → s j = o j) →
      rename (D.circleOf (update s c true)) (z s c) ∉ squareIdeal ℚ (D.Circle (update s c true)))
    (pt : D.Edge) :
    ∃ η : D.State → ℚ, (∀ s, η s ≠ 0) ∧ ∀ r : D.State → MvPolynomial D.Edge ℚ,
      circleChain pt η
          (fun t => ∑ c, if t c = true then r (update t c false) * z (update t c false) c else 0) =
        reducedDifferential ℚ D pt (circleChain pt η r) := by
  classical
  have hMS := CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs
  obtain ⟨η, hη0, hη⟩ := exists_scale_coeff_rename_mul D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective hMS z hhom hwd hsq o hne pt
  refine ⟨η, hη0, fun r => funext fun y => ?_⟩
  -- the component at one state of one edge, with the target state a variable
  have key : ∀ (s t : D.State) (c : D.Crossing), s c = false → update s c true = t →
      ∀ ℓ' : D.Circle t → Bool, ℓ' (D.circleOf t pt) = false →
      η t * coeff (labelExp ℓ') (rename (D.circleOf t) (r s * z s c)) =
        ∑ ℓ : {ℓ : D.Circle s → Bool // ℓ (D.circleOf s pt) = false},
          η s * coeff (labelExp ℓ.1) (rename (D.circleOf s) (r s)) *
            ((CubeCommutes.edgeSign s c * CubeCommutes.edgeCoeff (D.circleOf s) (D.circleOf t)
              (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff
              ℓ.1 ℓ' : ℤ) : ℚ) := by
    intro s t c hc ht
    subst ht
    exact hη s c hc (r s)
  obtain ⟨⟨t, ℓ'⟩, hℓ'⟩ := y
  let e : (Σ s : D.State, {ℓ : D.Circle s → Bool // ℓ (D.circleOf s pt) = false}) ≃
      ReducedState D pt :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.state, x.1.label, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  show η t * coeff (labelExp ℓ') (rename (D.circleOf t)
      (∑ c, if t c = true then r (update t c false) * z (update t c false) c else 0)) =
    ∑ x, circleChain pt η r x * (incidence D x.1 ⟨t, ℓ'⟩ : ℚ)
  simp only [incidence_eq_planarCube D.isPlanar, PlanarCube.incidence,
    CubeCommutes.cubeIncidence_eq, Int.cast_sum, Finset.mul_sum, map_sum, coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← e.sum_comp, Fintype.sum_sigma]
  by_cases hc : t c = true
  · have hback : update (update t c false) c true = t := by
      rw [update_idem, ← hc, update_eq_self]
    rw [if_pos hc, key _ t c (update_self ..) hback ℓ' hℓ',
      Fintype.sum_eq_single (update t c false)]
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      show _ = η (update t c false) * _ * _
      rw [CubeCommutes.edgeEntry, if_pos ⟨update_self .., hback.symm⟩]
      rfl
    · intro s hs
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      rw [CubeCommutes.edgeEntry, if_neg, mul_zero, Int.cast_zero, mul_zero]
      rintro ⟨h1, h2⟩
      refine hs ?_
      change t = update s c true at h2
      rw [h2, update_idem, ← h1]
      exact (update_eq_self c s).symm
  · rw [if_neg hc, map_zero, coeff_zero, mul_zero]
    refine (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ℓ _ => ?_).symm
    rw [CubeCommutes.edgeEntry, if_neg, mul_zero, Int.cast_zero, mul_zero]
    rintro ⟨-, h2⟩
    change t = update s c true at h2
    exact hc (by rw [h2, update_self])

end Dowlin
