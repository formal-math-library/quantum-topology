/-
From lists of pairs to iterated pairs of families at the constant terms.
-/
import Canon.Lemmas.Dowlin.BlockMatrix
import Canon.Lemmas.Dowlin.Family.GradedOps
import Canon.Lemmas.Dowlin.Vertex

/-!
# Pairs of families at the constant terms

The homology of `Grid.exists_hasPairsHomology_crossingless` is stated on combinations of states
and iterated products.  Read on functions of the states, one pair is `Dowlin.Family.pair` at the
constant terms, with the doubled grading of the pair.  When the list is empty, a graded
equivalence carries the generator into the other family, where every monomial has one degree.

## Main results

* `Dowlin.hasPairsHomology_weightedMatrix`: from combinations to functions of the states.
* `Dowlin.HasPairsHomology.pair`: one pair of a family.
* `Dowlin.HasPairsHomology.exists_gen_of_equivalence`: the generator in an equivalent family.
-/

open MvPolynomial LinearMap Matrix Function

namespace Dowlin

variable {σ : Type} [Fintype σ] {ι ι' : Type}

/-- The part of degree `d` of a function of the states of degrees `γ`. -/
noncomputable def funProj (γ : ι → ℤ) (d : ℤ) :
    (ι → MvPolynomial σ ℚ) →+ (ι → MvPolynomial σ ℚ) :=
  AddMonoidHom.mk' (fun v x => degreePart (γ x - d) (v x)) fun u v =>
    funext fun x => by simp

/-- The value of `funProj`. -/
@[simp]
theorem funProj_apply (γ : ι → ℤ) (d : ℤ) (v : ι → MvPolynomial σ ℚ) (x : ι) :
    funProj γ d v x = degreePart (γ x - d) (v x) :=
  rfl

/-- The monomials of a function of one degree. -/
theorem degree_of_funProj_eq_self {γ : ι → ℤ} {e : ℤ} {z : ι → MvPolynomial σ ℚ}
    (h : funProj γ e z = z) (x : ι) (m : σ →₀ ℕ) (hm : coeff m (z x) ≠ 0) :
    γ x - 2 * ∑ i, (m i : ℤ) = e := by
  have h' := congrArg (coeff m) (congrFun h x)
  rw [funProj_apply, coeff_degreePart] at h'
  split_ifs at h' with hd
  · linarith
  · exact absurd h'.symm hm

/-- The weighted boundary of a grid is its matrix on functions of the states. -/
theorem hasPairsHomology_weightedMatrix {n : ℕ} {S : Grid.SignAssignment n}
    {w : Fin n × Fin n → MvPolynomial σ ℚ} {γ : Equiv.Perm (Fin n) → ℤ}
    {l : List (MvPolynomial σ ℚ × MvPolynomial σ ℚ × ℤ)} {K : Ideal (MvPolynomial σ ℚ)} {e : ℤ}
    (h : HasPairsHomology l (Grid.weightedBoundary S w) (Grid.stateProj γ) ⊥ K e) :
    HasPairsHomology l (Grid.weightedMatrix S w).vecMulLinear (funProj γ) ⊥ K e := by
  let u := Finsupp.linearEquivFunOnFinite (MvPolynomial σ ℚ) (MvPolynomial σ ℚ)
    (Equiv.Perm (Fin n))
  have hu : ∀ v, (Grid.weightedMatrix S w).vecMulLinear (u v) =
      u (Grid.weightedBoundary S w v) := fun v => by
    funext y
    rw [vecMulLinear_apply, Grid.vecMul_weightedMatrix,
      show Finsupp.equivFunOnFinite.symm (u v) = v from Finsupp.equivFunOnFinite.symm_apply_apply v]
    rfl
  refine h.of_homotopyEquivalence
    { toMap := u.toLinearMap
      invMap := u.symm.toLinearMap
      homotopy := 0
      homotopy' := 0
      toMap_comm := hu
      invMap_comm := fun v => u.injective (by
        simp only [LinearEquiv.coe_coe, ← hu, LinearEquiv.apply_symm_apply])
      invMap_toMap := fun v => by simp
      toMap_invMap := fun v => by simp } fun d v => funext fun x => ?_
  simp [u, Grid.stateProj_apply]

variable [Fintype ι] [DecidableEq ι]

/-- An extension by a pair is the block matrix of the pair. -/
theorem vecMul_fromBlocks_pair {R : Type*} [CommRing R] (M : Matrix ι ι R) (f g : R)
    (v : ι ⊕ ι → R) :
    v ᵥ* fromBlocks M (f • 1) (g • 1) (-M) =
      Sum.elim (M.vecMulLinear.pairExtend f g (v ∘ Sum.inl, v ∘ Sum.inr)).1
        (M.vecMulLinear.pairExtend f g (v ∘ Sum.inl, v ∘ Sum.inr)).2 := by
  rw [vecMul_fromBlocks]
  simp [vecMul_smul, vecMul_neg, sub_eq_add_neg]

/-- **One pair on functions of the states.** -/
theorem hasPairsHomology_fromBlocks {M : Matrix ι ι (MvPolynomial σ ℚ)} {γ : ι → ℤ}
    {p : MvPolynomial σ ℚ × MvPolynomial σ ℚ × ℤ}
    {l : List (MvPolynomial σ ℚ × MvPolynomial σ ℚ × ℤ)} {K : Ideal (MvPolynomial σ ℚ)} {e : ℤ}
    (h : HasPairsHomology (p :: l) M.vecMulLinear (funProj γ) ⊥ K e) :
    HasPairsHomology l (fromBlocks M (p.1 • 1) (p.2.1 • 1) (-M)).vecMulLinear
      (funProj (Sum.elim γ fun x => γ x + (2 * p.2.2 - 2))) ⊥ K e := by
  rw [hasPairsHomology_cons] at h
  let u := (LinearEquiv.sumArrowLequivProdArrow ι ι (MvPolynomial σ ℚ) (MvPolynomial σ ℚ)).symm
  have hu : ∀ v, (fromBlocks M (p.1 • 1) (p.2.1 • 1) (-M)).vecMulLinear (u v) =
      u (M.vecMulLinear.pairExtend p.1 p.2.1 v) := fun v => by
    rw [vecMulLinear_apply, vecMul_fromBlocks_pair]
    ext x
    rcases x with x | x <;> rfl
  refine h.of_homotopyEquivalence
    { toMap := u.toLinearMap
      invMap := u.symm.toLinearMap
      homotopy := 0
      homotopy' := 0
      toMap_comm := hu
      invMap_comm := fun v => u.injective (by
        simp only [LinearEquiv.coe_coe, ← hu, LinearEquiv.apply_symm_apply])
      invMap_toMap := fun v => by simp
      toMap_invMap := fun v => by simp } fun d v => funext fun x => ?_
  rcases x with x | x
  · rfl
  · show degreePart (γ x - (d - (2 * p.2.2 - 2))) (v.2 x) =
      degreePart (γ x + (2 * p.2.2 - 2) - d) (v.2 x)
    rw [show γ x - (d - (2 * p.2.2 - 2)) = γ x + (2 * p.2.2 - 2) - d by ring]

variable {m : ℕ} {F : Family (MvPolynomial σ ℚ) m ι}

omit [Fintype σ] in
/-- The constant terms of a pair. -/
theorem Family.map_constantCoeff_pair (f g : MvPolynomial σ ℚ) (c : Fin m → Bool) :
    ((F.pair f g).mat c).map constantCoeff =
      fromBlocks ((F.mat c).map constantCoeff) (f • 1) (g • 1)
        (-(F.mat c).map constantCoeff) := by
  ext x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp [Family.pair, Matrix.one_apply, apply_ite (constantCoeff (R := MvPolynomial σ ℚ))]

omit [Fintype σ] in
/-- A family pushed to more blocks keeps its constant terms. -/
theorem Family.map_constantCoeff_push {R : Type*} [CommRing R] {k : ℕ}
    (G : Family R k ι) (e : Fin k → Fin m) (he : Injective e) (c : Fin m → Bool) :
    ((G.push e he).mat c).map constantCoeff = (G.mat (c ∘ e)).map constantCoeff := by
  ext x y
  simp [Family.push, constantCoeff_rename]

/-- **A pair of a family.**  The degrees are twice the grading, up to a constant. -/
theorem HasPairsHomology.pair {c : Fin m → Bool} {g : (Fin m → Bool) → ι → ℤ} {C : ℤ}
    {p : MvPolynomial σ ℚ × MvPolynomial σ ℚ × ℤ}
    {l : List (MvPolynomial σ ℚ × MvPolynomial σ ℚ × ℤ)} {K : Ideal (MvPolynomial σ ℚ)} {e : ℤ}
    (h : HasPairsHomology (p :: l) ((F.mat c).map constantCoeff).vecMulLinear
      (funProj fun x => 2 * g c x + C) ⊥ K e) :
    HasPairsHomology l (((F.pair p.1 p.2.1).mat c).map constantCoeff).vecMulLinear
      (funProj fun x => 2 * Sum.elim (g c) (fun y => g c y + p.2.2 - 1) x + C) ⊥ K e := by
  have h' := hasPairsHomology_fromBlocks h
  rw [Family.map_constantCoeff_pair]
  convert h' using 3 with x
  rcases x with x | x
  · simp
  · simp
    ring

variable [Fintype ι'] [DecidableEq ι'] {G : Family (MvPolynomial σ ℚ) m ι'}

/-- **The generator in an equivalent family**: cyclic homology, every monomial of the generator
of one degree. -/
theorem HasPairsHomology.exists_gen_of_equivalence {c : Fin m → Bool}
    {g : (Fin m → Bool) → ι → ℤ} {g' : (Fin m → Bool) → ι' → ℤ} {E : Family.Equivalence F G}
    (hE : E.IsGraded g g') {C : ℤ} {K : Ideal (MvPolynomial σ ℚ)} {e : ℤ}
    (h : HasPairsHomology [] ((F.mat c).map constantCoeff).vecMulLinear
      (funProj fun x => 2 * g c x + C) ⊥ K e) :
    ∃ z : ι' → MvPolynomial σ ℚ,
      IsCyclicHomology ((G.mat c).map constantCoeff).vecMulLinear ⊥ K z ∧
      ∀ y a, coeff a (z y) ≠ 0 → 2 * (g' c y - ∑ i, (a i : ℤ)) + C = e := by
  classical
  obtain ⟨z, hz, hc⟩ := h
  refine ⟨(E.homotopyEquivalence c).toMap z, hc.of_homotopyEquivalence _, fun y a ha => ?_⟩
  rw [Family.Equivalence.toMap_homotopyEquivalence, vecMulLinear_apply, vecMul, dotProduct,
    coeff_sum] at ha
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [coeff_mul] at hx
  obtain ⟨⟨a₁, a₂⟩, hab, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [Finset.mem_antidiagonal] at hab
  have h1 := degree_of_funProj_eq_self hz x a₁ (left_ne_zero_of_mul hx')
  have h2 := hE.isShift_map c x y a₂ (right_ne_zero_of_mul hx')
  have hs : (∑ i, (a i : ℤ)) = ∑ i, (a₁ i : ℤ) + ∑ i, (a₂ i : ℤ) := by
    rw [← hab, ← Finset.sum_add_distrib]
    simp
  linarith

end Dowlin
