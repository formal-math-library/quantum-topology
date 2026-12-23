/-
The tilde complex of a grid with boxes against its cube of smoothings.
-/
import Canon.Lemmas.Dowlin.PolyHomotopy
import Canon.Lemmas.FloerApplications.KhovanovRank.BoxCube
import Canon.Lemmas.FloerApplications.KhovanovRank.BoxSlot
import Canon.Lemmas.FloerApplications.KhovanovRank.EndgameVariables

/-!
# The endgame of a grid with boxes

A grid with boxes whose coefficients are polynomials over a field of characteristic two and whose
potential is zero has a cube of smoothings, homotopy equivalent to the count with the crossing at
every box.  The latter is a weighted grid complex plus a scalar.  If the marks of that grid are
those of a diagram of a knot and their weights generate the variables, every variable is
null-homotopic, so putting the variables to zero multiplies the homology of the cube by a power of
two.

## Main results

* `LinearMap.HomotopyEquivalence.nonempty_homologyIn`: equivalent endomorphisms, equal homology.
* `FarFloer.KhovanovRank.finite_and_finrank_weightedMatrix_add_smul`: the endgame with a scalar.
* `FarFloer.KhovanovRank.BoxGrid.finrank_homologyIn_weightedBoundary_eq_cube`: for a grid with
  boxes.
-/

open Finset

namespace LinearMap.HomotopyEquivalence

variable {R : Type*} [CommRing R] {M M' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {D : M →ₗ[R] M} {D' : M' →ₗ[R] M'}

/-- Homotopy equivalent endomorphisms have the same homology over any base of the coefficients. -/
theorem nonempty_homologyIn (e : HomotopyEquivalence D D') (k : Type*) [CommRing k] [Module k M]
    [Module k M'] [SMul k R] [IsScalarTower k R M] [IsScalarTower k R M'] :
    Nonempty (SubquotientHomology.homologyIn (D.restrictScalars k) ⊤ ⊤ ≃ₗ[k]
      SubquotientHomology.homologyIn (D'.restrictScalars k) ⊤ ⊤) :=
  SubquotientHomology.nonempty_homologyIn_equiv_of_homotopy
    (φ := e.toMap.restrictScalars k) (ψ := e.invMap.restrictScalars k)
    (h := e.homotopy.restrictScalars k) (h' := e.homotopy'.restrictScalars k)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) (LinearMap.ext e.toMap_comm)
    (LinearMap.ext e.invMap_comm) (fun c => sub_eq_of_eq_add' (e.invMap_toMap c))
    fun c => sub_eq_of_eq_add' (e.toMap_invMap c)

end LinearMap.HomotopyEquivalence

namespace FarFloer.KhovanovRank

/-- Adding a scalar keeps the null-homotopic scalars, in characteristic two. -/
theorem mem_nullScalars_add_smul_one {A σ : Type*} [CommRing A] [CharP A 2] [Fintype σ]
    [DecidableEq σ] {M : Matrix σ σ A} {a : A} (h : a ∈ nullScalars M) (L : A) :
    a ∈ nullScalars (M + L • (1 : Matrix σ σ A)) := by
  obtain ⟨H, hH⟩ := mem_nullScalars.1 h
  refine mem_nullScalars.2 ⟨H, ?_⟩
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, add_add_add_comm, hH, ← add_smul, CharTwo.add_self_eq_zero, zero_smul,
    add_zero]

open MvPolynomial in
/-- **The endgame with a scalar.**  Let the marks of a diagram of a knot carry polynomials, one
of the `O`s and one of the `X`s the zero polynomial, and the other cells one, and let the weights
of the marks generate the variables.  If the weighted matrix plus a scalar without constant term
squares to zero, its homology is finite-dimensional and the constant part has `2 ^ |ι|` times as
much. -/
theorem finite_and_finrank_weightedMatrix_add_smul {k ι : Type} [Field k] [CharP k 2] [Fintype ι]
    [DecidableEq ι] {n : ℕ} {D : Grid.Diagram n} (S : Grid.SignAssignment n)
    (w : Fin n × Fin n → MvPolynomial ι k) (L : MvPolynomial ι k)
    (h1 : ∀ p : Fin n × Fin n, p.2 ≠ D.O p.1 → p.2 ≠ D.X p.1 → w p = 1) (hn : 2 ≤ n)
    (hD : ∀ i j, D.comp i = D.comp j)
    (hsq : (Grid.weightedMatrix S w + L • 1) * (Grid.weightedMatrix S w + L • 1) = 0)
    (hL : constantCoeff L = 0) (hO : ∃ a, w (a, D.O a) = 0) (hX : ∃ b, w (b, D.X b) = 0)
    (hvar : ∀ j, X j ∈ Ideal.span
      (Set.range (fun i => w (i, D.O i)) ∪ Set.range fun i => w (i, D.X i))) :
    Module.Finite k (SubquotientHomology.homologyIn
        ((Matrix.vecMulLinear (Grid.weightedMatrix S w + L • 1)).restrictScalars k) ⊤ ⊤) ∧
      Module.finrank k (SubquotientHomology.homologyIn
          (Grid.weightedBoundary S (constantCoeff ∘ w)) ⊤ ⊤) =
        2 ^ Fintype.card ι * Module.finrank k (SubquotientHomology.homologyIn
          ((Matrix.vecMulLinear (Grid.weightedMatrix S w + L • 1)).restrictScalars k) ⊤ ⊤) := by
  refine finite_and_finrank_homologyIn_constantCoeff _ hsq (fun j => ?_) _ fun x y => ?_
  · refine mem_nullScalars_add_smul_one (Ideal.span_le.2 ?_ (hvar j)) L
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(weights_mem_nullScalars S h1 hn hD hO hX i).1,
      (weights_mem_nullScalars S h1 hn hD hO hX i).2]
  · rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hL, zero_mul,
      add_zero, ← Matrix.map_apply (f := constantCoeff) (M := Grid.weightedMatrix S w),
      Grid.weightedMatrix_map]
    rfl

namespace BoxGrid

variable {n : ℕ} {R : Type*} [CommRing R] {ι : Type*} (G : BoxGrid n R ι)

/-- The slot of the crossing at every box and the first slot at the other lines. -/
noncomputable def crossingSlots (c : Fin n) : Fin 3 := by
  classical exact if ∃ i, G.mid i = c then 2 else 0

/-- The tuple of crossings is allowed. -/
theorem crossingSlots_mem [Fintype ι] (c : Fin n) : G.crossingSlots c ∈ G.cubeSlots ∅ c := by
  classical
  unfold crossingSlots cubeSlots
  split_ifs with h₁ h₂ <;> simp_all

/-- Every allowed tuple is the tuple of crossings. -/
theorem slotTuple_eq [Fintype ι] (σ : SlotTuple (G.cubeSlots ∅)) : σ.1 = G.crossingSlots := by
  funext c
  have h := σ.2 c
  revert h
  unfold crossingSlots cubeSlots
  split_ifs <;> simp_all

variable [CharP R 2] [Fintype ι]

/-- The entries of the count with the crossing at every box. -/
theorem blockMatrix_crossings_apply (S : Grid.SignAssignment n)
    (p q : Equiv.Perm (Fin n) × SlotTuple (G.cubeSlots ∅)) :
    G.blockMatrix 0 (G.cubeSlots ∅) p q = (Grid.weightedMatrix S (G.slotWeight G.crossingSlots) +
      G.slotScalar G.crossingSlots • (1 : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) R) :
        Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) R) p.1 q.1 := by
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ← G.totalMatrix_diag S G.crossingSlots p.1 q.1]
  exact congrArg₂ (G.system 0).totalMatrix (Prod.ext rfl (G.slotTuple_eq p.2))
    (Prod.ext rfl (G.slotTuple_eq q.2))

/-- The count with the crossing at every box is a weighted matrix plus a scalar. -/
theorem nonempty_homotopyEquivalence_crossings (S : Grid.SignAssignment n) :
    Nonempty (LinearMap.HomotopyEquivalence (G.blockMatrix 0 (G.cubeSlots ∅)).vecMulLinear
      (Grid.weightedMatrix S (G.slotWeight G.crossingSlots) +
        G.slotScalar G.crossingSlots • 1).vecMulLinear) := by
  classical
  let σ₀ : SlotTuple (G.cubeSlots ∅) := ⟨G.crossingSlots, G.crossingSlots_mem⟩
  have hσ : ∀ σ : SlotTuple (G.cubeSlots ∅), σ = σ₀ := fun σ => Subtype.ext (G.slotTuple_eq σ)
  let e : Equiv.Perm (Fin n) × SlotTuple (G.cubeSlots ∅) ≃ Equiv.Perm (Fin n) :=
    { toFun := Prod.fst
      invFun := fun x => (x, σ₀)
      left_inv := fun p => Prod.ext rfl (hσ p.2).symm
      right_inv := fun _ => rfl }
  have hM : G.blockMatrix 0 (G.cubeSlots ∅) =
      (Grid.weightedMatrix S (G.slotWeight G.crossingSlots) +
        G.slotScalar G.crossingSlots • (1 : Matrix _ _ R)).submatrix e e :=
    Matrix.ext fun p q => G.blockMatrix_crossings_apply S p q
  rw [hM]
  generalize Grid.weightedMatrix S (G.slotWeight G.crossingSlots) +
    G.slotScalar G.crossingSlots • (1 : Matrix _ _ R) = N
  refine ⟨{ toMap := LinearMap.funLeft R R e.symm
            invMap := LinearMap.funLeft R R e
            homotopy := 0
            homotopy' := 0
            toMap_comm := fun v => ?_
            invMap_comm := fun v => ?_
            invMap_toMap := fun v => ?_
            toMap_invMap := fun v => ?_ }⟩
  · funext y
    simp only [Matrix.vecMulLinear_apply, LinearMap.funLeft_apply, Matrix.vecMul, dotProduct,
      Matrix.submatrix_apply, Equiv.apply_symm_apply]
    exact (Fintype.sum_equiv e _ _ fun x => by simp).symm
  · funext y
    simp only [Matrix.vecMulLinear_apply, LinearMap.funLeft_apply, Matrix.vecMul, dotProduct,
      Matrix.submatrix_apply]
    exact Fintype.sum_equiv e _ _ fun x => by simp
  · simp [funext_iff, LinearMap.funLeft_apply]
  · simp [funext_iff, LinearMap.funLeft_apply]

end BoxGrid

open MvPolynomial in
/-- **The endgame of a grid with boxes.**  Over polynomials with zero potential, if the crossing
at every box gives the marks of a diagram of a knot as in
`finite_and_finrank_weightedMatrix_add_smul`, then the homology of the cube of smoothings is
finite-dimensional and the weighted complex of the constant terms has `2 ^ |τ|` times as much. -/
theorem BoxGrid.finrank_homologyIn_weightedBoundary_eq_cube {k τ : Type} [Field k] [CharP k 2]
    [Fintype τ] [DecidableEq τ] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : BoxGrid n (MvPolynomial τ k) ι) (hn : 2 ≤ n) (hpot : G.potential = 0)
    {D : Grid.Diagram n} (hD : ∀ i j, D.comp i = D.comp j) (S : Grid.SignAssignment n)
    (h1 : ∀ p : Fin n × Fin n, p.2 ≠ D.O p.1 → p.2 ≠ D.X p.1 →
      G.slotWeight G.crossingSlots p = 1)
    (hL : constantCoeff (G.slotScalar G.crossingSlots) = 0)
    (hO : ∃ a, G.slotWeight G.crossingSlots (a, D.O a) = 0)
    (hX : ∃ b, G.slotWeight G.crossingSlots (b, D.X b) = 0)
    (hvar : ∀ j, X j ∈ Ideal.span (Set.range (fun i => G.slotWeight G.crossingSlots (i, D.O i)) ∪
      Set.range fun i => G.slotWeight G.crossingSlots (i, D.X i))) :
    Module.Finite k (SubquotientHomology.homologyIn
        ((Matrix.vecMulLinear (G.blockMatrix 0 (G.cubeSlots univ))).restrictScalars k) ⊤ ⊤) ∧
      Module.finrank k (SubquotientHomology.homologyIn
          (Grid.weightedBoundary S (constantCoeff ∘ G.slotWeight G.crossingSlots)) ⊤ ⊤) =
        2 ^ Fintype.card τ * Module.finrank k (SubquotientHomology.homologyIn
          ((Matrix.vecMulLinear (G.blockMatrix 0 (G.cubeSlots univ))).restrictScalars k) ⊤ ⊤) := by
  obtain ⟨e₁⟩ := G.exists_homotopyEquivalence_cube hn hpot univ
  obtain ⟨e₂⟩ := G.nonempty_homotopyEquivalence_crossings S
  obtain ⟨f⟩ := (e₁.trans e₂).nonempty_homologyIn k
  set N := Grid.weightedMatrix S (G.slotWeight G.crossingSlots) +
    G.slotScalar G.crossingSlots • (1 : Matrix _ _ (MvPolynomial τ k)) with hN
  have hconv : ∀ c a b l, a ∈ G.cubeSlots ∅ c → b ∈ G.cubeSlots ∅ c → a ≤ l → l ≤ b →
      l ∈ G.cubeSlots ∅ c := fun c a b l ha hb h₁ h₂ => by
    revert ha hb
    unfold cubeSlots
    split_ifs <;> simp_all <;> intro ha hb <;> subst ha hb <;>
      exact le_antisymm h₂ h₁
  have hsq : N * N = 0 := by
    have h := G.blockMatrix_mul_self hn 0 (G.cubeSlots ∅) hconv fun c => Or.inl fun _ _ => rfl
    simp only [hpot, Pi.zero_apply, sum_const_zero, add_zero, zero_smul] at h
    refine Matrix.ext fun x y => ?_
    let σ₀ : SlotTuple (G.cubeSlots ∅) := ⟨G.crossingSlots, G.crossingSlots_mem⟩
    have hxy := congrFun (congrFun h (x, σ₀)) (y, σ₀)
    rw [Matrix.zero_apply] at hxy ⊢
    rw [← hxy, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_eq_single σ₀ fun σ hσ => absurd (Subtype.ext (G.slotTuple_eq σ)) hσ,
      G.blockMatrix_crossings_apply S, G.blockMatrix_crossings_apply S]
  obtain ⟨hfin, hrank⟩ := finite_and_finrank_weightedMatrix_add_smul S
    (G.slotWeight G.crossingSlots) (G.slotScalar G.crossingSlots) h1 hn hD hsq hL hO hX hvar
  exact ⟨Module.Finite.equiv f.symm, hrank.trans (by rw [f.finrank_eq])⟩

end FarFloer.KhovanovRank
