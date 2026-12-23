import Canon.FiniteTypeFoundations.SymplecticJacobi
import Canon.Lemmas.Jacobi.StateSum

/-!
# The weight system of `so(3)` on coloured Jacobi diagrams

Three linear forms on the colours and the alternating tensor on three indices give a linear form
on the space of symplectic Jacobi diagrams: at every trivalent vertex the alternating tensor is
put, the edges are contracted, and the forms are evaluated on the colours of the legs. It tells
the small diagrams used in the tests from each other and from zero.

## Main definitions

* `FiniteTypeFoundations.SymplecticJacobi.so3Weight φ`: the linear form.
* `FiniteTypeFoundations.SymplecticJacobi.tripod`, `hGraph`, `theta`: small graphs.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymplecticJacobi

open Jacobi

variable {H : Type} [AddCommGroup H] [Module ℚ H]

section stateForm

variable {L : Type} [Fintype L] [DecidableEq L]

/-- The state sum of the alternating tensor, as a linear form on the graphs with fixed points. -/
def so3Form (a : L → Fin 3) : Jacobi.Space ℚ L →ₗ[ℚ] ℚ :=
  Jacobi.Space.lift (fun _ D => Diagram.stateSum (epsilon ℚ) D a)
    (fun _ D e => Diagram.stateSum_relabel _ D e a)
    (fun _ D v _ _ hij => Diagram.stateSum_swap_slots _ (epsilon_swap12 ℚ) (epsilon_swap23 ℚ) D v
      hij a)
    (fun _ D _ _ hvw h => Diagram.stateSum_ihx _ (epsilon_jacobi ℚ) D hvw h a)

@[simp]
theorem so3Form_of (a : L → Fin 3) (n : ℕ) (D : Diagram (Fin n) L) :
    so3Form a (Jacobi.Space.of ℚ n D) = Diagram.stateSum (epsilon ℚ) D a :=
  Jacobi.Space.lift_of _ _ _ _ n D

theorem so3Form_relabelLegs {M : Type} [Fintype M] [DecidableEq M] (a : M → Fin 3) (e : L ≃ M)
    (x : Jacobi.Space ℚ L) :
    so3Form a (Jacobi.Space.relabelLegs ℚ e x) = so3Form (a ∘ e) x := by
  have key : (so3Form a).comp (Jacobi.Space.relabelLegs ℚ e) = so3Form (a ∘ e) :=
    Jacobi.Space.hom_ext fun n D => by
      rw [LinearMap.comp_apply, Jacobi.Space.relabelLegs_of, so3Form_of, so3Form_of,
        Diagram.relabelLegs, Diagram.stateSum_map]
      unfold Diagram.stateSum Diagram.vertexProd
      refine Finset.sum_congr rfl fun col _ => if_congr (and_congr Iff.rfl ?_) rfl rfl
      refine ⟨fun h l => ?_, fun h l' => ?_⟩
      · simpa [Diagram.legEquiv] using h (e l)
      · simpa [Diagram.legEquiv] using h (e.symm l')
  exact LinearMap.congr_fun key x

/-- The linear forms on the colours evaluated along a choice of an index at each point. -/
def colourProduct (φ : Fin 3 → H →ₗ[ℚ] ℚ) (a : L → Fin 3) (c : L → H) : ℚ :=
  ∏ l, φ (a l) (c l)

theorem colourProduct_update (φ : Fin 3 → H →ₗ[ℚ] ℚ) (a : L → Fin 3) (c : L → H) (l : L)
    (x : H) :
    colourProduct φ a (Function.update c l x) =
      φ (a l) x * ∏ i ∈ Finset.univ.erase l, φ (a i) (c i) := by
  rw [colourProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The value of three linear forms and a family of colours on the graphs with fixed points. -/
def so3Value (φ : Fin 3 → H →ₗ[ℚ] ℚ) (c : L → H) : Jacobi.Space ℚ L →ₗ[ℚ] ℚ :=
  (∑ a : L → Fin 3, colourProduct φ a c • so3Form a).comp strutFree

end stateForm

/-- The weight system of `so(3)` with three linear forms on the colours, as a linear form on
`A(H)`. -/
def so3Weight (φ : Fin 3 → H →ₗ[ℚ] ℚ) : Space H →ₗ[ℚ] ℚ :=
  Space.lift (fun _ _ _ c => so3Value φ c)
    (fun _ _ _ _ _ _ e c x => by
      simp only [so3Value, LinearMap.comp_apply, strutFree_relabelLegs, LinearMap.sum_apply,
        LinearMap.smul_apply, so3Form_relabelLegs]
      refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl _)) _ _ fun a => ?_
      congr 1
      exact Fintype.prod_equiv e.symm _ _ fun i => by simp)
    (fun _ _ _ c l a b => by
      rw [so3Value, so3Value, so3Value, ← LinearMap.add_comp, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [colourProduct_update, colourProduct_update, colourProduct_update, map_add, add_mul,
          add_smul])
    (fun _ _ _ c l r a => by
      rw [so3Value, so3Value, ← LinearMap.smul_comp, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [colourProduct_update, colourProduct_update, map_smul, smul_eq_mul, mul_assoc,
          mul_smul])
    (fun n m D c h => by simp [so3Value, h])

theorem so3Weight_ofFin (φ : Fin 3 → H →ₗ[ℚ] ℚ) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (hD : D.LegsOnVertices) (c : Fin m → H) :
    so3Weight φ (Space.ofFin D c) =
      ∑ a : Fin m → Fin 3, colourProduct φ a c * Diagram.stateSum (epsilon ℚ) D a := by
  rw [so3Weight, Space.lift_ofFin]
  simp [so3Value, hD]

/-- The weight system on the element given by graphs with named points. -/
theorem so3Weight_ofSpace (φ : Fin 3 → H →ₗ[ℚ] ℚ) {L : Type} [Fintype L] [DecidableEq L]
    (c : L → H) (x : Jacobi.Space ℚ L) : so3Weight φ (Space.ofSpace c x) = so3Value φ c x := by
  rw [Space.ofSpace_eq_fin c (Fintype.equivFin L)]
  have key : ∀ (m : ℕ) (d : Fin m → H),
      (so3Weight φ).comp (Space.ofSpace d) = so3Value φ d := fun m d =>
    Jacobi.Space.hom_ext fun n D => by
      simp [so3Weight, Space.lift_ofFin]
  rw [← LinearMap.comp_apply, key]
  simp only [so3Value, LinearMap.comp_apply, strutFree_relabelLegs, LinearMap.sum_apply,
    LinearMap.smul_apply, so3Form_relabelLegs]
  refine Fintype.sum_equiv ((Fintype.equivFin L).symm.arrowCongr (Equiv.refl _)) _ _ fun a => ?_
  congr 1
  exact Fintype.prod_equiv (Fintype.equivFin L).symm _ _ fun i => by simp

/-- With zero forms the weight system only sees diagrams without legs. -/
theorem so3Weight_zero_ofSpace {L : Type} [Fintype L] [DecidableEq L] [Nonempty L] (c : L → H)
    (x : Jacobi.Space ℚ L) : so3Weight (0 : Fin 3 → H →ₗ[ℚ] ℚ) (Space.ofSpace c x) = 0 := by
  rw [so3Weight_ofSpace, so3Value]
  simp [colourProduct]

/-- An alternating form on the rational vectors with four coordinates: the first two coordinates
are a symplectic pair, the last two are orthogonal to everything. -/
def pairForm : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The last two coordinates and zero, as three linear forms. -/
def lastTwo : Fin 3 → (Fin 4 → ℚ) →ₗ[ℚ] ℚ := ![LinearMap.proj 2, LinearMap.proj 3, 0]

/-- The colours of a tripod: the coordinate vector `i`, then those of the last two coordinates. -/
def probeColours (i : Fin 4) : Fin 3 → Fin 4 → ℚ :=
  ![Pi.single i 1, Pi.single 2 1, Pi.single 3 1]

/-- The tripod: one vertex whose slot `i` is joined to the leg `i`. -/
def tripod : Diagram (Fin 1) (Fin 3) where
  pair :=
    { toFun := Sum.elim (fun p => Sum.inr p.2) fun l => Sum.inl (0, l)
      invFun := Sum.elim (fun p => Sum.inr p.2) fun l => Sum.inl (0, l)
      left_inv := by
        rintro (⟨v, i⟩ | l)
        · simp [Subsingleton.elim v 0]
        · rfl
      right_inv := by
        rintro (⟨v, i⟩ | l)
        · simp [Subsingleton.elim v 0]
        · rfl }
  pair_pair := by
    rintro (⟨v, i⟩ | l)
    · simp [Subsingleton.elim v 0]
    · rfl
  pair_ne := by rintro (⟨v, i⟩ | l) <;> simp

/-- The pairing of the graph with two vertices joined through their slots `0` and four legs. -/
def hGraphPair : HalfEdge (Fin 2) (Fin 4) → HalfEdge (Fin 2) (Fin 4)
  | Sum.inl (v, i) =>
    if i = 0 then Sum.inl (1 - v, 0)
    else if v = 0 then (if i = 1 then Sum.inr 0 else Sum.inr 1)
    else (if i = 1 then Sum.inr 2 else Sum.inr 3)
  | Sum.inr l => ![Sum.inl (0, 1), Sum.inl (0, 2), Sum.inl (1, 1), Sum.inl (1, 2)] l

/-- The graph `H`: two vertices joined through their slots `0`; the legs `0, 1` are at the slots
`1, 2` of the first and `2, 3` at those of the second. -/
def hGraph : Diagram (Fin 2) (Fin 4) where
  pair := Function.Involutive.toPerm hGraphPair (by unfold Function.Involutive; decide)
  pair_pair := by decide
  pair_ne := by decide

/-- The form on the vectors with six coordinates in which the coordinates `i` and `3 + i` are a
symplectic pair. -/
def sixForm : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ
    (fun x y => x 0 * y 3 - x 3 * y 0 + (x 1 * y 4 - x 4 * y 1) + (x 2 * y 5 - x 5 * y 2))
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The pairing of the theta graph: each slot of one vertex is joined to a slot of the other. -/
def thetaPair : HalfEdge (Fin 2) (Fin 0) → HalfEdge (Fin 2) (Fin 0)
  | Sum.inl (v, i) => Sum.inl (1 - v, i)
  | Sum.inr l => l.elim0

/-- The theta graph, in which the two vertices read the three edges in the same cyclic order. -/
def theta : Diagram (Fin 2) (Fin 0) where
  pair := Function.Involutive.toPerm thetaPair (by unfold Function.Involutive; decide)
  pair_pair := by decide
  pair_ne := by decide

theorem tripod_legsOnVertices : tripod.LegsOnVertices := fun l => ⟨(0, l), rfl⟩

theorem hGraph_legsOnVertices : hGraph.LegsOnVertices := by
  intro l
  fin_cases l <;> exact ⟨_, rfl⟩

theorem theta_legsOnVertices : theta.LegsOnVertices := fun l => l.elim0

end SymplecticJacobi

end FiniteTypeFoundations

end
