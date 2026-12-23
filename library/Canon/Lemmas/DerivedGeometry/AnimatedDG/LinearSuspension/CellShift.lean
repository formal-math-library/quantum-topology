import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.CellPolynomials

/-!
# Degrees in a freely adjoined cell of a simplicial algebra

Let `ι : A → A'` be a map of simplicial commutative algebras and `x` an `n`-simplex of `A'` whose
pullbacks along the operators that are not onto `[n]` come from `A`. Then the polynomials over `A`
in the operators onto `[n]` map to `A'`, and an operator of `A'` keeps the bound on the degree and
acts linearly on the top degree.

* `DerivedGeometry.cellEval`, `DerivedGeometry.HasDegreeLT`.
* `DerivedGeometry.exists_cellEval_eq`: the action of the operators on degrees.
-/

universe u

open CategoryTheory Simplicial Opposite MvPolynomial
open DerivedGeometry.simplexCells

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Degree

variable {σ : Type*} {S : Type*} [CommRing S] {P Q : MvPolynomial σ S} {v w : ℕ}

/-- All monomials have degree less than `w`. -/
def HasDegreeLT (w : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ e : σ →₀ ℕ, w ≤ e.degree → coeff e P = 0

theorem HasDegreeLT.zero (w : ℕ) : HasDegreeLT w (0 : MvPolynomial σ S) :=
  fun _ _ => coeff_zero _

theorem HasDegreeLT.add (hP : HasDegreeLT w P) (hQ : HasDegreeLT w Q) : HasDegreeLT w (P + Q) :=
  fun e he => by rw [coeff_add, hP e he, hQ e he, add_zero]

theorem HasDegreeLT.sub (hP : HasDegreeLT w P) (hQ : HasDegreeLT w Q) : HasDegreeLT w (P - Q) :=
  fun e he => by rw [coeff_sub, hP e he, hQ e he, sub_zero]

theorem HasDegreeLT.mono (hP : HasDegreeLT v P) (h : v ≤ w) : HasDegreeLT w P :=
  fun e he => hP e (h.trans he)

theorem HasDegreeLT.mul (hP : HasDegreeLT (v + 1) P) (hQ : HasDegreeLT w Q) :
    HasDegreeLT (v + w) (P * Q) := fun e he => by
  classical
  by_contra h
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q (mem_support_iff.2 h))
  have h₁ : a.degree < v + 1 := not_le.1 fun h' => mem_support_iff.1 ha (hP a h')
  have h₂ : b.degree < w := not_le.1 fun h' => mem_support_iff.1 hb (hQ b h')
  rw [map_add] at he
  omega

theorem hasDegreeLT_of_isHomogeneous (hP : P.IsHomogeneous w) : HasDegreeLT (w + 1) P :=
  fun e he => hP.coeff_eq_zero (by omega)

theorem hasDegreeLT_zero_iff : HasDegreeLT 0 P ↔ P = 0 :=
  ⟨fun h => MvPolynomial.ext _ _ fun e => by rw [h e (Nat.zero_le _), coeff_zero],
    fun h => h ▸ HasDegreeLT.zero 0⟩

theorem hasDegreeLT_totalDegree (P : MvPolynomial σ S) : HasDegreeLT (P.totalDegree + 1) P :=
  fun e he => by
    by_contra h
    have h' : e.degree ≤ P.totalDegree := le_totalDegree (mem_support_iff.2 h)
    omega

theorem HasDegreeLT.homogeneousComponent_eq_zero (hP : HasDegreeLT w P) :
    homogeneousComponent w P = 0 :=
  MvPolynomial.ext _ _ fun e => by
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with h
    exacts [hP e h.ge, rfl]

theorem HasDegreeLT.sub_homogeneousComponent (hP : HasDegreeLT (w + 1) P) :
    HasDegreeLT w (P - homogeneousComponent w P) := fun e he => by
  rw [coeff_sub, coeff_homogeneousComponent]
  split_ifs with h
  · exact sub_self _
  · rw [sub_zero]
    exact hP e (by omega)

end Degree

variable {A A' : SimplicialObject (CommAlgCat.{u} k)} (ι : A ⟶ A') {n : ℕ} (x : A' _⦋n⦌)

/-- The map from the polynomials in the cells given by the pullbacks of `x`. -/
def cellEval (d : SimplexCategoryᵒᵖ) : CellPolynomial A n d →+* A'.obj d :=
  eval₂Hom (ι.app d).hom.toRingHom fun θ => (A'.map θ.1.op).hom x

variable {ι x} {d e : SimplexCategoryᵒᵖ}

theorem cellEval_C (a : A.obj d) : cellEval ι x d (C a) = (ι.app d).hom a :=
  eval₂Hom_C _ _ a

theorem cellEval_cellVariable {θ : d.unop ⟶ ⦋n⦌} (h : CoversVertices Set.univ θ) :
    cellEval ι x d (cellVariable θ) = (A'.map θ.op).hom x := by
  rw [cellVariable, dif_pos h]
  exact eval₂Hom_X' _ _ _

/-- An operator takes a variable to the linear image plus a constant. -/
theorem exists_map_cellEval_cellVariable
    (hx : ∀ (d : SimplexCategoryᵒᵖ) (θ : d.unop ⟶ ⦋n⦌), ¬CoversVertices Set.univ θ →
      ∃ a, (ι.app d).hom a = (A'.map θ.op).hom x)
    (g : d ⟶ e) {θ : d.unop ⟶ ⦋n⦌} (h : CoversVertices Set.univ θ) :
    ∃ a, (A'.map g).hom (cellEval ι x d (cellVariable θ)) =
      cellEval ι x e (cellVariable (g.unop ≫ θ) + C a) := by
  have hmap : (A'.map g).hom ((A'.map θ.op).hom x) = (A'.map (g.unop ≫ θ).op).hom x := by
    rw [op_comp, A'.map_comp]
    rfl
  rw [cellEval_cellVariable h, hmap]
  by_cases h' : CoversVertices Set.univ (g.unop ≫ θ)
  · exact ⟨0, by rw [map_zero, add_zero, cellEval_cellVariable h']⟩
  · obtain ⟨a, ha⟩ := hx e _ h'
    exact ⟨a, by rw [cellVariable_of_not h', zero_add, cellEval_C, ha]⟩

/-- An operator takes a product of cells to the product of their images, up to lower degree. -/
theorem exists_map_cellEval_cellProduct
    (hx : ∀ (d : SimplexCategoryᵒᵖ) (θ : d.unop ⟶ ⦋n⦌), ¬CoversVertices Set.univ θ →
      ∃ a, (ι.app d).hom a = (A'.map θ.op).hom x)
    (g : d ⟶ e) : ∀ (w : ℕ) (t : (cellPowers A n w).obj d),
      ∃ L, HasDegreeLT w L ∧ (A'.map g).hom (cellEval ι x d (cellProduct A n w d t)) =
        cellEval ι x e (cellPolynomialMap g (cellProduct A n w d t) + L)
  | 0, t => ⟨0, HasDegreeLT.zero 0, by
      rw [add_zero]
      refine Eq.trans ?_ ((congrArg _ (cellPolynomialMap_C g t)).trans (cellEval_C _)).symm
      exact (congrArg _ (cellEval_C t)).trans (NatTrans.naturality_apply ι g t).symm⟩
  | w + 1, t => by
    change Carrier (cellPowers A n w) Set.univ d at t
    induction t using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, HasDegreeLT.zero _, ?_⟩
      erw [map_zero (cellProduct A n (w + 1) d)]
      simp
    | add a b ha hb =>
      obtain ⟨La, hLa, ea⟩ := ha
      obtain ⟨Lb, hLb, eb⟩ := hb
      refine ⟨La + Lb, hLa.add hLb, ?_⟩
      erw [map_add (cellProduct A n (w + 1) d)]
      rw [map_add, map_add, ea, eb, ← map_add, map_add (cellPolynomialMap g), add_add_add_comm]
    | single θ z =>
      obtain ⟨L, hL, eL⟩ := exists_map_cellEval_cellProduct hx g w z
      obtain ⟨a, ha⟩ := exists_map_cellEval_cellVariable hx g θ.2
      refine ⟨C a * cellPolynomialMap g (cellProduct A n w d z) +
        (cellVariable (g.unop ≫ θ.1) + C a) * L, ?_, ?_⟩
      · refine HasDegreeLT.add ?_ ?_
        · exact hasDegreeLT_of_isHomogeneous
            ((isHomogeneous_cellPolynomialMap g (isHomogeneous_cellProduct w z)).C_mul a)
        · rw [add_comm w 1]
          exact ((hasDegreeLT_of_isHomogeneous (isHomogeneous_cellVariable _)).add
            ((hasDegreeLT_of_isHomogeneous (isHomogeneous_C _ a)).mono (by omega))).mul hL
      · rw [← cell_of_covers θ.2, cellProduct_cell, map_mul, map_mul, ha, eL, ← map_mul,
          map_mul (cellPolynomialMap g), cellPolynomialMap_cellVariable]
        exact congrArg _ (by ring)

/-- An operator keeps a bound on the degree and acts linearly on the top degree. -/
theorem exists_cellEval_eq [Algebra ℚ k]
    (hx : ∀ (d : SimplexCategoryᵒᵖ) (θ : d.unop ⟶ ⦋n⦌), ¬CoversVertices Set.univ θ →
      ∃ a, (ι.app d).hom a = (A'.map θ.op).hom x)
    (g : d ⟶ e) {w : ℕ} {P : CellPolynomial A n d} (hP : HasDegreeLT w P) :
    ∃ Q, HasDegreeLT w Q ∧ (A'.map g).hom (cellEval ι x d P) = cellEval ι x e Q ∧
      ∀ v, v + 1 = w →
        homogeneousComponent v Q = cellPolynomialMap g (homogeneousComponent v P) := by
  induction w generalizing P with
  | zero =>
    obtain rfl := hasDegreeLT_zero_iff.1 hP
    exact ⟨0, HasDegreeLT.zero 0, by rw [map_zero, map_zero, map_zero],
      fun v hv => absurd hv (Nat.succ_ne_zero v)⟩
  | succ w ih =>
    let H := homogeneousComponent w P
    obtain ⟨Q, hQ, eQ, -⟩ := ih hP.sub_homogeneousComponent
    obtain ⟨L, hL, eL⟩ :=
      exists_map_cellEval_cellProduct hx g w (cellSection A n w d H)
    rw [cellProduct_cellSection w (homogeneousComponent_isHomogeneous w P)] at eL
    have hH := isHomogeneous_cellPolynomialMap g (homogeneousComponent_isHomogeneous w P)
    refine ⟨cellPolynomialMap g H + L + Q,
      ((hasDegreeLT_of_isHomogeneous hH).add (hL.mono (Nat.le_succ w))).add
        (hQ.mono (Nat.le_succ w)), ?_, fun v hv => ?_⟩
    · conv_lhs => rw [← add_sub_cancel H P, map_add, map_add, eL, eQ, ← map_add]
    · obtain rfl : v = w := Nat.succ.inj hv
      rw [map_add, map_add, homogeneousComponent_eq_self hH, hL.homogeneousComponent_eq_zero,
        hQ.homogeneousComponent_eq_zero, add_zero, add_zero]

end DerivedGeometry

end
