import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.Cells
import Canon.Lemmas.DerivedGeometry.EtaleLift.PolynomialFibre
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Homogeneous polynomials in the cells of a simplex

For a simplicial commutative algebra `A` the polynomials over `A` in the operators onto `[n]` form,
in each degree of homogeneity `w`, a simplicial abelian group, the operators acting linearly on the
variables. Over a `ℚ`-algebra it is a retract of the `w`-fold suspension of `A`: multiplication has
the section that sends a polynomial to its partial derivatives divided by `w`, by Euler's identity.

* `DerivedGeometry.cellPowers A n w`: the iterated suspensions.
* `DerivedGeometry.cellLayer A n w`: the homogeneous polynomials.
* `DerivedGeometry.cellLayerProduct`, `DerivedGeometry.cellLayerSection`,
  `DerivedGeometry.cellLayerSection_product`: the retraction.
-/

universe u

open CategoryTheory Simplicial Opposite MvPolynomial
open DerivedGeometry.simplexCells

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The operators onto `[n]`, the variables in dimension `d`. -/
abbrev CellIndex (n : ℕ) (d : SimplexCategoryᵒᵖ) : Type :=
  {θ : d.unop ⟶ ⦋n⦌ // CoversVertices Set.univ θ}

instance (n : ℕ) (d : SimplexCategoryᵒᵖ) : Finite (CellIndex n d) :=
  have : Finite (d.unop ⟶ ⦋n⦌) := Finite.of_injective (fun θ => θ.toOrderHom.toFun)
    fun _ _ h => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h)
  inferInstance

variable (A : SimplicialObject (CommAlgCat.{u} k)) (n : ℕ)

/-- The polynomials in the cells over `A`, in one dimension. -/
abbrev CellPolynomial (d : SimplexCategoryᵒᵖ) : Type u :=
  MvPolynomial (CellIndex n d) (A.obj d)

variable {A n}

open Classical in
/-- The variable of an operator, zero unless it is onto `[n]`. -/
def cellVariable {d : SimplexCategoryᵒᵖ} (θ : d.unop ⟶ ⦋n⦌) : CellPolynomial A n d :=
  if h : CoversVertices Set.univ θ then X ⟨θ, h⟩ else 0

theorem cellVariable_coe {d : SimplexCategoryᵒᵖ} (θ : CellIndex n d) :
    cellVariable (A := A) θ.1 = X θ :=
  dif_pos θ.2

theorem cellVariable_of_not {d : SimplexCategoryᵒᵖ} {θ : d.unop ⟶ ⦋n⦌}
    (h : ¬CoversVertices Set.univ θ) : (cellVariable θ : CellPolynomial A n d) = 0 :=
  dif_neg h

theorem isHomogeneous_cellVariable {d : SimplexCategoryᵒᵖ} (θ : d.unop ⟶ ⦋n⦌) :
    (cellVariable θ : CellPolynomial A n d).IsHomogeneous 1 := by
  rw [cellVariable]
  split_ifs
  exacts [isHomogeneous_X _ _, isHomogeneous_zero _ _ _]

variable {d e : SimplexCategoryᵒᵖ}

/-- The linear action of an operator on the polynomials in the cells. -/
def cellPolynomialMap (g : d ⟶ e) : CellPolynomial A n d →+* CellPolynomial A n e :=
  eval₂Hom ((C : A.obj e →+* _).comp (A.map g).hom.toRingHom)
    fun θ => cellVariable (g.unop ≫ θ.1)

theorem cellPolynomialMap_C (g : d ⟶ e) (a : A.obj d) :
    cellPolynomialMap (n := n) g (C a) = C ((A.map g).hom a) :=
  eval₂Hom_C _ _ a

theorem cellPolynomialMap_cellVariable (g : d ⟶ e) (θ : d.unop ⟶ ⦋n⦌) :
    cellPolynomialMap g (cellVariable θ : CellPolynomial A n d) = cellVariable (g.unop ≫ θ) := by
  by_cases h : CoversVertices Set.univ θ
  · rw [cellVariable, dif_pos h]
    exact eval₂Hom_X' _ _ _
  · rw [cellVariable_of_not h, map_zero, cellVariable_of_not fun h' => h h'.of_comp]

theorem cellPolynomialMap_id :
    cellPolynomialMap (𝟙 d) = RingHom.id (CellPolynomial A n d) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) fun θ => ?_
  · rw [cellPolynomialMap_C, A.map_id]
    rfl
  · exact (eval₂Hom_X' _ _ θ).trans ((congrArg cellVariable (Category.id_comp θ.1)).trans
      (cellVariable_coe θ))

theorem cellPolynomialMap_comp {f : SimplexCategoryᵒᵖ} (g : d ⟶ e) (g' : e ⟶ f) :
    cellPolynomialMap (g ≫ g') =
      (cellPolynomialMap g').comp (cellPolynomialMap (A := A) (n := n) g) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) fun θ => ?_
  · rw [RingHom.comp_apply, cellPolynomialMap_C, cellPolynomialMap_C, cellPolynomialMap_C,
      A.map_comp]
    rfl
  · rw [RingHom.comp_apply, ← cellVariable_coe, cellPolynomialMap_cellVariable,
      cellPolynomialMap_cellVariable, cellPolynomialMap_cellVariable]
    exact congrArg cellVariable (Category.assoc _ _ _)

theorem isHomogeneous_cellPolynomialMap (g : d ⟶ e) {w : ℕ} {P : CellPolynomial A n d}
    (hP : P.IsHomogeneous w) : (cellPolynomialMap g P).IsHomogeneous w := by
  have h : (cellPolynomialMap g P).IsHomogeneous (1 * w) := hP.eval₂ _ _
    (fun a => isHomogeneous_C _ ((A.map g).hom a)) fun θ => isHomogeneous_cellVariable _
  rwa [one_mul] at h

theorem constantCoeff_cellPolynomialMap (g : d ⟶ e) (P : CellPolynomial A n d) :
    constantCoeff (cellPolynomialMap g P) = (A.map g).hom (constantCoeff P) := by
  have h : (constantCoeff : CellPolynomial A n e →+* A.obj e).comp (cellPolynomialMap g) =
      (A.map g).hom.toRingHom.comp constantCoeff :=
    MvPolynomial.ringHom_ext (fun a => by simp [cellPolynomialMap_C]) fun θ => by
      rw [RingHom.comp_apply, ← cellVariable_coe, cellPolynomialMap_cellVariable, RingHom.comp_apply,
        cellVariable_coe θ, constantCoeff_X, map_zero]
      by_cases h : CoversVertices Set.univ (g.unop ≫ θ.1)
      · rw [cellVariable, dif_pos h, constantCoeff_X]
      · rw [cellVariable_of_not h, map_zero]
  exact RingHom.congr_fun h P

open Classical in
/-- The chain rule. -/
theorem pderiv_cellPolynomialMap [Fintype (CellIndex n d)] (g : d ⟶ e) (ψ : CellIndex n e)
    (P : CellPolynomial A n d) :
    pderiv ψ (cellPolynomialMap g P) = ∑ θ : CellIndex n d,
      if g.unop ≫ θ.1 = ψ.1 then cellPolynomialMap g (pderiv θ P) else 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [cellPolynomialMap_C]
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ => by split_ifs <;> simp
  | mul_X P i hP =>
    have hi : pderiv ψ (cellVariable (g.unop ≫ i.1) : CellPolynomial A n e) =
        if g.unop ≫ i.1 = ψ.1 then 1 else 0 := by
      by_cases h : CoversVertices Set.univ (g.unop ≫ i.1)
      · rw [cellVariable, dif_pos h, pderiv_X, Pi.single_apply]
        simp [Subtype.ext_iff, eq_comm]
      · rw [cellVariable_of_not h, map_zero, if_neg fun (he : g.unop ≫ i.1 = ψ.1) => h (he ▸ ψ.2)]
    have hX : cellPolynomialMap g (X i : CellPolynomial A n d) = cellVariable (g.unop ≫ i.1) := by
      rw [← cellVariable_coe, cellPolynomialMap_cellVariable]
    rw [map_mul, hX, pderiv_mul, hP, hi, Finset.sum_mul]
    have hr : ∀ θ : CellIndex n d,
        (if g.unop ≫ θ.1 = ψ.1 then cellPolynomialMap g (pderiv θ (P * X i)) else 0) =
          (if g.unop ≫ θ.1 = ψ.1 then cellPolynomialMap g (pderiv θ P) else 0) *
              cellVariable (g.unop ≫ i.1) +
            if θ = i then cellPolynomialMap g P * (if g.unop ≫ i.1 = ψ.1 then 1 else 0) else 0 :=
      fun θ => by
        by_cases h : θ = i
        · subst h
          rw [if_pos rfl]
          split_ifs <;> simp [hX, mul_comm, add_comm]
        · rw [if_neg h, add_zero, pderiv_mul, pderiv_X_of_ne (Ne.symm h), mul_zero, add_zero]
          split_ifs <;> simp [hX]
    rw [Finset.sum_congr rfl fun θ _ => hr θ, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

variable (A n)

/-- The iterated suspensions of `A` by the cells. -/
def cellPowers : ℕ → SimplicialObject AddCommGrpCat.{u}
  | 0 => additiveGroups A
  | w + 1 => simplexCells (cellPowers w) n Set.univ

/-- The homogeneous polynomials of degree `w` in the cells. -/
def cellLayer (w : ℕ) : SimplicialObject AddCommGrpCat.{u} where
  obj d := AddCommGrpCat.of (homogeneousSubmodule (CellIndex n d) (A.obj d) w)
  map g := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun P => ⟨cellPolynomialMap g P.1, isHomogeneous_cellPolynomialMap g P.2⟩)
    fun P Q => Subtype.ext (map_add (cellPolynomialMap g) P.1 Q.1))
  map_id d := by
    ext P : 2
    exact Subtype.ext (RingHom.congr_fun cellPolynomialMap_id P.1)
  map_comp g g' := by
    ext P : 2
    exact Subtype.ext (RingHom.congr_fun (cellPolynomialMap_comp g g') P.1)

/-- The product of a list of cells, as a polynomial. -/
def cellProduct : ∀ (w : ℕ) (d : SimplexCategoryᵒᵖ),
    (cellPowers A n w).obj d →+ CellPolynomial A n d
  | 0, d => (C : A.obj d →+* CellPolynomial A n d).toAddMonoidHom
  | w + 1, d => carrierLift fun θ => (AddMonoidHom.mulLeft (cellVariable θ)).comp (cellProduct w d)

variable {A n}

theorem cellProduct_cell {w : ℕ} (θ : d.unop ⟶ ⦋n⦌) (z : (cellPowers A n w).obj d) :
    cellProduct A n (w + 1) d (cell θ z) = cellVariable θ * cellProduct A n w d z :=
  carrierLift_cell _ (fun θ h => AddMonoidHom.ext fun z => by
    show cellVariable θ * cellProduct A n w d z = 0
    rw [cellVariable_of_not h, zero_mul]) θ z

theorem isHomogeneous_cellProduct : ∀ (w : ℕ) (t : (cellPowers A n w).obj d),
    (cellProduct A n w d t).IsHomogeneous w
  | 0, t => isHomogeneous_C _ _
  | w + 1, t => by
    change Carrier (cellPowers A n w) Set.univ d at t
    induction t using Finsupp.induction_linear with
    | zero => exact (map_zero (cellProduct A n (w + 1) d)).symm ▸ isHomogeneous_zero _ _ _
    | add a b ha hb => exact (map_add (cellProduct A n (w + 1) d) a b).symm ▸ ha.add hb
    | single θ z =>
      rw [← cell_of_covers θ.2]
      exact (cellProduct_cell θ.1 z).symm ▸ (add_comm 1 w ▸
        (isHomogeneous_cellVariable θ.1).mul (isHomogeneous_cellProduct w z) :)

theorem map_cellProduct (g : d ⟶ e) : ∀ (w : ℕ) (t : (cellPowers A n w).obj d),
    cellPolynomialMap g (cellProduct A n w d t) =
      cellProduct A n w e ((cellPowers A n w).map g t)
  | 0, t => cellPolynomialMap_C g t
  | w + 1, t => by
    refine DFunLike.congr_fun (carrier_hom_ext
      (f := (cellPolynomialMap g).toAddMonoidHom.comp (cellProduct A n (w + 1) d))
      (g := (cellProduct A n (w + 1) e).comp ((cellPowers A n (w + 1)).map g).hom)
      fun θ _ z => ?_) t
    show cellPolynomialMap g (cellProduct A n (w + 1) d (cell θ z)) =
      cellProduct A n (w + 1) e ((simplexCells (cellPowers A n w) n Set.univ).map g (cell θ z))
    exact ((congrArg _ (cellProduct_cell θ z)).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·)
      (cellPolynomialMap_cellVariable g θ) (map_cellProduct g w z)))).trans
      ((congrArg _ (map_cell g θ z)).trans (cellProduct_cell _ _)).symm

variable (A n) in
/-- Multiplication, onto the homogeneous polynomials. -/
def cellLayerProduct (w : ℕ) : cellPowers A n w ⟶ cellLayer A n w where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun t => ⟨cellProduct A n w d t, isHomogeneous_cellProduct w t⟩)
    fun s t => Subtype.ext (map_add (cellProduct A n w d) s t))
  naturality d e g := by
    ext t : 2
    exact Subtype.ext (map_cellProduct g w t).symm

section Section

variable [Algebra ℚ k]

variable (k) in
/-- The inverse of a positive natural number. -/
def invSucc (w : ℕ) : k :=
  algebraMap ℚ k (1 / (w + 1))

theorem succ_mul_invSucc (w : ℕ) : ((w + 1 : ℕ) : k) * invSucc k w = 1 := by
  rw [invSucc, ← map_natCast (algebraMap ℚ k) (w + 1), ← map_mul]
  have h : ((w + 1 : ℕ) : ℚ) * (1 / (w + 1)) = 1 := by
    rw [Nat.cast_add, Nat.cast_one, mul_one_div, div_self]
    exact Nat.cast_add_one_ne_zero w
  rw [h, map_one]

variable (A n) in
open Classical in
/-- The iterated derivatives, divided by the factorial. -/
def cellSection : ∀ (w : ℕ) (d : SimplexCategoryᵒᵖ),
    CellPolynomial A n d →+ (cellPowers A n w).obj d
  | 0, _ => constantCoeff.toAddMonoidHom
  | w + 1, d =>
    letI := Fintype.ofFinite (CellIndex n d)
    ∑ θ : CellIndex n d, (cell θ.1).comp ((cellSection w d).comp
      ((AddMonoidHom.mulLeft (C (algebraMap k (A.obj d) (invSucc k w)))).comp
        (pderiv θ).toLinearMap.toAddMonoidHom))

theorem cellSection_succ [Fintype (CellIndex n d)] (w : ℕ) (P : CellPolynomial A n d) :
    cellSection A n (w + 1) d P = ∑ θ : CellIndex n d, cell θ.1
      (cellSection A n w d (C (algebraMap k (A.obj d) (invSucc k w)) * pderiv θ P)) := by
  rw [cellSection]
  refine (AddMonoidHom.finsetSum_apply _ _ _).trans ?_
  exact Finset.sum_congr (by ext θ; simp) fun θ _ => rfl

theorem map_cellSection (g : d ⟶ e) : ∀ (w : ℕ) (P : CellPolynomial A n d),
    (cellPowers A n w).map g (cellSection A n w d P) =
      cellSection A n w e (cellPolynomialMap g P)
  | 0, P => (constantCoeff_cellPolynomialMap g P).symm
  | w + 1, P => by
    classical
    let _ := Fintype.ofFinite (CellIndex n d)
    let _ := Fintype.ofFinite (CellIndex n e)
    let c (f : SimplexCategoryᵒᵖ) : CellPolynomial A n f :=
      C (algebraMap k (A.obj f) (invSucc k w))
    have hc : cellPolynomialMap g (c d) = c e := by
      rw [cellPolynomialMap_C]
      exact congrArg C ((A.map g).hom.commutes _)
    let F : CellIndex n e → CellPolynomial A n e →+ Carrier (cellPowers A n w) Set.univ e :=
      fun ψ => (cell ψ.1).comp ((cellSection A n w e).comp (AddMonoidHom.mulLeft (c e)))
    let G : CellIndex n d → CellPolynomial A n e := fun θ => cellPolynomialMap g (pderiv θ P)
    rw [cellSection_succ, cellSection_succ]
    refine (map_sum ((simplexCells (cellPowers A n w) n Set.univ).map g).hom _ _).trans ?_
    change _ = ∑ ψ, F ψ (pderiv ψ (cellPolynomialMap g P))
    simp only [pderiv_cellPolynomialMap, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    refine (map_cell g θ.1 _).trans ?_
    rw [map_cellSection g w, map_mul, hc]
    by_cases h : CoversVertices Set.univ (g.unop ≫ θ.1)
    · rw [Finset.sum_eq_single_of_mem (⟨g.unop ≫ θ.1, h⟩ : CellIndex n e) (Finset.mem_univ _)]
      · rw [if_pos rfl]
        rfl
      · intro ψ _ hψ
        rw [if_neg fun he => hψ (Subtype.ext he.symm), map_zero]
    · rw [cell_of_not h, AddMonoidHom.zero_apply, Finset.sum_eq_zero fun ψ _ => by
        rw [if_neg fun (he : g.unop ≫ θ.1 = ψ.1) => h (he ▸ ψ.2), map_zero]]

theorem cellProduct_cellSection : ∀ (w : ℕ) {P : CellPolynomial A n d}, P.IsHomogeneous w →
    cellProduct A n w d (cellSection A n w d P) = P
  | 0, P, hP => (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)).symm
  | w + 1, P, hP => by
    classical
    let _ := Fintype.ofFinite (CellIndex n d)
    rw [cellSection_succ]
    refine (map_sum (cellProduct A n (w + 1) d) _ _).trans ?_
    have h : ∀ θ : CellIndex n d, cellProduct A n (w + 1) d (cell θ.1 (cellSection A n w d
        (C (algebraMap k (A.obj d) (invSucc k w)) * pderiv θ P))) =
        C (algebraMap k (A.obj d) (invSucc k w)) * (X θ * pderiv θ P) := fun θ => by
      rw [cellProduct_cell, cellVariable_coe, cellProduct_cellSection w ((hP.pderiv).C_mul _),
        mul_left_comm]
    rw [Finset.sum_congr rfl fun θ _ => h θ, ← Finset.mul_sum, hP.sum_X_mul_pderiv, nsmul_eq_mul,
      ← map_natCast (C : A.obj d →+* CellPolynomial A n d), ← mul_assoc, ← map_mul,
      ← map_natCast (algebraMap k (A.obj d)), ← map_mul, mul_comm (invSucc k w), succ_mul_invSucc,
      map_one, map_one, one_mul]

variable (A n) in
/-- The section of multiplication. -/
def cellLayerSection (w : ℕ) : cellLayer A n w ⟶ cellPowers A n w where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun P => cellSection A n w d P.1)
    fun P Q => map_add (cellSection A n w d) P.1 Q.1)
  naturality d e g := by
    ext P : 2
    exact (map_cellSection g w P.1).symm

theorem cellLayerSection_product (w : ℕ) :
    cellLayerSection A n w ≫ cellLayerProduct A n w = 𝟙 _ := by
  ext d P : 4
  exact Subtype.ext (cellProduct_cellSection w P.2)

end Section

end DerivedGeometry

end
