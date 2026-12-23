/-
A cube model as a cube of modules with the circle algebras as homology.
-/
import Canon.Lemmas.Dowlin.CubeModel
import Canon.Lemmas.Dowlin.CubePage

/-!
# A cube model as a cube of modules

The blocks of the matrix of a `Dowlin.CubeModel` between the generators over single states are the
differentials and edge maps of a `Dowlin.CircleCube`; the component of degree `g` keeps, at the
generator `x`, the monomials `U^e` with `2 (degree x - |e|) = g`.

## Main declarations

* `Dowlin.degreePart`: the monomials of one degree.
* `Dowlin.CubeModel.toCircleCube`: the cube of modules of a model.
-/

open MvPolynomial Finset Function

namespace Dowlin

variable {ι : Type} [Fintype ι]

/-- The monomials of a polynomial whose exponents sum to half of `a`. -/
noncomputable def degreePart (a : ℤ) : MvPolynomial ι ℚ →ₗ[ℚ] MvPolynomial ι ℚ :=
  (basisMonomials ι ℚ).constr ℚ fun e => if 2 * ∑ i, (e i : ℤ) = a then monomial e 1 else 0

/-- The coefficients of `degreePart`. -/
theorem coeff_degreePart (a : ℤ) (e : ι →₀ ℕ) (P : MvPolynomial ι ℚ) :
    coeff e (degreePart a P) = if 2 * ∑ i, (e i : ℤ) = a then coeff e P else 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial f c =>
    have h : monomial f c = c • basisMonomials ι ℚ f := by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
    rw [h, map_smul, degreePart, Module.Basis.constr_basis, ← h, coeff_smul, smul_eq_mul]
    classical
    by_cases hf : f = e
    · subst hf
      split_ifs <;> simp
    · split_ifs <;> simp [coeff_monomial, hf]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]; split_ifs <;> simp

/-- The degree parts of a product with a homogeneous polynomial. -/
theorem degreePart_mul {r : MvPolynomial ι ℚ} {k : ℕ} (hr : r.IsHomogeneous k) (a : ℤ)
    (P : MvPolynomial ι ℚ) : degreePart a (r * P) = r * degreePart (a - 2 * k) P := by
  classical
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [coeff_degreePart, coeff_mul, coeff_mul]
  have key : ∀ x ∈ antidiagonal e, coeff x.1 r ≠ 0 →
      (2 * ∑ i, (e i : ℤ) = a ↔ 2 * ∑ i, (x.2 i : ℤ) = a - 2 * k) := by
    intro x hx h
    have h1 : x.1.degree = k := by
      by_contra hne
      exact h (hr.coeff_eq_zero hne)
    rw [Finsupp.degree_eq_sum] at h1
    have h2 : (∑ i, (e i : ℤ)) = ∑ i, (x.1 i : ℤ) + ∑ i, (x.2 i : ℤ) := by
      rw [← sum_add_distrib, ← Finset.mem_antidiagonal.1 hx]
      simp
    have h3 : (∑ i, (x.1 i : ℤ)) = k := by exact_mod_cast h1
    omega
  split_ifs with he
  · refine sum_congr rfl fun x hx => ?_
    by_cases h0 : coeff x.1 r = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [coeff_degreePart, if_pos ((key x hx h0).1 he)]
  · refine (sum_eq_zero fun x hx => ?_).symm
    by_cases h0 : coeff x.1 r = 0
    · rw [h0, zero_mul]
    · rw [coeff_degreePart, if_neg fun h => he ((key x hx h0).2 h), mul_zero]

/-- A polynomial all of whose monomials have one degree is homogeneous. -/
theorem isHomogeneous_of_sum_eq {P : MvPolynomial ι ℚ} {d : ℤ}
    (h : ∀ e, coeff e P ≠ 0 → ∑ i, (e i : ℤ) = d) : P.IsHomogeneous d.toNat := by
  intro e he
  have hdeg : Finsupp.weight (1 : ι → ℕ) e = ∑ i, e i := by
    rw [show (1 : ι → ℕ) = fun _ => 1 from rfl, ← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  rw [hdeg, ← h e he, ← Nat.cast_sum, Int.toNat_natCast]

/-- Taking the monomials of one degree twice is taking them once. -/
theorem degreePart_degreePart (a : ℤ) (P : MvPolynomial ι ℚ) :
    degreePart a (degreePart a P) = degreePart a P := by
  refine MvPolynomial.ext _ _ fun e => ?_
  simp only [coeff_degreePart]
  split_ifs <;> rfl

namespace CubeModel

variable {D : Diagram.PD} {σ : Type} [Fintype σ] (M : CubeModel D ι σ)

/-- An entry of the matrix never lowers a state. -/
theorem vertex_le' {x y : σ} (h : M.matrix x y ≠ 0) : M.vertex x ≤ M.vertex y :=
  fun c hc => M.vertex_le x y h c hc

/-- The block of the matrix between the generators over two states. -/
def block (s t : D.State) :
    Matrix {x // M.vertex x = s} {x // M.vertex x = t} (MvPolynomial ι ℚ) :=
  M.matrix.submatrix Subtype.val Subtype.val

/-- The component of one degree at the generators over a state. -/
noncomputable def component (s : D.State) (g : ℤ) :
    ({x // M.vertex x = s} → MvPolynomial ι ℚ) →ₗ[ℚ]
      ({x // M.vertex x = s} → MvPolynomial ι ℚ) :=
  LinearMap.pi fun x => degreePart (2 * M.degree x.1 - g) ∘ₗ LinearMap.proj x

/-- The components of a block commute with it up to the shift of degree. -/
theorem component_block (s t : D.State) (g : ℤ) (v : {x // M.vertex x = s} → MvPolynomial ι ℚ) :
    M.component t g (Matrix.vecMulLinear (M.block s t) v) =
      Matrix.vecMulLinear (M.block s t) (M.component s (g + 2) v) := by
  funext y
  show degreePart _ (∑ x, v x * M.matrix x.1 y.1) =
    ∑ x, degreePart (2 * M.degree x.1 - (g + 2)) (v x) * M.matrix x.1 y.1
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : M.matrix x.1 y.1 = 0
  · rw [h, mul_zero, mul_zero, map_zero]
  · have hsum : ∀ e, coeff e (M.matrix x.1 y.1) ≠ 0 →
        ∑ i, (e i : ℤ) = M.degree y.1 - M.degree x.1 + 1 := fun e he => by
      have := M.isShift x.1 y.1 e he
      omega
    obtain ⟨e, he⟩ := exists_coeff_ne_zero h
    have hpos : 0 ≤ M.degree y.1 - M.degree x.1 + 1 :=
      (hsum e he) ▸ sum_nonneg fun i _ => Int.natCast_nonneg _
    rw [mul_comm (v x), degreePart_mul (isHomogeneous_of_sum_eq hsum), mul_comm (M.matrix x.1 y.1),
      Int.toNat_of_nonneg hpos]
    congr 3
    omega

/-- The sum over all generators of a product of two entries splits into the sums over the states
between the two ends. -/
theorem sum_states_mul_eq_zero (x y : σ) (S : Finset D.State)
    (hS : ∀ s, M.vertex x ≤ s → s ≤ M.vertex y → s ∈ S) :
    ∑ s ∈ S, ∑ z : {z // M.vertex z = s}, M.matrix x z.1 * M.matrix z.1 y = 0 := by
  have h : ∀ s : D.State, ∑ z : {z // M.vertex z = s}, M.matrix x z.1 * M.matrix z.1 y =
      ∑ z with M.vertex z = s, M.matrix x z * M.matrix z y := fun s =>
    (sum_subtype (univ.filter fun z => M.vertex z = s) (fun z => by simp)
      fun z => M.matrix x z * M.matrix z y).symm
  rw [sum_congr rfl fun s _ => h s, sum_fiberwise_eq_sum_filter, sum_filter_of_ne,
    ← Matrix.mul_apply, M.matrix_mul_self, Matrix.zero_apply]
  intro z _ hz
  exact hS _ (M.vertex_le' (left_ne_zero_of_mul hz)) (M.vertex_le' (right_ne_zero_of_mul hz))

/-- **The cube of modules of a model**, with one variable marked. -/
noncomputable def toCircleCube (i : ι) (p : D.Edge)
    (hp : ∃ u : ℚ, u ≠ 0 ∧ M.arcs (X i) = MvPolynomial.C u * X p) :
    CircleCube D ι fun s => {x // M.vertex x = s} → MvPolynomial ι ℚ where
  toArcs := M.arcs
  toArcs_surjective := M.arcs_surjective
  toArcs_isHomogeneous k r hr := by
    choose u e _ hue using M.arcs_X
    have h : M.arcs = aeval fun i => MvPolynomial.C (u i) * X (e i) :=
      algHom_ext fun i => by rw [hue, aeval_X]
    rw [h, ← one_mul k]
    exact hr.aeval _ fun i => isHomogeneous_C_mul_X _ _
  pt := p
  marked := X i
  marked_isHomogeneous := isHomogeneous_X _ i
  marked_eq := hp
  marked_regular _ v h := funext fun x =>
    (mul_eq_zero.1 (congrFun h x : X i * v x = 0)).resolve_left (X_ne_zero i)
  component := M.component
  component_smul s g k r v hr := funext fun x => by
    show degreePart _ (r * v x) = r * degreePart (2 * M.degree x.1 - (g + 2 * k)) (v x)
    rw [degreePart_mul hr, sub_sub]
  diff s := Matrix.vecMulLinear (M.block s s)
  diff_diff s v := by
    rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    suffices h : M.block s s * M.block s s = 0 by rw [h, Matrix.vecMul_zero]
    ext x y : 1
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have h := M.sum_states_mul_eq_zero x.1 y.1 {s} fun t h1 h2 => by
      rw [x.2] at h1
      rw [y.2] at h2
      exact mem_singleton.2 (le_antisymm h2 h1)
    rwa [sum_singleton] at h
  component_diff s g v := M.component_block s s g v
  edge s t := Matrix.vecMulLinear (M.block s t)
  component_edge s c _ g v := M.component_block s _ g v
  diff_edge s c hc v := by
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← Matrix.vecMul_add]
    suffices h : M.block s (update s c true) * M.block (update s c true) (update s c true) +
        M.block s s * M.block s (update s c true) = 0 by rw [h, Matrix.vecMul_zero]
    ext x y : 1
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
    have hne : s ≠ update s c true := fun h => by
      have := congrFun h c
      rw [update_self, hc] at this
      exact Bool.false_ne_true this
    have h := M.sum_states_mul_eq_zero x.1 y.1 {s, update s c true} fun t h1 h2 => by
      rw [x.2] at h1
      rw [y.2] at h2
      rw [mem_insert, mem_singleton]
      by_cases htc : t c = true
      · refine Or.inr (le_antisymm h2 fun j => ?_)
        rcases eq_or_ne j c with rfl | hj
        · rw [update_self, htc]
        · rw [update_of_ne hj]; exact h1 j
      · refine Or.inl (le_antisymm (fun j => ?_) h1)
        rcases eq_or_ne j c with rfl | hj
        · rw [Bool.eq_false_iff.2 htc]; exact Bool.false_le _
        · have := h2 j; rwa [update_of_ne hj] at this
    rw [sum_pair hne, add_comm] at h
    exact h
  edge_edge s c c' hne hc hc' v hv := by
    set t₁ := update s c true
    set t₂ := update s c' true
    set u := update t₁ c' true with hu
    refine ⟨-Matrix.vecMulLinear (M.block s u) v, ?_⟩
    have hmat : M.block s s * M.block s u + M.block s u * M.block u u +
        M.block s t₁ * M.block t₁ u + M.block s t₂ * M.block t₂ u = 0 := by
      ext x y : 1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply]
      have hval : ∀ (t : D.State) (a b : Bool), (∀ j, j ≠ c → j ≠ c' → t j = s j) → t c = a →
          t c' = b → t = update (update s c a) c' b := by
        intro t a b h1 h2 h3
        funext j
        rcases eq_or_ne j c' with rfl | hj'
        · rw [update_self, h3]
        · rw [update_of_ne hj']
          rcases eq_or_ne j c with rfl | hj
          · rw [update_self, h2]
          · rw [update_of_ne hj]; exact h1 j hj hj'
      have hsc : update s c false = s := by rw [← hc]; exact update_eq_self c s
      have hsc' : update s c' false = s := by rw [← hc']; exact update_eq_self c' s
      have htc' : t₁ c' = false := by rw [show t₁ = update s c true from rfl, update_of_ne hne.symm, hc']
      have h := M.sum_states_mul_eq_zero x.1 y.1 {s, u, t₁, t₂} fun t h1 h2 => by
        rw [x.2] at h1
        rw [y.2] at h2
        simp only [mem_insert, mem_singleton]
        have hout : ∀ j, j ≠ c → j ≠ c' → t j = s j := fun j hj hj' => le_antisymm (by
          have := h2 j
          rwa [hu, update_of_ne hj', show t₁ = update s c true from rfl, update_of_ne hj] at this)
          (h1 j)
        have h' := hval t (t c) (t c') hout rfl rfl
        rcases htc : t c with _ | _ <;> rcases htc'' : t c' with _ | _ <;> rw [htc, htc''] at h'
        · rw [hsc, hsc'] at h'
          exact Or.inl h'
        · rw [hsc] at h'
          exact Or.inr (Or.inr (Or.inr h'))
        · refine Or.inr (Or.inr (Or.inl (h'.trans ?_)))
          conv_lhs => rw [show update s c true = t₁ from rfl, ← htc']
          exact update_eq_self c' t₁
        · exact Or.inr (Or.inl h')
      have h1 : s ≠ u := fun h => by
        have := congrFun h c'; rw [hu, update_self, hc'] at this; exact Bool.false_ne_true this
      have h2 : s ≠ t₁ := fun h => by
        have := congrFun h c
        rw [show t₁ = update s c true from rfl, update_self, hc] at this
        exact Bool.false_ne_true this
      have h3 : s ≠ t₂ := fun h => by
        have := congrFun h c'
        rw [show t₂ = update s c' true from rfl, update_self, hc'] at this
        exact Bool.false_ne_true this
      have h4 : u ≠ t₁ := fun h => by
        have := congrFun h c'; rw [hu, update_self, htc'] at this
        exact Bool.false_ne_true this.symm
      have h5 : u ≠ t₂ := fun h => by
        have := congrFun h c
        rw [hu, update_of_ne hne, show t₁ = update s c true from rfl, update_self,
          show t₂ = update s c' true from rfl, update_of_ne hne, hc] at this
        exact Bool.false_ne_true this.symm
      have h6 : t₁ ≠ t₂ := fun h => by
        have := congrFun h c'
        rw [htc', show t₂ = update s c' true from rfl, update_self] at this
        exact Bool.false_ne_true this
      rw [sum_insert (by simp [h1, h2, h3]), sum_insert (by simp [h4, h5]), sum_pair h6] at h
      rw [← h]
      simp only [block, Matrix.submatrix_apply]
      abel
    have hv' : Matrix.vecMul v (M.block s s) = 0 := hv
    have h := congrArg (Matrix.vecMul v) hmat
    simp only [Matrix.vecMul_add, Matrix.vecMul_zero, ← Matrix.vecMul_vecMul, hv',
      Matrix.zero_vecMul, zero_add] at h
    rw [add_assoc] at h
    simp only [Matrix.vecMulLinear_apply, Matrix.neg_vecMul]
    exact neg_eq_of_add_eq_zero_right h
  gen := M.gen
  isCyclic := M.cyclic
  shift := M.shift
  component_gen s g := by
    funext x
    rw [ite_apply, Pi.zero_apply]
    show degreePart _ (M.gen s x) = _
    refine MvPolynomial.ext _ _ fun e => ?_
    rw [coeff_degreePart]
    by_cases he : coeff e (M.gen s x) = 0
    · rw [he, ite_self, apply_ite (coeff e), he, coeff_zero, ite_self]
    · have h := M.gen_degree s x e he
      rw [show stateHeight s = ((univ.filter fun c => s c = true).card : ℤ) from rfl]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rw [coeff_zero]
  base := M.base
  edge_gen_notMem := M.edge_ne_zero

end CubeModel

end Dowlin
