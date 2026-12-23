import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial
import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantialSpace.Sanity
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PairingValues
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PartsValues
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Recolour
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingProduct
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ExponentialShift
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GroupLike

/-!
# Tests for the top-substantial series

Struts from bottom to top colours compose like matrices, a factor of struts shifts the colours of
the other series, exponentials of struts compose to exponentials, the identities are units, and the
tensor product puts the second factor to the right and is strictly associative, with the identity of
`0` as its unit.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace JacobiCategoryTopSubstantialSanity

open DiagramSpace

universe u

variable {k : Type u} [CommRing k]

/-- The series of the combination `∑ A j i • (i⁺ — j⁻)` of struts. -/
def matrixSeries {g f : ℕ} (A : Matrix (Fin f) (Fin g) k) : JacobiSeries k (Fin g ⊕ Fin f) :=
  GradedCompletion.ofHomogeneous _ 1 ⟨∑ j, ∑ i, A j i • strut k (Sum.inl i) (Sum.inr j),
    Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
      Submodule.smul_mem _ _ (strut_mem_degreePart _ _)⟩

/-- Such a series is a morphism. -/
theorem matrixSeries_mem {g f : ℕ} (A : Matrix (Fin f) (Fin g) k) :
    matrixSeries A ∈ topSubstantial k g f := by
  refine JacobiSeries.mem_substantial.mpr fun d => ?_
  rw [matrixSeries, GradedCompletion.component_ofHomogeneous]
  split_ifs
  · show (∑ j, ∑ i, A j i • strut k (Sum.inl i) (Sum.inr j)) ∈
      substantialPart k (Set.range Sum.inl)
    exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (of_mem_substantialPart (V := Empty) (L := Fin 2) (G := SmallDiagram.strut.graph)
        (col := ![Sum.inl i, Sum.inr j]) (by simp [isSubstantial_strut_iff]))
  · exact Submodule.zero_mem _

/-- A strut from a top colour to a bottom colour and the empty diagram are morphisms, so the
hypotheses of the tests below hold. -/
theorem strut_one_mem {g f : ℕ} (i : Fin g) (j : Fin f) :
    (∃ h : strut k (Sum.inl i : Fin g ⊕ Fin f) (Sum.inr j) ∈ degreePart k (Fin g ⊕ Fin f) 1,
        GradedCompletion.ofHomogeneous _ 1 ⟨_, h⟩ ∈ topSubstantial k g f) ∧
      (1 : JacobiSeries k (Fin g ⊕ Fin f)) ∈ topSubstantial k g f := by
  refine ⟨⟨strut_mem_degreePart _ _, JacobiSeries.mem_substantial.mpr fun d => ?_⟩,
    JacobiSeries.one_mem_substantial _⟩
  rw [GradedCompletion.component_ofHomogeneous]
  split_ifs
  · exact of_mem_substantialPart (V := Empty) (L := Fin 2) (G := SmallDiagram.strut.graph)
      (col := ![Sum.inl i, Sum.inr j]) (by simp [isSubstantial_strut_iff])
  · exact Submodule.zero_mem _

/-- **Struts compose like matrices:** the first term of a composite is the product of the two
matrices. -/
theorem component_one_comp_matrix {h g f : ℕ} (A : Matrix (Fin f) (Fin g) k)
    (B : Matrix (Fin g) (Fin h) k) :
    GradedCompletion.component _ 1
        (TsA.comp ⟨_, matrixSeries_mem A⟩ ⟨_, matrixSeries_mem B⟩).1 =
      ∑ j, ∑ l, (A * B) j l • strut k (Sum.inl l : Fin h ⊕ Fin f) (Sum.inr j) := by
  classical
  simp only [TsA.comp, JacobiSeries.recolour, GradedCompletion.component_map,
    JacobiSeries.component_pairing, matrixSeries, GradedCompletion.component_ofHomogeneous]
  rw [Finset.sum_eq_single 1, Finset.sum_eq_single 1]
  · simp only [if_true, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      recolour_strut, Sum.swap_inl, Sum.swap_inr, Matrix.mul_apply, Finset.sum_smul]
    have hterm : ∀ (j : Fin f) (i : Fin g) (i' : Fin g) (l : Fin h),
        recolour k Sum.swap (degreeProj 1 (pairing k (Fin f) (Fin h) (Fin g)
          (strut k (Sum.inr i) (Sum.inl j)) (strut k (Sum.inl l) (Sum.inr i')))) =
          if i = i' then strut k (Sum.inl l : Fin h ⊕ Fin f) (Sum.inr j) else 0 := by
      intro j i i' l
      rw [strut_swap (Sum.inr i) (Sum.inl j)]
      split_ifs with hii
      · subst hii
        rw [pairing_strut_strut, strut_eq_of_strutGraph, degreeProj_of,
          if_pos (by simp), ← strut_eq_of_strutGraph, recolour_strut, Sum.swap_inl, Sum.swap_inr,
          strut_swap]
      · rw [pairing_strut_strut_of_ne j l hii, map_zero, map_zero]
    simp only [hterm, smul_ite, smul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_comm]
  · intro j _ hj
    simp [hj]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The exponential of a matrix of struts from bottom to top. -/
theorem exp_matrixSeries_eq {h g : ℕ} (D : Matrix (Fin g) (Fin h) ℚ) :
    GradedCompletion.exp (matrixSeries D) = TsA.expLink D := by
  rw [matrixSeries, TsA.expLink, JacobiSeries.shiftExp]
  refine congrArg _ (congrArg _ (Subtype.ext ?_))
  simp [shiftStruts, Fintype.sum_prod_type, strut_comm (Sum.inl _)]

/-- **The exponential shift:** composing `x` with `y` times the exponential of the struts of `D`
is composing with `y` after each colour `i⁺` of `x` became itself plus `∑ j, D i j • j⁺`. -/
theorem comp_mul_exp {h g f : ℕ} (x : TsA ℚ g f) (y : TsA ℚ h g)
    (hy : y.1 ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (D : Matrix (Fin g) (Fin h) ℚ)
    (hD : y.1 * GradedCompletion.exp (matrixSeries D) ∈ topSubstantial ℚ h g) :
    (TsA.comp x ⟨_, hD⟩).1 = JacobiSeries.recolour ℚ (Sum.elim id Sum.inl)
      (JacobiSeries.pairing ℚ (Fin h ⊕ Fin f) (Fin h) (Fin g)
        (JacobiSeries.mix (Sum.elim (fun i => Sum.elim (Sum.elim (D i) 0) (Pi.single i 1))
          fun m => Pi.single (Sum.inl (Sum.inr m)) 1) x.1) y.1) := by
  simp only [exp_matrixSeries_eq]
  exact TsA.comp_mul_shiftExp x y hy D

/-- **Exponentials of struts compose by the rule for the parts without vertices:** with symmetric
middle struts `B'` the composite has the product from bottom to top and `A' + A B' Aᵀ` at the
bottom. So middle struts are glued in chains and every way of gluing is counted once. -/
theorem comp_exp_struts {h g f : ℕ} (A : Matrix (Fin f) (Fin g) ℚ) (A' : Matrix (Fin f) (Fin f) ℚ)
    (B : Matrix (Fin g) (Fin h) ℚ) (B' : Matrix (Fin g) (Fin g) ℚ) (hB' : B'.IsSymm)
    (hx : GradedCompletion.exp (matrixSeries A) *
      JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ A') ∈ topSubstantial ℚ g f)
    (hy : GradedCompletion.exp (matrixSeries B) *
      JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ B') ∈ topSubstantial ℚ h g) :
    (TsA.comp ⟨_, hx⟩ ⟨_, hy⟩).1 = GradedCompletion.exp (matrixSeries (A * B)) *
      JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ (A' + A * B' * A.transpose)) := by
  simp only [exp_matrixSeries_eq] at hx hy ⊢
  exact TsA.comp_shiftExp A A' B B' hB' hx hy

/-- Composites of group-like morphisms are group-like. -/
theorem comp_isGroupLike {h g f : ℕ} {x : TsA ℚ g f} {y : TsA ℚ h g}
    (hx : JacobiSeries.IsGroupLike x.1) (hy : JacobiSeries.IsGroupLike y.1) :
    JacobiSeries.IsGroupLike (TsA.comp x y).1 :=
  ((hx.recolour Sum.swap).pairing hy
    (JacobiSeries.recolour_mem_substantial _
      (by rintro (a | a) ⟨b, hb⟩ <;> simp_all) x.2)).recolour _

/-- The identities are units and composition is associative. -/
theorem comp_laws [Algebra ℚ k] {e h g f : ℕ} (x : TsA k g f) (y : TsA k h g) (z : TsA k e h) :
    TsA.comp x (TsA.id k g) = x ∧ TsA.comp (TsA.id k f) x = x ∧
      TsA.comp (TsA.comp x y) z = TsA.comp x (TsA.comp y z) :=
  ⟨TsA.comp_id x, TsA.id_comp x, TsA.comp_assoc x y z⟩

/-- The term of degree zero of an identity is the empty diagram. -/
theorem component_zero_id :
    GradedCompletion.component _ 0 (TsA.id ℚ 1).1 = (1 : DiagramSpace ℚ (Fin 1 ⊕ Fin 1)) := by
  simp only [TsA.id, JacobiSeries.component_exp_ofHomogeneous]
  simp

/-- **The identity is the exponential of a matrix of struts:** half of the matrix that joins each
colour `i⁺` to `i⁻` and `i⁻` to `i⁺`. -/
theorem id_eq_expStruts (g : ℕ) :
    (TsA.id ℚ g).1 = JacobiSeries.expStruts ℚ
      (Matrix.of fun a b : Fin g ⊕ Fin g => if b = a.swap then (2⁻¹ : ℚ) else 0) := by
  have h : strutsOfMatrix ℚ (Matrix.of fun a b : Fin g ⊕ Fin g => if b = a.swap then (2⁻¹ : ℚ) else 0)
      = ∑ i : Fin g, strut ℚ (Sum.inl i : Fin g ⊕ Fin g) (Sum.inr i) := by
    simp only [strutsOfMatrix, Matrix.of_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Fintype.sum_sum_type, Sum.swap_inl, Sum.swap_inr]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [strut_swap (Sum.inr i) (Sum.inl i), ← add_smul]
    norm_num
  simp only [TsA.id, JacobiSeries.expStruts, h]

/-- The term of degree one of an identity is the sum of the struts from top to bottom. -/
theorem component_one_id :
    GradedCompletion.component _ 1 (TsA.id ℚ 2).1 =
      strut ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2) (Sum.inr 0) + strut ℚ (Sum.inl 1) (Sum.inr 1) := by
  simp only [TsA.id, JacobiSeries.component_exp_ofHomogeneous]
  simp [Fin.sum_univ_two]

/-- The identity of one strand has the square of its strut over two in degree two. -/
theorem component_two_id :
    GradedCompletion.component _ 2 (TsA.id ℚ 1).1 =
      (2⁻¹ : ℚ) • (strut ℚ (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) *
        strut ℚ (Sum.inl 0) (Sum.inr 0)) := by
  simp only [TsA.id, JacobiSeries.component_exp_ofHomogeneous]
  simp [pow_two]

/-- Tensoring with the empty diagram on the right keeps the first colours. -/
theorem tensor_one_right
    (h : strut ℚ (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) ∈ degreePart ℚ (Fin 1 ⊕ Fin 1) 1)
    (hx : GradedCompletion.ofHomogeneous _ 1 ⟨_, h⟩ ∈ topSubstantial ℚ 1 1)
    (h1 : (1 : JacobiSeries ℚ (Fin 1 ⊕ Fin 1)) ∈ topSubstantial ℚ 1 1) :
    GradedCompletion.component _ 1 (TsA.tensor (⟨_, hx⟩ : TsA ℚ 1 1) ⟨_, h1⟩).1 =
      strut ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 2) (Sum.inr 0) := by
  simp only [TsA.tensor, map_one, mul_one, JacobiSeries.recolour, GradedCompletion.component_map,
    GradedCompletion.component_ofHomogeneous_self, recolour_strut]
  rfl

/-- Tensoring with the empty diagram on the left shifts the colours by the size of the first
factor. -/
theorem tensor_one_left
    (h : strut ℚ (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) ∈ degreePart ℚ (Fin 1 ⊕ Fin 1) 1)
    (hx : GradedCompletion.ofHomogeneous _ 1 ⟨_, h⟩ ∈ topSubstantial ℚ 1 1)
    (h1 : (1 : JacobiSeries ℚ (Fin 1 ⊕ Fin 1)) ∈ topSubstantial ℚ 1 1) :
    GradedCompletion.component _ 1 (TsA.tensor (⟨_, h1⟩ : TsA ℚ 1 1) ⟨_, hx⟩).1 =
      strut ℚ (Sum.inl 1 : Fin 2 ⊕ Fin 2) (Sum.inr 1) := by
  simp only [TsA.tensor, map_one, one_mul, JacobiSeries.recolour, GradedCompletion.component_map,
    GradedCompletion.component_ofHomogeneous_self, recolour_strut]
  rfl

/-- The tensor product of identities is an identity and it commutes with composition. -/
theorem tensor_laws [Algebra ℚ k] {g g' f f' h h' : ℕ} (x : TsA k g f) (x' : TsA k g' f')
    (y : TsA k h g) (y' : TsA k h' g') :
    TsA.tensor (TsA.id k g) (TsA.id k g') = TsA.id k (g + g') ∧
      TsA.comp (TsA.tensor x x') (TsA.tensor y y') =
        TsA.tensor (TsA.comp x y) (TsA.comp x' y') :=
  ⟨TsA.id_tensor_id g g', TsA.tensor_comp x x' y y'⟩

/-- **The tensor product is strictly associative**: the two ways of putting three series side by
side agree, up to the equality of the sums of the numbers of colours. -/
theorem tensor_assoc {g g' g'' f f' f'' : ℕ} (x : TsA k g f) (y : TsA k g' f')
    (z : TsA k g'' f'') :
    JacobiSeries.recolour k (Sum.map (Fin.cast (Nat.add_assoc g g' g''))
        (Fin.cast (Nat.add_assoc f f' f''))) (TsA.tensor (TsA.tensor x y) z).1 =
      (TsA.tensor x (TsA.tensor y z)).1 := by
  simp only [TsA.tensor, map_mul, JacobiSeries.recolour_recolour_apply, mul_assoc]
  refine congrArg₂ _ (congrArg (JacobiSeries.recolour k · _) ?_) (congrArg₂ _
    (congrArg (JacobiSeries.recolour k · _) ?_) (congrArg (JacobiSeries.recolour k · _) ?_)) <;>
  · funext c
    rcases c with i | j <;> simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr] <;>
      congr 1 <;> ext <;> simp [Nat.add_assoc]

/-- **The identity of `0` is a unit for the tensor product on both sides.** -/
theorem tensor_unit [Algebra ℚ k] {g f : ℕ} (x : TsA k g f) :
    TsA.tensor x (TsA.id k 0) = x ∧
      JacobiSeries.recolour k (Sum.map (Fin.cast (Nat.zero_add g)) (Fin.cast (Nat.zero_add f)))
        (TsA.tensor (TsA.id k 0) x).1 = x.1 := by
  have h1 : (TsA.id k 0).1 = 1 := by
    simp only [TsA.id, Finset.univ_eq_empty, Finset.sum_empty]
    exact (congrArg _ (map_zero _)).trans GradedCompletion.exp_zero
  refine ⟨Subtype.ext ?_, ?_⟩
  · simp only [TsA.tensor, h1, map_one, mul_one]
    refine (congrArg (JacobiSeries.recolour k · x.1) (funext fun c => ?_)).trans
      (JacobiSeries.recolour_id_apply x.1)
    rcases c with i | j <;> rfl
  · simp only [TsA.tensor, h1, map_one, one_mul, JacobiSeries.recolour_recolour_apply]
    refine (congrArg (JacobiSeries.recolour k · x.1) (funext fun c => ?_)).trans
      (JacobiSeries.recolour_id_apply x.1)
    rcases c with i | j <;> simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr] <;>
      exact congrArg _ (Fin.ext (by simp))

/-- Struts compose: from `1⁺` of the first to `1⁻` of the second through the middle colour. -/
theorem component_one_comp_struts
    (h : strut ℚ (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) ∈ degreePart ℚ (Fin 1 ⊕ Fin 1) 1)
    (hx : GradedCompletion.ofHomogeneous _ 1 ⟨_, h⟩ ∈ topSubstantial ℚ 1 1) :
    GradedCompletion.component _ 1
        (TsA.comp (⟨_, hx⟩ : TsA ℚ 1 1) (⟨_, hx⟩ : TsA ℚ 1 1)).1 =
      strut ℚ (Sum.inl 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) := by
  classical
  simp only [TsA.comp, JacobiSeries.recolour, GradedCompletion.component_map,
    JacobiSeries.component_pairing, GradedCompletion.component_ofHomogeneous]
  rw [Finset.sum_eq_single 1, Finset.sum_eq_single 1]
  · simp only [if_true, recolour_strut, Sum.swap_inl, Sum.swap_inr]
    rw [strut_swap (Sum.inr 0) (Sum.inl 0), pairing_strut_strut, strut_eq_of_strutGraph,
      degreeProj_of, if_pos (by simp), ← strut_eq_of_strutGraph, recolour_strut, Sum.swap_inl,
      Sum.swap_inr, strut_swap]
  · intro j _ hj
    simp [hj]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Legs in different middle colours are not glued: the strut at the first middle colour and the
strut at the second compose to a series without a term of degree one. -/
theorem comp_struts_of_middle_ne
    (hx : strut ℚ (Sum.inl 0 : Fin 2 ⊕ Fin 1) (Sum.inr 0) ∈ degreePart ℚ (Fin 2 ⊕ Fin 1) 1)
    (hy : strut ℚ (Sum.inl 0 : Fin 1 ⊕ Fin 2) (Sum.inr 1) ∈ degreePart ℚ (Fin 1 ⊕ Fin 2) 1)
    (hx' : GradedCompletion.ofHomogeneous _ 1 ⟨_, hx⟩ ∈ topSubstantial ℚ 2 1)
    (hy' : GradedCompletion.ofHomogeneous _ 1 ⟨_, hy⟩ ∈ topSubstantial ℚ 1 2) :
    GradedCompletion.component _ 1
        (TsA.comp (⟨_, hx'⟩ : TsA ℚ 2 1) (⟨_, hy'⟩ : TsA ℚ 1 2)).1 = 0 := by
  classical
  simp only [TsA.comp, JacobiSeries.recolour, GradedCompletion.component_map,
    JacobiSeries.component_pairing, GradedCompletion.component_ofHomogeneous]
  rw [Finset.sum_eq_single 1, Finset.sum_eq_single 1]
  · simp only [if_true, recolour_strut, Sum.swap_inl, Sum.swap_inr]
    rw [strut_swap (Sum.inr 0) (Sum.inl 0), pairing_strut_strut_of_ne 0 0 (by decide), map_zero,
      map_zero]
  · intro j _ hj
    simp [hj]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

end JacobiCategoryTopSubstantialSanity

end FiniteTypeFoundations

end
