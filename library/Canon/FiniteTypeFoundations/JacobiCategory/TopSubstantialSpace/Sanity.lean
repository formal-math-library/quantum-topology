import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantialSpace
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PairingValues
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PartsValues
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree

/-!
# Tests for the space of top-substantial series

The exponential of a symmetric matrix of struts is top-substantial exactly when the block of the
matrix between the top colours vanishes. Trees with all their legs at the top are top-substantial,
but not beside a strut between top colours, and without top colours every series is.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace JacobiCategoryTopSubstantialSanity

open DiagramSpace

universe u

variable {k : Type u} [CommRing k]

/-- Keeping the substantial diagrams fixes every substantial combination. -/
theorem keep_eq_self {C : Type} {T : Set C} {x : DiagramSpace k C}
    (hx : x ∈ substantialPart k T) : keep k (isSubstantial_stable T) x = x := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, m, G, col, hG, rfl⟩ := hy
    rw [keep_of, if_pos hG]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, ha]

/-- The series of a symmetric matrix of struts is top-substantial exactly when no coefficient
between two top colours is left. -/
theorem struts_mem_iff {g f : ℕ} {M : Matrix (Fin g ⊕ Fin f) (Fin g ⊕ Fin f) ℚ} (hM : M.IsSymm) :
    GradedCompletion.ofHomogeneous _ 1
        ⟨strutsOfMatrix ℚ M, strutsOfMatrix_mem_degreePart M⟩ ∈ topSubstantial ℚ g f ↔
      ∀ i j, M (Sum.inl i) (Sum.inl j) = 0 := by
  classical
  constructor
  · intro h
    have h1 := keep_eq_self (JacobiSeries.mem_substantial.mp h 1)
    rw [GradedCompletion.component_ofHomogeneous_self] at h1
    have hq : ∀ t : Fin g → ℚ, ∑ i, ∑ j, M (Sum.inl i) (Sum.inl j) * (t i * t j) = 0 := fun t => by
      have h2 := congrArg (crossEval ℚ (Sum.elim (fun i a => if a = 0 then t i else 0)
        fun _ _ => 0)) h1
      simpa [strutsOfMatrix, keep_strut, isSubstantial_strut_iff, crossEval_strut, apply_ite,
        Fintype.sum_sum_type] using h2.symm
    intro i j
    have hi := hq (Pi.single i 1)
    have hj := hq (Pi.single j 1)
    have hij := hq (Pi.single i 1 + Pi.single j 1)
    have hs := hM.apply (Sum.inl i) (Sum.inl j)
    simp [Pi.single_apply, mul_add, Finset.sum_add_distrib] at hi hj hij
    linarith
  · intro h
    refine JacobiSeries.ofHomogeneous_mem_substantial 1 (Submodule.sum_mem _ fun a _ =>
      Submodule.sum_mem _ fun b _ => ?_)
    by_cases hab : a ∈ Set.range (Sum.inl : Fin g → Fin g ⊕ Fin f) ∧ b ∈ Set.range Sum.inl
    · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hab
      rw [h i j, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (strut_mem_substantialPart hab)

/-- **Exponentials of struts:** `[M]`, for a symmetric matrix `M`, is top-substantial exactly when
the block of `M` between the top colours vanishes. -/
theorem expStruts_mem_iff {g f : ℕ} {M : Matrix (Fin g ⊕ Fin f) (Fin g ⊕ Fin f) ℚ}
    (hM : M.IsSymm) :
    JacobiSeries.expStruts ℚ M ∈ topSubstantial ℚ g f ↔ ∀ i j, M (Sum.inl i) (Sum.inl j) = 0 := by
  rw [← struts_mem_iff hM]
  refine ⟨fun h => JacobiSeries.ofHomogeneous_mem_substantial 1 ?_,
    fun h => JacobiSeries.exp_mem_substantial h⟩
  have h1 := JacobiSeries.mem_substantial.mp h 1
  rwa [JacobiSeries.expStruts, JacobiSeries.component_exp_ofHomogeneous, Nat.factorial_one,
    Nat.cast_one, inv_one, map_one, one_smul, pow_one] at h1

/-- A strut with an end at the bottom is top-substantial, whatever its other end. -/
theorem bottom_strut_mem {g f : ℕ} (x : Fin g ⊕ Fin f) (j : Fin f) :
    GradedCompletion.ofHomogeneous _ 1 ⟨strut k x (Sum.inr j), strut_mem_degreePart _ _⟩ ∈
      topSubstantial k g f :=
  JacobiSeries.ofHomogeneous_mem_substantial 1 (strut_mem_substantialPart (by simp))

/-- A tripod with three top legs, of degree two, as a series from `g` to `f`. -/
def topTripod {g f : ℕ} (col : Fin 3 → Fin g) : JacobiSeries k (Fin g ⊕ Fin f) :=
  GradedCompletion.ofHomogeneous _ 2
    ⟨of k Diagram.tripod (Sum.inl ∘ col), of_mem_degreePart _ _ (by simp)⟩

/-- **A tree whose legs are all at the top is a morphism:** only struts are forbidden. -/
theorem topTripod_mem {g f : ℕ} (col : Fin 3 → Fin g) :
    (topTripod col : JacobiSeries k (Fin g ⊕ Fin f)) ∈ topSubstantial k g f :=
  JacobiSeries.ofHomogeneous_mem_substantial 2
    (of_mem_substantialPart (isSubstantial_tripod _ _))

/-- The same tree is a morphism beside a strut between bottom colours and beside a strut between
a top and a bottom colour. -/
theorem topTripod_mul_struts_mem {g f : ℕ} (col : Fin 3 → Fin g) (i : Fin g) (j j' : Fin f) :
    GradedCompletion.ofHomogeneous _ (2 + 1)
        ⟨of k Diagram.tripod (Sum.inl ∘ col) * strut k (Sum.inr j : Fin g ⊕ Fin f) (Sum.inr j'),
          SetLike.mul_mem_graded (of_mem_degreePart _ _ (by simp)) (strut_mem_degreePart _ _)⟩
        ∈ topSubstantial k g f ∧
      GradedCompletion.ofHomogeneous _ (2 + 1)
        ⟨of k Diagram.tripod (Sum.inl ∘ col) * strut k (Sum.inl i : Fin g ⊕ Fin f) (Sum.inr j),
          SetLike.mul_mem_graded (of_mem_degreePart _ _ (by simp)) (strut_mem_degreePart _ _)⟩
        ∈ topSubstantial k g f :=
  ⟨JacobiSeries.ofHomogeneous_mem_substantial _ (mul_mem_substantialPart
      (of_mem_substantialPart (isSubstantial_tripod _ _)) (strut_mem_substantialPart (by simp))),
    JacobiSeries.ofHomogeneous_mem_substantial _ (mul_mem_substantialPart
      (of_mem_substantialPart (isSubstantial_tripod _ _)) (strut_mem_substantialPart (by simp)))⟩

/-- **A strut component is forbidden inside a larger diagram:** a strut between two top colours
beside a tree is not a morphism. -/
theorem topTripod_mul_top_strut_notMem :
    GradedCompletion.ofHomogeneous _ (2 + 1)
        ⟨of ℚ Diagram.tripod (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 1) *
            strut ℚ (Sum.inl 0 : Fin 3 ⊕ Fin 1) (Sum.inl 0),
          SetLike.mul_mem_graded (of_mem_degreePart _ _ (by simp)) (strut_mem_degreePart _ _)⟩
        ∉ topSubstantial ℚ 3 1 := by
  classical
  intro hm
  have h1 := keep_eq_self (JacobiSeries.mem_substantial.mp hm (2 + 1))
  rw [GradedCompletion.component_ofHomogeneous_self] at h1
  dsimp only at h1
  rw [strut_eq_of_strutGraph, of_mul_of, keep_of,
    if_neg fun h => h (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) rfl ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩,
    ← of_mul_of, ← strut_eq_of_strutGraph] at h1
  have h2 := congrArg
    (crossEval ℚ (Sum.elim (fun i a => if i = a then 1 else 0) fun _ _ => 0)) h1
  rw [map_zero, crossEval_mul, crossEval_tripod, crossEval_strut, Finset.sum_eq_single id] at h2
  · simp [epsilon, epsilonInt_zero_one_two] at h2
  · intro c _ hc
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hc
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun e => hl e.symm), zero_mul]
  · exact fun hm => absurd (Finset.mem_univ _) hm

/-- With no top colours every series is a morphism. -/
theorem mem_of_no_top (f : ℕ) (x : JacobiSeries k (Fin 0 ⊕ Fin f)) : x ∈ topSubstantial k 0 f := by
  classical
  refine JacobiSeries.mem_substantial.mpr fun d => ?_
  have h : ∀ y : DiagramSpace k (Fin 0 ⊕ Fin f),
      y ∈ substantialPart k (Set.range (Sum.inl : Fin 0 → Fin 0 ⊕ Fin f)) := fun y => by
    have hz : (substantialPart k (Set.range (Sum.inl : Fin 0 → Fin 0 ⊕ Fin f))).mkQ = 0 :=
      hom_ext fun n L _ _ G col => (Submodule.Quotient.mk_eq_zero _).mpr
        (of_mem_substantialPart fun l l' _ hl => by
          obtain ⟨i, -⟩ := hl.1
          exact i.elim0)
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hz y)
  exact h _

end JacobiCategoryTopSubstantialSanity

end FiniteTypeFoundations

end
