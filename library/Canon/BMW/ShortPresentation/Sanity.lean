import Canon.BMW.ShortPresentation
import Canon.Lemmas.BMW.MinusPlus
import Canon.Lemmas.BMW.Models
import Canon.Lemmas.BMW.ShortPresentation
import Canon.Lemmas.BMW.SkeinAlgebra.Presentation
import Canon.Lemmas.BMW.SmallStrands
import Mathlib.Tactic.FinCases

/-!
# Tests of the short presentation of the Birman–Wenzl algebra

* The relations of the normalisation hold for the generators, and the algebra has the universal
  property of the presentation.
* It is the algebra `BMWAlgebraB` of the long list of relations, crossings to crossings and cups
  over caps to cups over caps; so `e e = δ e` for `δ = (l + l⁻¹) / m - 1`.
* With a square root of `-1` it is the algebra `BWMAlgebra`, whose skein relation has a minus sign.
* On two strands `1`, `g` and `e` are independent.
* Examples: the character `g ↦ l⁻¹` on two strands, and for `l = 2`, `m = 1` a representation of
  dimension three on three strands with `e ≠ 0` and crossings that do not commute.  An algebra
  that fails a relation, `g = 1` and `e = 1` over `ℚ` for `l = 2`, receives no such map.
-/

namespace BMWShortAlgebra

namespace ShortPresentationSanity

variable {R : Type*} [CommRing R] (l m : Rˣ) {n : ℕ}

/-- The skein relation of the normalisation. -/
theorem skein (i : Fin (n - 1)) :
    (g l m i : BMWShortAlgebra R l m n) + ((g l m i)⁻¹ : (BMWShortAlgebra R l m n)ˣ) =
      (m : R) • (1 + e l m i) := by
  have h := mk_rel l m (n := n) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))))
  simp only [map_add, map_smul, map_one] at h
  exact h

/-- Neighbouring crossings braid and distant ones commute. -/
theorem braid_comm (i j : Fin (n - 1)) :
    (j.val = i.val + 1 → (g l m i : BMWShortAlgebra R l m n) * g l m j * g l m i =
        g l m j * g l m i * g l m j) ∧
      (i.val + 2 ≤ j.val → (g l m i : BMWShortAlgebra R l m n) * g l m j = g l m j * g l m i) :=
  ⟨g_braid l m i j, g_comm l m i j⟩

/-- The untwisting relations `g e = e g = l⁻¹ e`. -/
theorem untwist (i : Fin (n - 1)) :
    (g l m i : BMWShortAlgebra R l m n) * e l m i = ((l⁻¹ : Rˣ) : R) • e l m i ∧
      e l m i * (g l m i : BMWShortAlgebra R l m n) = ((l⁻¹ : Rˣ) : R) • e l m i := by
  refine ⟨g_mul_e l m i, ?_⟩
  have h := mk_rel l m (n := n)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))))))
  simp only [map_mul, map_smul] at h
  exact h

/-- The algebra is the one of the long list of relations, by a map that keeps the generators. -/
theorem exists_equiv_long :
    ∃ f : BMWShortAlgebra R l m n ≃ₐ[R] BMWAlgebraB R l m n, ∀ i,
      f (g l m i : BMWShortAlgebra R l m n) = (BMWAlgebraB.g l m i : BMWAlgebraB R l m n) ∧
        f (e l m i) = BMWAlgebraB.e l m i :=
  ⟨equivBMWAlgebraB l m, fun i => ⟨toBMWAlgebraB_g l m i, by
    show toBMWAlgebraB l m (e l m i) = BMWAlgebraB.e l m i
    exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
      (FreeAlgebra.lift_ι_apply (R := R) (letterValue l m) (2, i))⟩⟩

/-- With a square root `j` of `-1` it is also the algebra `BWMAlgebra` with the skein relation
`g - g⁻¹ = z (e - 1)`, where `z = j⁻¹ m`: there `g` is `j` times the crossing and `e` is minus the
cup over a cap. -/
theorem exists_equiv_minus (j : Rˣ) (hj : (j : R) * j = -1) :
    ∃ f : BWMAlgebra R (j⁻¹ * l) (-BMWAlgebraB.delta l m) ((j⁻¹ * m : Rˣ) : R) n ≃ₐ[R]
        BMWShortAlgebra R l m n, ∀ i,
      f ((BWMAlgebra.g (j⁻¹ * l) (-BMWAlgebraB.delta l m) ((j⁻¹ * m : Rˣ) : R) i :) :) =
          (j : R) • (g l m i : BMWShortAlgebra R l m n) ∧
        f (BWMAlgebra.e _ _ _ i) = -e l m i := by
  obtain ⟨f, hf⟩ := exists_equiv_long l m (n := n)
  refine ⟨(BWMAlgebra.plusFormEquiv l m j hj n).trans f.symm, fun i => ?_⟩
  simp only [AlgEquiv.trans_apply, BWMAlgebra.plusFormEquiv_apply, BWMAlgebra.toPlus_g,
    BWMAlgebra.toPlus_e, map_smul, map_neg, ← (hf i).1, ← (hf i).2, AlgEquiv.symm_apply_apply,
    and_self]

/-- Units and elements of an algebra with the relations of the normalisation are the images of the
generators under exactly one map. -/
theorem existsUnique_algHom {A : Type*} [Ring A] [Algebra R A] (G : Fin (n - 1) → Aˣ)
    (E : Fin (n - 1) → A)
    (hbraid : ∀ i j : Fin (n - 1), Nat.dist i.val j.val = 1 →
      (G i : A) * G j * G i = G j * G i * G j)
    (hcomm : ∀ i j : Fin (n - 1), 2 ≤ Nat.dist i.val j.val → (G i : A) * G j = G j * G i)
    (hskein : ∀ i, (G i : A) + ((G i)⁻¹ : Aˣ) = (m : R) • (1 + E i))
    (hgE : ∀ i, (G i : A) * E i = ((l⁻¹ : Rˣ) : R) • E i)
    (hEg : ∀ i, E i * (G i : A) = ((l⁻¹ : Rˣ) : R) • E i)
    (hege : ∀ i j : Fin (n - 1), Nat.dist i.val j.val = 1 →
      E i * (G j : A) * E i = (l : R) • E i ∧
        E i * ((G j)⁻¹ : Aˣ) * E i = ((l⁻¹ : Rˣ) : R) • E i) :
    ∃! f : BMWShortAlgebra R l m n →ₐ[R] A,
      ∀ i, f (g l m i : BMWShortAlgebra R l m n) = G i ∧ f (e l m i) = E i := by
  let v : Letter n → A := fun p => ![(G p.2 : A), (((G p.2)⁻¹ : Aˣ) : A), E p.2] p.1
  have hv : ∀ ⦃x y : FreeAlgebra R (Letter n)⦄, Rel R l m n x y →
      FreeAlgebra.lift R v x = FreeAlgebra.lift R v y := by
    intro x y h
    rcases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ |
      ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ <;>
      simp only [map_mul, map_one, map_add, map_smul, FreeAlgebra.lift_ι_apply, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exacts [Units.mul_inv _, Units.inv_mul _, hbraid i j h, hcomm i j h, hskein i, hgE i, hEg i,
      (hege i j h).1, (hege i j h).2]
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R v, hv⟩, fun i => ⟨?_, ?_⟩, fun f hf => ?_⟩
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
      (FreeAlgebra.lift_ι_apply (R := R) v (0, i))
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
      (FreeAlgebra.lift_ι_apply (R := R) v (2, i))
  · refine algHom_ext l m fun i => (hf i).1.trans ?_
    exact ((RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
      (FreeAlgebra.lift_ι_apply (R := R) v (0, i))).symm

/-- A loop has the value `δ = (l + l⁻¹) / m - 1`. -/
theorem e_mul_e (i : Fin (n - 1)) :
    e l m i * e l m i = (((l : R) + (l⁻¹ : Rˣ)) * (m⁻¹ : Rˣ) - 1) • e l m i := by
  obtain ⟨f, hf⟩ := exists_equiv_long l m (n := n)
  apply f.injective
  rw [map_mul, map_smul, (hf i).2]
  exact BMWAlgebraB.e_mul_e l m i

/-- For `l = 2`, `m = 1` there is a representation of dimension three on three strands. -/
theorem exists_rep_three (l m : ℚˣ) (hl : (l : ℚ) = 2) (hm : (m : ℚ) = 1) :
    ∃ f : BMWShortAlgebra ℚ l m 3 →ₐ[ℚ] Matrix (Fin 3) (Fin 3) ℚ, ∀ i : Fin 2,
      f (g (n := 3) l m i : BMWShortAlgebra ℚ l m 3) = BMWAlgebraB.Models.threeG i ∧
        f (e (n := 3) l m i) = BMWAlgebraB.Models.threeE i := by
  have hl' : ((l⁻¹ : ℚˣ) : ℚ) = 1 / 2 := by rw [Units.val_inv_eq_inv_val, hl, one_div]
  have hne : ∀ i j : Fin 2, Nat.dist i.val j.val = 1 → i ≠ j := by
    rintro i j h rfl
    simp at h
  refine (existsUnique_algHom (n := 3) l m
    (fun i => ⟨BMWAlgebraB.Models.threeG i, BMWAlgebraB.Models.threeGInv i,
      BMWAlgebraB.Models.threeG_mul_inv i, BMWAlgebraB.Models.threeGInv_mul i⟩)
    BMWAlgebraB.Models.threeE (fun i j _ => BMWAlgebraB.Models.three_braid i j)
    (fun i j h => absurd h (by have := i.2; have := j.2; unfold Nat.dist; omega))
    (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i j h => ⟨?_, ?_⟩)).exists
  · rw [hm, one_smul]
    exact BMWAlgebraB.Models.three_skein i
  · rw [hl']
    exact BMWAlgebraB.Models.three_g_mul_e i
  · rw [hl']
    exact BMWAlgebraB.Models.three_e_mul_g i
  · rw [hl]
    exact BMWAlgebraB.Models.three_e_g_e i j (hne i j h)
  · rw [hl']
    revert h
    revert i j
    decide +kernel

/-- In that representation `e` is not zero and neighbouring crossings do not commute. -/
theorem three_nondegenerate :
    (∀ i : Fin 2, e (n := 3) (Units.mk0 (2 : ℚ) two_ne_zero) 1 i ≠ 0) ∧
      (g (n := 3) (Units.mk0 (2 : ℚ) two_ne_zero) 1 (0 : Fin 2) :
          BMWShortAlgebra ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 3) *
          g (n := 3) (Units.mk0 (2 : ℚ) two_ne_zero) 1 (1 : Fin 2) ≠
        g (n := 3) (Units.mk0 (2 : ℚ) two_ne_zero) 1 (1 : Fin 2) *
          g (n := 3) (Units.mk0 (2 : ℚ) two_ne_zero) 1 (0 : Fin 2) := by
  obtain ⟨f, hf⟩ := exists_rep_three (Units.mk0 (2 : ℚ) two_ne_zero) 1 rfl rfl
  refine ⟨fun i h => ?_, fun h => ?_⟩
  · have h1 := congrArg f h
    rw [(hf i).2, map_zero] at h1
    exact BMWAlgebraB.Models.threeE_ne_zero i h1
  · have h1 := congrArg f h
    rw [map_mul, map_mul, (hf 0).1, (hf 1).1] at h1
    exact BMWAlgebraB.Models.threeG_not_comm h1

/-- Values that fail the untwisting relation are not taken: over `ℚ` at `l = 2` no character has
`g ↦ 1` and `e ↦ 1`. -/
theorem not_exists_algHom_one :
    ¬ ∃ f : BMWShortAlgebra ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 →ₐ[ℚ] ℚ,
      f (g (n := 2) (Units.mk0 (2 : ℚ) two_ne_zero) 1 (0 : Fin 1) :
          BMWShortAlgebra ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 2) = 1 ∧
        f (e (n := 2) (Units.mk0 (2 : ℚ) two_ne_zero) 1 (0 : Fin 1)) = 1 := by
  rintro ⟨f, h₁, h₂⟩
  have h := congrArg f (untwist (n := 2) (Units.mk0 (2 : ℚ) two_ne_zero) 1 (0 : Fin 1)).1
  rw [map_mul, map_smul, h₁, h₂] at h
  norm_num at h

/-- For `l = 2`, `m = 1` a crossing on two strands may act by `1/2` and a cup over a cap by
`3/2`, the value of a loop. -/
theorem exists_character_two :
    ∃ f : BMWShortAlgebra ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 2 →ₐ[ℚ] ℚ,
      f (g (n := 2) (Units.mk0 (2 : ℚ) two_ne_zero) 1 (0 : Fin 1) :
          BMWShortAlgebra ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 2) = 1 / 2 ∧
        f (e (n := 2) (Units.mk0 (2 : ℚ) two_ne_zero) 1 (0 : Fin 1)) = 3 / 2 := by
  obtain ⟨f, hf, -⟩ := existsUnique_algHom (n := 2) (Units.mk0 (2 : ℚ) two_ne_zero) 1
    (fun _ => Units.mk0 (1 / 2 : ℚ) (by norm_num)) (fun _ => (3 / 2 : ℚ))
    (fun i j h => absurd h (by unfold Nat.dist; omega))
    (fun i j h => absurd h (by unfold Nat.dist; omega))
    (fun i => by simp; norm_num) (fun i => by simp) (fun i => by simp; norm_num)
    (fun i j h => absurd h (by unfold Nat.dist; omega))
  exact ⟨f, (hf 0).1, (hf 0).2⟩

/-- On two strands `1`, `g` and `e` are independent: the relations collapse neither the crossing
nor the cup over a cap into the scalars. -/
theorem linearIndependent_two :
    LinearIndependent R
      ![(1 : BMWShortAlgebra R l m 2), (g (n := 2) l m 0 : BMWShortAlgebra R l m 2), e l m 0] := by
  obtain ⟨f, hf⟩ := exists_equiv_long l m (n := 2)
  refine LinearIndependent.of_comp f.toLinearMap ?_
  convert BMWAlgebraB.linearIndependent_one_g_e l m using 1
  funext i
  fin_cases i
  · exact map_one f
  · exact (hf 0).1
  · exact (hf 0).2

section Tangles

open FurtherNotions FurtherNotions.UndirectedTangle MonoidAlgebra

/-- The two relations of the source between framed tangles, with `a` and `b` vertical strands beside
the region described, `v` below and `u` above it: the two crossings add up to `m` times the sum of
the two smoothings, and a minimum with a curl is `l` times the minimum. -/
def TangleRelation (l m : ℂ) (x y : MonoidAlgebra ℂ (UndirectedTangle n n)) : Prop :=
  ∃ a b : ℕ,
    (∃ (v : UndirectedTangle n (a + (2 + b))) (u : UndirectedTangle (a + (2 + b)) n),
      x = single (plug v u (crossing true)) 1 + single (plug v u (crossing false)) 1 ∧
        y = m • (single (plug v u (comp cap cup)) 1 + single (plug v u (strands 2)) 1)) ∨
    ∃ (v : UndirectedTangle n (a + (0 + b))) (u : UndirectedTangle (a + (2 + b)) n),
      x = single (plug v u (comp cup (crossing false))) 1 ∧ y = l • single (plug v u cup) 1

/-- For nonzero complex numbers `l`, `m` and at least one strand the algebra is the source's algebra
of tangles: that of the monoid of framed tangles modulo the two relations, crossings being `g i` and
a minimum over a maximum being `e i`. -/
theorem exists_surjective_tangles (l m : ℂˣ) (hn : 0 < n) :
    ∃ F : MonoidAlgebra ℂ (UndirectedTangle n n) →ₐ[ℂ] BMWShortAlgebra ℂ l m n,
      Function.Surjective F ∧
      (∀ i, F (single (place i (crossing true)) 1) = (g l m i).1 ∧
        F (single (place i (comp cap cup)) 1) = e l m i) ∧
      ∀ x y, F x = F y ↔ RingConGen.Rel (TangleRelation l m) x y :=
  BMWShortAlgebra.exists_surjective_tangles l m hn

end Tangles

end ShortPresentationSanity

end BMWShortAlgebra
