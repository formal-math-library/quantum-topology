/-
Dictionary between the representations of a presented group in `SL₂(ℂ)`, the points of the
affine space of matrices, and words.
-/
import Canon.Lemmas.CharacterVariety.ListMatrix
import Canon.Lemmas.CharacterVariety.TraceAlgebra
import Canon.Lemmas.CharacterVariety.UnitaryDensity
import Canon.Lemmas.CharacterVariety.SurfaceGroup.Jacobian
import Mathlib.GroupTheory.PresentedGroup

/-!
# Representations, points and words

A representation of a presented group in `SL₂(ℂ)` is known by the matrices of the generators; the
matrix of the class of a word is the matrix of the list of its letters at these matrices
(`CharacterVariety.listMatrix`).  This file collects the translations between the three ways of
speaking: representations of the presented group, points of the affine space with coordinates
the entries of the matrices of the generators, and lists of letters.

## Main results

* `CharacterVariety.coe_apply_mk_eq_listMatrix`: the value of a representation on the class of
  a word.
* `CharacterVariety.exists_sum_trace_listMatrix_of_mem_traceAlgebra`: a trace function is a
  linear combination of traces of words.
* `CharacterVariety.map_eval_relatorMatrix`: the value at a point of the matrix of a word in the
  generic matrices.
* `CharacterVariety.forall_eval_surfaceEquations_iff`: the zeros of the equations of the surface
  group.
* `CharacterVariety.exists_unitaryRep_of_listMatrix_surfaceRelator`: unitary matrices at which
  the relator is the identity give a unitary representation of the surface group.
* `CharacterVariety.exists_listMatrix_surfaceRelator_split`: the relator of the surface, split
  at a handle.
-/

open Matrix

namespace CharacterVariety

open Surface (surfaceRelator)

/-- The value of a representation of a presented group on the class of a word is the matrix of
the list of letters of the word at the matrices of the generators. -/
theorem coe_apply_mk_eq_listMatrix {α : Type*} [DecidableEq α] (rels : Set (FreeGroup α))
    (ρ : PresentedGroup rels →* SpecialLinearGroup (Fin 2) ℂ) (w : FreeGroup α) :
    (ρ (PresentedGroup.mk rels w)).1 =
      listMatrix (fun a => (ρ (PresentedGroup.of a)).1) w.toWord := by
  rw [listMatrix_eq_lift (fun a => ρ (PresentedGroup.of a)), FreeGroup.mk_toWord]
  have h : ρ.comp (PresentedGroup.mk rels) =
      FreeGroup.lift fun a => ρ (PresentedGroup.of a) := by
    ext a
    simp [PresentedGroup.of]
  rw [← h]
  rfl

/-- A trace function on the representations of a presented group in `SL₂(ℂ)` is a linear
combination of traces of words in the matrices of the generators. -/
theorem exists_sum_trace_listMatrix_of_mem_traceAlgebra {α : Type*} [DecidableEq α]
    (rels : Set (FreeGroup α))
    {f : (PresentedGroup rels →* SpecialLinearGroup (Fin 2) ℂ) → ℂ}
    (hf : f ∈ traceAlgebra (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
      (PresentedGroup rels)) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → FreeGroup α),
      ∀ ρ : PresentedGroup rels →* SpecialLinearGroup (Fin 2) ℂ,
        f ρ = ∑ k, c k *
          (listMatrix (fun a => (ρ (PresentedGroup.of a)).1) (w k).toWord).trace := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have hspan : f ∈ Submodule.span ℂ (Set.range (traceFun (Γ := PresentedGroup rels)
      (SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)))) := by
    rw [← traceAlgebra_toSubmodule_eq_span _ (fun g => g.2)]
    exact hf
  clear hf
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective rels γ
    refine ⟨1, fun _ => 1, fun _ => w, fun ρ => ?_⟩
    rw [Fin.sum_univ_one, one_mul, ← coe_apply_mk_eq_listMatrix]
    rfl
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun ρ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, c, w, h⟩ := hx
    obtain ⟨m, d, v, h'⟩ := hy
    refine ⟨n + m, Fin.append c d, Fin.append w v, fun ρ => ?_⟩
    rw [Pi.add_apply, h, h', Fin.sum_univ_add]
    simp
  | smul a x _ hx =>
    obtain ⟨n, c, w, h⟩ := hx
    refine ⟨n, fun k => a * c k, w, fun ρ => ?_⟩
    rw [Pi.smul_apply, h, smul_eq_mul, Finset.mul_sum]
    simp [mul_assoc]

/-- The value at a point of the matrix of a word in the generic matrices is the matrix of the
list of letters of the word at the matrices of the point. -/
theorem map_eval_relatorMatrix {α : Type*} [DecidableEq α] (x : α × Fin 2 × Fin 2 → ℂ)
    (w : FreeGroup α) :
    (relatorMatrix ℂ w).map (MvPolynomial.eval x) = listMatrix (pointMatrix x) w.toWord := by
  rw [relatorMatrix, listMatrix]
  generalize w.toWord = L
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, Matrix.map_mul, ih, List.map_cons, List.prod_cons]
    congr 1
    split_ifs
    · exact map_eval_generatorMatrix x p.1
    · rw [map_eval_adjugate, map_eval_generatorMatrix]

/-- The zeros of the equations of the surface group: every generator has determinant `1` and
the product of the commutators of the handles is the identity. -/
theorem forall_eval_surfaceEquations_iff {g : ℕ} (x : (Fin g ⊕ Fin g) × Fin 2 × Fin 2 → ℂ) :
    (∀ i, MvPolynomial.eval x (surfaceEquations ℂ g i) = 0) ↔
      (∀ a, (pointMatrix x a).det = 1) ∧
        listMatrix (pointMatrix x) (surfaceRelator g).toWord = 1 := by
  have hdet : ∀ a : Fin g ⊕ Fin g, MvPolynomial.eval x ((generatorMatrix ℂ a).det - 1) =
      (pointMatrix x a).det - 1 := by
    intro a
    rw [map_sub, map_one, RingHom.map_det, RingHom.mapMatrix_apply, map_eval_generatorMatrix]
  have hent : ∀ i j, MvPolynomial.eval x (relatorMatrix ℂ (surfaceRelator g) i j) =
      listMatrix (pointMatrix x) (surfaceRelator g).toWord i j := by
    intro i j
    rw [← map_eval_relatorMatrix, Matrix.map_apply]
  constructor
  · intro h
    have h1 : ∀ a, (pointMatrix x a).det = 1 := fun a => by
      have h2 := h (Sum.inl a)
      rw [surfaceEquations, Sum.elim_inl, hdet, sub_eq_zero] at h2
      exact h2
    refine ⟨h1, ?_⟩
    have hM := det_listMatrix h1 (surfaceRelator g).toWord
    have e00 := h (Sum.inr 0)
    have e01 := h (Sum.inr 1)
    have e10 := h (Sum.inr 2)
    simp only [surfaceEquations, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero, map_sub, map_one,
      hent] at e00 e01 e10
    rw [Matrix.det_fin_two, e01, sub_eq_zero.1 e00, zero_mul, sub_zero, one_mul] at hM
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using sub_eq_zero.1 e00
    · simpa using e01
    · simpa using e10
    · simpa using hM
  · rintro ⟨h1, hM⟩ i
    rcases i with a | j
    · rw [surfaceEquations, Sum.elim_inl, hdet, h1, sub_self]
    · fin_cases j <;> simp [surfaceEquations, hent, hM]

/-- A family of matrices of `SU(2)` at which the relator of the surface is the identity is a
unitary representation of the surface group. -/
theorem exists_unitaryRep_of_listMatrix_surfaceRelator {g : ℕ}
    (U : Fin g ⊕ Fin g → specialUnitaryGroup (Fin 2) ℂ)
    (hU : listMatrix (fun a => (U a).1) (surfaceRelator g).toWord = 1) :
    ∃ ρ : PresentedGroup {surfaceRelator g} →* specialUnitaryGroup (Fin 2) ℂ,
      ∀ a, ρ (PresentedGroup.of a) = U a := by
  have h : ∀ r ∈ ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift U r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.1 hr]
    have hcomp : specialUnitaryGroup.toSpecialLinearGroup.comp (FreeGroup.lift U) =
        FreeGroup.lift fun a => specialUnitaryGroup.toSpecialLinearGroup (U a) := by
      ext a
      simp
    have h1 : listMatrix (fun a => (specialUnitaryGroup.toSpecialLinearGroup (U a)).1)
        (surfaceRelator g).toWord = 1 := hU
    rw [listMatrix_eq_lift, FreeGroup.mk_toWord, ← hcomp] at h1
    exact Subtype.ext h1
  exact ⟨PresentedGroup.toGroup h, fun a => PresentedGroup.toGroup.of h⟩

/-- The relator of the surface, split at the handle `i`: its matrix at any family of matrices
is the matrix of a list without the letters of the handle, times the commutator of the handle
with the inverses read as adjugates, times the matrix of a second such list. -/
theorem exists_listMatrix_surfaceRelator_split {g : ℕ} (i : Fin g) :
    ∃ R₁ R₂ : List ((Fin g ⊕ Fin g) × Bool),
      (∀ p ∈ R₁, p.1 ≠ Sum.inl i ∧ p.1 ≠ Sum.inr i) ∧
      (∀ p ∈ R₂, p.1 ≠ Sum.inl i ∧ p.1 ≠ Sum.inr i) ∧
      ∀ X : Fin g ⊕ Fin g → Matrix (Fin 2) (Fin 2) ℂ,
        listMatrix X (surfaceRelator g).toWord =
          listMatrix X R₁ *
            (X (Sum.inl i) * X (Sum.inr i) * (X (Sum.inl i)).adjugate *
              (X (Sum.inr i)).adjugate) * listMatrix X R₂ := by
  set quad : Fin g → List ((Fin g ⊕ Fin g) × Bool) := fun j =>
    [((Sum.inl j : Fin g ⊕ Fin g), true), (Sum.inr j, true), (Sum.inl j, false),
      (Sum.inr j, false)] with hquad
  obtain ⟨s, t, hst⟩ := List.append_of_mem (List.mem_finRange i)
  have hnd : (s ++ i :: t).Nodup := hst ▸ List.nodup_finRange g
  have his : i ∉ s := fun h => by
    have := (List.nodup_append.1 hnd).2.2 i h i (List.mem_cons_self)
    exact this rfl
  have hit : i ∉ t := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hmem : ∀ l : List (Fin g), i ∉ l → ∀ p ∈ (l.map quad).flatten,
      p.1 ≠ Sum.inl i ∧ p.1 ≠ Sum.inr i := by
    intro l hl p hp
    obtain ⟨q, hq, hpq⟩ := List.mem_flatten.1 hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
    have hji : j ≠ i := fun h => hl (h ▸ hj)
    simp only [hquad, List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl | rfl | rfl <;> simp [hji]
  refine ⟨(s.map quad).flatten, (t.map quad).flatten, hmem s his, hmem t hit, fun X => ?_⟩
  rw [toWord_surfaceRelator, List.ofFn_eq_map, hst, List.map_append, List.map_cons,
    List.flatten_append, List.flatten_cons, listMatrix_append, listMatrix_append, ← mul_assoc]
  congr 2
  simp [listMatrix, mul_assoc]

end CharacterVariety
