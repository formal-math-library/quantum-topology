/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.Variable
import Canon.Lemmas.Cluster.SnakeGraph.Strip

/-!
# The cluster variable of the ends of a strip

In the values of an evaluation the variable of the two ends of a strip of triangles is the strip
sum in the field, divided by the product of the crossed variables and by the strip sum taken in
the semifield with all variables one. The same holds read from any dart.
-/

namespace Cluster.Farey.Chart.Evaluation

open ClusterAlgebra

variable {D L P F : Type*} [Field L] {C : Chart D L} [CoefficientSemifield P] [Field F]
  (E : C.Evaluation P F)

/-- The value in the field of a product of crossed variables, and that it is positive of value
one in the semifield. -/
theorem toF_stripCross (e : D) (l : List Bool) :
    stripCross C.rot C.glue C.x e l ∈ C.pos ∧
      E.toF (stripCross C.rot C.glue C.x e l) =
        stripCross C.rot C.glue (fun d => E.toF (C.x d)) e l ∧
      E.toP (stripCross C.rot C.glue C.x e l) = 1 := by
  induction l generalizing e with
  | nil => simp [stripCross, stripDarts, C.x_mem, E.toP_x]
  | cons b l ih =>
    obtain ⟨hm, hF, hP⟩ := ih (stripNext C.rot C.glue e b)
    rw [stripCross_cons, stripCross_cons, E.toF_mul (C.x_mem e) hm, E.toP_mul (C.x_mem e) hm,
      hF, hP, E.toP_x, one_mul]
    exact ⟨C.pos.mul_mem (C.x_mem e) hm, rfl, rfl⟩

/-- The cluster variable of the two ends of a strip. -/
theorem clusterVar_strip (d : D) (l : List Bool) :
    E.clusterVar d ⟨[.rot], false⟩ ⟨[.glue] ++ turns l ++ [.rot], false⟩ =
      stripSum C.rot C.glue (fun e => E.toF (C.x e)) (fun e => E.coeff (E.toP (C.y e))) (C.glue d) l
          (stripStart C.rot C.glue (fun e => E.toF (C.x e)) (fun e => E.coeff (E.toP (C.y e))) d) /
        (stripCross C.rot C.glue (fun e => E.toF (C.x e)) (C.glue d) l *
          E.coeff (stripSum C.rot C.glue (fun _ => (1 : P)) (fun e => E.toP (C.y e)) (C.glue d) l
            (stripStart C.rot C.glue (fun _ => (1 : P)) (fun e => E.toP (C.y e)) d))) := by
  have hy : ∀ e, C.y e ∈ C.pos := fun e => C.mono_le (C.y_mem e)
  have h2 : (stripStart C.rot C.glue C.x C.y d).2 ∈ C.pos := C.pos.mul_mem (hy _) (C.x_mem _)
  obtain ⟨hmem, hF⟩ := Cluster.Farey.map_stripSum (f := E.toF) (fun a => a ∈ C.pos)
    (fun ha hb => ⟨C.pos.add_mem ha hb, E.toF_add ha hb⟩)
    (fun ha hb => ⟨C.pos.mul_mem ha hb, E.toF_mul ha hb⟩) C.rot C.glue C.x_mem hy (C.glue d) l
    (s := stripStart C.rot C.glue C.x C.y d) (C.x_mem _) h2
  obtain ⟨-, hP⟩ := Cluster.Farey.map_stripSum (f := E.toP) (fun a => a ∈ C.pos)
    (fun ha hb => ⟨C.pos.add_mem ha hb, E.toP_add ha hb⟩)
    (fun ha hb => ⟨C.pos.mul_mem ha hb, E.toP_mul ha hb⟩) C.rot C.glue C.x_mem hy (C.glue d) l
    (s := stripStart C.rot C.glue C.x C.y d) (C.x_mem _) h2
  obtain ⟨hKm, hKF, hKP⟩ := E.toF_stripCross (C.glue d) l
  have hdiv := C.pos.div_mem hmem hKm
  have hK := C.stripCross_ne_zero (C.glue d) l
  have e1 : stripSum C.rot C.glue C.x C.y (C.glue d) l (stripStart C.rot C.glue C.x C.y d) =
      stripSum C.rot C.glue C.x C.y (C.glue d) l (stripStart C.rot C.glue C.x C.y d) /
        stripCross C.rot C.glue C.x (C.glue d) l * stripCross C.rot C.glue C.x (C.glue d) l :=
    (div_mul_cancel₀ _ hK).symm
  have eF := congrArg E.toF e1
  have eP := congrArg E.toP e1
  rw [E.toF_mul hdiv hKm, hF, hKF] at eF
  rw [E.toP_mul hdiv hKm, hP, hKP, mul_one] at eP
  rw [Evaluation.clusterVar, C.length_strip, normalized, ← eP]
  simp only [stripStart, E.toF_mul (hy _) (C.x_mem _), E.toP_mul (hy _) (C.x_mem _), E.toP_x,
    E.toF_mono (C.y_mem _)] at eF ⊢
  have hne := E.toF_ne_zero hKm
  rw [hKF] at hne
  rw [eF]
  field_simp

/-- The variable of the ends of a strip, read from any dart. -/
theorem clusterVar_strip_from [Finite D] (d : D) (γ : List Move) (l : List Bool) :
    E.clusterVar d ⟨γ ++ [.rot], false⟩ ⟨γ ++ ([.glue] ++ turns l ++ [.rot]), false⟩ =
      E.clusterVar (C.dest d γ) ⟨[.rot], false⟩ ⟨[.glue] ++ turns l ++ [.rot], false⟩ := by
  set f := C.dest d γ with hf
  set p : Tagged := ⟨[.rot], false⟩
  set q : Tagged := ⟨[.glue] ++ turns l ++ [.rot], false⟩
  have hne : C.intLength f p q ≠ 0 := by
    have h := C.length_strip f l
    intro h0
    have hm : stripSum C.rot C.glue C.x C.y (C.glue f) l (stripStart C.rot C.glue C.x C.y f) ∈
        C.pos :=
      (Cluster.Farey.map_stripSum (f := id) (fun a => a ∈ C.pos)
        (fun ha hb => ⟨C.pos.add_mem ha hb, rfl⟩) (fun ha hb => ⟨C.pos.mul_mem ha hb, rfl⟩)
        C.rot C.glue C.x_mem (fun e => C.mono_le (C.y_mem e)) (C.glue f) l (C.x_mem _)
        (C.pos.mul_mem (C.mono_le (C.y_mem _)) (C.x_mem _))).1
    rw [Chart.length, h0, Int.sign_zero, Int.cast_zero, zero_mul] at h
    exact div_ne_zero (C.pos.ne_zero hm) (C.stripCross_ne_zero _ _) h.symm
  have hap : Apart p q := by
    intro h0
    apply hne
    rw [intLength, C.intVec_eq, C.intVec_eq]
    simp only [det₂] at h0 ⊢
    linear_combination C.mult f p * C.mult f q * h0
  have hi : C.intLength d ⟨γ ++ p.word, false⟩ ⟨γ ++ q.word, false⟩ = C.intLength f p q := by
    simp only [intLength, intVec, mult, Bool.false_eq_true, if_false, p, q, actInt_append γ,
      det₂_actInt]
  have hl : C.length d ⟨γ ++ p.word, false⟩ ⟨γ ++ q.word, false⟩ =
      C.weight d γ * C.length f p q := by
    rw [Chart.length, Chart.length, hi, signedLength, signedLength]
    simp only [vec, Bool.false_eq_true, if_false, p, q, C.act_append d γ, C.det₂_act, ← hf]
    have := C.x_ne_zero d
    field_simp
  rw [Evaluation.clusterVar, Evaluation.clusterVar, hl,
    E.normalized_mul (C.mono_le (C.weight_mem d γ)) (C.length_mem hap),
    E.normalized_mono (C.weight_mem d γ), one_mul]

end Cluster.Farey.Chart.Evaluation
