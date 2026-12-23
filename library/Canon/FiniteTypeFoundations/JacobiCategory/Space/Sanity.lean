import Canon.FiniteTypeFoundations.JacobiCategory.Space
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Recolour
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Tests for the series with a change of colours and for the exponential of struts

The colours change in every term, and the terms of the exponential of struts are the powers of
the combination over factorials and do not vanish.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace JacobiCategorySpaceSanity

open DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' : Type}

/-- The vectors `e₀`, `e₁`, `e₂`. -/
def unit (i a : Fin 3) : k := if i = a then 1 else 0

/-- On series the colours change in every term. -/
theorem series_recolour_component (u : C → C') (x : JacobiSeries k C) (d : ℕ) :
    GradedCompletion.component _ d (JacobiSeries.recolour k u x) =
      recolour k u (GradedCompletion.component _ d x) :=
  GradedCompletion.component_map _ _ d x

/-- The terms of the exponential of struts: the powers over factorials. -/
theorem component_expStruts [Algebra ℚ k] [Fintype C] (A : Matrix C C k) (d : ℕ) :
    GradedCompletion.component _ d (JacobiSeries.expStruts k A) =
      algebraMap ℚ k ((d.factorial : ℚ)⁻¹) • strutsOfMatrix k A ^ d :=
  JacobiSeries.component_exp_ofHomogeneous _ d

/-- The exponential of one strut has a non-zero term in every degree. -/
theorem component_expStruts_ne_zero (d : ℕ) :
    GradedCompletion.component _ d
      (JacobiSeries.expStruts ℚ (Matrix.single (0 : Fin 2) 1 (1 : ℚ))) ≠ 0 := by
  intro h
  rw [component_expStruts, show strutsOfMatrix ℚ (Matrix.single (0 : Fin 2) 1 (1 : ℚ)) =
    strut ℚ 0 1 by simp [strutsOfMatrix, Fin.sum_univ_two]] at h
  have h' := congrArg (crossEval ℚ fun (_ : Fin 2) a => (unit 0 a : ℚ)) h
  rw [map_zero, map_smul] at h'
  have hpow : ∀ n : ℕ, crossEval ℚ (fun (_ : Fin 2) a => (unit 0 a : ℚ))
      (strut ℚ (0 : Fin 2) 1 ^ n) = 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, crossEval_one]
    | succ n ih =>
      rw [pow_succ, crossEval_mul, ih, crossEval_strut]
      simp [unit]
  rw [hpow] at h'
  simp [Nat.factorial_ne_zero] at h'

/-- The exponential of no struts is the empty diagram. -/
theorem expStruts_zero [Algebra ℚ k] [Fintype C] :
    JacobiSeries.expStruts k (0 : Matrix C C k) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_expStruts, GradedCompletion.component_one]
  rcases d with _ | d
  · simp
  · simp [strutsOfMatrix]

/-- Half a symmetric matrix gives each strut between two colours once. -/
theorem component_one_expStruts_half :
    GradedCompletion.component _ 1
      (JacobiSeries.expStruts ℚ ((2⁻¹ : ℚ) • !![0, 1; 1, 0])) = strut ℚ (0 : Fin 2) 1 := by
  rw [component_expStruts]
  simp [strutsOfMatrix, Fin.sum_univ_two, strut_swap (1 : Fin 2) 0, ← add_smul]
  norm_num

/-- Keeping the colours keeps the series of one strut. -/
theorem series_recolour_id_strut
    (h : strut ℚ (0 : Fin 2) 1 ∈ degreePart ℚ (Fin 2) 1) :
    GradedCompletion.component _ 1 (JacobiSeries.recolour ℚ (id : Fin 2 → Fin 2)
      (GradedCompletion.ofHomogeneous _ 1 ⟨_, h⟩)) = strut ℚ (0 : Fin 2) 1 := by
  rw [series_recolour_component, GradedCompletion.component_ofHomogeneous_self]
  refine (recolour_of (V := Empty) (L := Fin 2) id SmallDiagram.strut.graph ![0, 1]).trans ?_
  rw [Function.id_comp]
  rfl

/-- Merging the two colours sends the series of the strut between them to the strut with both
ends of the merged colour, with coefficient one. -/
theorem series_recolour_merge :
    GradedCompletion.component _ 1 (JacobiSeries.recolour ℚ (fun _ : Fin 2 => (0 : Fin 2))
      (GradedCompletion.ofHomogeneous _ 1 ⟨strut ℚ 0 1, strut_mem_degreePart _ _⟩)) =
      strut ℚ (0 : Fin 2) 0 := by
  rw [series_recolour_component, GradedCompletion.component_ofHomogeneous_self]
  exact (recolour_of (V := Empty) (L := Fin 2) _ SmallDiagram.strut.graph ![0, 1]).trans
    (congrArg (of ℚ SmallDiagram.strut.graph) (funext fun (l : Fin 2) => by fin_cases l <;> rfl))

/-- The exponential turns sums of matrices into disjoint unions. -/
theorem expStruts_add [Algebra ℚ k] [Fintype C] (A B : Matrix C C k) :
    JacobiSeries.expStruts k (A + B) =
      JacobiSeries.expStruts k A * JacobiSeries.expStruts k B := by
  have h : strutsOfMatrix k (A + B) = strutsOfMatrix k A + strutsOfMatrix k B := by
    simp [strutsOfMatrix, add_smul, Finset.sum_add_distrib]
  unfold JacobiSeries.expStruts
  rw [← GradedCompletion.exp_add (by rw [GradedCompletion.component_ofHomogeneous, if_neg zero_ne_one])
    (by rw [GradedCompletion.component_ofHomogeneous, if_neg zero_ne_one])
    (Commute.all _ _), ← map_add]
  exact congrArg (fun z => GradedCompletion.exp
    (GradedCompletion.ofHomogeneous (degreePart k C) 1 z)) (Subtype.ext h)

/-- **On series a strut `x — y` goes to the strut `u x — u y`** and stays in degree one. -/
theorem series_recolour_strut (u : C → C') (x y : C) :
    JacobiSeries.recolour k u
        (GradedCompletion.ofHomogeneous (degreePart k C) 1 ⟨strut k x y, strut_mem_degreePart x y⟩) =
      GradedCompletion.ofHomogeneous (degreePart k C') 1
        ⟨strut k (u x) (u y), strut_mem_degreePart (u x) (u y)⟩ := by
  refine GradedCompletion.ext fun d => ?_
  rw [series_recolour_component, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · refine (recolour_of (V := Empty) (L := Fin 2) u SmallDiagram.strut.graph ![x, y]).trans
      (congrArg (of k SmallDiagram.strut.graph) (funext fun (l : Fin 2) => ?_))
    fin_cases l <;> rfl
  · exact map_zero _

/-- **Renamed colours rename the legs of every term, and identified colours are merged:** with two
colours exchanged a tripod gets the exchanged colours, and with both sent to one colour the
series of their strut goes to a non-zero loop strut. -/
theorem series_recolour_values :
    GradedCompletion.component _ 2 (JacobiSeries.recolour ℚ (Equiv.swap (0 : Fin 3) 1)
        (GradedCompletion.ofHomogeneous _ 2
          ⟨of ℚ Diagram.tripod id, of_mem_degreePart _ _ (by simp)⟩)) =
        of ℚ Diagram.tripod ![1, 0, 2] ∧
      GradedCompletion.component _ 1 (JacobiSeries.recolour ℚ (fun _ : Fin 2 => (0 : Fin 1))
        (GradedCompletion.ofHomogeneous _ 1 ⟨strut ℚ 0 1, strut_mem_degreePart _ _⟩)) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [series_recolour_component, GradedCompletion.component_ofHomogeneous_self, recolour_of]
    refine congrArg (of ℚ Diagram.tripod) (funext fun l => ?_)
    fin_cases l <;> decide
  · rw [series_recolour_strut, GradedCompletion.component_ofHomogeneous_self] at h
    have h' := congrArg (crossEval ℚ fun _ a => if a = 0 then (1 : ℚ) else 0) h
    simp [crossEval_strut] at h'

/-- Changes of colours of series compose, and keeping every colour is the identity; so a
bijection of colours is undone by its inverse. -/
theorem series_recolour_comp {C'' : Type} (u : C → C') (w : C' → C'') (e : C ≃ C') :
    (JacobiSeries.recolour k w).comp (JacobiSeries.recolour k u) =
        JacobiSeries.recolour k (w ∘ u) ∧
      JacobiSeries.recolour k (id : C → C) = AlgHom.id k _ ∧
      ∀ x, JacobiSeries.recolour k e.symm (JacobiSeries.recolour k e x) = x :=
  ⟨AlgHom.ext fun x => JacobiSeries.recolour_recolour_apply u w x,
    AlgHom.ext fun x => JacobiSeries.recolour_id_apply x, fun x => by
      rw [JacobiSeries.recolour_recolour_apply, Equiv.symm_comp_self,
        JacobiSeries.recolour_id_apply]⟩

end JacobiCategorySpaceSanity

end FiniteTypeFoundations

end
