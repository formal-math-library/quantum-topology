/-
Diagrams with curls in place of stacks of cabled curls in the boxes.
-/
import Canon.Diagram.BlackboardDiagram
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlInsertion
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Stability
import Canon.Lemmas.Diagram.CurlBlackboard

/-!
# Curls in the diagram against curls in the boxes

A cabled curl in the box of a component is a curl in the diagram, a shift of the quantum
degree apart.  So a stack of `t l` curls in the box of each component `l` of a blackboard diagram
of `L` gives the homology of a blackboard diagram of `L` with `t l` negative twists on that
component, with empty boxes.

## Main results

* `Diagram.PD.IsBlackboardDiagramOf.exists_twist_tower`: the twisted diagrams.
-/

open CategoryTheory BarNatan

noncomputable section

namespace Diagram

namespace PD

variable {k : ℕ} {n : Fin k → ℕ} {hn : ∀ i, 0 < n i}

/-- **Stacks of curls in the boxes are curls in the diagram.**  For every number of twists on
each component there is a blackboard diagram of the twisted link whose homology with stacks of
`s l` curls in the boxes is that of the given diagram with stacks of `s l + t l` of them, moved
up by `∑ t l n l (n l - 1)`. -/
theorem IsBlackboardDiagramOf.exists_twist_tower
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {P : PD} {o : P.Orientation}
    {e : P.Component ≃ Fin k} (hP : P.IsBlackboardDiagramOf o L e) (cut : P.CutPoints o)
    (t : Fin k → ℕ) :
    ∃ (P' : PD) (o' : P'.Orientation) (e' : P'.Component ≃ Fin k) (cut' : P'.CutPoints o'),
      P'.IsBlackboardDiagramOf o' (L.twist fun l => -(t l : ℤ)) e' ∧
      ∀ (s : Fin k → ℕ) (i q : ℤ),
        Nonempty (boxedHomology e' n hn cut' (fun l => curlPow ℚ (n l) (s l))
            (fun l => boundedAbove_curlPow ℚ (n l) (s l)) i q ≅
          boxedHomology e n hn cut (fun l => curlPow ℚ (n l) (s l + t l))
            (fun l => boundedAbove_curlPow ℚ (n l) (s l + t l)) i
            (q + ∑ l, (t l : ℤ) * ((n l : ℤ) * ((n l : ℤ) - 1)))) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, ∑ l, t l = N := ⟨_, rfl⟩
  induction N generalizing t with
  | zero =>
    obtain rfl : t = 0 :=
      funext fun l => Finset.sum_eq_zero_iff.1 hN l (Finset.mem_univ l)
    obtain ⟨K, D, comp, par, hLK, h⟩ := hP
    have hz : (fun l : Fin k => -(((0 : Fin k → ℕ) l : ℕ) : ℤ)) = 0 :=
      funext fun _ => by simp
    refine ⟨P, o, e, cut, ⟨K, D, comp, par, ?_, h⟩, fun s i q => ?_⟩
    · rw [hz]
      exact L.isotopic_twist_zero.symm.trans hLK
    · simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      exact ⟨CategoryTheory.Iso.refl _⟩
  | succ N ih =>
    obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := by
      by_contra h
      have h0 : ∀ l, t l = 0 := fun l => not_not.1 fun hl => h ⟨l, hl⟩
      simp [h0] at hN
    obtain ⟨t', rfl⟩ : ∃ t', t = Function.update t' j (t' j + 1) :=
      ⟨Function.update t j (t j - 1), by
        rw [Function.update_idem, Function.update_self, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj),
          Function.update_eq_self]⟩
    have hrest := Finset.sum_update_of_mem (f := t') (Finset.mem_univ j) (t' j)
    rw [Function.update_eq_self] at hrest
    rw [Finset.sum_update_of_mem (Finset.mem_univ j)] at hN
    obtain ⟨P₁, o₁, e₁, cut₁, hP₁, h₁⟩ := ih t' (by omega)
    obtain ⟨P₂, o₂, e₂, cut₂, ⟨d, hd, -, hover, hdj, hc⟩, h₂⟩ :=
      exists_curl_insertion (R := ℚ) e₁ n hn cut₁ j
    refine ⟨P₂, o₂, e₂, cut₂, ?_, fun s i q => ?_⟩
    · have h := hP₁.twist_of_negative_curl hd hover hdj hc
      rw [Knot.FramedLink.twist_twist] at h
      have hfun : (fun l => -(Function.update t' j (t' j + 1) l : ℤ)) =
          (fun l => -(t' l : ℤ)) + Pi.single j (-1) := funext fun l => by
        by_cases hl : l = j
        · subst hl
          simp
          ring
        · simp [Function.update_of_ne hl, Pi.single_eq_of_ne hl]
      rwa [hfun]
    · -- one curl more in the box `j`
      have hfun : Function.update (fun l => curlPow ℚ (n l) (s l)) j
          (stackComplex (Or.inl rfl) (curlPow ℚ (n j) (s j)) (curlComplex ℚ (n j))
            (boundedAbove_curlPow ℚ (n j) (s j)) (boundedAbove_curlComplex ℚ (n j))) =
          fun l => curlPow ℚ (n l) (Function.update s j (s j + 1) l) := funext fun l => by
        by_cases hl : l = j
        · subst hl
          rw [Function.update_self, Function.update_self]
          rfl
        · rw [Function.update_of_ne hl, Function.update_of_ne hl]
      obtain ⟨f⟩ := h₂ (fun l => curlPow ℚ (n l) (s l))
        (fun l => boundedAbove_curlPow ℚ (n l) (s l))
        (by rw [hfun]; exact fun l => boundedAbove_curlPow ℚ (n l) _) i q
      obtain ⟨g⟩ := h₁ (Function.update s j (s j + 1)) i (q + (n j : ℤ) * ((n j : ℤ) - 1))
      have hst : ∀ l, Function.update s j (s j + 1) l + t' l =
          s l + Function.update t' j (t' j + 1) l := fun l => by
        by_cases hl : l = j
        · subst hl
          rw [Function.update_self, Function.update_self]
          omega
        · rw [Function.update_of_ne hl, Function.update_of_ne hl]
      have hcast : ∀ l, (Function.update t' j (t' j + 1) l : ℤ) =
          t' l + if l = j then 1 else 0 := fun l => by
        by_cases hl : l = j
        · subst hl
          rw [Function.update_self, if_pos rfl]
          push_cast
          rfl
        · rw [Function.update_of_ne hl, if_neg hl, add_zero]
      have hsum : q + (n j : ℤ) * ((n j : ℤ) - 1) +
            ∑ l, (t' l : ℤ) * ((n l : ℤ) * ((n l : ℤ) - 1)) =
          q + ∑ l, (Function.update t' j (t' j + 1) l : ℤ) * ((n l : ℤ) * ((n l : ℤ) - 1)) := by
        simp only [hcast, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      simp only [hfun] at f
      simp only [hst, hsum] at g
      exact ⟨f ≪≫ g⟩

end PD

end Diagram

end
