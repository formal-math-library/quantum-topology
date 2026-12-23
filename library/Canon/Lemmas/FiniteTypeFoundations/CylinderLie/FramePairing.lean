/-
Caps composed with the struts of frames.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FrameLinking
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketValue

/-!
# Caps composed with the struts of frames

The identity beside a series on the leaves, composed with the exponential of struts on the arcs of
the product and the leaves, is this series glued into these struts.

## Main results

* `FiniteTypeFoundations.CylinderLie.comp_tensor_id_expStruts`: the composite.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open Jacobi

variable {g m : ℕ}

/-- A series on the leaves with the leaves as glued colours. -/
def leavesSeries (δ : TsA ℚ m 0) : JacobiSeries ℚ (Empty ⊕ Fin m) :=
  JacobiSeries.recolour ℚ (Sum.elim Sum.inr Fin.elim0) δ.1

/-- The series on the leaves has no strut between glued colours. -/
theorem leavesSeries_mem_substantial (δ : TsA ℚ m 0) :
    leavesSeries δ ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
  JacobiSeries.recolour_mem_substantial _ (by
    rintro (a | a) ⟨b, hb⟩
    · exact ⟨a, rfl⟩
    · exact a.elim0) δ.2

/-- A series that is struts of the identity beside one on the leaves, composed with struts. -/
theorem comp_expStruts_of_eq {x : TsA ℚ (g + m) g} {Z : JacobiSeries ℚ (Empty ⊕ Fin m)}
    (hZ : Z ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (hx : JacobiSeries.recolour ℚ Sum.swap x.1 =
      JacobiSeries.recolour ℚ (Sum.map (Sum.elim id Empty.elim : Fin g ⊕ Empty → Fin g) id)
        (JacobiSeries.recolour ℚ (Sum.map id finSumFinEquiv)
          (JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl) (JacobiSeries.linksSeries ℚ id) *
            JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr) Z)))
    (X : Matrix (ArcIndex g g ⊕ Fin m) (ArcIndex g g ⊕ Fin m) ℚ)
    (hy : JacobiSeries.expStruts ℚ (X.submatrix (frameArc g m).symm (frameArc g m).symm) ∈
      topSubstantial ℚ g (g + m)) :
    (TsA.comp x ⟨_, hy⟩).1 =
      JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
        (JacobiSeries.pairing ℚ (Fin g ⊕ Fin g) Empty (Fin m) (JacobiSeries.expStruts ℚ X) Z) := by
  classical
  let e : Fin g ⊕ Fin m ≃ Fin (g + m) := finSumFinEquiv
  have hy' : JacobiSeries.expStruts ℚ (X.submatrix (frameArc g m).symm (frameArc g m).symm) =
      JacobiSeries.recolour ℚ (Sum.map id e)
        (JacobiSeries.recolour ℚ (Equiv.sumAssoc (Fin g) (Fin g) (Fin m))
          (JacobiSeries.expStruts ℚ X)) := by
    rw [JacobiSeries.recolour_recolour_apply,
      show Sum.map id e ∘ (Equiv.sumAssoc (Fin g) (Fin g) (Fin m)) = (frameArc g m) from
        funext fun x => by rcases x with (x | x) | x <;> rfl,
      JacobiSeries.recolour_expStruts]
  have hren : (JacobiSeries.renamedColours (id : Fin g → Fin g) ∘
      (Equiv.sumAssoc (Fin g) (Fin g) (Fin m))) = id := funext fun x => by
    rcases x with (x | x) | x <;> rfl
  simp only [TsA.comp]
  rw [JacobiSeries.pairing_comm, JacobiSeries.recolour_recolour_apply, Sum.swap_swap_eq,
    JacobiSeries.recolour_id_apply, hy', hx]
  conv_lhs => rw [← JacobiSeries.recolour_id_apply (JacobiSeries.recolour ℚ (Sum.map id e)
    (JacobiSeries.recolour ℚ (Equiv.sumAssoc (Fin g) (Fin g) (Fin m)) _)), ← Sum.map_id_id]
  rw [JacobiSeries.pairing_recolour_free, JacobiSeries.pairing_recolour_injective e.injective,
    JacobiSeries.pairing_linksSeries_mul id _ hZ,
    JacobiSeries.recolour_recolour_apply _ _ (JacobiSeries.expStruts ℚ _), hren,
    JacobiSeries.recolour_id_apply, JacobiSeries.recolour_recolour_apply]
  refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
  rcases x with (x | x) | x
  · rfl
  · rfl
  · exact x.elim

/-- **The identity beside a series on the leaves composed with struts.** -/
theorem comp_tensor_id_expStruts (δ : TsA ℚ m 0)
    (X : Matrix (ArcIndex g g ⊕ Fin m) (ArcIndex g g ⊕ Fin m) ℚ)
    (hy : JacobiSeries.expStruts ℚ (X.submatrix (frameArc g m).symm (frameArc g m).symm) ∈
      topSubstantial ℚ g (g + m)) :
    (TsA.comp (TsA.tensor (TsA.id ℚ g) δ) ⟨_, hy⟩).1 =
      JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
        (JacobiSeries.pairing ℚ (Fin g ⊕ Fin g) Empty (Fin m) (JacobiSeries.expStruts ℚ X)
          (leavesSeries δ)) := by
  let e : Fin g ⊕ Fin m ≃ Fin (g + m) := finSumFinEquiv
  set Z := leavesSeries δ with hZ
  let x₀ : TsA ℚ (g + m) g := TsA.tensor (TsA.id ℚ g) δ
  have hx : JacobiSeries.recolour ℚ Sum.swap x₀.1 =
      JacobiSeries.recolour ℚ (Sum.map (Sum.elim id Empty.elim : Fin g ⊕ Empty → Fin g) id)
        (JacobiSeries.recolour ℚ (Sum.map id e)
          (JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl) (JacobiSeries.linksSeries ℚ id) *
            JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr) Z)) := by
    rw [← recolour_swap_id]
    simp only [x₀, TsA.tensor, map_mul, JacobiSeries.recolour_recolour_apply, hZ, leavesSeries]
    congr 1
    · refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
      rcases x with x | x <;> rfl
    · refine congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => ?_)
      rcases x with x | x
      · rfl
      · exact x.elim0
  exact comp_expStruts_of_eq (x := x₀)
    (leavesSeries_mem_substantial δ) hx X hy

end FiniteTypeFoundations.CylinderLie

end
