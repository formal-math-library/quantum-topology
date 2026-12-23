import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.Tangle.Components
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.LevelCut

/-!
# Disjoint unions of framed tangles in one box

Two framed tangles with disjoint images in one box are one framed tangle, the numbers of its
components being given by two bijections.

## Main definitions and results

* `FiniteTypeFoundations.disjointUnion`: the framed tangle.
* `FiniteTypeFoundations.orientedCarrier_disjointUnion`: its oriented image.
* `FiniteTypeFoundations.isSmoothFamily_disjointUnion`: smooth families go along.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set
open scoped ContDiff

variable {a c a' c' a'' c'' : ℕ}

/-- The components of a disjoint union: those of the first and those of the second tangle. -/
def unionComponents (σ : Fin a ⊕ Fin a' ≃ Fin a'') (τ : Fin c ⊕ Fin c' ≃ Fin c'') :
    (Fin a ⊕ Fin c) ⊕ (Fin a' ⊕ Fin c') ≃ Fin a'' ⊕ Fin c'' :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr σ τ)

variable (T : FramedTangleB a c) (U : FramedTangleB a' c') (σ : Fin a ⊕ Fin a' ≃ Fin a'')
  (τ : Fin c ⊕ Fin c' ≃ Fin c'') (hw : T.width = U.width) (hh : T.height = U.height)
  (hd : Disjoint T.carrier U.carrier)

/-- The arcs and circles of two framed tangles with disjoint images in one box. -/
def disjointUnion : FramedTangleB a'' c'' where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc i := Sum.elim T.arc U.arc (σ.symm i)
  circle j := Sum.elim T.circle U.circle (τ.symm j)
  arc_contDiff i := by
    rcases σ.symm i with x | x <;> exact (FramedTangleB.toTangleB _).arc_contDiff x
  circle_contDiff j := by
    rcases τ.symm j with x | x <;> exact (FramedTangleB.toTangleB _).circle_contDiff x
  circle_periodic j := by
    rcases τ.symm j with x | x <;> exact (FramedTangleB.toTangleB _).circle_periodic x
  arc_deriv_ne_zero i := by
    rcases σ.symm i with x | x <;> exact (FramedTangleB.toTangleB _).arc_deriv_ne_zero x
  circle_deriv_ne_zero j := by
    rcases τ.symm j with x | x <;> exact (FramedTangleB.toTangleB _).circle_deriv_ne_zero x
  arc_injective i i' t ht t' ht' := by
    obtain ⟨x, rfl⟩ := σ.surjective i
    obtain ⟨x', rfl⟩ := σ.surjective i'
    simp only [Equiv.symm_apply_apply]
    intro e
    rcases x with x | x <;> rcases x' with x' | x'
    · obtain ⟨rfl, rfl⟩ := T.arc_injective x x' t ht t' ht' e
      exact ⟨rfl, rfl⟩
    · exact absurd e (hd.ne_of_mem (Or.inl (mem_iUnion.2 ⟨x, t, ht, rfl⟩))
        (Or.inl (mem_iUnion.2 ⟨x', t', ht', rfl⟩)))
    · exact absurd e.symm (hd.ne_of_mem (Or.inl (mem_iUnion.2 ⟨x', t', ht', rfl⟩))
        (Or.inl (mem_iUnion.2 ⟨x, t, ht, rfl⟩)))
    · obtain ⟨rfl, rfl⟩ := U.arc_injective x x' t ht t' ht' e
      exact ⟨rfl, rfl⟩
  circle_injective j j' t ht t' ht' := by
    obtain ⟨x, rfl⟩ := τ.surjective j
    obtain ⟨x', rfl⟩ := τ.surjective j'
    simp only [Equiv.symm_apply_apply]
    intro e
    rcases x with x | x <;> rcases x' with x' | x'
    · obtain ⟨rfl, rfl⟩ := T.circle_injective x x' t ht t' ht' e
      exact ⟨rfl, rfl⟩
    · exact absurd e (hd.ne_of_mem (Or.inr (mem_iUnion.2 ⟨x, t, rfl⟩))
        (Or.inr (mem_iUnion.2 ⟨x', t', rfl⟩)))
    · exact absurd e.symm (hd.ne_of_mem (Or.inr (mem_iUnion.2 ⟨x', t', rfl⟩))
        (Or.inr (mem_iUnion.2 ⟨x, t, rfl⟩)))
    · obtain ⟨rfl, rfl⟩ := U.circle_injective x x' t ht t' ht' e
      exact ⟨rfl, rfl⟩
  arc_ne_circle i j t ht t' := by
    obtain ⟨x, rfl⟩ := σ.surjective i
    obtain ⟨y, rfl⟩ := τ.surjective j
    simp only [Equiv.symm_apply_apply]
    rcases x with x | x <;> rcases y with y | y
    · exact T.arc_ne_circle x y t ht t'
    · exact hd.ne_of_mem (Or.inl (mem_iUnion.2 ⟨x, t, ht, rfl⟩))
        (Or.inr (mem_iUnion.2 ⟨y, t', rfl⟩))
    · exact (hd.ne_of_mem (Or.inr (mem_iUnion.2 ⟨y, t', rfl⟩))
        (Or.inl (mem_iUnion.2 ⟨x, t, ht, rfl⟩))).symm
    · exact U.arc_ne_circle x y t ht t'
  arc_mem_openBox i := by
    rcases σ.symm i with x | x
    · exact T.arc_mem_openBox x
    · rw [hw, hh]; exact U.arc_mem_openBox x
  circle_mem_openBox j := by
    rcases τ.symm j with x | x
    · exact T.circle_mem_openBox x
    · rw [hw, hh]; exact U.circle_mem_openBox x
  arc_zero_mem i := by
    rcases σ.symm i with x | x
    · exact T.arc_zero_mem x
    · rw [hw, hh]; exact U.arc_zero_mem x
  arc_one_mem i := by
    rcases σ.symm i with x | x
    · exact T.arc_one_mem x
    · rw [hw, hh]; exact U.arc_one_mem x
  arcFrame i := Sum.elim T.arcFrame U.arcFrame (σ.symm i)
  circleFrame j := Sum.elim T.circleFrame U.circleFrame (τ.symm j)
  arcFrame_not_tangent i := by
    rcases σ.symm i with x | x
    · exact T.arcFrame_not_tangent x
    · exact U.arcFrame_not_tangent x
  arcFrame_zero i := by
    rcases σ.symm i with x | x
    · exact T.arcFrame_zero x
    · exact U.arcFrame_zero x
  arcFrame_one i := by
    rcases σ.symm i with x | x
    · exact T.arcFrame_one x
    · exact U.arcFrame_one x
  arcFrame_contDiff i := by
    rcases σ.symm i with x | x
    · exact T.arcFrame_contDiff x
    · exact U.arcFrame_contDiff x
  circleFrame_not_tangent j := by
    rcases τ.symm j with x | x
    · exact T.circleFrame_not_tangent x
    · exact U.circleFrame_not_tangent x
  circleFrame_periodic j := by
    rcases τ.symm j with x | x
    · exact T.circleFrame_periodic x
    · exact U.circleFrame_periodic x
  circleFrame_contDiff j := by
    rcases τ.symm j with x | x
    · exact T.circleFrame_contDiff x
    · exact U.circleFrame_contDiff x

/-- The components of the union are those of the two tangles. -/
theorem comp_disjointUnion (κ : (Fin a ⊕ Fin c) ⊕ (Fin a' ⊕ Fin c')) :
    (disjointUnion T U σ τ hw hh hd).toTangleB.comp (unionComponents σ τ κ) =
      Sum.elim T.toTangleB.comp U.toTangleB.comp κ := by
  rcases κ with (i | j) | (i | j) <;>
    simp [unionComponents, disjointUnion, TangleB.comp, Equiv.sumSumSumComm]

/-- The oriented image of the union. -/
theorem orientedCarrier_disjointUnion :
    (disjointUnion T U σ τ hw hh hd).toTangleB.orientedCarrier =
      T.toTangleB.orientedCarrier ∪ U.toTangleB.orientedCarrier := by
  ext q
  simp only [TangleB.mem_orientedCarrier_iff_comp, mem_union]
  rw [← (unionComponents σ τ).exists_congr_right, Sum.exists]
  simp only [comp_disjointUnion, Sum.elim_inl, Sum.elim_inr]
  refine or_congr (exists_congr fun κ => ?_) (exists_congr fun κ => ?_) <;>
    rcases κ with i | j <;> simp [unionComponents, Equiv.sumSumSumComm, TangleB.familyDomain]

/-- A union of blackboard framings is one. -/
theorem isBlackboard_disjointUnion (hT : T.IsBlackboard) (hU : U.IsBlackboard) :
    (disjointUnion T U σ τ hw hh hd).IsBlackboard := by
  refine ⟨fun i t ht => ?_, fun j t => ?_⟩
  · show Sum.elim T.arcFrame U.arcFrame (σ.symm i) t = _
    rcases σ.symm i with x | x
    exacts [hT.1 x t ht, hU.1 x t ht]
  · show Sum.elim T.circleFrame U.circleFrame (τ.symm j) t = _
    rcases τ.symm j with x | x
    exacts [hT.2 x t, hU.2 x t]

variable {T U} in
/-- The union respects changes of parametrisation that keep the numbers. -/
theorem isNumberedReparam_disjointUnion {T' : FramedTangleB a c} {U' : FramedTangleB a' c'}
    {hw' : T'.width = U'.width} {hh' : T'.height = U'.height}
    {hd' : Disjoint T'.carrier U'.carrier} (hT : IsNumberedReparam T T')
    (hU : IsNumberedReparam U U') :
    IsNumberedReparam (disjointUnion T U σ τ hw hh hd)
      (disjointUnion T' U' σ τ hw' hh' hd') := by
  obtain ⟨φ, ψ, ⟨e1, e2, hφ, hψ⟩, hA, hC⟩ := hT
  obtain ⟨φ', ψ', ⟨-, -, hφ', hψ'⟩, hA', hC'⟩ := hU
  refine ⟨fun i => Sum.elim φ φ' (σ.symm i), fun j => Sum.elim ψ ψ' (τ.symm j),
    ⟨e1, e2, fun i => ?_, fun j => ?_⟩, fun i t ht => ?_, fun j t => ?_⟩
  · obtain ⟨x, rfl⟩ := σ.surjective i
    simp only [Equiv.Perm.one_apply, disjointUnion, Equiv.symm_apply_apply]
    rcases x with x | x
    exacts [hφ x, hφ' x]
  · obtain ⟨x, rfl⟩ := τ.surjective j
    simp only [Equiv.Perm.one_apply, disjointUnion, Equiv.symm_apply_apply]
    rcases x with x | x
    exacts [hψ x, hψ' x]
  · obtain ⟨x, rfl⟩ := σ.surjective i
    simp only [disjointUnion, Equiv.symm_apply_apply]
    rcases x with x | x
    exacts [hA x t ht, hA' x t ht]
  · obtain ⟨x, rfl⟩ := τ.surjective j
    simp only [disjointUnion, Equiv.symm_apply_apply]
    rcases x with x | x
    exacts [hC x t, hC' x t]

/-- Smooth families of disjoint tangles go along. -/
theorem isSmoothFamily_disjointUnion {F : ℝ → FramedTangleB a c} {G : ℝ → FramedTangleB a' c'}
    (hF : FramedTangleB.IsSmoothFamily F) (hG : FramedTangleB.IsSmoothFamily G)
    (σ : Fin a ⊕ Fin a' ≃ Fin a'') (τ : Fin c ⊕ Fin c' ≃ Fin c'')
    (hw : ∀ s, (F s).width = (G s).width) (hh : ∀ s, (F s).height = (G s).height)
    (hd : ∀ s, Disjoint (F s).carrier (G s).carrier) :
    FramedTangleB.IsSmoothFamily fun s => disjointUnion (F s) (G s) σ τ (hw s) (hh s) (hd s) := by
  refine ⟨TangleB.IsSmoothFamily.of_forall hF.1.1 hF.1.2.1 (fun i => ?_) fun j => ?_,
    fun i => ?_, fun j => ?_⟩ <;> simp only [disjointUnion]
  · rcases σ.symm i with x | x
    exacts [hF.1.2.2.1 x, hG.1.2.2.1 x]
  · rcases τ.symm j with x | x
    exacts [hF.1.2.2.2 x, hG.1.2.2.2 x]
  · rcases σ.symm i with x | x
    exacts [hF.2.1 x, hG.2.1 x]
  · rcases τ.symm j with x | x
    exacts [hF.2.2 x, hG.2.2 x]

end FiniteTypeFoundations
