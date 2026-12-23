/-
Lemmas only: a chain of moves between admissible marked diagrams can be made admissible.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Numbered
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.AdmissibleMoves

/-!
# Chains of moves through admissible marked diagrams

A move need not keep admissibility.  But when two admissible marked diagrams are joined by moves
off the marked points, stabilisations included, they are joined by moves through admissible
diagrams: each diagram on the way is replaced by an admissible one to which it is isotopic off the
marked points (after Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 5).  The further points filter the hat complexes of all these diagrams as
soon as they filter the first.

## Main results

* `ComparisonTheorems.HatHomology.exists_isIsotopic_filteredSteps`: a chain to an admissible diagram in
  the isotopy class of the last one.
* `ComparisonTheorems.HatHomology.filteredSteps_of_moveSteps`: a chain to an admissible last diagram.
-/

open Set Function Manifold3 Relation FloerAnalysis FloerAnalysis.BP FloerAnalysis.Link
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {k : ℕ} {P Q R : LinkPointed k}

/-- The further points filter the diagram under a numbered one. -/
abbrev Vanishes (P : LinkPointed k) : Prop := (marked P).1.VanishesOnPeriodic (marked P).2

/-- Moves of numbered diagrams keep the vanishing on periodic domains. -/
theorem Vanishes.of_isMove (hP : Vanishes P) (h : P.IsMove Q) : Vanishes Q :=
  vanishesOnPeriodic_of_moveStep (moveStep_marked h) hP

/-- The further points of a filtered numbered diagram are off the circles. -/
theorem Vanishes.z_notMem (hP : Vanishes P) (i : Fin k) :
    P.z i ∉ circleSet P.D.lower ∪ circleSet P.D.upper :=
  notMem_circleSet_of_mem_marks hP (Or.inr (coe_marked P ▸ mem_range_self i))

/-- A move from a filtered numbered diagram to an admissible one is a filtered step. -/
theorem Vanishes.filteredStep (hP : Vanishes P) (h : P.IsMove Q) (hQ : Q.D.IsAdmissible) :
    FilteredStep (marked P) (marked Q) :=
  ⟨moveStep_marked h, hQ, hP.of_isMove h⟩

/-- **Chains follow isotopy classes.**  When moves lead from an admissible filtered diagram to
another diagram, filtered steps lead to an admissible diagram in the isotopy class of the latter. -/
theorem exists_isIsotopic_filteredSteps (h : ReflTransGen LinkPointed.IsMove P Q)
    (hP : IsFiltered (marked P)) :
    Vanishes Q ∧ ∃ R : LinkPointed k, R.D.IsAdmissible ∧ Q.IsIsotopic R ∧
      ReflTransGen FilteredStep (marked P) (marked R) := by
  induction h with
  | refl => exact ⟨hP.2, P, hP.1, .refl (Vanishes.z_notMem hP.2), .refl⟩
  | @tail Q S _ hmove ih =>
    obtain ⟨hQ, R₀, hR₀, hiso₀, hchain⟩ := ih
    have hS : Vanishes S := hQ.of_isMove hmove
    have hv₀ : Vanishes R₀ := hQ.of_isMove (.inr (.inl hiso₀))
    refine ⟨hS, ?_⟩
    rcases hmove with hd | hi | hs | hs | hs
    · obtain ⟨R', hR', hQR', hd'⟩ := hd.exists_isAdmissible hiso₀ hR₀
      exact ⟨R', hR', hQR', hchain.tail (hv₀.filteredStep (.inl hd') hR')⟩
    · exact ⟨R₀, hR₀, hi.symm.trans hiso₀, hchain⟩
    · obtain ⟨R, R', hR, hR', hPR, hQR', hs'⟩ := hs.exists_isAdmissible hQ.z_notMem hS.z_notMem
      exact ⟨R', hR', hQR', (hchain.tail (hv₀.filteredStep
        (.inr (.inl (hiso₀.symm.trans hPR))) hR)).tail
        ((hQ.of_isMove (.inr (.inl hPR))).filteredStep (.inr (.inr (.inl hs'))) hR')⟩
    · obtain ⟨R, R₁, R', hR, hR₁, hR', hPR, hQR', hs', hd⟩ := hs.exists_isAdmissible hQ.z_notMem
      have hvR : Vanishes R := hQ.of_isMove (.inr (.inl hPR))
      have hm : R.IsMove R₁ := .inr (.inr (.inr (.inl hs')))
      exact ⟨R', hR', hQR', ((hchain.tail (hv₀.filteredStep
        (.inr (.inl (hiso₀.symm.trans hPR))) hR)).tail (hvR.filteredStep hm hR₁)).tail
        ((hvR.of_isMove hm).filteredStep (.inl hd) hR')⟩
    · obtain ⟨R, R₁, R', hR, hR₁, hR', hQR, hPR', hs', hd⟩ := hs.exists_isAdmissible hS.z_notMem
      have hvR' : Vanishes R' := hQ.of_isMove (.inr (.inl hPR'))
      have hm : R'.IsMove R₁ := .inl hd.symm
      exact ⟨R, hR, hQR, ((hchain.tail (hv₀.filteredStep
        (.inr (.inl (hiso₀.symm.trans hPR'))) hR')).tail (hvR'.filteredStep hm hR₁)).tail
        ((hvR'.of_isMove hm).filteredStep (.inr (.inr (.inr (.inr hs')))) hR)⟩

/-- **Admissible chains.**  When moves off the marked points lead from an admissible filtered
diagram with as many further points as basepoints to an admissible diagram, the latter is filtered
and moves through admissible filtered diagrams lead to it. -/
theorem filteredSteps_of_moveSteps {P Q : MarkedDiagram} (hP : IsFiltered P)
    (hk : P.2.card = P.1.k) (hQ : Q.1.IsAdmissible)
    (h : ReflTransGen MoveStep ⟨P.1, (P.2 : Set P.1.Surface)⟩ ⟨Q.1, (Q.2 : Set Q.1.Surface)⟩) :
    IsFiltered Q ∧ ReflTransGen FilteredStep P Q := by
  obtain ⟨k, L, -, rfl⟩ := exists_marked_eq P hk
  rw [coe_marked] at h
  obtain ⟨L', hL', he⟩ := exists_isMoves_of_moveSteps h
  obtain ⟨hv, R, -, hiso, hchain⟩ := exists_isIsotopic_filteredSteps hL' hP
  have hm : marked L' = Q := by
    obtain ⟨D, z⟩ := Q
    obtain ⟨D', w, y, hw, hr⟩ := L'
    obtain ⟨rfl, he'⟩ := Sigma.mk.inj_iff.1 he
    refine congrArg (Sigma.mk D') (Finset.coe_injective ?_)
    exact ((finite_range y).coe_toFinset).trans (eq_of_heq he')
  subst hm
  have hstep := (hv.of_isMove (.inr (.inl hiso))).filteredStep (.inr (.inl hiso.symm)) hQ
  exact ⟨hstep.2, hchain.tail hstep⟩

end ComparisonTheorems.HatHomology

end
