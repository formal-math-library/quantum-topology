/-
CoCartesian edges detected along inert legs.
-/
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.CoCartesianLegs

/-!
# Detection along inert legs

An edge of a symmetric monoidal infinity-category is coCartesian when every point below its
target survives some inert coCartesian leg out of the target whose composite with the edge is
coCartesian (Lurie, *Higher algebra*, Remark 2.1.2.19).

## Main results

* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_of_legs`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **CoCartesian edges are detected along inert legs that cover the target.** -/
theorem isCoCartesianEdge_of_legs (hq : IsSymmetricMonoidal q) {a b : V _⦋0⦌} (e : Edge a b)
    {n : ℕ} (hb : q.app _ b = NFin.pt n)
    (h : ∀ i : Fin n, ∃ (m : ℕ) (φ : FinPtd.of.{u} n ⟶ FinPtd.of m) (c : V _⦋0⦌)
      (g : Edge b c) (f : Edge a c), FinPtd.IsInert φ ∧ φ i ≠ none ∧
        IsCoCartesianEdge q g.edge ∧ q.app _ g.edge = ComposableArrows.mk₁ φ ∧
        Nonempty (Edge.CompStruct e g f) ∧ IsCoCartesianEdge q f.edge) :
    IsCoCartesianEdge q e.edge := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine NonAbsorbing.isCoCartesianEdge_of_rho hq e hb fun i => ?_
  obtain ⟨m, φ, c, g, f, hφ, hi, hg, hgφ, ⟨t⟩, hf⟩ := h i
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hi
  have hc : q.app _ c = NFin.pt m := by
    rw [← g.tgt_eq, δ_naturality_apply, hgφ]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨R, hR₁, hRp, hR⟩ := hq.isCoCartesianFibration.2 c (NFin.rho m l).edge
    ((NFin.rho m l).src_eq.trans hc.symm)
  let r : Edge c (V.δ 0 R) := Edge.mk R hR₁ rfl
  obtain ⟨g', ⟨s⟩⟩ := exists_compStruct g r
  obtain ⟨f', ⟨s'⟩⟩ := exists_compStruct f r
  refine ⟨_, g', f', ?_, ?_, (TwoCells.nonempty_compStruct_iff e g' f').2 ?_, ?_⟩
  · exact s.d₁ ▸ IsCoCartesianEdge.long_of_triangle hq.isCoCartesianFibration.1 s.simplex
      (s.d₂.symm ▸ hg) (s.d₀.symm ▸ hR)
  · have h₂ : NFin.{u}.δ 2 (q.app _ s.simplex) = ComposableArrows.mk₁ φ := by
      rw [← δ_naturality_apply, s.d₂, hgφ]
    have h₀ : NFin.{u}.δ 0 (q.app _ s.simplex) = (NFin.rho m l).edge := by
      rw [← δ_naturality_apply, s.d₀]
      exact hRp
    have key : ∀ (T : ComposableArrows FinPtd.{u} 2),
        (nerve FinPtd.{u}).δ 2 T = ComposableArrows.mk₁ φ →
        (nerve FinPtd.{u}).δ 0 T = ComposableArrows.mk₁ (FinPtd.rho m l) →
        (nerve FinPtd.{u}).δ 1 T = ComposableArrows.mk₁ (φ ≫ FinPtd.rho m l) := by
      intro T h₂ h₀
      obtain ⟨A, B, C, x, y, rfl⟩ := ComposableArrows.mk₂_surjective T
      rw [nerve.δ₂_mk₂_eq] at h₂
      rw [nerve.δ₀_mk₂_eq] at h₀
      obtain rfl : A = FinPtd.of n := congrArg (fun z : ComposableArrows FinPtd.{u} 1 => z.obj 0) h₂
      obtain rfl : B = FinPtd.of m := congrArg (fun z : ComposableArrows FinPtd.{u} 1 => z.obj 1) h₂
      obtain rfl : C = FinPtd.of 1 := congrArg (fun z : ComposableArrows FinPtd.{u} 1 => z.obj 1) h₀
      rw [nerve.δ₁_mk₂_eq, mk₁_injective h₂, mk₁_injective h₀]
    rw [← s.d₁, δ_naturality_apply]
    exact (key _ h₂ h₀).trans (congrArg ComposableArrows.mk₁
      (FinPtd.IsInert.comp_rho (K := PUnit) (k := fun _ => m) (α := fun _ => φ) (c := ⟨⟩) hφ hl))
  · rw [← (TwoCells.nonempty_compStruct_iff g r g').1 ⟨s⟩,
      ← (TwoCells.nonempty_compStruct_iff f r f').1 ⟨s'⟩, ← Category.assoc,
      (TwoCells.nonempty_compStruct_iff e g f).1 ⟨t⟩]
  · exact s'.d₁ ▸ IsCoCartesianEdge.long_of_triangle hq.isCoCartesianFibration.1 s'.simplex
      (s'.d₂.symm ▸ hf) (s'.d₀.symm ▸ hR)

end FieldTheoryResults.DefectTriple

end
