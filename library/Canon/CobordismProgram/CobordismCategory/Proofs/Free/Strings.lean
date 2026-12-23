import Canon.CobordismProgram.CobordismCategory.Proofs.ArrowStrings
import Canon.CobordismProgram.CobordismCategory.Proofs.Free.ArrowMaps
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.LiftedStrings
import Canon.Models.WeakEquivalence.BallHomotopy

/-!
# Families of strings with free lifts are continuous

Every family of strings of embedded bordisms with free lifts, of positive dimension, is a continuous
family of strings of composable morphisms of the cobordism category.

## Main results

* `ComparisonTheorems.CobordismCategory.exists_continuous_strings_of_isMember`
-/

open CategoryTheory Filter Set TopCat CobordismProgram.Topological ComparisonTheorems.StringFamilies
open FurtherTheorems.TangentialFibration WeakEquivalence
open scoped Topology

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d p : ℕ} {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
  {θ : C(B, infiniteGrassmannian d)} {x : T → StringGraph B p}

/-- The times of a family of strings are continuous and in order, and two of them agree on an open
set. -/
theorem times_of_isMember (hx : (freeClass θ p).IsMember x) : (Continuous fun s ↦ (x s).1) ∧
    (∀ i j, IsOpen {s | (x s).1 i = (x s).1 j}) ∧ ∀ s, Monotone (x s).1 := by
  obtain ⟨N, h⟩ := hx.1
  obtain ⟨v, hv, hvx⟩ := h N le_rfl
  have ht : ∀ s, (v s).1 = (x s).1 := fun s ↦ congrArg Prod.fst (hvx s)
  simp only [← ht]
  exact ⟨hv.1.1.1, hv.1.1.2.1, fun s ↦ (hv.1.1.2.2.1 s).1⟩

/-- Families of strings with free lifts are parts of families of long manifolds with lifts, which
are products near the times. -/
theorem exists_isLongFamily (hx : (freeClass θ p).IsMember x) :
    ∃ (N : ℕ) (S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)) (g : S → B)
      (g₀ : S → FrameSpace (ContinuousMap.id (infiniteGrassmannian d))), IsLongFamily θ S g ∧
      IsLongFamily (frames (ContinuousMap.id _)) S g₀ ∧
      (∀ s₀, ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ i, IsInvariantAt g₀ ε s ((x s).1 i)) ∧
      ∀ s, GMTW.restrict (liftGraph g s) ((x s).1 0) ((x s).1 (Fin.last p)) = (x s).2 := by
  obtain ⟨N, h⟩ := hx.1
  obtain ⟨v, hv, hvx⟩ := h N le_rfl
  obtain ⟨g, hg, -, rfl⟩ := exists_lift hv hx hvx
  have hlong := isLongFamily_familyFrame hv.1.1.2.2.2
  refine ⟨N, _, g, _, ⟨hlong.isFibrewiseSubmanifold, hlong.isClosed, hlong.exists_bound,
    g.continuous, fun q ↦ (congrArg Subtype.val (hg q)).trans (hlong.plane_eq q)⟩, hlong,
      fun s₀ ↦ ?_, fun s ↦ rfl⟩
  obtain ⟨ε, hε, h⟩ := hv.1.2 s₀
  exact ⟨ε, hε, h.mono fun s hs i ↦ isInvariantAt_familyFrame _ (hs i)⟩

variable [NeZero d]

/-- The objects of a family of strings with free lifts are a continuous family. -/
theorem exists_continuous_identity_of_isMember (hx : (freeClass θ p).IsMember x)
    (i : Fin (p + 1)) : ∃ A : T → Arrow (Obj θ), (∀ s, (A s).left.time = (x s).1 i ∧
      (A s).right.time = (x s).1 i ∧
        Hom.graph (A s).hom = GMTW.restrict (x s).2 ((x s).1 i) ((x s).1 i)) ∧
          Continuous[_, arrowTopology θ] A := by
  obtain ⟨N, S, g, g₀, hg, -, hcol, hG⟩ := exists_isLongFamily hx
  obtain ⟨ht, -, hm⟩ := times_of_isMember hx
  obtain ⟨o, ho, hoc⟩ := exists_continuous_identity hg ((continuous_apply i).comp ht)
    (single_mem_of_isInvariantAt fun s ↦ (hcol s).imp fun ε h ↦ ⟨h.1, h.2.self_of_nhds i⟩)
  refine ⟨fun s ↦ Arrow.mk (𝟙 (o s)), fun s ↦ ⟨(ho s).1, (ho s).1, (ho s).2.trans ?_⟩, hoc⟩
  rw [← hG s, GMTW.restrict_restrict _ (hm s (Fin.zero_le i)) (hm s (Fin.le_last i))]
  rfl

/-- The morphisms of a family of strings with free lifts between two different times are a
continuous family. -/
theorem exists_continuous_cobordism_of_isMember (hx : (freeClass θ p).IsMember x)
    {i j : Fin (p + 1)} (hij : ∀ s, (x s).1 i < (x s).1 j) :
    ∃ A : T → Arrow (Obj θ), (∀ s, (A s).left.time = (x s).1 i ∧ (A s).right.time = (x s).1 j ∧
      Hom.graph (A s).hom = GMTW.restrict (x s).2 ((x s).1 i) ((x s).1 j)) ∧
        Continuous[_, arrowTopology θ] A := by
  obtain ⟨N, S, g, g₀, hg, hg₀, hcol, hG⟩ := exists_isLongFamily hx
  obtain ⟨ht, -, hm⟩ := times_of_isMember hx
  obtain ⟨A, hA, hAc⟩ := exists_continuous_cobordism hg ((continuous_apply i).comp ht)
    ((continuous_apply j).comp ht) hij hg₀ fun s₀ ↦
      (hcol s₀).imp fun ε h ↦ ⟨h.1, h.2.mono fun s hs ↦ ⟨hs i, hs j⟩⟩
  refine ⟨A, fun s ↦ ⟨(hA s).1, (hA s).2.1, (hA s).2.2.trans ?_⟩, hAc⟩
  rw [← hG s, GMTW.restrict_restrict _ (hm s (Fin.zero_le i)) (hm s (Fin.le_last j))]
  rfl

/-- **Families of strings with free lifts are continuous families of strings of morphisms**, in
positive dimensions. -/
theorem exists_continuous_strings_of_isMember (hx : (freeClass θ p).IsMember x) :
    ∃ σ : C(T, TopologicalCategory.Strings (arrowTopology θ) p), ∀ s, stringData (σ s) = x s := by
  let _ : TopologicalSpace (Arrow (Obj θ)) := arrowTopology θ
  classical
  obtain ⟨ht, ho, hm⟩ := times_of_isMember hx
  refine exists_continuous_strings (fun s ↦ ?_) fun i j hij ↦ ?_
  · obtain ⟨N, S, g, -, -, -, -, hG⟩ := exists_isLongFamily hx
    rw [← hG s, GMTW.restrict_restrict _ le_rfl le_rfl]
  · have hc : ∀ k, Continuous fun s ↦ (x s).1 k := fun k ↦ (continuous_apply k).comp ht
    obtain ⟨A, hA, hAc⟩ := exists_continuous_identity_of_isMember hx i
    obtain ⟨A', hA', hAc'⟩ := exists_continuous_cobordism_of_isMember (i := i) (j := j)
      ((freeClass θ p).comp hx
        ⟨(Subtype.val : {s // ¬ (x s).1 i = (x s).1 j} → T), continuous_subtype_val⟩)
      fun s ↦ lt_of_le_of_ne (hm s hij) s.2
    let F : T → Arrow (Obj θ) := fun s ↦ if h : (x s).1 i = (x s).1 j then A s else A' ⟨s, h⟩
    refine ⟨F, fun s ↦ ?_, continuous_dite_of_isClosed (isClosed_eq (hc i) (hc j))
      (ho i j).isClosed_compl (fun s ↦ em _) (fun s ↦ A s) A' (hAc.comp continuous_subtype_val)
        hAc' fun s h h' ↦ absurd h h'⟩
    by_cases h : (x s).1 i = (x s).1 j
    · rw [show F s = A s from dif_pos h, ← h]
      exact hA s
    · rw [show F s = A' ⟨s, h⟩ from dif_neg h]
      exact hA' ⟨s, h⟩

end ComparisonTheorems.CobordismCategory
