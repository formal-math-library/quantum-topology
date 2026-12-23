/-
Closed walks of labels with places in a simply connected part of the space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.WalkClasses
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.WalkEquivalence
import Canon.Lemmas.Covering.TransportPotential
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Paths

/-!
# Walks in a simply connected part

If every node of a closed walk has a place in the member of its label and consecutive places are
joined inside a member and a simply connected part of the space, then the walk of labels contracts.

## Main results

* `LowDimensionalTopology.Tower.isNullPath_of_joinedIn`.
-/

open Set Function unitInterval
open LowDimensionalTopology.ListedGroup Manifold3
open NormalSurfaces.Conjugacy (walkVal labelPoint labelPoint_mem faceSet faceSet_subset
  convex_faceSet wordGroup)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {N : Type*} {P : Set (Fin (d.1 + 1) → ℝ)}

/-- **A closed walk in a simply connected part contracts.** -/
theorem isNullPath_of_joinedIn [SimplyConnectedSpace (Subtype.val ⁻¹' P : Set (tetrahedraSpace d))]
    (lab : N → Fin (d.1 + 1)) (ψ : N → Fin (d.1 + 1) → ℝ)
    (hat : ∀ u, ∃ m ∈ d.2, (lab u : ℕ) ∈ m ∧ ψ u ∈ faceSet d.1 m) {u : N} {l : List N}
    (hl : (u :: l).IsChain fun a b => ∃ m ∈ d.2, (lab a : ℕ) ∈ m ∧ (lab b : ℕ) ∈ m ∧
      JoinedIn (faceSet d.1 m ∩ P) (ψ a) (ψ b))
    (hlast : (u :: l).getLast? = some u) : IsNullPath d ((u :: l).map lab) := by
  set X := tetrahedraSpace d
  set T := labelTransport d
  obtain ⟨w, hw⟩ := T.exists_isPotentialOn (Subtype.val ⁻¹' P : Set X)
  choose m hm hlm hψm using hat
  have hle : ∀ a, (lab a : ℕ) ≤ d.1 := fun a => Nat.lt_succ_iff.1 (lab a).isLt
  have hS : ∀ a, SameMember d (lab a) (lab a) := fun a =>
    ⟨hle a, hle a, m a, hm a, hlm a, hlm a⟩
  have hsub : ∀ {m}, m ∈ d.2 → faceSet d.1 m ⊆ X := fun hm =>
    faceSet_subset hm (List.Subset.refl _)
  let z : N → X := fun a => ⟨ψ a, hsub (hm a) (hψm a)⟩
  -- the straight path from the label of a node to its place
  let e : ∀ a, Path (labelVertex (hS a)) (z a) := fun a =>
    { toFun := fun q => ⟨(1 - (q : ℝ)) • labelPoint d.1 (lab a) + (q : ℝ) • ψ a,
        hsub (hm a) (convex_faceSet _ _ (labelPoint_mem (hle a) (hlm a)) (hψm a)
          (sub_nonneg.2 q.2.2) q.2.1 (sub_add_cancel _ _))⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [labelVertex])
      target' := Subtype.ext (by simp [z]) }
  let A : N → wordGroup (faceWords d) := fun a => w (z a) * (T.toFun (e a))⁻¹
  have hstep : ∀ a b, (∃ m ∈ d.2, (lab a : ℕ) ∈ m ∧ (lab b : ℕ) ∈ m ∧
      JoinedIn (faceSet d.1 m ∩ P) (ψ a) (ψ b)) →
      stepVal d (lab a) (lab b) = (A a)⁻¹ * A b := by
    rintro a b ⟨m', hm', ha, hb, hj⟩
    have hab : SameMember d (lab a) (lab b) := ⟨hle a, hle b, m', hm', ha, hb⟩
    let δ : Path (z a) (z b) :=
      { toFun := fun q => ⟨hj.somePath q, hsub hm' (hj.somePath_mem q).1⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext hj.somePath.source
        target' := Subtype.ext hj.somePath.target }
    have hδ : T.toFun δ = (w (z a))⁻¹ * w (z b) := hw δ fun q => (hj.somePath_mem q).2
    have hla := labelPoint_mem (hle a) ha
    have hlb := labelPoint_mem (hle b) hb
    have hza : ψ a ∈ faceSet d.1 m' := by simpa using (hj.somePath_mem 0).1
    have hzb : ψ b ∈ faceSet d.1 m' := by simpa using (hj.somePath_mem 1).1
    have hhom : T.toFun (e a) * T.toFun δ = stepVal d (lab a) (lab b) * T.toFun (e b) := by
      rw [← labelTransport_stepPath hab, ← T.map_trans, ← T.map_trans]
      refine T.map_homotopic (homotopic_of_mem_faceSet hm' _ _ (fun q => ?_) fun q => ?_) <;>
        rw [Path.trans_apply] <;> split_ifs
      · exact convex_faceSet _ _ hla hza (sub_nonneg.2 (le_one _)) (nonneg _)
          (sub_add_cancel _ _)
      · exact (hj.somePath_mem _).1
      · exact convex_faceSet _ _ hla hlb (sub_nonneg.2 (le_one _)) (nonneg _) (sub_add_cancel _ _)
      · exact convex_faceSet _ _ hlb hzb (sub_nonneg.2 (le_one _)) (nonneg _) (sub_add_cancel _ _)
    rw [← mul_inv_eq_iff_eq_mul.2 hhom, hδ]
    simp only [A]
    group
  have hval : ∀ (l : List N) (u c : N), (u :: l).IsChain (fun a b => ∃ m ∈ d.2, (lab a : ℕ) ∈ m ∧
      (lab b : ℕ) ∈ m ∧ JoinedIn (faceSet d.1 m ∩ P) (ψ a) (ψ b)) →
      (u :: l).getLast? = some c →
      walkVal (stepVal d) (((u :: l).map lab).map Fin.val) = (A u)⁻¹ * A c := by
    intro l
    induction l with
    | nil =>
      intro u c _ hc
      obtain rfl : u = c := by simpa using hc
      simp [walkVal]
    | cons b l ih =>
      intro u c hl hc
      rw [List.isChain_cons_cons] at hl
      rw [List.getLast?_cons_cons] at hc
      simp only [List.map_cons, walkVal]
      rw [hstep u b hl.1]
      have := ih b c hl.2 hc
      simp only [List.map_cons] at this
      rw [this]
      group
  refine isNullPath_of_walkVal_eq_one ?_ ?_ ((hval l u u hl hlast).trans (inv_mul_cancel _))
  · rw [← List.map_cons, List.isChain_map]
    exact hl.imp fun a b ⟨m, hm, ha, hb, _⟩ => ⟨m, hm, ha, ha, hb⟩
  · rw [← List.map_cons, List.getLast?_map, hlast]
    rfl

end LowDimensionalTopology.Tower
