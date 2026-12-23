/-
Distributional functionals are given by distributional forms on the two parts of the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.BoundaryPower
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.Superfields

/-!
# Distributional functionals and distributional forms

A formal function of residual and boundary fields is continuous in every boundary field exactly when
each of its multilinear components is an integral over `(∂₁M)^m₁ × (∂₂M)^m₂` of the boundary fields
against a distributional form, the same one for fields of all degrees.

## Main results

* `BVBFV.isDistributional_iff_exists_distributionalForm`: the theorem.
-/

open scoped Topology
open Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {m₁ m₂ : ℕ} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- Only one entry of the list of placed fields changes with one of the fields. -/
theorem exists_map_update (y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point) (a : Fin m₁ ⊕ Fin m₂) :
    ∃ pre post : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point,
      ∀ z, (boundaryFactors m₁ m₂).map (fun b => boundaryPoint V (Function.update y a z b).2) =
        pre ++ boundaryPoint V z.2 :: post := by
  obtain ⟨s, t, h⟩ := List.append_of_mem (mem_boundaryFactors a)
  have hn := h ▸ nodup_boundaryFactors (m₁ := m₁) (m₂ := m₂)
  have hs : a ∉ s := fun ha => (List.nodup_append.1 hn).2.2 _ ha _ List.mem_cons_self rfl
  have ht : a ∉ t := (List.nodup_cons.1 hn.of_append_right).1
  refine ⟨s.map fun b => boundaryPoint V (y b).2, t.map fun b => boundaryPoint V (y b).2,
    fun z => ?_⟩
  rw [h, List.map_append, List.map_cons, Function.update_self]
  congr 1
  · exact List.map_congr_left fun b hb => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hb hs)]
  · exact congrArg _ (List.map_congr_left fun b hb => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ht)])

/-- The values of a distributional functional on boundary fields in the order of the factors of
`(∂₁M)^m₁ × (∂₂M)^m₂` are the integrals of their product against a distributional form, also with
factors that depend on the kinds of the fields. -/
theorem IsDistributional.exists_distributionalForm (hf : IsDistributional f)
    (pre : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)
    (c : (Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Index) → ℂ) :
    ∃ γ ∈ distributionalForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) ℂ,
      ∀ y, (∀ a, (y a).1.isLeft = a.isLeft) → γ (boundaryProduct y) = c (fun a => (y a).1) *
        f (pre ++ (boundaryFactors m₁ m₂).map fun a => boundaryPoint V (y a).2) := by
  rw [isDistributional_iff] at hf
  have hc : ∀ (y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point) a i
      (v v' : (boundaryFields P).space i), (fun b => (Function.update y a ⟨i, v⟩ b).1) =
        fun b => (Function.update y a ⟨i, v'⟩ b).1 := fun y a i v v' => funext fun b => by
    rcases eq_or_ne b a with rfl | h
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  refine BVBFV.exists_distributionalForm (fun y => c (fun a => (y a).1) *
    f (pre ++ (boundaryFactors m₁ m₂).map fun a => boundaryPoint V (y a).2))
    (fun y a i v v' => ?_) (fun y a i r v => ?_) fun y a i b hb => ?_
  all_goals obtain ⟨s, t, h⟩ := exists_map_update (V := V) y a
  · simp only [h, hc y a i v (v + v'), hc y a i v' (v + v'), ← mul_add, ← List.append_assoc]
    exact congrArg _ (hf.1.1 (pre ++ s) t (Sum.inr i) v v')
  · simp only [h, hc y a i v (r • v), ← mul_smul_comm, ← List.append_assoc]
    exact congrArg _ (hf.1.2.1 (pre ++ s) t (Sum.inr i) r v)
  · simp only [h, hc y a i (b _) 0, ← List.append_assoc]
    obtain ⟨u, hu, hs⟩ := exists_const_move hf.1 (Sum.inr i) (pre ++ s)
    have h2 := ((hf.2 i b hb (pre ++ s ++ t)).const_mul u).const_mul
      (c fun b => (Function.update y a ⟨i, 0⟩ b).1)
    rw [mul_zero, mul_zero] at h2
    refine h2.congr fun j => congrArg _ ?_
    have h3 := hs [] t (b j)
    rw [List.nil_append, List.nil_append] at h3
    rw [h3, ← mul_assoc, hu, one_mul]
    rfl

/-- The value of a formal function on a boundary field followed by any arguments is, up to a factor,
its value on residual arguments followed by a list of boundary fields that starts with it. -/
theorem exists_const_cons
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ)
    (i : (boundaryFields P).Index)
    (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    ∃ (r : List (GradedSpace.ofDegrees V).Point) (b : List (boundaryFields P).Point) (c : ℂ),
      ∀ a : (boundaryFields P).space i, f (⟨Sum.inr i, a⟩ :: l) =
        c * f (residualList r ++ (⟨i, a⟩ :: b).map fun x => boundaryPoint V x.2) := by
  obtain ⟨r, m, κ, β, c, h⟩ := exists_const_front hf i l
  refine ⟨r, List.ofFn fun k => ⟨κ k, β k⟩, c, fun a => (h a).trans ?_⟩
  rw [List.ofFn_succ, List.map_cons, List.map_ofFn]
  rfl

/-- A placement of a list of fields depends on the first of them at one factor. -/
theorem get_comp_eq_update (i : (boundaryFields P).Index) (a a' : (boundaryFields P).space i)
    (b : List (boundaryFields P).Point) (π : Fin m₁ ⊕ Fin m₂ ≃ Fin (b.length + 1)) :
    (fun c => List.get (⟨i, a⟩ :: b) (π c)) =
      Function.update (fun c => List.get (⟨i, a'⟩ :: b) (π c)) (π.symm 0) ⟨i, a⟩ := by
  funext c
  obtain ⟨k, rfl⟩ := π.symm.surjective c
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
  · simp
  · rw [Function.update_of_ne (π.symm.injective.ne (Fin.succ_ne_zero k))]
    simp

/-- The kinds of the fields do not depend on the first field. -/
theorem fst_get_cons (i : (boundaryFields P).Index) (a a' : (boundaryFields P).space i)
    (b : List (boundaryFields P).Point) (k : Fin (b.length + 1)) :
    (List.get (⟨i, a⟩ :: b) k).1 = (List.get (⟨i, a'⟩ :: b) k).1 :=
  Fin.cases rfl (fun _ => rfl) k

/-- The value of a formal function on a boundary field followed by any arguments is, up to a factor,
its value on residual arguments followed by boundary fields in the order of the factors of some
`(∂₁M)^m₁ × (∂₂M)^m₂`. -/
theorem exists_const_placement
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ)
    (i : (boundaryFields P).Index)
    (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    ∃ (r : List (GradedSpace.ofDegrees V).Point) (m₁ m₂ : ℕ)
      (y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point) (k : Fin m₁ ⊕ Fin m₂) (c : ℂ),
      ∀ a : (boundaryFields P).space i,
        (∀ b, (Function.update y k ⟨i, a⟩ b).1.isLeft = b.isLeft) ∧
        f (⟨Sum.inr i, a⟩ :: l) = c * f (residualList r ++ (boundaryFactors m₁ m₂).map fun b =>
          boundaryPoint V (Function.update y k ⟨i, a⟩ b).2) := by
  obtain ⟨r, b, c, hc⟩ := exists_const_cons hf i l
  obtain ⟨m₁, m₂, π, hπ⟩ := exists_placement fun k => (List.get (⟨i, 0⟩ :: b) k).1.isLeft
  let d : Fin (b.length + 1) → ℤ := fun k => (boundaryFields P).degree (List.get (⟨i, 0⟩ :: b) k).1
  refine ⟨r, m₁, m₂, fun k => List.get (⟨i, 0⟩ :: b) (π k), π.symm 0, c * ((reorderingSign d
    ((boundaryFactors m₁ m₂).map π) (List.finRange (b.length + 1)) : ℤˣ) : ℤ), fun a => ?_⟩
  have hd : (fun k => (boundaryFields P).degree (List.get (⟨i, a⟩ :: b) k).1) = d :=
    funext fun k => congrArg _ (fst_get_cons i a 0 b k)
  have h := apply_map_placement hf (residualList r) (⟨i, a⟩ :: b) π
  rw [← get_comp_eq_update i a, hc, mul_assoc]
  exact ⟨fun k => (congrArg Sum.isLeft (fst_get_cons i a 0 b _)).trans (hπ k),
    congrArg (c * ·) (hd ▸ h)⟩

/-- **Distributional functionals are given by distributional forms.**  A formal function `f` of
residual and boundary fields is distributional exactly when each of its multilinear components is
an integral against a distributional form: for all residual arguments `r` and all `m₁` and `m₂`
there is a distributional form `γ` on `(∂₁M)^m₁ × (∂₂M)^m₂` with
`f (r, α₁, …, αₘ₁, β₁, …, βₘ₂) = ∫ γ π₁₁*α₁ ⋯ π₁ₘ₁*αₘ₁ π₂₁*β₁ ⋯ π₂ₘ₂*βₘ₂` for all forms `αᵢ` on
`∂₁M` and `βⱼ` on `∂₂M`, of any degrees. -/
theorem isDistributional_iff_exists_distributionalForm :
    IsDistributional f ↔ f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ ∧
      ∀ (r : List (GradedSpace.ofDegrees V).Point) (m₁ m₂ : ℕ),
        ∃ γ ∈ distributionalForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) ℂ,
          ∀ y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point, (∀ a, (y a).1.isLeft = a.isLeft) →
            f (r.map (fun x => ⟨Sum.inl x.1, x.2⟩) ++
              (boundaryFactors m₁ m₂).map fun a => ⟨Sum.inr (y a).1, (y a).2⟩) =
                γ (boundaryProduct y) := by
  refine ⟨fun hf => ⟨hf.1, fun r m₁ m₂ => ?_⟩, fun ⟨hf, h⟩ => (isDistributional_iff f).2
    ⟨hf, fun i a ha l => ?_⟩⟩
  · obtain ⟨γ, hγ, h⟩ := hf.exists_distributionalForm (m₁ := m₁) (m₂ := m₂) (residualList r) 1
    exact ⟨γ, hγ, fun y hy => ((h y hy).trans (one_mul _)).symm⟩
  · obtain ⟨r, m₁, m₂, y, k, c, hc⟩ := exists_const_placement hf i l
    obtain ⟨γ, hγ, h⟩ := h r m₁ m₂
    refine (((tendsto_boundaryProduct hγ y k i a ha).const_mul c).congr fun j => ?_).trans
      (by rw [mul_zero])
    exact ((hc _).2.trans (congrArg (c * ·) (h _ (hc _).1))).symm

end BVBFV

end
