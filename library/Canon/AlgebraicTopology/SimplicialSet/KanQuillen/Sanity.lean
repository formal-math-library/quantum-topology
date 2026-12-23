import Canon.AlgebraicTopology.SimplicialSet.KanQuillen

universe u

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite
open SSet SSet.modelCategoryQuillen

namespace KanQuillenSanity

/-- A map of simplicial sets is a cofibration iff each of its components `f_q : X_q → Y_q` is
injective (May–Ponto, Definition 17.5.1(i), in its levelwise form). -/
theorem cofibration_iff_injective_app {X Y : SSet.{u}} (f : X ⟶ Y) :
    Cofibration f ↔ ∀ n : SimplexCategoryᵒᵖ, Function.Injective (f.app n) := by
  rw [cofibration_iff, NatTrans.mono_iff_mono_app]
  simp only [mono_iff_injective]

/-- Every simplicial set is cofibrant (May–Ponto, after Definition 17.5.1). -/
theorem isCofibrant (X : SSet.{u}) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff]
  infer_instance

/-- The collapse `Δ[1] → Δ[0]` identifies the two vertices of `Δ[1]`, so it is not a
cofibration. -/
theorem not_cofibration_stdSimplex_one_to_zero :
    ¬ Cofibration (stdSimplex.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) := by
  intro h
  rw [cofibration_iff, NatTrans.mono_iff_mono_app] at h
  have hinj := (mono_iff_injective _).1 (h (op ⦋0⦌))
  have h01 := @hinj (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1)
    (stdSimplex.obj₀Equiv.injective ((Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm))
  exact stdSimplex.obj₀Equiv.symm.injective.ne (by decide) h01

/-- The generating cofibrations include `n = 0`: `∂Δ[0] → Δ[0]` is in `I`, and `∂Δ[0]` has no
vertex, so this is the inclusion `∅ → Δ[0]`. -/
theorem boundary_zero_ι_mem_I :
    I.{u} (boundary 0).ι ∧ IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) := by
  refine ⟨boundary_ι_mem_I 0, ⟨fun ⟨y, hy⟩ => ?_⟩⟩
  simp [boundary_zero] at hy

/-- The generating acyclic cofibrations exclude `n = 0`: the inclusion `Λ[0, 0] → Δ[0]` (that is,
`∅ → Δ[0]`, not a weak equivalence) is not in `J`. -/
theorem horn_zero_zero_ι_not_mem_J : ¬ J.{u} (horn 0 0).ι := by
  have key : ∀ {A B : SSet.{u}} (f : A ⟶ B), J f → Nonempty (Δ[0] ⟶ A) := by
    rintro A B f hf
    simp only [J, MorphismProperty.iSup_iff] at hf
    obtain ⟨n, ⟨i⟩⟩ := hf
    exact ⟨SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫
      horn.ι i (i.succAbove 0) (Fin.succAbove_ne i 0)⟩
  intro h
  obtain ⟨g⟩ := key _ h
  have hx := (yonedaEquiv g).2
  rw [mem_horn_iff] at hx
  apply hx
  rw [Set.eq_univ_iff_forall]
  intro j
  exact Or.inr (Fin.fin_one_eq_zero j)

/-- `J` contains the outer horns: both `Λ[2, 0] → Δ[2]` and `Λ[2, 2] → Δ[2]` are in `J` (all
`0 ≤ k ≤ n`, not only the inner horns). -/
theorem outer_horns_mem_J : J.{u} (horn 2 0).ι ∧ J.{u} (horn 2 2).ι :=
  ⟨horn_ι_mem_J 2 0, horn_ι_mem_J 2 2⟩

end KanQuillenSanity
