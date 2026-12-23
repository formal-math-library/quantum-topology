import Canon.Lemmas.DeligneProduct.Solvable.Defs
import Canon.Lemmas.DeligneProduct.Solvable.Fusion

/-!
# The grading of a Deligne product through a faithful grading is faithful

If the grading of the first factor of a Deligne product is faithful, every degree contains a
non-zero direct sum of objects `T (X, Y)` with `X` of that degree
(`TensorCat.IsDeligneProduct.exists_leftDegree_not_isZero`).
-/

universe w v u₁ u₂ u₃ u₄ u₅ x

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

variable [IsAlgClosed k] [IsFusion k C] [IsFusion k D] [IsFusion k E]

omit [MonoidalCategory E] [IsAlgClosed k] [IsFusion k C] [IsFusion k E] in
/-- If the grading of the first factor is faithful, every degree of the
induced grading contains a non-zero object. -/
theorem IsDeligneProduct.exists_leftDegree_not_isZero {T : C × D ⥤ E}
    (hT : IsDeligneProduct k T) {G : Type x} [Group G] (γ : Grading G C) (hγ : γ.IsFaithful)
    (g : G) : ∃ Z : E, IsDeligneProduct.leftDegree T γ g Z ∧ ¬ IsZero Z := by
  obtain ⟨X, hX, hX0⟩ := hγ g
  have hunit : Simple (𝟙_ D) := IsFusion.simple_unit k D
  refine ⟨T.obj (X, 𝟙_ D), ?_, ?_⟩
  · let b : Bicone (fun _ : Fin 1 => T.obj (X, 𝟙_ D)) :=
      { pt := T.obj (X, 𝟙_ D)
        π := fun _ => 𝟙 _
        ι := fun _ => 𝟙 _
        ι_π := fun i j => by
          have hij : i = j := Subsingleton.elim i j
          subst hij
          simp }
    refine ⟨1, fun _ => X, fun _ => 𝟙_ D, b, fun _ => hX, ⟨isBilimitOfTotal b ?_⟩, ⟨Iso.refl _⟩⟩
    simp [b]
  · rw [IsZero.iff_id_eq_zero]
    exact hT.id_ne_zero (fun h => hX0 ((IsZero.iff_id_eq_zero X).2 h)) (id_nonzero (𝟙_ D))

end TensorCat
