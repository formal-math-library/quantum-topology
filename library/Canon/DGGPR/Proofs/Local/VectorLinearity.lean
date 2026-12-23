/-
Vectors of cube families of fillings.
-/
import Canon.DGGPR.Proofs.Local.GluedFamily
import Canon.DGGPR.Proofs.Universal.Theory

/-!
# Vectors of cube families of fillings

A linear relation between the values of all closed cube families with given expressions holds
between the vectors of every cube family of fillings with these expressions.

## Main results

* `DGGPR.Spanning.IsCubeFamily.sum_smul_vector_eq_zero`.
* `DGGPR.Spanning.IsCubeFamily.vector_eq`: two members with one closed value have one vector.
-/

open CategoryTheory MonoidalCategory DGGPR.Universal Canon.SpinTQFT

noncomputable section

universe w' w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k] {L : CobordismLaws C}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  (hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X')
  {ι : Type w'} [Fintype ι] {X Y : FreeMonoidalCategory (C × Bool)}
  {E : ι → RibbonDiagramB C X Y}

/-- **Vectors of cube families.** A relation of the values of all closed cube families with the
expressions `E` is one of the vectors of every cube family of fillings with them. -/
theorem IsCubeFamily.sum_smul_vector_eq_zero {T : Cob L}
    {W : ι → DecoratedCobordism DecoratedSurface.empty T.surface} (h : IsCubeFamily W E)
    (hW : ∀ i, (W i).IsAdmissible) (c : ι → k)
    (hclosed : ∀ V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, IsCubeFamily V E → (∀ i, (V i).IsAdmissible) →
        ∑ i, c i * Z (V i) = 0) :
    ∑ i, c i • Space.vector (value hcongr) (Cob.homMk (S := 𝟙_ (Cob L)) (W i) (hW i)) = 0 := by
  refine Space.ext_evaluate fun y => ?_
  obtain ⟨N, hN, rfl⟩ := Cob.exists_homMk y
  simp only [map_sum, map_smul, map_zero, Space.evaluate_vector, smul_eq_mul]
  let V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty :=
    fun i => (Cob.glue ⟨W i, hW i⟩ ⟨N, hN⟩).1
  have hV : ∀ i, (W i).IsGluing N (V i) := fun i => Cob.isGluing_glue ⟨W i, hW i⟩ ⟨N, hN⟩
  exact hclosed V (h.glued_left hV) fun i => (Cob.glue ⟨W i, hW i⟩ ⟨N, hN⟩).2

/-- **Replacement in a cube.** When in all closed cube families of two expressions the two values
agree, so do the vectors in every cube family of two fillings with them. -/
theorem IsCubeFamily.vector_eq {T : Cob L} {E : Fin 2 → RibbonDiagramB C X Y}
    {W : Fin 2 → DecoratedCobordism DecoratedSurface.empty T.surface} (h : IsCubeFamily W E)
    (hW : ∀ i, (W i).IsAdmissible)
    (hclosed : ∀ V : Fin 2 → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, IsCubeFamily V E → (∀ i, (V i).IsAdmissible) →
        Z (V 0) = Z (V 1)) :
    Space.vector (value hcongr) (Cob.homMk (S := 𝟙_ (Cob L)) (W 0) (hW 0)) =
      Space.vector (value hcongr) (Cob.homMk (S := 𝟙_ (Cob L)) (W 1) (hW 1)) := by
  have := h.sum_smul_vector_eq_zero hcongr hW ![1, -1] fun V hV hA => by
    simp [Fin.sum_univ_two, hclosed V hV hA]
  simpa [Fin.sum_univ_two, add_neg_eq_zero] using this

end DGGPR.Spanning

end
