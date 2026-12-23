import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice

/-!
# Inverses up to homotopy over a base, pulled back

A map between simplicial sets over `S` that has an inverse up to homotopies over `S` still has one
after pulling back along a map `T ⟶ S`, up to homotopies over `T`.

## Main results

* `ComparisonTheorems.LimitOfDiagram.isHomotopicOver_of_isPullback`: maps to a pullback are homotopic
  over `T` when their projections are homotopic over `S`.
* `ComparisonTheorems.LimitOfDiagram.exists_inverse_of_isPullback`: the pulled back map has an inverse.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet
  InfinityCat.altSliceOver

namespace ComparisonTheorems.LimitOfDiagram

variable {S T B B' P P' Z : SSet.{u}} {π : B ⟶ S} {π' : B' ⟶ S} {c : T ⟶ S} {f : P ⟶ B} {a : P ⟶ T}
  {f' : P' ⟶ B'} {a' : P' ⟶ T}

/-- Homotopic maps over a base stay homotopic over it when precomposed. -/
theorem isHomotopicOver_precomp {g g' : B' ⟶ B} (h : IsHomotopicOver π g g') (k : Z ⟶ B') :
    IsHomotopicOver π (k ≫ g) (k ≫ g') := by
  obtain ⟨H, h₀, h₁, hπ⟩ := h
  exact ⟨k ▷ Δ[1] ≫ H, by rw [ι₀_comp_assoc, h₀], by rw [ι₁_comp_assoc, h₁], by
    rw [Category.assoc, hπ, whiskerRight_fst_assoc, Category.assoc]⟩

/-- Two maps to a pullback that agree over `T` are homotopic over `T` when their projections are
homotopic over `S`. -/
theorem isHomotopicOver_of_isPullback (hP : IsPullback f a π c) {g g' : Z ⟶ P}
    (hT : g ≫ a = g' ≫ a) (h : IsHomotopicOver π (g ≫ f) (g' ≫ f)) : IsHomotopicOver a g g' := by
  obtain ⟨H, h₀, h₁, hπ⟩ := h
  refine ⟨hP.lift H (fst _ _ ≫ g ≫ a) (by
    rw [hπ, Category.assoc, Category.assoc, Category.assoc, hP.w]), hP.hom_ext ?_ ?_,
    hP.hom_ext ?_ ?_, hP.lift_snd _ _ _⟩
  · rw [Category.assoc, hP.lift_fst, h₀]
  · rw [Category.assoc, hP.lift_snd, ι₀_fst_assoc]
  · rw [Category.assoc, hP.lift_fst, h₁]
  · rw [Category.assoc, hP.lift_snd, ι₁_fst_assoc, hT]

/-- A map over `S` with an inverse up to homotopy over `S`, pulled back along `T ⟶ S`, has an
inverse up to homotopy over `T`. -/
theorem exists_inverse_of_isPullback (hP : IsPullback f a π c) (hP' : IsPullback f' a' π' c)
    {φ : B ⟶ B'} {u : P ⟶ P'} (hf : u ≫ f' = f ≫ φ) (ha : u ≫ a' = a)
    (h : ∃ (ψ : B' ⟶ B) (d : B' ⟶ B'), ψ ≫ π = π' ∧ IsHomotopicOver π (φ ≫ ψ) (𝟙 _) ∧
      IsHomotopicOver π' (ψ ≫ φ) d ∧ IsHomotopicOver π' (𝟙 _) d) :
    ∃ (v : P' ⟶ P) (e : P' ⟶ P'), v ≫ a = a' ∧ IsHomotopicOver a (u ≫ v) (𝟙 _) ∧
      IsHomotopicOver a' (v ≫ u) e ∧ IsHomotopicOver a' (𝟙 _) e := by
  obtain ⟨ψ, d, hψ, h₁, h₂, h₃⟩ := h
  have hd : d ≫ π' = π' := by
    obtain ⟨H, -, hH, hHπ⟩ := h₃
    rw [← hH, Category.assoc, hHπ, ι₁_fst_assoc, Category.id_comp]
  refine ⟨hP.lift (f' ≫ ψ) a' (by rw [Category.assoc, hψ, hP'.w]),
    hP'.lift (f' ≫ d) a' (by rw [Category.assoc, hd, hP'.w]), hP.lift_snd _ _ _,
    isHomotopicOver_of_isPullback hP ?_ ?_, isHomotopicOver_of_isPullback hP' ?_ ?_,
    isHomotopicOver_of_isPullback hP' ?_ ?_⟩
  · rw [Category.assoc, hP.lift_snd, ha, Category.id_comp]
  · rw [Category.assoc, hP.lift_fst, reassoc_of% hf, Category.id_comp]
    exact Category.comp_id f ▸ isHomotopicOver_precomp h₁ f
  · rw [Category.assoc, ha, hP.lift_snd, hP'.lift_snd]
  · rw [Category.assoc, hf, hP.lift_fst_assoc, hP'.lift_fst, Category.assoc]
    exact isHomotopicOver_precomp h₂ f'
  · rw [hP'.lift_snd, Category.id_comp]
  · rw [hP'.lift_fst, Category.id_comp]
    exact Category.comp_id f' ▸ isHomotopicOver_precomp h₃ f'

end ComparisonTheorems.LimitOfDiagram
