/-
Composites of cells with short intervals.
-/
import Canon.Lemmas.Bordism.Torus.SlabModel
import Canon.Lemmas.HigherCat.TwoFold.Composite

/-!
# Composites of cells with short intervals

A cell over short intervals round three values of one of the two functions is a composite of the
cells round the first two and round the last two values; so the cell round the outer values has
an invertible value when the two pieces have.

## Main results

* `HigherBord.StructuredSubset.invVert_cell_of_horizontal`: three values of the first function.
* `HigherBord.StructuredSubset.invVert_cell_of_vertical`: three values of the second function.
* `HigherBord.StructuredSubset.invVert_cell_of_vertical_upper`: the upper of two factors.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord

theorem Cuts.three_comp_δ_zero {x₀ x₁ x₂ : ℝ} (h : x₀ ≤ x₁) (h' : x₁ ≤ x₂) :
    (Cuts.three x₀ x₁ x₂ h h').comp (SimplexCategory.δ (0 : Fin 3)).toOrderHom =
      Cuts.two x₁ x₂ h' :=
  OrderHom.ext _ _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

theorem Cuts.three_comp_δ_one {x₀ x₁ x₂ : ℝ} (h : x₀ ≤ x₁) (h' : x₁ ≤ x₂) :
    (Cuts.three x₀ x₁ x₂ h h').comp (SimplexCategory.δ (1 : Fin 3)).toOrderHom =
      Cuts.two x₀ x₂ (h.trans h') :=
  OrderHom.ext _ _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

theorem Cuts.three_comp_δ_two {x₀ x₁ x₂ : ℝ} (h : x₀ ≤ x₁) (h' : x₁ ≤ x₂) :
    (Cuts.three x₀ x₁ x₂ h h').comp (SimplexCategory.δ (2 : Fin 3)).toOrderHom =
      Cuts.two x₀ x₁ h :=
  OrderHom.ext _ _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n a b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

namespace StructuredSubset

variable (N : StructuredSubset F E n V) {s t : V → ℝ} (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t)
  {δ : ℝ} (hδ : 0 < δ)

include hs ht hδ in
/-- **Horizontal composites.** -/
theorem invVert_cell_of_horizontal (hC : IsSymmetricMonoidalComplete C) {x₀ c x₂ : ℝ}
    (h₀ : x₀ ≤ c) (h₂ : c ≤ x₂) {y : Fin (1 + 1) →o ℝ}
    (h : N.Fits (pairMap s t) (Cuts.around (Cuts.three x₀ c x₂ h₀ h₂) y hδ))
    (hl : ∀ h' : N.Fits (pairMap s t) (Cuts.around (Cuts.two x₀ c h₀) y hδ),
      InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ h'))
    (hr : ∀ h' : N.Fits (pairMap s t) (Cuts.around (Cuts.two c x₂ h₂) y hδ),
      InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ h'))
    (h' : N.Fits (pairMap s t) (Cuts.around (Cuts.two x₀ x₂ (h₀.trans h₂)) y hδ)) :
    InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ h') := by
  set q : Cell (PBordStrGamma F E n (1 + 1)) 1 2 1 := N.cell _ (contDiff_pairMap hs ht) _ h with hq
  have hface : ∀ i : Fin 3, ∃ hi : N.Fits (pairMap s t) (Cuts.around
      ((Cuts.three x₀ c x₂ h₀ h₂).comp (SimplexCategory.δ i).toOrderHom) y hδ),
      q.horFace i = N.cell _ (contDiff_pairMap hs ht) _ hi := fun i => by
    refine ⟨Cuts.select_around (SimplexCategory.δ i) (𝟙 _) ▸ h.select _ _, ?_⟩
    exact (N.reindex_cell _ h _ _).trans (N.cell_congr _ _ rfl
      (Cuts.select_around (SimplexCategory.δ i) (𝟙 _)))
  obtain ⟨h2, e2⟩ := hface 2
  obtain ⟨h0, e0⟩ := hface 0
  obtain ⟨h1, e1⟩ := hface 1
  have hh2 : InvVert C Z (q.horFace 2) := by
    rw [e2]
    simp only [Cuts.three_comp_δ_two]
    exact hl _
  have hh0 : InvVert C Z (q.horFace 0) := by
    rw [e0]
    simp only [Cuts.three_comp_δ_zero]
    exact hr _
  have hh1 := invVert_horFace_one hC q hh2 hh0
  rw [e1] at hh1
  simp only [Cuts.three_comp_δ_one] at hh1
  exact hh1

include hs ht hδ in
/-- The faces of a cell over three values of the second function are the cells over two of
them. -/
theorem exists_vertFace_eq {x : Fin (a + 1) →o ℝ} {y : Fin (2 + 1) →o ℝ}
    (h : N.Fits (pairMap s t) (Cuts.around x y hδ)) (i : Fin 3) :
    ∃ hi : N.Fits (pairMap s t)
        (Cuts.around x (y.comp (SimplexCategory.δ i).toOrderHom) hδ),
      (N.cell _ (contDiff_pairMap hs ht) _ h :
          Cell (PBordStrGamma F E n (1 + 1)) 1 a 2).vertFace i =
        N.cell _ (contDiff_pairMap hs ht) _ hi := by
  refine ⟨Cuts.select_around (𝟙 _) (SimplexCategory.δ i) ▸ h.select _ _, ?_⟩
  exact (N.reindex_cell _ h _ _).trans (N.cell_congr _ _ rfl
    (Cuts.select_around (𝟙 _) (SimplexCategory.δ i)))

include hs ht hδ in
/-- **Vertical composites.** -/
theorem invVert_cell_of_vertical (hC : IsSymmetricMonoidalComplete C) {x : Fin (a + 1) →o ℝ}
    {y₀ c y₂ : ℝ} (h₀ : y₀ ≤ c) (h₂ : c ≤ y₂)
    (h : N.Fits (pairMap s t) (Cuts.around x (Cuts.three y₀ c y₂ h₀ h₂) hδ))
    (hl : ∀ h' : N.Fits (pairMap s t) (Cuts.around x (Cuts.two y₀ c h₀) hδ),
      InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ h'))
    (hr : ∀ h' : N.Fits (pairMap s t) (Cuts.around x (Cuts.two c y₂ h₂) hδ),
      InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ h'))
    (h' : N.Fits (pairMap s t) (Cuts.around x (Cuts.two y₀ y₂ (h₀.trans h₂)) hδ)) :
    InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ h') := by
  obtain ⟨_, e2⟩ := N.exists_vertFace_eq hs ht hδ h 2
  obtain ⟨_, e0⟩ := N.exists_vertFace_eq hs ht hδ h 0
  obtain ⟨_, e1⟩ := N.exists_vertFace_eq hs ht hδ h 1
  have hh1 := invVert_vertFace_one (Z := Z) hC (N.cell _ (contDiff_pairMap hs ht) _ h)
    (by rw [e2]; simp only [Cuts.three_comp_δ_two]; exact hl _)
    (by rw [e0]; simp only [Cuts.three_comp_δ_zero]; exact hr _)
  rw [e1] at hh1
  simp only [Cuts.three_comp_δ_one] at hh1
  exact hh1

include hs ht hδ in
/-- **The second factor**: the upper part of a vertical composite is invertible when the composite
and the lower part are. -/
theorem invVert_cell_of_vertical_upper (hC : IsSymmetricMonoidalComplete C)
    {x : Fin (a + 1) →o ℝ} {y₀ c y₂ : ℝ} (h₀ : y₀ ≤ c) (h₂ : c ≤ y₂)
    (h : N.Fits (pairMap s t) (Cuts.around x (Cuts.three y₀ c y₂ h₀ h₂) hδ))
    (hl : ∀ h' : N.Fits (pairMap s t) (Cuts.around x (Cuts.two y₀ c h₀) hδ),
      InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ h'))
    (hw : ∀ h' : N.Fits (pairMap s t) (Cuts.around x (Cuts.two y₀ y₂ (h₀.trans h₂)) hδ),
      InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ h'))
    (h' : N.Fits (pairMap s t) (Cuts.around x (Cuts.two c y₂ h₂) hδ)) :
    InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ h') := by
  obtain ⟨_, e2⟩ := N.exists_vertFace_eq hs ht hδ h 2
  obtain ⟨_, e0⟩ := N.exists_vertFace_eq hs ht hδ h 0
  obtain ⟨_, e1⟩ := N.exists_vertFace_eq hs ht hδ h 1
  have hh0 := invVert_vertFace_zero (Z := Z) hC (N.cell _ (contDiff_pairMap hs ht) _ h)
    (by rw [e2]; simp only [Cuts.three_comp_δ_two]; exact hl _)
    (by rw [e1]; simp only [Cuts.three_comp_δ_one]; exact hw _)
  rw [e0] at hh0
  simp only [Cuts.three_comp_δ_zero] at hh0
  exact hh0

end StructuredSubset

end HigherBord
