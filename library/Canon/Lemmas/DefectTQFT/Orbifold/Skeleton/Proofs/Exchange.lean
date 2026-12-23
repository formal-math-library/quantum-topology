/-
The contents of several cubes of a ribbon graph in a bordism replaced by other diagrams.
-/
import Canon.DGGPR.Proofs.Local.Exchange
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Calculus
import Canon.Lemmas.RibbonDiagram.FigureAt

/-!
# Exchanging the contents of several cubes

The contents of finitely many cubes in a bordism, which may touch each other at their left and right
faces, can be exchanged for other ribbon diagrams.  If these have the same values, the ribbon graph
stays the same by graphical calculus.

## Main results

* `DefectTQFT.isEqualInCalculus_of_eval_eq`: graphs with diagrams of one value in a cube are equal.
* `DefectTQFT.exists_exchange`: the contents of several cubes can be exchanged.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Supplements
open FurtherTheorems.GeneralisedOrbifolds
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {S S' : DGGPR.DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- Graphs with one figure are equal by graphical calculus. -/
theorem isEqualInCalculus_of_figure_eq {G G' : DGGPR.CobordismGraph (S := S) (S' := S') W}
    (h : G.figure = G'.figure) (n : ℤ) : IsEqualInCalculus k θ ⟨W, G, n⟩ ⟨W, G', n⟩ := by
  obtain ⟨ψ, hψ, h', -⟩ := DGGPR.DecoratedCobordism.isDiffeomorphic_refl
    (⟨W, G, n⟩ : DGGPR.DecoratedCobordism S S')
  exact isEqualInCalculus_of_isDiffeomorphic ⟨ψ, hψ, h'.trans h, rfl⟩

/-- Two ribbon graphs that agree outside a cube and show in it diagrams with the same value are
equal by graphical calculus. -/
theorem isEqualInCalculus_of_eval_eq {T T' : DGGPR.CobordismGraph (S := S) (S' := S') W}
    {β : ℝ × ℝ × ℝ → W.carrier} (hβ : IsOrientedCube W.orientation β)
    {X Y : FreeMonoidalCategory (C × Bool)} {E E' : RibbonDiagramB C X Y}
    (hT : ManifoldFigure.part T.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β E.figure)
    (hT' : ManifoldFigure.part T'.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β E'.figure)
    (ho : ManifoldFigure.part T'.figure (β '' Icc 0 1)ᶜ =
      ManifoldFigure.part T.figure (β '' Icc 0 1)ᶜ)
    (h : E.eval θ = E'.eval θ) (n : ℤ) : IsEqualInCalculus k θ ⟨W, T, n⟩ ⟨W, T', n⟩ := by
  obtain ⟨D, hD⟩ := E.isDrawn
  obtain ⟨D', hD'⟩ := E'.isDrawn
  refine ⟨.refl _, Submodule.subset_span (Or.inr ⟨W, n, 2, ![1, -1], ![T, T'],
    ⟨β, X, Y, ![D, D'], ![E, E'], hβ, ?_, ?_, ?_, ?_⟩, ?_⟩)⟩
  · simp [Fin.forall_fin_two, ho]
  · simp [Fin.forall_fin_two, hT, hT', hD, hD']
  · exact Fin.forall_fin_two.2 ⟨⟨D, .refl _, hD⟩, D', .refl _, hD'⟩
  · simp [h]
  · simp [sub_eq_add_neg]

variable (k θ) in
/-- **The contents of several cubes exchanged.**  The cubes may touch each other at their left and
right faces. -/
theorem exists_exchange {ι : Type*} [Finite ι] (T : DGGPR.CobordismGraph (S := S) (S' := S') W)
    {β : ι → ℝ × ℝ × ℝ → W.carrier} (hβ : ∀ i, IsOrientedCube W.orientation (β i))
    (hd : ∀ i j, i ≠ j → ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      β i p = β j q → p.2.1 = 0 ∨ p.2.1 = 1)
    {X Y : ι → FreeMonoidalCategory (C × Bool)} {E : ∀ i, RibbonDiagramB C (X i) (Y i)}
    (hE : ∀ i, (E i).IsCompressible)
    (hT : ∀ i, ManifoldFigure.part T.figure (β i '' Icc 0 1) =
      Figure.image (𝓡∂ (2 + 1)) (β i) (E i).figure)
    (E' : ∀ i, RibbonDiagramB C (X i) (Y i)) :
    ∃ T' : DGGPR.CobordismGraph (S := S) (S' := S') W,
      (∀ i, ManifoldFigure.part T'.figure (β i '' Icc 0 1) =
        Figure.image (𝓡∂ (2 + 1)) (β i) (E' i).figure) ∧
      (∀ x, (∀ i, x ∉ β i '' Icc 0 1) →
        ManifoldFigure.part T'.figure {x} = ManifoldFigure.part T.figure {x}) ∧
      ((∀ i, (E i).eval θ = (E' i).eval θ) → ∀ n, IsEqualInCalculus k θ ⟨W, T, n⟩ ⟨W, T', n⟩) := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ T' : DGGPR.CobordismGraph (S := S) (S' := S') W,
      (∀ i, ManifoldFigure.part T'.figure (β i '' Icc 0 1) =
        Figure.image (𝓡∂ (2 + 1)) (β i) (if i ∈ s then E' i else E i).figure) ∧
      (∀ x, (∀ i, x ∉ β i '' Icc 0 1) →
        ManifoldFigure.part T'.figure {x} = ManifoldFigure.part T.figure {x}) ∧
      ((∀ i, (E i).eval θ = (E' i).eval θ) →
        ∀ n, IsEqualInCalculus k θ ⟨W, T, n⟩ ⟨W, T', n⟩) by
    obtain ⟨T', h, h'⟩ := key Finset.univ
    exact ⟨T', fun i => by simpa using h i, h'⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨T, by simpa using hT, fun _ _ => rfl,
      fun _ _ => isEqualInCalculus_equivalence.refl _⟩
  | insert j s hj ih =>
    obtain ⟨T₁, h₁, ho₁, hc₁⟩ := ih
    have hj' : ManifoldFigure.part T₁.figure (β j '' Icc 0 1) =
        Figure.image (𝓡∂ (2 + 1)) (β j) (E j).figure := by rw [h₁, if_neg hj]
    obtain ⟨T₂, h₂, ho₂⟩ := DGGPR.Spanning.exists_exchange T₁ (hβ j) (hE j) hj' (E' j)
    have hx {x : W.carrier} (hx : x ∉ β j '' Icc 0 1) :
        ManifoldFigure.part T₂.figure {x} = ManifoldFigure.part T₁.figure {x} := by
      have h := singleton_subset_iff.2 (mem_compl hx)
      rw [← FurtherTheory.Orbifold.part_part_of_subset _ h, ho₂,
        FurtherTheory.Orbifold.part_part_of_subset _ h]
    refine ⟨T₂, fun i => ?_, fun x hx' => (hx (hx' j)).trans (ho₁ x hx'),
      fun h n => isEqualInCalculus_equivalence.trans (hc₁ h n)
        (isEqualInCalculus_of_eval_eq (hβ j) hj' h₂ ho₂ (h j) n)⟩
    by_cases hi : i = j
    · subst hi
      rw [h₂, if_pos (Finset.mem_insert_self _ _)]
    · rw [if_congr (Finset.mem_insert.trans (or_iff_right hi)) rfl rfl]
      refine (RibbonDiagramB.part_cube_eq_iff (hβ i).2.2 _ _).2 fun p hp => ?_
      rw [← (RibbonDiagramB.part_cube_eq_iff (hβ i).2.2 _ _).1 (h₁ i) p hp]
      by_cases h : β i p ∈ β j '' Icc 0 1
      · obtain ⟨q, hq, e⟩ := h
        have hq' := hd j i (Ne.symm hi) q hq p hp e
        rw [← e, (RibbonDiagramB.part_cube_eq_iff (hβ j).2.2 _ _).1 h₂ q hq,
          (RibbonDiagramB.part_cube_eq_iff (hβ j).2.2 _ _).1 hj' q hq,
          RibbonDiagramB.inside_eq_bot _ hq', RibbonDiagramB.inside_eq_bot _ hq']
      · exact hx h

end DefectTQFT

end
