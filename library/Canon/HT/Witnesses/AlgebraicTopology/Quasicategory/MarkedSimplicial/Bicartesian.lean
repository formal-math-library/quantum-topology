import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian
import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian.Sanity

open CategoryTheory Simplicial SSet SSet.BicartesianSanity

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian

/-- The correspondence `σ 1 : Δ[2] ⟶ Δ[1]` of the adjunction `F ⊣ G` between `[0]` and `[1]`,
with `E` its `σ 1`-Cartesian and `E'` its `σ 1`-coCartesian edges: an `S`-bifibered object of
`(Set⁺⁺_Δ)_{/S}` for `S = Δ[1]` (Lurie, Higher Algebra, Definition 4.7.4.2). -/
noncomputable def correspondenceMarked : SSet.MarkedOver (Δ[1] : SSet.{0}) (Fin 2) :=
  corrMarked false

theorem correspondenceMarked_isBifibered :
    DoublyMarkedOver.IsBifibered correspondenceMarked :=
  isBifibered_corrMarked

/-- `Δ[1]` over itself with every edge in both markings (`(Δ[1]♯, Δ[1]♯)`). -/
def sharpΔ₁ : SSet.MarkedOver (Δ[1] : SSet.{0}) (Fin 2) := sharpSelf Δ[1]

/-- The section `δ 2 : Δ[1] ⟶ Δ[2]` of `σ 1`. -/
noncomputable abbrev sδ : (Δ[1] : SSet.{0}) ⟶ Δ[2] := stdSimplex.map (SimplexCategory.δ 2)

lemma sδ_apply {d : ℕ} (x : (Δ[1] : SSet.{0}) _⦋d⦌) (j : Fin (d + 1)) :
    sδ.app _ x j = (![0, 1] : Fin 2 → Fin 3) (x j) := by
  have h : ∀ a : Fin 2, (SimplexCategory.δ (2 : Fin 3)).toOrderHom a = ![0, 1] a := by decide
  exact h (x j)

lemma sδ_edge (e : (Δ[1] : SSet.{0}) _⦋1⦌) :
    (sδ.app _ e 0 = sδ.app _ e 1 ∨ sδ.app _ e 0 = 0) ∧
      (sδ.app _ e 0 = sδ.app _ e 1 ∨ sδ.app _ e 1 = 1) := by
  rw [sδ_apply, sδ_apply]
  have t : e 0 ≤ e 1 := stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  generalize e 0 = a at *
  generalize e 1 = b at *
  revert a b
  decide

/-- The section `δ 2` of the correspondence `σ 1 : Δ[2] ⟶ Δ[1]` (the edge `0 → 1`, both
`σ 1`-Cartesian and `σ 1`-coCartesian), a morphism `(Δ[1]♯, Δ[1]♯) ⟶ (Δ[2], E, E')` of doubly
marked simplicial sets over `Δ[1]` (Lurie, Higher Algebra, Definition 4.7.4.2). -/
noncomputable def sectionHom : SSet.MarkedOver.Hom sharpΔ₁ correspondenceMarked where
  hom := sδ
  w := by
    change sδ ≫ pσ = 𝟙 _
    apply hom_ext_vert
    intro x
    change pσ.app _ (sδ.app _ x) 0 = x 0
    rw [pσ_apply, sδ_apply]
    generalize x 0 = a
    revert a
    decide
  map_mem i e _ := by
    obtain ⟨h₁, h₂⟩ := sδ_edge e
    fin_cases i
    · exact cart_of _ h₁
    · exact cocart_of _ h₂

/-- The canonical categorical pattern on `Δ[1]`: every edge and every 2-simplex marked, no
diagrams; its fibered objects are the coCartesian fibrations over `Δ[1]` with their coCartesian
edges marked (Lurie, Higher Algebra, Example B.0.21). -/
def canonicalPattern : SSet.CategoricalPattern (Δ[1] : SSet.{0}) :=
  edgePattern Δ[1] Set.univ (Set.subset_univ _)

end HT.Witnesses.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian
