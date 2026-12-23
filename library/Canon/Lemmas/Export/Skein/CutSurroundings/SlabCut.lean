/-
A slab cut out of diagrams over the square, with single diagrams below and above it.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabCut

/-!
# Slabs between common diagrams

`RibbonGraphB.Diagram.exists_stackHom_of_slab` cuts diagrams over the square at two heights into
their slabs and one morphism below and one above.  Here the parts below and above are recorded as
single diagrams, shared by the family: a combination of diagrams would not give common
surroundings of graphs.

## Main results

* `Export.exists_diagrams_of_slab`: the diagrams below and above the slabs.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe w v u

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Cutting out a slab between common diagrams.**  Diagrams that are isomorphic over the open
square to diagrams with the same slabs below `a` and above `b` are stacks of one diagram, their
slabs between `a` and `b`, and one diagram. -/
theorem exists_diagrams_of_slab (k : Type w) [CommRing k] {A B X Y : Boundary C} {n : ℕ}
    (T : Fin n → Diagram A B)
    (T' : Fin n → SurfaceDiagram openSquareOpens A.toSurface B.toSurface)
    (hiso : ∀ i, (T i).toSurface.Isomorphic (T' i)) (i₀ : Fin n) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < 1)
    (hcuta : ∀ i, (T' i).IsCut a) (hcutb : ∀ i, (T' i).IsCut b)
    (hX : ∀ i, X.toSurface.IsSection (T' i).figure a)
    (hY : ∀ i, Y.toSurface.IsSection (T' i).figure b)
    (hlow : ∀ i, (T' i₀).figure.slabPart 0 a = (T' i).figure.slabPart 0 a)
    (hhigh : ∀ i, (T' i₀).figure.slabPart b 1 = (T' i).figure.slabPart b 1) :
    ∃ (L : Diagram A X) (H : Diagram Y B) (S : Fin n → Diagram X Y),
      (∀ i, (S i).figure.toSurface = (T' i).figure.slabPart a b) ∧
      ∀ i, (T i).toHom k = RibbonCat.stackHom k (L.toHom k)
        (RibbonCat.stackHom k ((S i).toHom k) (H.toHom k)) := by
  have hsq : ∀ i, ∀ {I : Set ℝ}, ∀ x ∈ (T' i).support, x.2 ∈ I → x.1 ∈ openSquareOpens :=
    fun i _ _ hx _ => (T' i).fst_mem_of_mem_support hx
  obtain ⟨L₀, hL⟩ := (T' i₀).exists_figure_eq_slabPart ((T' i₀).isCut_level false) (hcuta i₀)
    le_rfl ha (hab.trans hb).le (hsq i₀) ((T' i₀).isSection_level false) (hX i₀)
  obtain ⟨H₀, hH⟩ := (T' i₀).exists_figure_eq_slabPart (hcutb i₀) ((T' i₀).isCut_level true)
    (ha.trans hab).le hb le_rfl (hsq i₀) (hY i₀) ((T' i₀).isSection_level true)
  choose S₀ hS using fun i => (T' i).exists_figure_eq_slabPart (hcuta i) (hcutb i) ha.le hab
    hb.le (hsq i) (hX i) (hY i)
  choose R hR using fun i => (T' i).exists_figure_eq_slabPart (hcuta i)
    ((T' i).isCut_level true) ha.le (hab.trans hb) le_rfl (hsq i) (hX i)
    ((T' i).isSection_level true)
  obtain ⟨L, rfl⟩ := Diagram.surfaceEquiv.surjective L₀
  obtain ⟨H, rfl⟩ := Diagram.surfaceEquiv.surjective H₀
  choose S hS' using fun i => Diagram.surfaceEquiv.surjective (S₀ i)
  obtain rfl : S₀ = fun i => Diagram.surfaceEquiv (S i) := funext fun i => (hS' i).symm
  refine ⟨L, H, S, fun i => (Diagram.figure_toSurface _).symm.trans (hS i), fun i => ?_⟩
  have hSi : (S i).toSurface.figure = (T' i).figure.slabPart a b := hS i
  have hHi : H.toSurface.figure = (T' i).figure.slabPart b 1 := hH.trans (hhigh i)
  rw [← squareHom_toHom k L, ← squareHom_toHom k H]
  refine toHom_eq_of_toSurface k
    ((SurfaceRibbonCat.toHom_eq_of_isomorphic k (hiso i)).trans (Eq.symm ?_))
  rw [SurfaceRibbonCat.toHom_comp_of_slabPart (S := T' i) k hab hb hSi hHi (hR i)]
  exact SurfaceRibbonCat.toHom_comp_of_slabPart (S := T' i) k ha (hab.trans hb)
    (hL.trans (hlow i)) (hR i) (T' i).slabPart_figure.symm

end Export

end
