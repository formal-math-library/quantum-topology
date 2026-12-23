import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Final
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Local

/-!
# Functions of graphs that are local on the cells

A function of coloured graphs is local on the cells of a decomposition when it is linear in the
colour of every vertex inside a polygon and, in the parallelograms of the polygons and of the kites
of the edges, depends only on the value.  Then it kills the null combinations of every disc off the
vertices of the decomposition.

## Main definitions and results

* `BordismPresentation.StringNets.DependsOnValue`: in a disc the function depends on the value.
* `BordismPresentation.StringNets.IsCellLocal`: it is local on the cells.
* `BordismPresentation.StringNets.IsCellLocal.killsNullGraphs`: the null combinations of the discs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u t

variable (k : Type z) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [RightRigidCategory C] [PivotalCategoryB C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {N : Type w} [AddCommGroup N] [Module k N]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)

/-- In the disc `g` the function of graphs depends only on the value: it is equal on graphs which
agree outside the disc and have one value in it. -/
def DependsOnValue {N : Type w} (φ : ColouredGraph C σ U → N) (g : ℂ → S) : Prop :=
  ∀ (G G' : ColouredGraph C σ U) (L : List (Leg C)) (y : 𝟙_ C ⟶ legsObj L),
    G.AgreeOutside G'.toGraphData (g '' unitSquare) → HasValue G.toGraphData g unitSquare L y →
    HasValue G'.toGraphData g unitSquare L y → φ G = φ G'

/-- The function of graphs is local on the cells of the decomposition. -/
structure IsCellLocal (φ : ColouredGraph C σ U → N) : Prop where
  /-- It is linear in the colour of a vertex inside a polygon. -/
  recolour : ∀ (G : ColouredGraph C σ U) (v : Fin G.numVertices) (f : F),
    G.vertex v ∈ Δ.cell f '' openUnitSquare → ∀ {n : ℕ} (a : Fin n → k)
      (α : Fin n → (𝟙_ C ⟶ lineObj (G.ends v))), ∑ i, a i • α i = 0 →
        ∑ i, a i • φ (recolourGraph G v (α i)) = 0
  /-- In a parallelogram of an open polygon it depends only on the value. -/
  cell : ∀ (f : F) (A : ℂ →ᵃ[ℝ] ℂ), 0 < LinearMap.det A.linear → A '' unitSquare ⊆ openUnitSquare →
    DependsOnValue φ (Δ.cell f ∘ A)
  /-- In a parallelogram of a box in the kite of an edge it depends only on the value. -/
  kite : ∀ (d : D) (a b h : ℝ), Icc a b ×ℂ Icc (-h) h ⊆ edgeRhombus → ∀ A : ℂ →ᵃ[ℝ] ℂ,
    0 < LinearMap.det A.linear → A '' unitSquare ⊆ Ioo a b ×ℂ Ioo (-h) h →
      DependsOnValue φ (edgeKite Δ d ∘ A)

variable {k Δ} [T2Space S]

/-- **Disc invariance**: a function of the graphs off some vertices of the decomposition that is
local on the cells kills the null combinations of every disc off the vertices. -/
theorem IsCellLocal.killsNullGraphs (hC : IsUnitCentral C) {P : Set S}
    (hP : P ⊆ range Δ.point) (hU : U = Pᶜ) {φ : ColouredGraph C σ U → N}
    (hφ : IsCellLocal k Δ φ) {h : ℂ → S} (hd : IsEmbeddedDisc σ (range Δ.point)ᶜ h) :
    KillsNullGraphs k φ h := by
  subst hU
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hoff : ∀ z ∈ unitSquare, h z ∉ P := fun z hz hzP => hd.mapsTo hz (hP hzP)
  have hloc : IsLocallyNull k P h φ := ⟨fun z hz _ => by
    obtain ⟨Ψ, O, hΨ, hx, hdis, H⟩ := exists_cell_chart Δ (hd.mapsTo hz)
    refine ⟨Ψ, O, hΨ, hx, hdis.mono_right hP, fun A hA hAO => ?_⟩
    have hdep : DependsOnValue φ (Ψ ∘ A) := by
      obtain ⟨f, rfl, hsub⟩ | ⟨d, a, b, h, rfl, hbox, hsub⟩ := (H A hA hAO).2
      exacts [hφ.cell f A hA hsub, hφ.kite d a b h hbox A hA hsub]
    intro n
    exact killsNullGraphs_of_value hφ.recolour
      ((hΨ.disc A hA hAO).mono (hdis.mono_right hP).subset_compl_right) (H A hA hAO).1 hdep,
    fun z hz hzP => absurd hzP (hoff z hz)⟩
  intro n
  exact hloc.killsNullGraphs hC (hd.mono (subset_univ _)) ((finite_range _).subset hP)
    fun z hz hzP => absurd hzP (hoff z hz)

end BordismPresentation.StringNets
