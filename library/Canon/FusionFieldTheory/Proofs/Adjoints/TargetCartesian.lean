/-
Edges between marks along maps cartesian over the vertices of edges.
-/
import Canon.FusionFieldTheory.Proofs.Adjoints.PinnedInclusion
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFaithful

/-!
# Edges between marks along maps cartesian over the vertices

A map of bisimplicial spaces is cartesian on edges when the spaces of edges are, in every length
of the second direction, the homotopy pullback of those of the target along the vertices.  Then
the edges between two marks form equivalent categories.  A weak equivalence does not change this,
and an inclusion of components which contains the edges between its vertices has it.

## Main definitions and results

* `FusionFieldTheory.IsCartesianOnEdges`, `isCartesianOnEdges_iff_of_square`
* `FusionFieldTheory.isCartesianOnEdges_of_componentInclusion`
* `FusionFieldTheory.isEquivalence_homFunctor_of_isCartesianOnEdges`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace FusionFieldTheory

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (ψ : Y' ⟶ Y)

/-- The edges of the source are the homotopy pullback of those of the target along vertices. -/
def IsCartesianOnEdges : Prop :=
  ∀ b, IsHomotopyPullback ((ψ.app (op ⦋1⦌)).app b) (((vertexLeg Y').app (op ⦋1⦌)).app b)
    (((vertexLeg Y).app (op ⦋1⦌)).app b) (((vertexRowsMap (ψ.app (op ⦋0⦌))).app (op ⦋1⦌)).app b)

variable {ψ}

/-- The square of a map over the vertices commutes. -/
theorem vertexLeg_square (b : SimplexCategoryᵒᵖ) :
    (ψ.app (op ⦋1⦌)).app b ≫ ((vertexLeg Y).app (op ⦋1⦌)).app b =
      ((vertexLeg Y').app (op ⦋1⦌)).app b ≫
        ((vertexRowsMap (ψ.app (op ⦋0⦌))).app (op ⦋1⦌)).app b :=
  (congrArg (fun t => (t.app (op ⦋1⦌)).app b) (vertexLeg_naturality ψ)).symm

/-- Weak equivalences between maps do not change this. -/
theorem isCartesianOnEdges_iff_of_square {Z Z' : SimplicialObject (SimplicialObject SSet.{u})}
    {χ : Z' ⟶ Z} {p : Y' ⟶ Z'} {q : Y ⟶ Z} (e : ψ ≫ q = p ≫ χ)
    (hp : ∀ a b, IsWeakEquivalence ((p.app a).app b))
    (hq : ∀ a b, IsWeakEquivalence ((q.app a).app b))
    (kY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (kY' : ∀ a b, SSet.KanComplex ((Y'.obj a).obj b))
    (kZ : ∀ a b, SSet.KanComplex ((Z.obj a).obj b))
    (kZ' : ∀ a b, SSet.KanComplex ((Z'.obj a).obj b)) :
    IsCartesianOnEdges ψ ↔ IsCartesianOnEdges χ := by
  refine forall_congr' fun b => ?_
  have := kY (op ⦋0⦌) b
  have := kY' (op ⦋0⦌) b
  have := kZ (op ⦋0⦌) b
  have := kZ' (op ⦋0⦌) b
  refine isHomotopyPullback_iff_of_isWeakEquivalence (hp _ b) (hq _ b)
    ((hp _ b).vertexPower_map _) ((hq _ b).vertexPower_map _) ?_
    (congrArg (fun t => (t.app (op ⦋1⦌)).app b) (vertexLeg_naturality p))
    (congrArg (fun t => (t.app (op ⦋1⦌)).app b) (vertexLeg_naturality q)) ?_
    (vertexLeg_square b) (vertexLeg_square b)
  · exact congrArg (fun t => (t.app (op ⦋1⦌)).app b) e
  · exact ((vertexPower.obj (op ⦋1⦌)).map_comp _ _).symm.trans
      ((congrArg (fun t => (vertexPower.obj (op ⦋1⦌)).map ((t.app (op ⦋0⦌)).app b)) e).trans
        ((vertexPower.obj (op ⦋1⦌)).map_comp _ _))

/-- An inclusion of components containing the edges between its vertices is cartesian. -/
theorem isCartesianOnEdges_of_componentInclusion
    (hψ : ∀ a b, IsComponentInclusion ((ψ.app a).app b))
    (hK : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (hfull : ∀ b (w : ((Y.obj (op ⦋1⦌)).obj b) _⦋0⦌),
      (((vertexLeg Y).app (op ⦋1⦌)).app b).app (op ⦋0⦌) w ∈
        Set.range ((((vertexRowsMap (ψ.app (op ⦋0⦌))).app (op ⦋1⦌)).app b).app (op ⦋0⦌)) →
      w ∈ Set.range (((ψ.app (op ⦋1⦌)).app b).app (op ⦋0⦌))) :
    IsCartesianOnEdges ψ := fun b => by
  have := hK (op ⦋1⦌) b
  have := hK (op ⦋0⦌) b
  have : SSet.KanComplex (((vertexRows (Y _⦋0⦌)).obj (op ⦋1⦌)).obj b) :=
    kanComplex_vertexPower (op ⦋1⦌) ((Y _⦋0⦌).obj b)
  exact IsComponentInclusion.isHomotopyPullback
    (iW := (ψ.app (op ⦋1⦌)).app b) (iX := 𝟙 _)
    (iY := ((vertexRowsMap (ψ.app (op ⦋0⦌))).app (op ⦋1⦌)).app b) (iZ := 𝟙 _)
    (hψ _ b) (.of_isIso (𝟙 _)) (isComponentInclusion_vertexPower_map _ (hψ _ b))
    (.of_isIso (𝟙 _))
    rfl (vertexLeg_square b).symm rfl (Category.comp_id _) (fun w _ h => hfull b w h)
    (IsHomotopyPullback.of_isWeakEquivalence_lift
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      (isWeakEquivalence_hoPullback_lift_id _))

/-- **Along a map cartesian on edges the edges between two marks form equivalent categories.** -/
theorem isEquivalence_homFunctor_of_isCartesianOnEdges
    (hr' : ∀ a, IsSegalSpace (Y'.obj a))
    (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
    (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    (hψ : IsCartesianOnEdges ψ) (a b : MarkedBicat (isMarked_pinned hr' hc')) :
    ((pinnedMarkMap ψ hr' hc' hr hc).homFunctor a b).IsEquivalence := by
  have hB := BraidedDualizability.FramedPart.bijectiveOnCells_of_isHomotopyPullback hr hr' hψ
  let hW := isPinned_pinned hr hc
  have hm : ∀ f g : MarkedArr (isMarked_pinned hr' hc') a b, marksOf f.edge = marksOf g.edge :=
    fun f g => (marksOf_edge hr' hc' f).trans (marksOf_edge hr' hc' g).symm
  refine
    { full := ⟨fun {f g} k => (hB f.edge g.edge (hm f g)).2 k⟩
      faithful := ⟨fun {f g} _ _ e => (hB f.edge g.edge (hm f g)).1 e⟩
      essSurj := ⟨fun e => ?_⟩ }
  obtain ⟨ω, h₁, h₂⟩ := exists_point_of_cover
    (fun c => ((isSegalSpace_pinned_row hr _).kanComplex_obj c))
    (fun c => (isSegalSpace_marksRow Y' (op ⦋1⦌)).kanComplex_obj c)
    (fun c => (isSegalSpace_marksRow Y (op ⦋1⦌)).kanComplex_obj c)
    (fun c => BraidedDualizability.FramedPart.isHomotopyPullback_pinnedMap_of_cartesian hr hr'
      (op ⦋1⦌) c (hψ c))
    e.edge ![a.mark, b.mark]
    (congrArg SSet.π₀.mk (funext fun v => by
      rw [show (((marksLeg Y).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) e.edge = marksOf e.edge
        from rfl, marksOf_edge hr hc e]
      fin_cases v <;> rfl))
  have hω : ∀ v, marksOf ω v = ![a.mark, b.mark] v := fun v => by
    have h : SSet.π₀.mk (X := discrete.obj (levelPoint Y' 0)) (marksOf ω v) =
        SSet.π₀.mk (X := discrete.obj (levelPoint Y' 0)) (![a.mark, b.mark] v) :=
      π₀_mk_app_eq (vertexPower.π (op ⦋1⦌) (discrete.obj (levelPoint Y' 0)) v) h₂
    have : SSet.KanComplex (discrete.obj (levelPoint Y' 0)) := discrete_kanComplex _
    obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (discrete.obj (levelPoint Y' 0)) h
    exact γ.src_eq.symm.trans γ.tgt_eq
  let f : a ⟶ b := ⟨ω, (marksOf_levelMap _ ω _).trans (hω 0),
    (marksOf_levelMap _ ω _).trans (hω 1)⟩
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hW.segal 1)
    (p := ⟨mapPoint (pinnedMap ψ) ω⟩) (q := e.point) h₁
  exact ⟨f, ⟨isoOfCell i⟩⟩

end FusionFieldTheory
