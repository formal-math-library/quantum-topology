import Canon.DGGPR.Proofs.Local.CommonPresentation
import Canon.DGGPR.Proofs.Local.PresentedValues
import Canon.DGGPR.StateSpace.Proofs.Closed.Parts
import Canon.DefectTQFT.Proofs.RT.Recolour.MapColours
import Canon.Lemmas.DGGPR.Bichrome.Labels
import Canon.Lemmas.DGGPR.ColourPart

/-!
# Red cycles turn blue in closed manifolds

The cycles of a bichrome graph have two kinds, and one cycle is of the first kind. When it passes
by a projective blue strand it can be made blue: a coupon is put there, and the cycle gets a label.
This is a property of two expressions, shown in a cube by graphs that agree outside it. By a common
surgery presentation it holds in connected closed manifolds when it holds in space.

## Main definitions

* `DGGPR.TurnsBlue`: the property of the two expressions, in space.

## Main results

* `DGGPR.TurnsBlue.exists_isRenormalizedValueAt`: red cycles turn blue in closed manifolds.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open DGGPR.Spanning (column columnSlab columnFigure)
open LatticeConjectures.Skein (mapGraph)

noncomputable section

universe w v u

/-- A part of a graph is connected in its surgery presentations. -/
theorem DGGPR.isPreconnected_colourPart {K : Type u} [Category.{v} K] [MonoidalCategory K]
    [RightRigidCategory K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {G : Diagram (Boundary.empty : Boundary K) Boundary.empty} {κ : Fin n → Fin G.graph.ribbons}
    {T : InManifold K o} (h : CGP.IsSurgeryPresentation Tb φ G κ T) {c : K}
    (hκ : ∀ j, G.colouring.ribbon (κ j) ≠ c) (hT : _root_.IsPreconnected (T.colourPart c)) :
    _root_.IsPreconnected (colourPart G c) := by
  have := h.1.1
  have hsub : colourPart G c ⊆ outside G κ := by
    rw [colourPart_eq_iUnion]
    exact iUnion_subset fun r => edgePiece_subset_outside h fun j hj => hκ j (hj ▸ r.2)
  rw [← image_colourPart h c, inter_eq_left.2 hsub] at hT
  obtain h0 | ⟨x, hx⟩ := (colourPart G c).eq_empty_or_nonempty
  · exact h0 ▸ isPreconnected_empty
  have hi := (injOn_outside h).mono hsub
  have e := connectedComponentIn_image (isCompact_colourPart G c)
    ((continuousOn_outside h).mono hsub) hi hx
  rw [hT.connectedComponentIn (mem_image_of_mem _ hx),
    hi.image_eq_image_iff subset_rfl (connectedComponentIn_subset _ _)] at e
  exact e ▸ isPreconnected_connectedComponentIn

namespace DGGPR

open LabelColour

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {X Y : FreeMonoidalCategory (LabelColour (Fin 2) C × Bool)}

/-- A closed graph with other labels. -/
abbrev relabelled {J : Type} (s : C → J → C)
    (G : Diagram (Boundary.empty : Boundary (LabelColour J C)) Boundary.empty) :
    Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty :=
  DefectTQFT.RT.Recolour.closed (isStrictOnObjects_relabel s) G

variable (k θ hF Λ t) in
/-- **Red turns blue.** Closed graphs in space, with red edges of two kinds and blue ones, show the
expressions `E 0` and `E 1` in a cube and agree outside it, and the first has one cycle of the kind
`0`. Then the first graph, with one label for both kinds, and the second, with the label `P` for the
kind `0`, have a value in common at the colour `V`. -/
def TurnsBlue (P V : C) (E : Fin 2 → RibbonDiagramB (LabelColour (Fin 2) C) X Y) : Prop :=
  ∀ (G : Fin 2 → Diagram (Boundary.empty : Boundary (LabelColour (Fin 2) C)) Boundary.empty)
    (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ),
    SurfaceDiagram.IsCubePicture ε (fun a => RibbonDiagramB.figure (E a))
      (fun a => (G a).toSurface) →
    (∀ a r, (∃ j, (G a).colouring.ribbon r = red C j) ∨ ∃ W, (G a).colouring.ribbon r = blue W) →
    _root_.IsPreconnected (colourPart (G 0) (red C 0)) →
    IsBichrome i (relabelled (fun X _ => X) (G 0)) →
    IsBichrome i (relabelled (fun X => ![P, X]) (G 1)) →
    ∃ x, IsGraphValueAt k θ hF Λ t (relabelled (fun X _ => X) (G 0)) V x ∧
      IsGraphValueAt k θ hF Λ t (relabelled (fun X => ![P, X]) (G 1)) V x

/-- **Red cycles turn blue in closed manifolds**, if they do in space. -/
theorem TurnsBlue.exists_isRenormalizedValueAt [Nontrivial C] {P V : C}
    {E : Fin 2 → RibbonDiagramB (LabelColour (Fin 2) C) X Y} (hE : TurnsBlue k θ hF Λ t P V E)
    (hR : Lyubashenko.IsRenormalizationPair k θ i Λ D δ)
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
    (T : Fin 2 → InManifold (LabelColour (Fin 2) C) M.orientation)
    {χ : ℝ × ℝ × ℝ → M.carrier} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hcU : column ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ U) (hinj : InjOn χ U)
    (hor : ∀ p ∈ U,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt M.orientation χ p)
    {rest : Set (Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x ×
        LabelColour (Fin 2) C) × Set ((unitSquare → M.carrier) × Arrow (LabelColour (Fin 2) C))}
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hT : ∀ a, (T a).figure = rest ⊔ RibbonGraphB.Figure.image (𝓡 3) χ (columnFigure (E a)))
    (hcol : ∀ a, ∀ z ∈ (T a).figure.1, (∃ j, z.2.2.2 = red C j) ∨ ∃ W, z.2.2.2 = blue W)
    (hA : _root_.IsPreconnected ((T 0).colourPart (red C 0)))
    {T₀ T₁ : InManifold (BichromeColour C) M.orientation}
    (hT₀ : T₀.figure = LatticeConjectures.Skein.mapFigure (relabel fun X _ => X) (T 0).figure)
    (hT₁ : T₁.figure = LatticeConjectures.Skein.mapFigure (relabel fun X => ![P, X]) (T 1).figure)
    (hb : ∀ T ∈ ({T₀, T₁} : Set (InManifold (BichromeColour C) M.orientation)), ∀ {n : ℕ}
      {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
      {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier}
      {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
      {κ : Fin n → Fin G.graph.ribbons}, CGP.IsSurgeryPresentation Tb φ G κ T →
        (∀ j, G.colouring.ribbon (κ j) = BichromeColour.red C) → IsBichrome i G) :
    ∃ z, IsRenormalizedValueAt k θ hF Λ t D δ T₀ V z ∧
      IsRenormalizedValueAt k θ hF Λ t D δ T₁ V z := by
  obtain ⟨n, L, Tb, φ, G, κ, Dr, ε, hG, hDr, hpic, hoff, hsame⟩ :=
    Spanning.exists_cubePresentation M E T hU hcU hχ hinj hor hr₁ hr₂ hT
  have hann : ∀ a j, (G a).graph.annular (κ a j) = true := fun a j => ((hG a).2.2.1 j).1
  set G' := fun a => (G a).recolourAnnuli (hann a) fun _ => red C 1 with hG'
  have hcol' : ∀ a j, (G' a).colouring.ribbon (κ a j) = red C 1 := fun a j =>
    (G a).annuliColours_apply (hG a).2.1 (fun _ => red C 1) j
  have hpres : ∀ a, CGP.IsSurgeryPresentation Tb φ (G' a) (κ a) (T a) := fun a =>
    (hG a).recolourAnnuli fun _ => red C 1
  have hpic' : SurfaceDiagram.IsCubePicture ε (fun a => RibbonDiagramB.figure (E a))
      fun a => (G' a).toSurface := by
    have h := Diagram.isCubePicture_recolourAnnuli κ (fun a => (hG a).2.1) hann (red C 1)
      (hpic id) hoff hsame
    simpa only [id, hDr] using h
  have hred : (red C 1 : LabelColour (Fin 2) C) ≠ red C 0 := fun e => by
    obtain ⟨A, B, hAB⟩ := exists_pair_ne C
    exact hAB (congrArg (fun c : LabelColour (Fin 2) C => c.obj ⟨![B, A]⟩) e)
  have h₀ := DefectTQFT.RT.Recolour.isSurgeryPresentation
    (isStrictOnObjects_relabel fun (X : C) (_ : Fin 2) => X) (hpres 0) hT₀
  have h₁ := DefectTQFT.RT.Recolour.isSurgeryPresentation
    (isStrictOnObjects_relabel fun X : C => ![P, X]) (hpres 1) hT₁
  have hr₀ : ∀ j, (relabelled (fun X _ => X) (G' 0)).colouring.ribbon (κ 0 j) =
      BichromeColour.red C := fun j =>
    (congrArg (relabel fun X _ => X).obj (hcol' 0 j)).trans (relabel_red fun _ => rfl)
  have hr₁ : ∀ j, (relabelled (fun X => ![P, X]) (G' 1)).colouring.ribbon (κ 1 j) =
      BichromeColour.red C := fun j =>
    (congrArg (relabel fun X => ![P, X]).obj (hcol' 1 j)).trans (relabel_red fun _ => rfl)
  have hc : ∀ a r, (∃ j, (G' a).colouring.ribbon r = red C j) ∨
      ∃ W, (G' a).colouring.ribbon r = blue W := fun a r => by
    by_cases hr : ∃ j, κ a j = r
    · obtain ⟨j, rfl⟩ := hr
      exact .inl ⟨1, hcol' a j⟩
    · refine hcol a _ ((congrArg Prod.fst (hpres a).2.2.2).superset ⟨_, ⟨⟨r, 0, ⟨le_rfl,
        zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, fun j s e => hr ⟨j, ?_⟩⟩, rfl⟩)
      obtain ⟨s', hs', e'⟩ := exists_mem_Icc_of_annular (G' a) (hann a j) s
      exact ((G' a).strand_injective _ _ _ _ hs' ⟨le_rfl, zero_le_one⟩ (e'.trans e.symm)).1
  obtain ⟨x, hx₀, hx₁⟩ := hE G' ε hpic' hc
    (isPreconnected_colourPart (hpres 0) (fun j => (hcol' 0 j).trans_ne hred) hA)
    (hb T₀ (.inl rfl) h₀ hr₀) (hb T₁ (.inr rfl) h₁ hr₁)
  exact ⟨_, ⟨hR, n, L, Tb, φ, _, κ 0, x, h₀, hr₀, hx₀, rfl⟩,
    hR, n, L, Tb, φ, _, κ 1, x, h₁, hr₁, hx₁, rfl⟩

end DGGPR

end
