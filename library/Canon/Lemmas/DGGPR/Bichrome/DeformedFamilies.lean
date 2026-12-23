import Canon.Lemmas.DGGPR.Bichrome.Deformed
import Canon.Lemmas.FurtherNotions.KirbyPlug.ValueMap

/-!
# Deformations of graphs that give all labelled graphs

The colours of a closed ribbon graph `E` may be families, which give the colours of a bichrome graph
and, for all labels `X` of its red cycles, those of the graph with these labels. Every deformation of
`E` keeps this property.

## Main results

* `Supplements.Bichrome.colouring_eq_of_figure_eq`: the colours are read off the figure.
* `Supplements.Bichrome.exists_isLabelled_mapColours`: **deformations keep the labelled graphs**.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR LatticeConjectures.Skein
open FurtherNotions.KirbyRoute (recoloured)

universe v u v' u'

noncomputable section

namespace Supplements.Bichrome

/-- The colours of a ribbon graph are read off its figure. -/
theorem colouring_eq_of_figure_eq {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [RightRigidCategory V] {A B : Boundary V} {D : Diagram A B} {κ : D.graph.Colouring V}
    {h : ∀ b, D.graph.IsFree b → κ.ribbon b.1 = D.colouring.ribbon b.1}
    (e : (recoloured D κ h).figure = D.figure) : κ = D.colouring := by
  refine FurtherNotions.KirbyRoute.colouring_ext (funext fun r => ?_) fun c => ?_
  · obtain ⟨r', s', hs', a, -, b, -, γ, e'⟩ := (congrArg Prod.fst e).subset
      ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain rfl : r = r' := (D.strand_injective r r' 0 s' ⟨le_rfl, zero_le_one⟩ hs'
      (congrArg Prod.fst e')).1
    exact congrArg (fun z => z.2.2.2) e'
  · obtain ⟨c', e'⟩ := (congrArg Prod.snd e).subset ⟨c, rfl⟩
    obtain rfl : c' = c := (D.plaque_injective c' c 0 0 zero_mem_unitSquare zero_mem_unitSquare
      (congrFun (congrArg Prod.fst e') ⟨0, zero_mem_unitSquare⟩)).1
    exact (congrArg Prod.snd e').symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {K : Type u'} [Category.{v'} K] [MonoidalCategory K]
  [RightRigidCategory K]

/-- A closed graph with its colours carried along a functor. -/
abbrev mapClosed {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V] {S : K ⥤ V}
    (hS : IsStrictOnObjects S) (E : Diagram (Boundary.empty : Boundary K) Boundary.empty) :
    Diagram (Boundary.empty : Boundary V) Boundary.empty :=
  mapColours hS (image_empty _).symm (image_empty _).symm E

/-- A family of closed graphs with its colours carried along a functor. -/
def mapFamily {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V] {S : K ⥤ V}
    (hS : IsStrictOnObjects S) {I : Set ℝ}
    (Φ : Diagram.Family (Boundary.empty : Boundary K) Boundary.empty I) :
    Diagram.Family (Boundary.empty : Boundary V) Boundary.empty I where
  graph := Φ.graph
  colouring := mapColouring hS Φ.colouring
  strand := Φ.strand
  framing := Φ.framing
  plaque := Φ.plaque
  strand_contDiffOn := Φ.strand_contDiffOn
  framing_contDiffOn := Φ.framing_contDiffOn
  plaque_contDiffOn := Φ.plaque_contDiffOn
  exists_diagram t ht := ⟨mapClosed hS (Φ.diagram t ht), rfl⟩

theorem mapClosed_diagram {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V]
    {S : K ⥤ V} (hS : IsStrictOnObjects S) {I : Set ℝ}
    (Φ : Diagram.Family (Boundary.empty : Boundary K) Boundary.empty I) {t : ℝ} (ht : t ∈ I) :
    mapClosed hS (Φ.diagram t ht) = (mapFamily hS Φ).diagram t ht :=
  (mapFamily hS Φ).eq_diagram ht rfl

theorem figure_mapClosed_eq {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V]
    {S : K ⥤ V} (hS : IsStrictOnObjects S)
    {E E' : Diagram (Boundary.empty : Boundary K) Boundary.empty} (h : E.figure = E'.figure) :
    (mapClosed hS E).figure = (mapClosed hS E').figure :=
  (figure_mapColours _ _ _ E).trans
    ((congrArg (mapSpaceFigure S) h).trans (figure_mapColours _ _ _ E').symm)

section Family

variable {S : K ⥤ BichromeColour C} (hS : IsStrictOnObjects S) {n : ℕ} {I : Set ℝ}
  {Φ : Diagram.Family (Boundary.empty : Boundary K) Boundary.empty I} {s t : ℝ} {hs : s ∈ I}
  {ht : t ∈ I} {Z Z' : Fin n → Set (ℝ × ℝ × ℝ)} {X : Fin n → C} {T : K ⥤ C}
  (hT : IsStrictOnObjects T)

/-- The labelled graph comes from the graph with families as colours at all times if it does so at
one time. -/
theorem isLabelled_diagram (hG : IsBichrome i ((mapFamily hS Φ).diagram s hs))
    (hZ : AreCycles ((mapFamily hS Φ).diagram s hs).figure Z)
    (hZ' : AreCycles ((mapFamily hS Φ).diagram t ht).figure Z')
    (h : ∀ r : RedEdge ((mapFamily hS Φ).diagram s hs), hZ'.number r = hZ.number r)
    (hX : IsLabelled ((mapFamily hS Φ).diagram s hs).figure Z X
      ((mapFamily hT Φ).diagram s hs).figure) :
    IsLabelled ((mapFamily hS Φ).diagram t ht).figure Z' X
      ((mapFamily hT Φ).diagram t ht).figure := by
  have hG' : IsBichrome i ((mapFamily hS Φ).diagram t ht) := isBichrome_diagram hG
  have h1 := hZ.isLabelled_labelled X hG
  have e : hZ.labelColouring X hG = mapColouring hT Φ.colouring := by
    refine colouring_eq_of_figure_eq (D := (mapFamily hT Φ).diagram s hs) (h := fun b hb => by
      obtain ⟨top, a, ha, -⟩ := ((mapFamily hT Φ).diagram s hs).free_end b hb
      cases top <;> exact ha.elim) ?_
    exact (congrArg Diagram.figure (Diagram.shape_injective rfl)).trans
      (Prod.ext (h1.1.trans hX.1.symm) (h1.2.trans hX.2.symm))
  have e' : hZ'.labelled X hG' = (mapFamily hT Φ).diagram t ht :=
    (mapFamily hT Φ).eq_diagram ht <|
      congrArg (fun K => (⟨Φ.graph, K, fun r s => Φ.strand r (t, s),
        fun r s => Φ.framing r (t, s), fun c q => Φ.plaque c (t, q)⟩ : Shape C))
          ((labelColouring_eq hG hG' hZ hZ' h X).trans e)
  exact e' ▸ hZ'.isLabelled_labelled X hG'

end Family

/-- **Deformations keep the labelled graphs** that come from one graph with families as colours. -/
theorem exists_isLabelled_mapColours {S : K ⥤ BichromeColour C} (hS : IsStrictOnObjects S) {n : ℕ}
    {R : (Fin n → C) → K ⥤ C} (hR : ∀ X, IsStrictOnObjects (R X))
    {E E' : Diagram (Boundary.empty : Boundary K) Boundary.empty} (h : E.IsDeformableTo E')
    (hE : IsBichrome i (mapClosed hS E) ∧ ∃ Z : Fin n → Set (ℝ × ℝ × ℝ),
      AreCycles (mapClosed hS E).figure Z ∧
        ∀ X, IsLabelled (mapClosed hS E).figure Z X (mapClosed (hR X) E).figure) :
    IsBichrome i (mapClosed hS E') ∧ ∃ Z : Fin n → Set (ℝ × ℝ × ℝ),
      AreCycles (mapClosed hS E').figure Z ∧
        ∀ X, IsLabelled (mapClosed hS E').figure Z X (mapClosed (hR X) E').figure := by
  let P (E : Diagram (Boundary.empty : Boundary K) Boundary.empty) : Prop :=
    IsBichrome i (mapClosed hS E) ∧ ∃ Z : Fin n → Set (ℝ × ℝ × ℝ),
      AreCycles (mapClosed hS E).figure Z ∧
        ∀ X, IsLabelled (mapClosed hS E).figure Z X (mapClosed (hR X) E).figure
  suffices H : P E ↔ P E' from H.1 hE
  clear hE
  have hfig : ∀ {E E' : Diagram (Boundary.empty : Boundary K) Boundary.empty},
      E.figure = E'.figure → P E → P E' := fun {E E'} e ⟨h, Z, hZ, hX⟩ =>
    ⟨isBichrome_of_figure_eq (figure_mapClosed_eq hS e) h, Z, figure_mapClosed_eq hS e ▸ hZ,
      fun X => figure_mapClosed_eq hS e ▸ figure_mapClosed_eq (hR X) e ▸ hX X⟩
  have hfam : ∀ {s t : ℝ} {hs : s ∈ Icc (0 : ℝ) 1} {ht : t ∈ Icc (0 : ℝ) 1}
      (Φ : Diagram.Family (Boundary.empty : Boundary K) Boundary.empty (Icc (0 : ℝ) 1)),
      P (Φ.diagram s hs) → P (Φ.diagram t ht) := fun {s t hs ht} Φ hP => by
    simp only [P, mapClosed_diagram] at hP ⊢
    obtain ⟨hG, Z, hZ, hX⟩ := hP
    obtain ⟨Z', hZ', hn⟩ := exists_areCycles_number hZ ht
    exact ⟨isBichrome_diagram hG, Z', hZ', fun X => isLabelled_diagram hS (hR X) hG hZ hZ' hn (hX X)⟩
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · exact ⟨hfig h, hfig h.symm⟩
    · obtain ⟨Φ, h₀, h₁⟩ := Diagram.isDeformationStep_iff_exists_family.1 h
      rw [Φ.eq_diagram (left_mem_Icc.2 zero_le_one) h₀,
        Φ.eq_diagram (right_mem_Icc.2 zero_le_one) h₁]
      exact ⟨hfam Φ, hfam Φ⟩
  | refl E => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Supplements.Bichrome

end
