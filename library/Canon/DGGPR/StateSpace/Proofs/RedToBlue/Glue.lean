import Canon.DGGPR.Proofs.ClosedInvariant.TradeGlued
import Canon.DGGPR.Proofs.Local.GluedFamily
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.IsTurn

/-!
# Red cycles turn blue in composites

When a red cycle of a bichrome cobordism turns blue, so it does in the composites with another one.

## Main results

* `DGGPR.BichromeCobordism.IsTurn.glue_left`, `DGGPR.BichromeCobordism.IsTurn.glue_right`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open DefectTQFT.RT

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C]

/-- The part of a colour in a union with a figure without this colour. -/
theorem BordismFigure.colourPart_sup {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {T T' : BordismFigure C Y} {c : C}
    (h₁ : ∀ z ∈ T'.1, z.2.2.2 ≠ c) (h₂ : ∀ w ∈ T'.2, ∀ z ∈ T.1, z.1 ∉ range w.1) :
    colourPart (T ⊔ T') c = colourPart T c := by
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨z, hz | hz, hc, hp⟩
    · refine ⟨z, hz, hc, hp.imp_right ?_⟩
      rintro ⟨w, hw | hw, hzw, hpw⟩
      exacts [⟨w, hw, hzw, hpw⟩, (h₂ w hw z hz hzw).elim]
    · exact (h₁ z hz hc).elim
  · rintro p ⟨z, hz, hc, hp⟩
    exact ⟨z, .inl hz, hc, hp.imp_right fun ⟨w, hw, h⟩ => ⟨w, .inl hw, h⟩⟩

namespace DecoratedCobordism.IsGluing

variable [MonoidalCategory C] [RightRigidCategory C] {R S T : DecoratedSurface C}
  {M : DecoratedCobordism R S} {N : DecoratedCobordism S T} {X : DecoratedCobordism R T}
  (h : M.IsGluing N X)
include h

/-- The colours of a composite. -/
theorem colour {p : C → Prop} (hM : ∀ z ∈ M.graph.figure.1, p z.2.2.2)
    (hN : ∀ z ∈ N.graph.figure.1, p z.2.2.2) (hS : ∀ q ∈ S.marks, p q.colour) :
    ∀ z ∈ X.graph.figure.1, p z.2.2.2 := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, -⟩ := h
  intro z hz
  rw [figure_eq_of_isGluing hg hsupp hfig₁ hfig₂] at hz
  rcases hz with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | hz
  · exact hM z hz
  · exact hN z hz
  · obtain ⟨q, hq, _, -, _, -, _, -, _, rfl⟩ := mem_ribbonsOver_iff.1 hz
    exact hS q hq

/-- A colour that the second cobordism does not have in a composite. -/
theorem exists_colourPart_left {c : C} (hN : ∀ z ∈ N.graph.figure.1, z.2.2.2 ≠ c)
    (hS : ∀ q ∈ S.marks, q.colour ≠ c) :
    ∃ j : M.toBordismB.carrier → X.toBordismB.carrier, Continuous j ∧
      BordismFigure.colourPart X.graph.figure c =
        j '' BordismFigure.colourPart M.graph.figure c := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, -⟩ := h
  refine ⟨j₁, hg.continuous_left, ?_⟩
  rw [figure_eq_of_isGluing hg hsupp hfig₁ hfig₂, ← BordismFigure.colourPart_map hg.injective_left]
  refine BordismFigure.colourPart_sup ?_ ?_
  · rintro z (⟨z, hz, rfl⟩ | hz)
    · exact hN z hz
    · obtain ⟨q, hq, _, -, _, -, _, -, _, rfl⟩ := mem_ribbonsOver_iff.1 hz
      exact hS q hq
  · rintro w (⟨w, hw, rfl⟩ | hw) _ ⟨z, hz, rfl⟩ ⟨q, hq⟩
    · obtain ⟨y, hy, -⟩ := (hg.eq_iff z.1 (w.1 q)).1 hq.symm
      exact (M.graph.fst_mem_of_mem_figure hz).2.2 ⟨(Manifold.halfLineMk 0, y),
        (halfLine_coord_eq_zero_iff _).2 rfl, hy.symm⟩
    · exact hw.elim

/-- A colour that the first cobordism does not have in a composite. -/
theorem exists_colourPart_right {c : C} (hM : ∀ z ∈ M.graph.figure.1, z.2.2.2 ≠ c)
    (hS : ∀ q ∈ S.marks, q.colour ≠ c) :
    ∃ j : N.toBordismB.carrier → X.toBordismB.carrier, Continuous j ∧
      BordismFigure.colourPart X.graph.figure c =
        j '' BordismFigure.colourPart N.graph.figure c := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, -⟩ := h
  refine ⟨j₂, hg.continuous_right, ?_⟩
  rw [figure_eq_of_isGluing hg hsupp hfig₁ hfig₂, sup_left_comm,
    ← BordismFigure.colourPart_map hg.injective_right]
  refine BordismFigure.colourPart_sup ?_ ?_
  · rintro z (⟨z, hz, rfl⟩ | hz)
    · exact hM z hz
    · obtain ⟨q, hq, _, -, _, -, _, -, _, rfl⟩ := mem_ribbonsOver_iff.1 hz
      exact hS q hq
  · rintro w (⟨w, hw, rfl⟩ | hw) _ ⟨z, hz, rfl⟩ ⟨q, hq⟩
    · obtain ⟨y, -, hy⟩ := (hg.eq_iff (w.1 q) z.1).1 hq
      exact (N.graph.fst_mem_of_mem_figure hz).2.1 ⟨(Manifold.halfLineMk 0, y),
        (halfLine_coord_eq_zero_iff _).2 rfl, hy.symm⟩
    · exact hw.elim

end DecoratedCobordism.IsGluing

variable {K : Type u} {R S T : DecoratedSurface C}

/-- The marks of a surface with constant families as colours are blue. -/
theorem DecoratedSurface.colour_labelled {q : MarkedPoint (Discrete K ⥤ C) S.surface}
    (hq : q ∈ (S.labelled K).marks) : ∃ V : C, q.colour = (Functor.const (Discrete K)).obj V := by
  obtain ⟨q, -, rfl⟩ := hq
  exact ⟨q.colour, rfl⟩

variable [MonoidalCategory C] [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- A composite with several labels, read at given ones. -/
theorem DecoratedCobordism.IsGluing.read {M : DecoratedCobordism (R.labelled K) (S.labelled K)}
    {N : DecoratedCobordism (S.labelled K) (T.labelled K)}
    {X : DecoratedCobordism (R.labelled K) (T.labelled K)} (h : M.IsGluing N X) (s : C → K) :
    (M.read s).IsGluing (N.read s) (X.read s) :=
  Recolour.isGluing (isStrictOnObjects_relabel s) h

namespace BichromeCobordism

variable [Nontrivial C] {X Y : FreeMonoidalCategory (LabelColour (Fin 2) C × Bool)} {P : C}
  {E : Fin 2 → RibbonDiagramB (LabelColour (Fin 2) C) X Y}

/-- A bichrome cobordism with all red cycles in the kind `1`. -/
theorem exists_kind_one (N : BichromeCobordism i R S) :
    ∃ U : DecoratedCobordism (R.labelled (Fin 2 → C)) (S.labelled (Fin 2 → C)),
      (∀ z ∈ U.graph.figure.1,
        (∃ j, z.2.2.2 = LabelColour.red C j) ∨ ∃ V, z.2.2.2 = LabelColour.blue V) ∧
      (∀ z ∈ U.graph.figure.1, z.2.2.2 ≠ LabelColour.red C 0) ∧
      ∀ s : C → Fin 2 → C, (∀ X, s X 1 = X) → (U.read s).IsDiffeomorphic N.toDecorated := by
  have hl : IsCycleLabel N.toDecorated.graph.diagram fun _ (X : Fin 2 → C) => X 1 :=
    fun _ _ _ _ => rfl
  have hcol : ∀ z ∈ (N.lift hl).graph.figure.1,
      z.2.2.2 = LabelColour.red C 1 ∨ ∃ V, z.2.2.2 = LabelColour.blue V := fun z hz => by
    obtain ⟨h, -⟩ := ((N.liftGraph hl).mem_figure_fst_iff z).1 hz
    exact N.colour_lift (h := h) (κ := fun _ => 1) hl hz
  refine ⟨N.lift hl, fun z hz => (hcol z hz).imp_left fun h => ⟨1, h⟩, fun z hz h => ?_,
    fun s hs => ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
      (BordismFigure.map_id_eq _).trans (N.figure_read_lift hl fun _ => hs), rfl⟩⟩
  rcases hcol z hz with h' | ⟨V, h'⟩
  · exact zero_ne_one (LabelColour.red_injective (h.symm.trans h'))
  · exact LabelColour.red_ne_blue 0 V (h.symm.trans h')

/-- **A red cycle turns blue in a composite** when it does in the first cobordism. -/
theorem IsTurn.glue_left {M₀ M₁ : BichromeCobordism i R S} (h : IsTurn P E M₀ M₁)
    {N : BichromeCobordism i S T} {X₀ X₁ : BichromeCobordism i R T}
    (h₀ : M₀.toDecorated.IsGluing N.toDecorated X₀.toDecorated)
    (h₁ : M₁.toDecorated.IsGluing N.toDecorated X₁.toDecorated) : IsTurn P E X₀ X₁ := by
  obtain ⟨U, hU, hcol, hpre, e₀, e₁⟩ := h
  obtain ⟨N', hN, hN₀, hN'⟩ := N.exists_kind_one
  choose V hV using fun a => (U a).exists_isGluing N'
  obtain ⟨j, hj, e⟩ := (hV 0).exists_colourPart_left hN₀ fun q hq h =>
    have ⟨V, h'⟩ := DecoratedSurface.colour_labelled hq
    LabelColour.red_ne_blue 0 V (h.symm.trans h')
  exact ⟨V, hU.glued_left hV, fun a => (hV a).colour
    (p := fun c => (∃ j, c = LabelColour.red C j) ∨ ∃ V, c = LabelColour.blue V) (hcol a) hN
    fun q hq => .inr (DecoratedSurface.colour_labelled hq), e ▸ hpre.image j hj.continuousOn,
    ((hV 0).read _).isDiffeomorphic_congr e₀ (hN' _ fun _ => rfl) h₀,
    ((hV 1).read _).isDiffeomorphic_congr e₁ (hN' _ fun _ => rfl) h₁⟩

/-- **A red cycle turns blue in a composite** when it does in the second cobordism. -/
theorem IsTurn.glue_right {M₀ M₁ : BichromeCobordism i S T} (h : IsTurn P E M₀ M₁)
    {N : BichromeCobordism i R S} {X₀ X₁ : BichromeCobordism i R T}
    (h₀ : N.toDecorated.IsGluing M₀.toDecorated X₀.toDecorated)
    (h₁ : N.toDecorated.IsGluing M₁.toDecorated X₁.toDecorated) : IsTurn P E X₀ X₁ := by
  obtain ⟨U, hU, hcol, hpre, e₀, e₁⟩ := h
  obtain ⟨N', hN, hN₀, hN'⟩ := N.exists_kind_one
  choose V hV using fun a => N'.exists_isGluing (U a)
  obtain ⟨j, hj, e⟩ := (hV 0).exists_colourPart_right hN₀ fun q hq h =>
    have ⟨V, h'⟩ := DecoratedSurface.colour_labelled hq
    LabelColour.red_ne_blue 0 V (h.symm.trans h')
  exact ⟨V, hU.glued_right hV, fun a => (hV a).colour
    (p := fun c => (∃ j, c = LabelColour.red C j) ∨ ∃ V, c = LabelColour.blue V) hN (hcol a)
    fun q hq => .inr (DecoratedSurface.colour_labelled hq), e ▸ hpre.image j hj.continuousOn,
    ((hV 0).read _).isDiffeomorphic_congr (hN' _ fun _ => rfl) e₀ h₀,
    ((hV 1).read _).isDiffeomorphic_congr (hN' _ fun _ => rfl) e₁ h₁⟩

end BichromeCobordism

end DGGPR

end
