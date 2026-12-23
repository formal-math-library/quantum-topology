/-
Walls evaluated by the graphs of the unit algebra.
-/
import Canon.Lemmas.DefectTQFT.RT.IsModular
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.Graph
import Canon.Lemmas.DefectTQFT.RTDefect.UnitLabel
import Canon.Lemmas.DefectTQFT.RTDefect.UnitTheory
import Canon.Lemmas.FurtherTheory.UnitColours.Theory

/-!
# Walls evaluated by the graphs of the unit algebra

In the Reshetikhin–Turaev theory of a category with one simple object, with the root one of its
dimension, the graphs of the unit algebra on walls have the values of no graph.  So the trivial
defect theory agrees with it in every region and its walls are evaluated by these graphs.

## Main results

* `DefectTQFT.RTDefect.exists_isEvaluatedByGraphs`: the agreement and the evaluation.
* `DefectTQFT.RTDefect.exists_isEvaluatedByGraphs_vect`: vector spaces.
-/

open CategoryTheory MonoidalCategory DGGPR TensorCat
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsWallGraph)
open FurtherTheory.UnitColours

noncomputable section

universe v u w

namespace DefectTQFT.RTDefect

attribute [local instance] FrobeniusObj.instTensorUnit

section Rows

open MonObj ComonObj
open scoped Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Morphisms to and from the unit object, inverse to each other where there are isomorphisms, and
the identity for the unit object itself. -/
theorem exists_unit_maps [Preadditive C] :
    ∃ (t : ∀ V : C, V ⟶ 𝟙_ C) (s : ∀ V : C, 𝟙_ C ⟶ V), t (𝟙_ C) = 𝟙 _ ∧
      ∀ V : C, Nonempty (V ≅ 𝟙_ C) → t V ≫ s V = 𝟙 V ∧ s V ≫ t V = 𝟙 (𝟙_ C) := by
  have : ∀ V : C, ∃ p : (V ⟶ 𝟙_ C) × (𝟙_ C ⟶ V), (∀ h : V = 𝟙_ C, p.1 = eqToHom h) ∧
      (Nonempty (V ≅ 𝟙_ C) → p.1 ≫ p.2 = 𝟙 V ∧ p.2 ≫ p.1 = 𝟙 (𝟙_ C)) := fun V => by
    by_cases h : V = 𝟙_ C
    · exact ⟨(eqToHom h, eqToHom h.symm), fun _ => rfl, fun _ => by simp⟩
    by_cases hV : Nonempty (V ≅ 𝟙_ C)
    · obtain ⟨e⟩ := hV
      exact ⟨(e.hom, e.inv), fun h' => absurd h' h, fun _ => by simp⟩
    · exact ⟨0, fun h' => absurd h' h, fun h' => absurd h' hV⟩
  choose p h1 h2 using this
  exact ⟨fun V => (p V).1, fun V => (p V).2, h1 (𝟙_ C) rfl, h2⟩

variable [RightRigidCategory C] {t : ∀ V : C, V ⟶ 𝟙_ C} {s : ∀ V : C, 𝟙_ C ⟶ V}

/-- The rebracketing of a row of two entries is the identity. -/
theorem rowIso_pair (a b : C × Bool) :
    RibbonDiagramB.rowIso (.tensor (.of a) (.of b)) = Iso.refl _ :=
  Iso.ext ((Category.id_comp _).trans (id_tensorHom_id _ _))

/-- The product of the unit algebra respects the morphisms to the unit object. -/
theorem isUnital_mul (ht : t (𝟙_ C) = 𝟙 _) :
    IsUnital t s ([(𝟙_ C, true), (𝟙_ C, true)], [(𝟙_ C, true)], Arrow.mk μ[𝟙_ C]) := by
  refine ⟨.tensor (.of (𝟙_ C, true)) (.of (𝟙_ C, true)), .of (𝟙_ C, true), μ[𝟙_ C], ?_, ?_⟩
  · refine congrArg (fun f => ([(𝟙_ C, true), (𝟙_ C, true)], [(𝟙_ C, true)], Arrow.mk f)) ?_
    rw [rowIso_pair]
    exact (Category.id_comp _).trans (Category.comp_id _)
  · change μ[𝟙_ C] ≫ t (𝟙_ C) = (t (𝟙_ C) ⊗ₘ t (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom
    simp [ht, mul_def]

/-- The coproduct of the unit algebra respects the morphisms to the unit object. -/
theorem isUnital_comul (ht : t (𝟙_ C) = 𝟙 _) :
    IsUnital t s ([(𝟙_ C, true)], [(𝟙_ C, true), (𝟙_ C, true)], Arrow.mk Δ[𝟙_ C]) := by
  refine ⟨.of (𝟙_ C, true), .tensor (.of (𝟙_ C, true)) (.of (𝟙_ C, true)), Δ[𝟙_ C], ?_, ?_⟩
  · refine congrArg (fun f => ([(𝟙_ C, true)], [(𝟙_ C, true), (𝟙_ C, true)], Arrow.mk f)) ?_
    rw [rowIso_pair]
    exact (Category.id_comp _).trans (Category.comp_id _)
  · change Δ[𝟙_ C] ≫ (t (𝟙_ C) ⊗ₘ t (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = t (𝟙_ C)
    simp [ht]

/-- **The graphs of the unit algebra on walls** have colours and coupons that respect the morphisms
to the unit object. -/
theorem isUnitalGraph_of_isWallGraph (ht : t (𝟙_ C) = 𝟙 _) {S S' : DecoratedSurface C}
    {W : BordismB S.surface S'.surface} (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    {F : BordismB.ClosedOrientedManifold 2} {Φ : F.carrier × ℝ → W.carrier}
    {T : TriangulationB F.carrier} (hT : TriangulationB.IsOfClass (𝓡 2) 1 T)
    {G : CobordismGraph (S := S) (S' := S') W}
    (hG : IsWallGraph (𝟙_ C) W.orientation Φ T G.figure) : IsUnitalGraph t s G := by
  obtain ⟨hΦ, square, core, hdr, h1, h2⟩ := hG
  refine ⟨fun z hz => ?_, fun c => ?_⟩
  · obtain ⟨i, j, -, -, s, -, a, -, b, -, c, rfl⟩ := h1.subset hz
    exact ⟨Iso.refl _⟩
  · obtain ⟨N, hN1, hN2, hN⟩ :=
      FieldTheoryResults.RTDefect.exists_graph_of_drawing hT hS hS' hΦ hdr (𝟙_ C)
    have hf : G.figure.map id = N.figure :=
      (BordismFigure.map_id_eq _).trans (Prod.ext (h1.trans hN1.symm) (h2.trans hN2.symm))
    obtain ⟨c', harr, hlegs⟩ := G.exists_coupon_of_map N Function.injective_id
      (fun _ _ => mdifferentiableAt_id)
      ((Set.sep_eq_self_iff_mem_true.2 fun z _ => ⟨z.1, rfl⟩).trans (congrArg Prod.fst hf).symm)
      (congrArg Prod.snd hf).subset c
    rw [show G.diagram.couponRow c = N.diagram.couponRow c' from
      Prod.ext (hlegs false) (Prod.ext (hlegs true) harr)]
    obtain h | h := hN c'
    exacts [h ▸ isUnital_comul ht, h ▸ isUnital_mul ht]

end Rows

variable {k : Type v} [Field k] [CharZero k] {C : Type w} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : DefectData.{u} 3}

/-- **Walls evaluated by graphs**: for a category with one simple object the trivial defect theory
agrees in every region with the Reshetikhin–Turaev theory, and there the graphs of the unit algebra
evaluate its walls. -/
theorem exists_isEvaluatedByGraphs (Z : RTTheory k θ 1)
    (hC : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) (r : D.Label 3) :
    ∃ η : BulkIdentification (unitTheory k D) Z r, ∀ (x : D.Label 2) (hx : LeadsBetween x r r),
      IsEvaluatedByGraphs η (𝟙_ C) ⟨x, hx⟩ := by
  obtain ⟨e, he, hμ, hε⟩ := exists_lines Z hC
  obtain ⟨t, s, ht, hts⟩ := exists_unit_maps (C := C)
  have hcast : ∀ {S T : DecoratedSurface C} (hS : S.marks = ∅) (hST : S = T),
      (e S hS).hom ≫ eqToHom (congrArg Z.obj hST) = (e T (hST ▸ hS)).hom := by
    rintro S _ hS rfl
    exact Category.comp_id _
  refine ⟨⟨fun S _ => e (S.plain C) rfl, fun _ _ M _ => ⟨⟨CobordismGraph.void rfl rfl _,
      CobordismGraph.figure_void rfl rfl _⟩, fun G hG => ?_⟩, fun _ _ _ _ eU => ?_,
        fun _ _ eU => ?_⟩,
    fun x hx => ⟨⟨Z.isModular.1.2.1, isDeltaSeparableSymmetric_tensorUnit _⟩,
      fun S T hS hT M hM F Φ hΦ T' hT' => ⟨?_, fun G hG => ?_⟩⟩⟩
  · exact (Category.id_comp _).trans
      (he (S := DefectSurface.plain C _) (T := DefectSurface.plain C _) rfl rfl
        ⟨M.toBordismB, G, M.weight⟩ hG).symm
  · exact (congrArg ((λ_ _).hom ≫ ·) (hcast (S := DefectSurface.plain C _) rfl eU)).trans
      (hμ (S := DefectSurface.plain C _) (T := DefectSurface.plain C _) rfl rfl).symm
  · exact (congrArg (_ ≫ ·) (hcast rfl eU)).trans
      ((Category.id_comp _).trans (congrArg Iso.hom hε))
  · obtain ⟨square, core, hdr⟩ := FieldTheoryResults.RTDefect.exists_isDualGraphDrawing hT'
    exact FieldTheoryResults.RTDefect.exists_isWallGraph hT' rfl rfl hΦ.1 hdr _
  · exact (Category.id_comp _).trans (hom_comp_map_of_isUnitalGraph Z hC hts he
      (S := S.plain C) (T := T.plain C) rfl rfl ⟨M.toBordismB, G, M.weight⟩
        (isUnitalGraph_of_isWallGraph ht rfl rfl hT' hG)).symm

/-- The case of vector spaces. -/
theorem exists_isEvaluatedByGraphs_vect
    (Z : RTTheory k (Iso.refl (𝟭 (FGModuleCat.{v} k))) 1) (r : D.Label 3) :
    ∃ η : BulkIdentification (unitTheory k D) Z r, ∀ (x : D.Label 2) (hx : LeadsBetween x r r),
      IsEvaluatedByGraphs η (𝟙_ (FGModuleCat.{v} k)) ⟨x, hx⟩ :=
  exists_isEvaluatedByGraphs Z (fun X _ => fgModuleCat_simple_iso X) r

end DefectTQFT.RTDefect

end
