import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.Kernel
import Canon.Lemmas.InfinityCat.SpanDiagram.RestrictionValues

/-!
# One correspondence under the map of infinity-categories

Along an edge of correspondences the map of infinity-categories is, up to the equivalences at
vertices, the functor of the forward leg followed by any right adjoint of that of the backward
leg: pulling back and pushing forward.

## Main results

* `InfinityCat.spanDiagramsOver.exists_spanFunctor_pushPull`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent

noncomputable section

namespace InfinityCat

namespace SpanShape

/-- The interval of both ends of an edge. -/
abbrev span : SpanShape.{u} 1 :=
  ⟨0, 1, Fin.zero_le _⟩

/-- The first point lies in it. -/
theorem firstPoint_le_span : (firstPoint : SpanShape.{u} 1) ≤ span :=
  le_iff.2 ⟨le_rfl, Fin.zero_le _⟩

/-- The last point lies in it. -/
theorem point_one_le_span : (point 1 : SpanShape.{u} 1) ≤ span :=
  le_iff.2 ⟨Fin.zero_le _, le_rfl⟩

end SpanShape

namespace spanDiagramsOver

open SpanShape

variable {O : Type (u + 1)} [Category.{u} O] {F : O ⥤ SSet.{u}} {B : Type (u + 1)}
  [Category.{0} B] {P : O ⥤ B}

/-- The source of an edge is the first point of its diagram. -/
theorem src_firstPoint {x y : (spanDiagramsOver F P) _⦋0⦌} (e : Edge x y) :
    x.1.1.1.obj firstPoint = e.edge.1.1.1.obj firstPoint := by
  refine (congrArg (fun z : (spanDiagramsOver F P) _⦋0⦌ => z.1.1.1.obj firstPoint)
    e.src_eq).symm.trans ?_
  exact congrArg e.edge.1.1.1.obj (SpanShape.ext rfl rfl)

/-- The target of an edge is the last point of its diagram. -/
theorem tgt_point {x y : (spanDiagramsOver F P) _⦋0⦌} (e : Edge x y) :
    e.edge.1.1.1.obj (point 1) = y.1.1.1.obj firstPoint := by
  refine Eq.trans ?_ (congrArg (fun z : (spanDiagramsOver F P) _⦋0⦌ => z.1.1.1.obj firstPoint)
    e.tgt_eq)
  exact congrArg e.edge.1.1.1.obj (SpanShape.ext rfl rfl)

/-- Values at the two ends of a map to sections give the composite along the correspondence. -/
theorem areNaturallyEquivalent_of_evaluations {X S A A' T C C' : SSet.{u}} [Quasicategory A]
    [Quasicategory A'] [Quasicategory C] [Quasicategory C'] {w : X ⟶ S} {r : S ⟶ A'}
    {ev : S ⟶ A} {i : A ⟶ A'} {i' : A' ⟶ A} {cx : X ⟶ A'} {q : S ⟶ C'} {z : X ⟶ C'} {V : S ⟶ C}
    {j : C ⟶ C'} {f : A ⟶ T} {g : T ⟶ C} {f' : A' ⟶ T}
    (hs : AreNaturallyEquivalent (w ≫ r) cx) (ht : AreNaturallyEquivalent (w ≫ q) z)
    (hr : r = ev ≫ i) (hq : q = V ≫ j) (hV : AreNaturallyEquivalent V (ev ≫ f ≫ g))
    (hi : i ≫ i' = 𝟙 A) (hf : f' = i' ≫ f) :
    AreNaturallyEquivalent z (cx ≫ f' ≫ g ≫ j) := by
  subst hr hq hf
  refine ht.symm.trans (((hV.comp_right j).comp_left w).trans ?_)
  have h := (hs.comp_right i').comp_right (f ≫ g ≫ j)
  simpa only [Category.assoc, reassoc_of% hi] using h

/-- **An edge pulls back and pushes forward.** -/
theorem exists_spanFunctor_pushPull (hF : ∀ X, Quasicategory (F.obj X))
    {Φ : spanDiagramsOver F P ⟶ CatInfty.{u}}
    (hΦ : NatEquiv (firstVertex (spanDiagramsOver F P) ≫ Φ)
      (diagram (sectionsFunctor F P)
        fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _)) :
    ∃ c : ∀ x : (spanDiagramsOver F P) _⦋0⦌,
        (CatInfty.obj (Φ.app _ x)).obj ⟶ F.obj (x.1.1.1.obj firstPoint),
      (∀ x, IsEquivalence (c x)) ∧
        ∀ {x y : (spanDiagramsOver F P) _⦋0⦌} (e : Edge x y)
          {G : F.obj (e.edge.1.1.1.obj span) ⟶ F.obj (e.edge.1.1.1.obj (point 1))}
          {ε : F.obj (e.edge.1.1.1.obj span) ⊗ Δ[1] ⟶ F.obj (e.edge.1.1.1.obj span)},
          ι₀ ≫ ε = G ≫ F.map (e.edge.1.1.1.map (homOfLE point_one_le_span)) →
          ι₁ ≫ ε = 𝟙 _ →
          (∀ d, IsTerminalArrow (F.map (e.edge.1.1.1.map (homOfLE point_one_le_span)))
            (G.app _ d) (homotopyTrace ε d)) →
          AreNaturallyEquivalent ((CatInfty.functor (e.map Φ)).hom ≫ c y)
            (c x ≫ F.map (eqToHom (src_firstPoint e) ≫
              e.edge.1.1.1.map (homOfLE firstPoint_le_span)) ≫ G ≫
                F.map (eqToHom (tgt_point e))) := by
  obtain ⟨c, hc, he⟩ := exists_spanFunctor_values hF hΦ
  refine ⟨c, hc, fun {x y} e {G ε} h₀ h₁ hε => ?_⟩
  obtain ⟨w, -, hs, ht⟩ := he e
  let D := e.edge.1.1.1
  have := hF (D.obj (point 1))
  have := hF (y.1.1.1.obj firstPoint)
  have := hF (x.1.1.1.obj firstPoint)
  have hsrc : (sectionsFunctor F P).map (toSource e) ≫ evaluation F x.1.1.1 =
      evaluation F D ≫ F.map (eqToHom (src_firstPoint e).symm) := by
    obtain ⟨h, heq⟩ := restrictSections_evaluation (F := F)
      ((CategoryOfElements.map (forget F P)).map (toSource e)).1.unop
      (congrArg Subtype.val ((CategoryOfElements.map (forget F P)).map (toSource e)).2) rfl
    exact heq
  have htgt : (sectionsFunctor F P).map (toTarget e) ≫ evaluation F y.1.1.1 =
      valueAt F D (point 1) ≫ F.map (eqToHom (tgt_point e)) := by
    rw [← valueAt_firstPoint]
    refine (restrictSections_valueAt (F := F) _ _ _).trans ?_
    have key : ∀ (z : SpanShape.{u} 1) (_ : z = point 1) (h : D.obj z = y.1.1.1.obj firstPoint),
        valueAt F D z ≫ F.map (eqToHom h) =
          valueAt F D (point 1) ≫ F.map (eqToHom (tgt_point e)) := by
      rintro _ rfl h
      rfl
    exact key _ (SpanShape.ext rfl rfl) _
  have hpp := areNaturallyEquivalent_pushPull (F := F) (D := D) hF e.edge.1.1.2
    firstPoint_le_span point_one_le_span rfl rfl h₀ h₁ hε
  exact areNaturallyEquivalent_of_evaluations hs ht hsrc htgt hpp
    (by rw [← F.map_comp, eqToHom_trans, eqToHom_refl, F.map_id]) (F.map_comp _ _)

end spanDiagramsOver

end InfinityCat
