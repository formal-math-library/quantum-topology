import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.OfNerveSection
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Span.Extension

/-!
# Sections agreeing on some vertices under a common one

Two sections over a small simplicial set which agree on the simplices with all vertices having a
property, one of which has colimit cocones at the other vertices, receive paths of sections from a
common one. These paths are equivalences at the vertices with the property, the one to the second
section at all vertices, the one to the first at those where it has a colimit cocone. The sections
are the restrictions of the extension along a span to its legs.

## Main definitions

* `Canon.RelativeExtension.legSection`

## Main results

* `Canon.RelativeExtension.exists_commonSource`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst)

universe u

namespace Canon.RelativeExtension

open Span

variable {I : Type} [SmallCategory I] {X₀ : SSet.{0}} {p₀ : X₀ ⟶ nerve I} {F : I ⥤ SSet.{u}}
  {P₀ : (SSet.uliftFunctor.{u, 0}.obj X₀) _⦋0⦌ → Prop}

/-- A cylinder over a small simplicial set on a leg of the span, in the universe of the values. -/
def upLeg (X₀ : SSet.{0}) {b : WalkingSpan} (j : WalkingSpan.zero ⟶ b) :
    SSet.uliftFunctor.{u, 0}.obj (X₀ ⊗ (Δ[1] : SSet.{0})) ⟶
      SSet.uliftFunctor.{u, 0}.obj X₀ ⊗ upSpan.{u} :=
  CartesianMonoidalCategory.lift (SSet.uliftFunctor.{u, 0}.map (fst X₀ (Δ[1] : SSet.{0})))
    (SSet.uliftFunctor.{u, 0}.map
      (CartesianMonoidalCategory.snd X₀ (Δ[1] : SSet.{0}) ≫ SSet.yonedaEquiv.symm (legChain j)))

variable (Ψ : PartialSection (fst (SSet.uliftFunctor.{u, 0}.obj X₀) upSpan.{u} ≫ upMap.{u} p₀) F
  fun {_} _ ↦ True) {b : WalkingSpan} (j : WalkingSpan.zero ⟶ b)

/-- The restriction of a section over the product with the span to a leg. -/
def legSection : NerveSection (fst X₀ (Δ[1] : SSet.{0}) ≫ p₀) F :=
  PartialSection.toNerveSection (p₀ := fst X₀ (Δ[1] : SSet.{0}) ≫ p₀)
    (Ψ.pullTotal (upLeg X₀ j))

/-- The values of a section at equal simplices, each over its last object, agree. -/
theorem val_mk_heq {m : SimplexCategoryᵒᵖ}
    {y z : (SSet.uliftFunctor.{u, 0}.obj X₀ ⊗ upSpan.{u}).obj m} (h : y = z) :
    Ψ.val _ (mk _ y (𝟙 _)) trivial ≍ Ψ.val _ (mk _ z (𝟙 _)) trivial := by
  subst h
  rfl

/-- The simplex of the span product that a simplex of a cylinder goes to on a leg. -/
abbrev legPlace {m : SimplexCategoryᵒᵖ} (x : X₀.obj m) (t : (Δ[1] : SSet.{0}).obj m) :
    (SSet.uliftFunctor.{u, 0}.obj X₀ ⊗ upSpan.{u}).obj m :=
  (⟨x⟩, ⟨(SSet.yonedaEquiv.symm (legChain j)).app m t⟩)

theorem legSection_app {m : SimplexCategoryᵒᵖ} (x : X₀.obj m) (t : (Δ[1] : SSet.{0}).obj m) :
    (legSection Ψ j).app (m := m) (x, t) = Ψ.val _ (mk _ (legPlace j x t) (𝟙 _)) trivial :=
  rfl

theorem legSection_start {b' : WalkingSpan} (j' : WalkingSpan.zero ⟶ b')
    {m : SimplexCategoryᵒᵖ} (x : X₀.obj m) :
    (legSection Ψ j).app (m := m) (x, SSet.stdSimplex.const 1 0 m) =
      (legSection Ψ j').app (m := m) (x, SSet.stdSimplex.const 1 0 m) :=
  eq_of_heq (((heq_of_eq (legSection_app Ψ j x _)).trans
    (val_mk_heq Ψ (y := legPlace j x (SSet.stdSimplex.const 1 0 m))
      (z := legPlace j' x (SSet.stdSimplex.const 1 0 m))
      (Prod.ext rfl (ULift.ext _ _ (spanChain_ext fun _ ↦ rfl))))).trans
    (heq_of_eq (legSection_app Ψ j' x (SSet.stdSimplex.const 1 0 m)).symm))

theorem legSection_end (Φ : PartialSection (upMap.{u} p₀) F fun {_} _ ↦ True)
    (hb : b ≠ WalkingSpan.zero)
    (hval : ∀ {c : I} {m : SimplexCategoryᵒᵖ}
      (y : (over (fst (SSet.uliftFunctor.{u, 0}.obj X₀) upSpan.{u} ≫ upMap.{u} p₀) c :
        SSet.{u}).obj m),
      under y ∈ ((SSet.uliftFunctor.{u, 0}.obj X₀ ⊗ upSpan.{u}).fullSubcomplex_o
        (IsFixed P₀)).obj m →
      (lastPlace (under y) = b ∨ lastPlace (under y) = WalkingSpan.zero) →
        Ψ.val c y trivial = (Φ.pullTotal (fst _ _)).val c y trivial)
    {m : SimplexCategoryᵒᵖ} (x : X₀.obj m) :
    (legSection Ψ j).app (m := m) (x, SSet.stdSimplex.const 1 1 m) = Φ.toNerveSection.app x :=
  hval _ (fun _ ↦ Or.inr hb) (Or.inl rfl)

theorem legSection_vertical (x : X₀ _⦋0⦌)
    (h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Ψ.val _
      (mk _ (m := op ⦋1⦌) (legEdge (⟨x⟩ : (SSet.uliftFunctor.{u, 0}.obj X₀) _⦋0⦌) j) (𝟙 _))
        trivial))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((legSection Ψ j).app (m := op ⦋1⦌)
      (X₀.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  have key : ∀ z, legEdge (⟨x⟩ : (SSet.uliftFunctor.{u, 0}.obj X₀) _⦋0⦌) j = z →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        (Ψ.val _ (mk _ (m := op ⦋1⦌) z (𝟙 _)) trivial)) := by
    rintro _ rfl
    exact h
  rw [legSection_app]
  exact key (legPlace j _ _) (Prod.ext rfl (ULift.ext _ _ (spanChain_ext fun _ ↦ rfl)))

/-- Two sections agreeing at the vertices with a property, the second with colimit cocones at the
others, receive paths of sections from a common one; they are equivalences except possibly at
vertices where the first has no colimit cocone. -/
theorem exists_commonSource [SSet.Quasicategory X₀] [∀ i, SSet.Quasicategory (F.obj i)]
    (Φs Φt : PartialSection (upMap.{u} p₀) F fun {_} _ ↦ True)
    (hagree : ∀ {c : I} {m : SimplexCategoryᵒᵖ} (x : (over (upMap.{u} p₀) c : SSet.{u}).obj m),
      under x ∈ ((SSet.uliftFunctor.{u, 0}.obj X₀).fullSubcomplex_o P₀).obj m →
        Φs.val c x trivial = Φt.val c x trivial)
    (hcol : ∀ x : (SSet.uliftFunctor.{u, 0}.obj X₀) _⦋0⦌, ¬ P₀ x →
      ∀ (c : I) (h : vertexObj (upMap.{u} p₀) x ⟶ c),
        SSet.IsColimitCylinder (sliceCocone (upMap.{u} p₀) (P := P₀) Φt x h)
          (vertexValue (upMap.{u} p₀) Φt x h)) :
    ∃ Es Et : NerveSection (fst X₀ (Δ[1] : SSet.{0}) ≫ p₀) F,
      (∀ {m : SimplexCategoryᵒᵖ} (x : X₀.obj m),
        Es.app (m := m) (x, SSet.stdSimplex.const 1 0 m) =
          Et.app (m := m) (x, SSet.stdSimplex.const 1 0 m)) ∧
      (∀ {m : SimplexCategoryᵒᵖ} (x : X₀.obj m),
        Es.app (m := m) (x, SSet.stdSimplex.const 1 1 m) = Φs.toNerveSection.app x) ∧
      (∀ {m : SimplexCategoryᵒᵖ} (x : X₀.obj m),
        Et.app (m := m) (x, SSet.stdSimplex.const 1 1 m) = Φt.toNerveSection.app x) ∧
      (∀ x : X₀ _⦋0⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Et.app (m := op ⦋1⦌)
        (X₀.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
          SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) ∧
      ∀ x : X₀ _⦋0⦌, (¬ P₀ ⟨x⟩ → SSet.IsColimitCylinder
          (sliceCocone (upMap.{u} p₀) (P := P₀) Φs ⟨x⟩ (𝟙 _))
          (vertexValue (upMap.{u} p₀) Φs ⟨x⟩ (𝟙 _))) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Es.app (m := op ⦋1⦌)
          (X₀.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  have : SSet.Quasicategory (SSet.uliftFunctor.{u, 0}.obj X₀) :=
    SSet.quasicategory_uliftFunctor X₀
  obtain ⟨Ψ, hs, ht, het, hes⟩ := exists_legExtension Φs Φt hagree hcol
  have hl : WalkingSpan.left ≠ WalkingSpan.zero := fun e ↦ nomatch e
  have hr : WalkingSpan.right ≠ WalkingSpan.zero := fun e ↦ nomatch e
  exact ⟨legSection Ψ WalkingSpan.Hom.fst, legSection Ψ WalkingSpan.Hom.snd,
    legSection_start Ψ _ _, legSection_end Ψ _ Φs hl hs,
    legSection_end Ψ _ Φt hr ht, fun x ↦ legSection_vertical Ψ _ x (het ⟨x⟩),
    fun x hx ↦ legSection_vertical Ψ _ x (hes ⟨x⟩ hx)⟩

end Canon.RelativeExtension
