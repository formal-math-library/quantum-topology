import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.MapExtension
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ArrowFamilies
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ConstantFamilies
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Kan
import Canon.Lemmas.FusionFieldTheory.FixedPoints.MapFibration
import Canon.Lemmas.HigherFusion.Ribbon.BraidedSpace

/-!
# The source and target of functors form a Kan fibration

A map between families of calculi over a horn extends to the whole simplex.  So the source and the
target of functors of rigid braided monoidal (∞,1)-categories form a Kan fibration, also for the
homotopy fixed points of the rotations: the functors between two of them are the strict fibre.

## Main definition

* `Supplements.ends X`: the source and the target of the arrows of a simplicial space.

## Main results

* `Supplements.exists_hornExtension`: maps of families of calculi extend from a horn.
* `Supplements.fibration_ends_braidedSpace`, `Supplements.fibration_ends_fixedPointSpace`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherFusion HomotopicalAlgebra
open FusionFieldTheory (mapFixedPoints fibration_mapFixedPoints)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace Supplements

/-- **Maps of families of calculi extend from a horn.** -/
theorem exists_hornExtension {n : ℕ} (i : Fin (n + 2))
    {F F' : (solidFramings ⦋n + 1⦌).Elements ⥤ SSet.{0}}
    (hF : IsCalculusFamily F) (hF' : IsCalculusFamily F')
    (α : CategoryOfElements.map (facetFramings {i}ᶜ).ι ⋙ F ⟶
      CategoryOfElements.map (facetFramings {i}ᶜ).ι ⋙ F') :
    ∃ γ : F ⟶ F', Functor.whiskerLeft (CategoryOfElements.map (facetFramings {i}ᶜ).ι) γ = α := by
  refine exists_extension_of_contractible bijective_framingOperator (bijective_hornSimplex i)
    (isWeakEquivalence_toUnit_operatorSSet _) (isWeakEquivalence_toUnit_horn i) (fun J x => ?_)
      hF.1 hF'.1 hF.2.1 hF'.2.1 α
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨⟨(x.1, OrderHom.const _ i), ⟨j, hj, fun ⟨_, h⟩ => hj h.symm⟩⟩,
    Prod.ext rfl (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))⟩

/-- The source and the target of the arrows of a simplicial space. -/
abbrev ends (X : SimplicialObject SSet.{1}) : X _⦋1⦌ ⟶ X _⦋0⦌ ⊗ X _⦋0⦌ :=
  lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

variable {p : SimplexCategory}

/-- A functor between families of calculi, as a diagram of arrows. -/
abbrev functorDiagram (s : (nerve (CalculusFunctors p)) _⦋1⦌) :
    (solidFramings p).Elements ⥤ Arrow SSet.{0} :=
  arrowFunctor (ComposableArrows.hom s).hom

/-- The functor between families that a diagram of arrows gives. -/
def ofFunctorDiagram (G : (solidFramings p).Elements ⥤ Arrow SSet.{0})
    (h : IsCalculusFamily (G ⋙ Arrow.leftFunc)) (h' : IsCalculusFamily (G ⋙ Arrow.rightFunc)) :
    (nerve (CalculusFunctors p)) _⦋1⦌ :=
  ComposableArrows.mk₁ (ObjectProperty.homMk (Functor.whiskerLeft G Arrow.leftToRight) :
    (⟨_, h⟩ : CalculusFunctors p) ⟶ ⟨_, h'⟩)

/-- Functors between families are determined by their diagrams of arrows. -/
theorem functorDiagram_injective : Function.Injective (functorDiagram (p := p)) := by
  intro s s' h
  have key (s : (nerve (CalculusFunctors p)) _⦋1⦌) : ofFunctorDiagram (functorDiagram s)
      (ComposableArrows.left s).property (ComposableArrows.right s).property = s := by
    obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective s
    rfl
  rw [← key s, ← key s']
  congr 1

/-- **The source and target of functors form a Kan fibration.** -/
theorem fibration_ends_braidedSpace : Fibration (ends braidedSpace) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {f g} sq => ?_⟩
  let s {p : SimplexCategory} (b : p ⟶ ⦋n + 1⦌) (hb : IsInFacets {i}ᶜ b.toOrderHom) :
      (nerve (CalculusFunctors p)) _⦋1⦌ :=
    f.app (op p) ⟨SSet.stdSimplex.objEquiv.symm b, (mem_horn_iff_isInFacets _).2 hb⟩
  let m : (braidedSpace _⦋0⦌ ⊗ braidedSpace _⦋0⦌ : SSet.{1}) _⦋n + 1⦌ := SSet.yonedaEquiv g
  let M : CalculusFunctors ⦋n + 1⦌ := ComposableArrows.left m.1
  let M' : CalculusFunctors ⦋n + 1⦌ := ComposableArrows.left m.2
  have hm {p : SimplexCategory} (b : p ⟶ ⦋n + 1⦌) :
      (braidedSpace _⦋0⦌ ⊗ braidedSpace _⦋0⦌ : SSet.{1}).map b.op m =
        g.app (op p) (SSet.stdSimplex.objEquiv.symm b) :=
    congrArg (fun t : Δ[n + 1] ⟶ braidedSpace _⦋0⦌ ⊗ braidedSpace _⦋0⦌ =>
      t.app (op p) (SSet.stdSimplex.objEquiv.symm b)) (SSet.yonedaEquiv.symm_apply_apply g)
  have hs {p : SimplexCategory} (b : p ⟶ ⦋n + 1⦌) (hb : IsInFacets {i}ᶜ b.toOrderHom) :
      (ends braidedSpace).app (op p) (s b hb) =
        (braidedSpace _⦋0⦌ ⊗ braidedSpace _⦋0⦌ : SSet.{1}).map b.op m :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op p))
      ⟨SSet.stdSimplex.objEquiv.symm b, (mem_horn_iff_isInFacets _).2 hb⟩).trans (hm b).symm
  have hM {p : SimplexCategory} (b : p ⟶ ⦋n + 1⦌) (hb : IsInFacets {i}ᶜ b.toOrderHom) :
      ComposableArrows.left (s b hb) =
        (CalculusFunctors.restrict _ (keepsVertices_map b)).obj M :=
    congrArg (fun z => ComposableArrows.left (C := CalculusFunctors p) z.1) (hs b hb)
  have hM' {p : SimplexCategory} (b : p ⟶ ⦋n + 1⦌) (hb : IsInFacets {i}ᶜ b.toOrderHom) :
      ComposableArrows.right (s b hb) =
        (CalculusFunctors.restrict _ (keepsVertices_map b)).obj M' :=
    congrArg (fun z => ComposableArrows.left (C := CalculusFunctors p) z.2) (hs b hb)
  obtain ⟨G, hG⟩ := exists_facetDiagram (J := {i}ᶜ) (fun b hb => functorDiagram (s b hb)) (by
    intro p q θ b hb
    have h := NatTrans.naturality_apply f θ.op
      ⟨SSet.stdSimplex.objEquiv.symm b, (mem_horn_iff_isInFacets _).2 hb⟩
    exact congrArg (functorDiagram (p := p)) h)
  have hGL : CategoryOfElements.map (facetFramings {i}ᶜ).ι ⋙ M.obj = G ⋙ Arrow.leftFunc :=
    ext_facetDiagram fun {p} b hb => Eq.symm <|
      (congrArg (· ⋙ Arrow.leftFunc) (hG b hb)).trans
        (congrArg ObjectProperty.FullSubcategory.obj (hM b hb))
  have hGR : G ⋙ Arrow.rightFunc = CategoryOfElements.map (facetFramings {i}ᶜ).ι ⋙ M'.obj :=
    ext_facetDiagram fun {p} b hb => (congrArg (· ⋙ Arrow.rightFunc) (hG b hb)).trans
      (congrArg ObjectProperty.FullSubcategory.obj (hM' b hb))
  obtain ⟨γ, hγ⟩ := exists_hornExtension i M.property M'.property
    (eqToHom hGL ≫ Functor.whiskerLeft G Arrow.leftToRight ≫ eqToHom hGR)
  let t : (nerve (CalculusFunctors ⦋n + 1⦌)) _⦋1⦌ :=
    ComposableArrows.mk₁ (ObjectProperty.homMk γ : M ⟶ M')
  refine ⟨⟨⟨(SSet.yonedaEquiv (X := braidedSpace _⦋1⦌)).symm t, ?_, ?_⟩⟩⟩
  · refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun ⟨b, hb⟩ => ?_
    obtain ⟨b, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective b
    refine functorDiagram_injective (p := k.unop) ?_
    refine Eq.trans ?_ (hG b ((mem_horn_iff_isInFacets _).1 hb))
    have h := (congrArg arrowFunctor hγ).trans (arrowFunctor_eq hGL hGR _)
    exact congrArg (CategoryOfElements.map (facetFramings.over b
      ((mem_horn_iff_isInFacets _).1 hb)) ⋙ ·) h
  · refine (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 ?_)
    exact Prod.ext (ComposableArrows.ext₀ (C := CalculusFunctors ⦋n + 1⦌) rfl)
      (ComposableArrows.ext₀ (C := CalculusFunctors ⦋n + 1⦌) rfl)

section Product

variable (G X Y : SSet.{1}) [GrpObj G] [ModObj G X] [ModObj G Y]

attribute [local instance] tensorModObj isModHom_fst_tensorModObj isModHom_snd_tensorModObj

/-- The homotopy fixed points of a product are pairs of homotopy fixed points. -/
theorem isIso_lift_mapFixedPoints : IsIso (lift (mapFixedPoints (G := G) (fst X Y))
    (mapFixedPoints (snd X Y))) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((lift (mapFixedPoints (G := G) (fst X Y))
      (mapFixedPoints (snd X Y))).app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun a b h => ?_, fun x => ?_⟩
    · refine Subtype.ext (Functor.functorHom_ext fun c β =>
        ConcreteCategory.hom_ext _ _ fun g => ?_)
      exact Prod.ext (congrArg (fun z => z.1.1.app c β g) h) (congrArg (fun z => z.2.1.app c β g) h)
    · refine ⟨⟨{ app := fun c β => ↾fun g => (x.1.1.app c β g, x.2.1.app c β g)
                 naturality := fun {c d} θ β => ConcreteCategory.hom_ext _ _ fun g => ?_ },
        fun c β g p => ?_⟩, rfl⟩
      · have h₁ := ConcreteCategory.congr_hom (x.1.1.naturality θ β) g
        have h₂ := ConcreteCategory.congr_hom (x.2.1.naturality θ β) g
        exact Prod.ext h₁ h₂
      · exact Prod.ext (x.1.2 c β g p) (x.2.2 c β g p)
  exact NatIso.isIso_of_isIso_app _

variable {X Y} {Z : SSet.{1}} [ModObj G Z]

/-- If a map to a product is a Kan fibration, so is that of homotopy fixed points. -/
theorem fibration_lift_mapFixedPoints (f : Z ⟶ X) (g : Z ⟶ Y) [IsModHom G f] [IsModHom G g]
    [Fibration (lift f g)] :
    Fibration (lift (mapFixedPoints (G := G) f) (mapFixedPoints (G := G) g)) := by
  have : IsModHom G (lift f g) := (isModHom_iff_smulApp G _ _ _).2 fun c a x =>
    Prod.ext ((isModHom_iff_smulApp G _ _ f).1 inferInstance c a x)
      ((isModHom_iff_smulApp G _ _ g).1 inferInstance c a x)
  have := fibration_mapFixedPoints (G := G) (lift f g)
  have := isIso_lift_mapFixedPoints G X Y
  have e : mapFixedPoints (G := G) (lift f g) ≫ lift (mapFixedPoints (G := G) (fst X Y))
      (mapFixedPoints (G := G) (snd X Y)) =
        lift (mapFixedPoints (G := G) f) (mapFixedPoints (G := G) g) := rfl
  rw [← e]
  infer_instance

end Product

/-- The same holds for homotopy fixed points. -/
theorem fibration_ends_fixedPointSpace : Fibration (ends fixedPointSpace) := by
  have := fibration_ends_braidedSpace
  exact fibration_lift_mapFixedPoints rotations
    (braidedSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (braidedSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

end Supplements
