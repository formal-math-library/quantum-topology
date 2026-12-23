import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Slots
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.ClassicalLanglands.Mukai.DerivedAdjunctionModel

/-!
# The homotopy category of a family, in terms of tuples of K-flat complexes

In a family of derived categories of quasi-coherent sheaves the tuples of K-flat complexes map to
the homotopy category, strongly coCartesian morphisms to strongly coCartesian arrows, and over a
scheme and a pointed set the tuples map to the fibre of the homotopy category by a localisation
at the componentwise quasi-isomorphisms.

## Main definitions and results

* `AlgebraicGeometry.Scheme.KFlatTuple.toHo`, `AlgebraicGeometry.Scheme.KFlatTuple.fibreToHo`.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isLocalization_comp_fibreToHo`.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isStronglyCocartesian_toHo`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.RelativeLocalization
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  (L : nerve (KFlatTuple P) ⟶ E) {q : E ⟶ operatorBase P}

/-- The tuples of K-flat complexes in the homotopy category. -/
def KFlatTuple.toHo : KFlatTuple P ⥤ ((truncation 2).obj E).HomotopyCategory :=
  nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)

variable {L}

namespace IsDerivedQCohFamily

variable (h : IsDerivedQCohFamily P L q)
include h

/-- The edge below the image of a morphism of tuples. -/
theorem app_toHo_edge {a b : KFlatTuple P} (φ : a ⟶ b) :
    q.app (op ⦋1⦌) ((nerve.edgeMk φ).map L).edge =
      ComposableArrows.mk₁ ((KFlatTuple.proj.{u} (P := P)).map φ) := by
  refine (congrArg (fun g => (g.app (op ⦋1⦌)) (nerve.edgeMk φ).edge) h.comp_proj).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Over the base, the tuples lie as their schemes and numbers of points. -/
theorem toHo_comp_indexFunctor :
    KFlatTuple.toHo L ⋙ indexFunctor q = KFlatTuple.proj.{u} (P := P) := by
  refine Arrow.functor_ext fun a b φ => ?_
  refine ComposableArrows.arrowEquiv.symm.injective ?_
  refine ((congrArg (fun z => ComposableArrows.arrowEquiv.symm (Arrow.mk z))
    (indexFunctor_map q ((nerve.edgeMk φ).map L))).trans (mk₁_arrowBelow q _)).trans ?_
  exact h.app_toHo_edge φ

/-- A lift among tuples is a lift in the homotopy category. -/
theorem isHomLift_toHo {a b : KFlatTuple P} {i j : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}}
    (g : i ⟶ j) (φ : a ⟶ b) [(KFlatTuple.proj.{u} (P := P)).IsHomLift g φ] :
    (indexFunctor q).IsHomLift g ((KFlatTuple.toHo L).map φ) :=
  have : (KFlatTuple.toHo L ⋙ indexFunctor q).IsHomLift g φ := by
    rw [h.toHo_comp_indexFunctor]
    infer_instance
  isHomLift_map_of_comp (KFlatTuple.toHo L) (indexFunctor q) g φ

/-- Strongly coCartesian morphisms of tuples go to strongly coCartesian arrows. -/
theorem isStronglyCocartesian_toHo {a b : KFlatTuple P}
    {i j : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}} (g : i ⟶ j) (φ : a ⟶ b)
    [(KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian g φ] :
    (indexFunctor q).IsStronglyCocartesian g ((KFlatTuple.toHo L).map φ) := by
  have : Quasicategory E := h.isLocalization.1
  subst_hom_lift (KFlatTuple.proj.{u} (P := P)) g φ
  refine (IsCoCartesianEdge.isStronglyCocartesian_homMk (e := (nerve.edgeMk φ).map L)
    (isCoCartesianEdge_app_mk₁ (fun A _ f => KFlatTuple.exists_isStronglyCocartesian A f)
      KFlatTuple.isStableVertical_verticalQuasiIso h.comp_proj
      ((KFlatTuple.isLocalizationAt_verticalQuasiIso_iff P L).2 h.isLocalization) φ ‹_›) _ ?_)
  exact h.app_toHo_edge φ

/-- The tuples over one object of the base in the fibre of the homotopy category. -/
def fibreToHo (i : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) :
    (KFlatTuple.proj.{u} (P := P)).Fiber i ⥤ (indexFunctor q).Fiber i :=
  Functor.Fiber.inducedFunctor (F := Functor.Fiber.fiberInclusion ⋙ KFlatTuple.toHo L)
    ((congrArg (Functor.Fiber.fiberInclusion ⋙ ·) h.toHo_comp_indexFunctor).trans
      Functor.Fiber.fiberInclusion_comp_eq_const)

/-- The tuples over one object localise to the fibre of the homotopy category. -/
theorem isLocalization_fibreToHo (i : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) :
    (h.fibreToHo i).IsLocalization
      ((KFlatTuple.verticalQuasiIso P).inverseImage Functor.Fiber.fiberInclusion) := by
  have : Quasicategory E := h.isLocalization.1
  have := h.isCoCartesianFibration.1
  have : Quasicategory (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) := quasicategory_fibre q _
  let W := (KFlatTuple.verticalQuasiIso P).inverseImage
    (Functor.Fiber.fiberInclusion (p := KFlatTuple.proj.{u} (P := P)) (S := i))
  let G := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (fibreLift h.comp_proj i))
  have : G.IsLocalization W := isLocalization_nerveToHo_comp
    (isLocalizationAt_fibreLift (fun A _ f => KFlatTuple.exists_isStronglyCocartesian A f)
      KFlatTuple.isStableVertical_verticalQuasiIso h.comp_proj
      ((KFlatTuple.isLocalizationAt_verticalQuasiIso_iff P L).2 h.isLocalization) i)
  let F : ((truncation 2).obj (fibre q (nerveEquiv.symm i) : SSet.{u + 1})).HomotopyCategory ⥤
    (indexFunctor q).Fiber i := fibreToFiber q (nerveEquiv.symm i)
  have : F.IsEquivalence := isEquivalence_fibreToFiber q (nerveEquiv.symm i)
  refine Functor.IsLocalization.of_equivalence_target G W (h.fibreToHo i) F.asEquivalence
    (NatIso.ofComponents (fun a => Iso.refl _) fun {a b} φ => Functor.Fiber.hom_ext
      ((Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)))
  refine congrArg (fun z : Edge _ _ => HomotopyCategory.homMk z.toTruncated) (Edge.ext ?_)
  refine (congrArg (fun g => (g.app (op ⦋1⦌)) (nerve.edgeMk φ).edge)
    (fibreLift_ι h.comp_proj i)).trans (congrArg (L.app _) ?_)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An equivalence onto the tuples over one object, followed by the map to the fibre of the
homotopy category, is a localisation. -/
theorem isLocalization_comp_fibreToHo {C : Type (u + 1)} [Category.{u} C]
    (i : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})
    (F : C ⥤ (KFlatTuple.proj.{u} (P := P)).Fiber i) [F.IsEquivalence] (W : MorphismProperty C)
    (hF : ∀ ⦃K K' : C⦄ (φ : K ⟶ K'), W φ ↔ KFlatTuple.verticalQuasiIso P (F.map φ).1) :
    (F ⋙ h.fibreToHo i).IsLocalization W := by
  have := h.isLocalization_fibreToHo i
  have hW := KFlatTuple.isStableVertical_verticalQuasiIso (P := P)
  have hiso : ∀ {a b : (KFlatTuple.proj.{u} (P := P)).Fiber i} (f : a ⟶ b) [IsIso f],
      KFlatTuple.verticalQuasiIso P f.1 := fun {a b} f hf => by
    have : IsIso f.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map f))
    refine hW.iso f.1 ?_
    obtain ⟨a, ha⟩ := a
    have := f.2
    exact ha.symm ▸ this
  let W' := (KFlatTuple.verticalQuasiIso P).inverseImage
    (Functor.Fiber.fiberInclusion (p := KFlatTuple.proj.{u} (P := P)) (S := i))
  let e := F.asEquivalence
  refine Functor.IsLocalization.of_equivalence_source (h.fibreToHo i) W' (F ⋙ h.fibreToHo i) W
    e.symm (fun a b f hf => ⟨_, _, e.inverse.map f, (hF _).2 ?_, ⟨Iso.refl _⟩⟩)
    (fun K K' φ hφ => Localization.inverts (h.fibreToHo i) W' _ ((hF φ).1 hφ))
    (Functor.isoWhiskerRight e.counitIso (h.fibreToHo i))
  rw [show F.map (e.inverse.map f) = e.counit.app a ≫ f ≫ e.counitInv.app b from
    e.fun_inv_map a b f]
  exact hW.comp _ _ (hiso (e.counit.app a)) (hW.comp f.1 _ hf (hiso (e.counitInv.app b)))

end IsDerivedQCohFamily

end AlgebraicGeometry.Scheme
