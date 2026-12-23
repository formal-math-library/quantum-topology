import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.EquivalenceLifting
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Strict extensions along localisations that are monomorphisms

Let `i : X ⟶ L` be a localisation at a class `S` of edges and a monomorphism, with `L` a
quasicategory. Restriction along `i` is both an isofibration and an equivalence onto the maps that
invert `S`, hence a trivial fibration. So a map out of `X` that inverts `S` extends to `L`, and two
extensions are homotopic relative to `X`.

## Main results

* `CobordismGeneral.Localisation.exists_restriction_rlp`
* `CobordismGeneral.Localisation.exists_strict_extension`
* `CobordismGeneral.Localisation.exists_homotopy_of_comp_eq`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat.LocalizationExistence

open InfinityCat (IsIsofibration)

namespace CobordismGeneral.Localisation

variable {X L E : SSet.{u}} [Quasicategory L] [Quasicategory E] {S : X _⦋1⦌ → Prop} {i : X ⟶ L}
  [Mono i]

/-- Restriction along a localisation that is a monomorphism is a trivial fibration onto the maps
that invert the class. -/
theorem exists_restriction_rlp (hi : IsLocalizationAt S i) :
    ∃ P : (ihom L).obj E ⟶ (InfinityCat.fullSubcomplex ((ihom X).obj E)
        {G | InvertsEdges S (homOfVertex G)} : SSet.{u}),
      P ≫ (InfinityCat.fullSubcomplex _ _).ι = (pre i).app E ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp P := by
  obtain ⟨P, hP, hPe⟩ := InfinityCat.exists_isEquivalence_restriction (E := E) hi
  obtain ⟨-, -, hin, hlift⟩ := InfinityCat.isIsofibration_pre (Y := E) i
  have := hPe.2.1
  refine ⟨P, hP, IsIsofibration.rlp_monomorphisms_of_isCategoricalEquivalence
    ⟨inferInstance, inferInstance, ⟨fun A B j hj => ⟨fun {a b} sq => ?_⟩⟩, fun x y f ⟨I⟩ => ?_⟩
    ((InfinityCat.isEquivalence_iff_isCategoricalEquivalence P).1 hPe)⟩
  · have := hin.mem j hj
    have sq' : CommSq a j ((pre i).app E) (b ≫ (InfinityCat.fullSubcomplex _ _).ι) :=
      ⟨by rw [← hP, ← Category.assoc, sq.w, Category.assoc]⟩
    refine ⟨⟨⟨sq'.lift, sq'.fac_left, ?_⟩⟩⟩
    rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι, Category.assoc, hP]
    exact sq'.fac_right
  · have hx : ∀ (l : SimplexCategoryᵒᵖ) (z : ((ihom L).obj E).obj l),
        (P.app l z).1 = ((pre i).app E).app l z := fun l z => by
      rw [← hP]
      rfl
    obtain ⟨x', e, he, hef⟩ := hlift x y.1
      ((f.map (InfinityCat.fullSubcomplex _ _).ι).ofEq (hx _ x) rfl)
      ⟨(I.map (InfinityCat.fullSubcomplex _ _).ι).ofEq rfl⟩
    exact ⟨x', e, he, Subtype.ext ((hx _ e.edge).trans hef)⟩

/-- A map that inverts the class extends along a localisation that is a monomorphism. -/
theorem exists_strict_extension (hi : IsLocalizationAt S i) (f : X ⟶ E)
    (hf : ∀ e, S e → E.IsInvertibleEdge (f.app _ e)) : ∃ g : L ⟶ E, i ≫ g = f := by
  obtain ⟨P, hP, hPr⟩ := exists_restriction_rlp (E := E) hi
  let v : Δ[0] ⟶ (InfinityCat.fullSubcomplex ((ihom X).obj E)
      {G | InvertsEdges S (homOfVertex G)} : SSet.{u}) :=
    yonedaEquiv.symm ⟨diagramVertex f, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 (by
      rw [Set.mem_ofPred_eq, homOfVertex_diagramVertex_eq]
      exact hf)⟩
  have := hPr ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι P v :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨homOfVertex (yonedaEquiv sq.lift), ?_⟩
  rw [← homOfVertex_pre_app_vertex, ← yonedaEquiv_comp, ← hP, sq.fac_right_assoc]
  exact homOfVertex_diagramVertex_eq f

/-- Two extensions along a localisation that is a monomorphism are homotopic relative to its
source. -/
theorem exists_homotopy_of_comp_eq (hi : IsLocalizationAt S i) {g g' : L ⟶ E}
    (h : i ≫ g = i ≫ g') :
    ∃ H : SSet.Homotopy g g', i ▷ Δ[1] ≫ H.h = fst _ _ ≫ i ≫ g := by
  obtain ⟨P, hP, hPr⟩ := exists_restriction_rlp (E := E) hi
  have := hPr ∂Δ[1].ι (MorphismProperty.monomorphisms.infer_property _)
  have hx : ∀ z : ((ihom L).obj E) _⦋0⦌, (P.app _ z).1 = ((pre i).app E).app _ z := fun z => by
    rw [← hP]
    rfl
  have hv : P.app _ (KanHomotopy.funVertex g') = P.app _ (KanHomotopy.funVertex g) :=
    Subtype.ext (by
      rw [hx, hx]
      exact (pre_app_diagramVertex i g').trans (h ▸ (pre_app_diagramVertex i g).symm))
  have sq : CommSq
      (HigherCat.boundaryOneDesc (KanHomotopy.funVertex g) (KanHomotopy.funVertex g')) ∂Δ[1].ι P
      (SSet.const (P.app _ (KanHomotopy.funVertex g))) := ⟨by
    refine SSet.boundary.hom_ext fun j => ?_
    obtain rfl | rfl : j = 0 ∨ j = 1 := by revert j; decide
    · rw [reassoc_of% HigherCat.boundary_ι_zero_comp_boundaryOneDesc, SSet.const_comp, hv,
        SSet.comp_const, SSet.comp_const]
    · rw [reassoc_of% HigherCat.boundary_ι_one_comp_boundaryOneDesc, SSet.const_comp,
        SSet.comp_const, SSet.comp_const]⟩
  refine ⟨KanHomotopy.homotopyOfFunEdge (Edge.mk (yonedaEquiv sq.lift) ?_ ?_), ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, sq.fac_left,
      HigherCat.boundary_ι_one_comp_boundaryOneDesc, yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι, Category.assoc, sq.fac_left,
      HigherCat.boundary_ι_zero_comp_boundaryOneDesc, yonedaEquiv_const]
  · change i ▷ Δ[1] ≫ uncurry (yonedaEquiv.symm (yonedaEquiv sq.lift)) = _
    have e : (SSet.const (P.app _ (KanHomotopy.funVertex g)) :
        Δ[1] ⟶ (InfinityCat.fullSubcomplex _ _ : SSet.{u})) ≫ (InfinityCat.fullSubcomplex _ _).ι =
        stdSimplex.isTerminalObj₀.from _ ≫ curry (fst X Δ[0] ≫ i ≫ g) := by
      refine (SSet.const_comp _ _).trans ((congrArg SSet.const ((hx _).trans
        (pre_app_diagramVertex i g))).trans ?_)
      rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from _), ← SSet.yonedaEquiv_symm_zero,
        diagramVertex, Equiv.symm_apply_apply]
    rw [Equiv.symm_apply_apply, ← uncurry_pre_app, ← hP, sq.fac_right_assoc, e,
      uncurry_natural_left, uncurry_curry, whiskerLeft_fst_assoc]

end CobordismGeneral.Localisation
