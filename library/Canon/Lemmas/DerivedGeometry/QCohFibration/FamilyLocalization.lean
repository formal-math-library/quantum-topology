import Canon.Lemmas.CategoryTheory.FiberedCategory.FreeSpan
import Canon.Lemmas.DerivedGeometry.FamilyTupleLocalization
import Canon.Lemmas.DerivedGeometry.QCohFibration.FamilyFunctors
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationIsoSource
import Canon.Lemmas.InfinityCat.RelativeLocalization.LargeFibresCriterion
import Canon.Lemmas.InfinityCat.RelativeLocalization.ProductBase
import Canon.Lemmas.InfinityCat.SectionKan.ProductFibration
import Canon.Lemmas.FurtherNotions.NerveFibre

/-!
# Comparisons as localisations of the total category

Let a category `T` over `Cᵒᵖ × Fin_*` have pullbacks and tensor products that keep a class `W` of
maps.  A functor from `T` to the family of the categories `QCoh (G c)` is the localisation at `W`
exactly when it keeps pullbacks and tensor products and is a localisation over each `c`.

## Main results

* `DerivedGeometry.QCohFibration.isLocalization_iff`
* `DerivedGeometry.QCohFibration.isFamilyComparison_iff_isLocalization`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.Monadicity InfinityCat.RelativeNerve InfinityCat.RelativeLocalization

noncomputable section

namespace DerivedGeometry.QCohFibration

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
  {T : Type (u + 1)} [Category.{u} T] {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {G : C ⥤ Prestack k}

variable (C) in
/-- The chains of `Cᵒᵖ`, from the universe of the simplicial sets. -/
def ofAsSmall : nerve (AsSmall.{u + 1} Cᵒᵖ) ⟶ (nerve Cᵒᵖ : SSet.{u + 1}) where
  app _ := ↾fun t => (t ⋙ AsSmall.down : ComposableArrows Cᵒᵖ _)
  naturality _ _ _ := rfl

instance : IsIso (ofAsSmall C) :=
  ⟨toAsSmall C, rfl, rfl⟩

/-- An isomorphism of positions is an invertible edge of pointed finite sets. -/
theorem isInvertibleEdge_operatorToNFin {A B : T} (ψ : A ⟶ B) [IsIso (pr.map ψ).2] :
    NFin.IsInvertibleEdge ((operatorToNFin pr).app (op ⦋1⦌) (ComposableArrows.mk₁ ψ)) := by
  rw [show (operatorToNFin pr).app (op ⦋1⦌) (ComposableArrows.mk₁ ψ) =
    ComposableArrows.mk₁ (pr.map ψ).2 from ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm]
  exact isInvertibleEdge_nerve_mk₁ (pr.map ψ).2

variable (G) in
/-- The projection of the family of the categories `QCoh (G c)` to `Cᵒᵖ`. -/
abbrev base : total G ⟶ (nerve Cᵒᵖ : SSet.{u + 1}) :=
  Export.relativeNerve.proj (diagram G) ≫ ofAsSmall C

/-- Quasi-coherent sheaves and their tuples form a quasicategory. -/
theorem quasicategory_QCohTensor (Y : Prestack k) :
    Quasicategory (QCohTensor Y : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have := (isSymmetricMonoidal_qcohProj
    (isCoCartesianFamily_moduleFamilyProj k) Y).isCoCartesianFibration.1
  exact quasicategory_of_innerFibration (qcohProj Y)

variable (G) in
/-- It is a coCartesian fibration. -/
theorem isCoCartesianFibration_base : IsCoCartesianFibration (base G) :=
  isCoCartesianFibration_proj_comp (fun _ => quasicategory_QCohTensor _) _

variable {L : nerve T ⟶ total G}

/-- A functor over `Cᵒᵖ × Fin_*` lies over `Cᵒᵖ`. -/
theorem comp_base (hL : L ≫ proj G = lift (smallBase pr) (operatorToNFin pr)) :
    L ≫ base G = operatorToBase pr :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ofAsSmall C) (comp_relativeNerve_proj hL))

/-- A functor is a localisation over `c` exactly when its restriction to the fibre is. -/
theorem isLocalization_iff_fibreLift (hL : L ≫ base G = nerveMap
      (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1})) (c : C)
    {l : (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}
    (hl : (operatorFibre pr c).ι ≫ L = l ≫ inclusion G c) (W : MorphismProperty T) :
    InfinityCat.IsLocalization l {e | W (show ComposableArrows T 1 from e.1).hom} ↔
      IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion))
        (fibreLift hL (op c)) := by
  obtain ⟨e, he⟩ := FurtherNotions.NerveFibre.exists_iso_fibre
    (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}) (op c)
  let v : (QCohTensor (G.obj c) : SSet.{u + 1}) ≅
      (InfinityCat.fibre (base G) (nerveEquiv.symm (op c)) : SSet.{u + 1}) :=
    fibreValueIso (diagram G) (ofAsSmall C) (AsSmall.up.{u, u + 1, u + 1}.obj (op c))
  have hv : v.hom ≫ (InfinityCat.fibre _ _).ι = inclusion G c := rfl
  have hF : fibreLift hL (op c) = e.hom ≫ l ≫ v.hom := by
    refine (cancel_mono (InfinityCat.fibre _ _).ι).1 ((fibreLift_ι hL (op c)).trans ?_)
    refine ((congrArg (· ≫ L) he).symm.trans (Category.assoc _ _ _)).trans
      ((congrArg (e.hom ≫ ·) hl).trans ?_)
    exact (Category.assoc _ _ _).symm
  have hW : ∀ x, e.hom.app (op ⦋1⦌) x ∈ {e : (operatorFibre pr c : SSet.{u + 1}) _⦋1⦌ |
      W (show ComposableArrows T 1 from e.1).hom} ↔
        nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion) x := fun x =>
    iff_of_eq (congrArg (fun φ : nerve _ ⟶ nerve T =>
      W (show ComposableArrows T 1 from φ.app (op ⦋1⦌) x).hom) he)
  have := quasicategory_QCohTensor (G.obj c)
  have := quasicategory_of_iso e
  have := quasicategory_of_iso v
  rw [hF]
  refine ⟨fun h => ?_, fun h => isLocalization_of_isLocalizationAt_mem ?_⟩
  · exact isLocalizationAt_iso_comp e hW (isLocalizationAt_comp_of_isEquivalence
      (isLocalizationAt_mem_of_isLocalization h) (isEquivalence_of_isIso v.hom))
  · have h' := isLocalizationAt_iso_comp (S := (· ∈ {e : (operatorFibre pr c : SSet.{u + 1}) _⦋1⦌ |
      W (show ComposableArrows T 1 from e.1).hom})) e.symm (fun x => ?_)
        (isLocalizationAt_comp_of_isEquivalence h (isEquivalence_of_isIso v.inv))
    · simpa using h'
    · refine (hW _).symm.trans (iff_of_eq (congrArg _ ?_))
      exact Iso.inv_hom_id_app_apply e (op ⦋1⦌) x

/-- **A functor that keeps coCartesian maps is a localisation exactly when it is one over each
object of `C`.** -/
theorem isLocalization_iff_forall
    {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}
    (hL : L ≫ proj G = lift (smallBase pr) (operatorToNFin pr))
    (hc : ∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
      IsCoCartesianEdge (proj G) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    (hΛ : ∀ c, (operatorFibre pr c).ι ≫ L = Λ c ≫ inclusion G c)
    (hp : ∀ (A : T) {c : Cᵒᵖ} (f : (pr.obj A).1 ⟶ c), ∃ (B : T) (ψ : A ⟶ B),
      pr.IsStronglyCocartesian ((f, 𝟙 _) : pr.obj A ⟶ (c, (pr.obj A).2)) ψ)
    {W : MorphismProperty T} (hW : IsStableVertical (pr ⋙ CategoryTheory.Prod.fst _ _) W) :
    InfinityCat.IsLocalization L {e | W (show ComposableArrows T 1 from e).hom} ↔
      ∀ c, InfinityCat.IsLocalization (Λ c) {e | W (show ComposableArrows T 1 from e.1).hom} := by
  have hq := isCoCartesianFibration_base G
  have := hq.1
  have : Quasicategory (total G) := quasicategory_of_innerFibration (base G)
  have key := isLocalizationAt_iff_large_fibres (Λ := L) (fun A c f => ?_) hW hq (comp_base hL)
  · refine Iff.trans ⟨isLocalizationAt_mem_of_isLocalization,
      isLocalization_of_isLocalizationAt_mem⟩ (key.trans ⟨fun h c => ?_, fun h c => ?_⟩)
    · exact (isLocalization_iff_fibreLift (comp_base hL) c (hΛ _) W).2 (h (op c))
    · exact (isLocalization_iff_fibreLift (comp_base hL) c.unop (hΛ _) W).1 (h _)
  · obtain ⟨B, ψ, hψ⟩ := hp A f
    have : IsIso ((f, 𝟙 _) : pr.obj A ⟶ (c, (pr.obj A).2)).2 := inferInstanceAs (IsIso (𝟙 _))
    obtain ⟨h₁, h₂⟩ := isStronglyCocartesian_comp_fst hψ
    refine ⟨B, ψ, h₁, isCoCartesianEdge_comp_iso _ ?_⟩
    refine IsCoCartesianEdge.comp_of_app (q := fst _ _ ≫ 𝟙 _)
      (hc ψ (CategoryTheory.isStronglyCocartesian_map_self pr _ ψ hψ)) ?_
    refine SectionKan.isCoCartesianEdge_fst_comp (fun n σ τ w _ => ⟨τ, ?_, Category.comp_id _⟩) ?_
    · exact w.symm.trans (Category.comp_id _)
    · have h' : L ≫ proj G ≫ snd _ _ = operatorToNFin pr :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hL).trans (lift_snd _ _))
      exact (congrArg (fun φ : nerve T ⟶ NFin => NFin.IsInvertibleEdge (φ.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ψ))) h').mpr (isInvertibleEdge_operatorToNFin ψ)

/-- **Comparisons are localisations of the total category.** -/
theorem isFamilyComparison_iff_isLocalization
    {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}
    (h : IsFamilyOver pr G Φ Λ)
    (hL : L ≫ proj G = lift (smallBase pr) (operatorToNFin pr))
    (hc : ∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
      IsCoCartesianEdge (proj G) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    (hΛ : ∀ c, (operatorFibre pr c).ι ≫ L = Λ c ≫ inclusion G c)
    (hp : ∀ (A : T) {c : Cᵒᵖ} (f : (pr.obj A).1 ⟶ c), ∃ (B : T) (ψ : A ⟶ B),
      pr.IsStronglyCocartesian ((f, 𝟙 _) : pr.obj A ⟶ (c, (pr.obj A).2)) ψ)
    {W : MorphismProperty T} (hW : IsStableVertical (pr ⋙ CategoryTheory.Prod.fst _ _) W) :
    IsFamilyComparison pr G W Φ Λ ↔
      InfinityCat.IsLocalization L {e | W (show ComposableArrows T 1 from e).hom} :=
  Iff.trans ⟨fun h' => h'.isLocalization, fun h' => ⟨h, h'⟩⟩
    (isLocalization_iff_forall hL hc hΛ hp hW).symm

/-- Chains of pairs are pairs of chains. -/
theorem lift_toPairs (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) :
    lift (smallBase pr) (operatorToNFin pr) ≫ toPairs C = nerveMap pr :=
  rfl

instance : IsIso (toPairs C) :=
  ⟨lift (smallBase (𝟭 _)) (operatorToNFin (𝟭 _)), rfl, lift_toPairs (𝟭 _)⟩

/-- A functor over `Cᵒᵖ × Fin_*` that keeps coCartesian maps is symmetric monoidal over each
object of `C`. -/
theorem isSymMonFunctor_restriction
    {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}
    (hL : L ≫ proj G ≫ toPairs C = nerveMap pr)
    (hΛ : ∀ c, (operatorFibre pr c).ι ≫ L = Λ c ≫ inclusion G c)
    (hp : ∀ (A : T) {i : Cᵒᵖ × FinPtd.{u + 1}} (f : pr.obj A ⟶ i), ∃ (B : T) (ψ : A ⟶ B),
      pr.IsStronglyCocartesian f ψ)
    (hc : ∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
      IsCoCartesianEdge (proj G ≫ toPairs C) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) (c : C) :
    IsSymMonFunctor ((operatorFibre pr c).ι ≫ operatorToNFin pr) (qcohProj (G.obj c)) (Λ c) := by
  have hL' : L ≫ proj G = lift (smallBase pr) (operatorToNFin pr) :=
    (cancel_mono (toPairs C)).1 ((Category.assoc _ _ _).trans (hL.trans (lift_toPairs pr).symm))
  have h := (isFamilyOver_familyOf hL' hΛ fun f hf => IsCoCartesianEdge.of_isPullback (t := 𝟙 _)
    (g := toPairs C) (IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩)
      (hc f hf)).isSymMonFunctor hp (c := c)
  let e := nerveFamilyFibreIso pr c
  have he : IsPullback e.hom (operatorProj (familyFibreIndex pr c))
      ((operatorFibre pr c).ι ≫ operatorToNFin pr) (𝟙 _) := IsPullback.of_horiz_isIso ⟨rfl⟩
  refine ⟨(cancel_epi e.hom).1 ?_, fun x hx => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans h.1
  · exact h.2 (e.inv.app _ x) (IsCoCartesianEdge.of_isPullback he hx)

/-- **A functor over `Cᵒᵖ × Fin_*` is a localisation exactly when it keeps coCartesian maps and is
one over each object of `C`.** -/
theorem isLocalization_iff {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}
    (hL : L ≫ proj G ≫ toPairs C = nerveMap pr)
    (hΛ : ∀ c, (operatorFibre pr c).ι ≫ L = Λ c ≫ inclusion G c)
    (hp : ∀ (A : T) {i : Cᵒᵖ × FinPtd.{u + 1}} (f : pr.obj A ⟶ i), ∃ (B : T) (ψ : A ⟶ B),
      pr.IsStronglyCocartesian f ψ)
    {V W : MorphismProperty T} [W.RespectsIso]
    (hW : ∀ ⦃A B : T⦄ (f : A ⟶ B), W f → IsIso (pr.map f)) (hV : IsStableVertical pr V)
    (hVW : ∀ ⦃A B : T⦄ (f : A ⟶ B), V f ↔ pr.IsHomLift (𝟙 (pr.obj A)) f ∧ W f) :
    InfinityCat.IsLocalization L {e | W (show ComposableArrows T 1 from e).hom} ↔
      (∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
        IsCoCartesianEdge (proj G ≫ toPairs C) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) ∧
      ∀ c, InfinityCat.IsLocalization (Λ c) {e | W (show ComposableArrows T 1 from e.1).hom} := by
  have hL' : L ≫ proj G = lift (smallBase pr) (operatorToNFin pr) :=
    (cancel_mono (toPairs C)).1 ((Category.assoc _ _ _).trans (hL.trans (lift_toPairs pr).symm))
  have hb := isCoCartesianFibration_base G
  have := hb.1
  have : Quasicategory (total G) := quasicategory_of_innerFibration (base G)
  let p₁ : T ⥤ Cᵒᵖ := pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}
  have hp₁ : ∀ (A : T) {c : Cᵒᵖ} (f : (pr.obj A).1 ⟶ c), ∃ (B : T) (ψ : A ⟶ B),
      pr.IsStronglyCocartesian ((f, 𝟙 _) : pr.obj A ⟶ (c, (pr.obj A).2)) ψ := fun A c f => hp A _
  have hV' : V = fun A _ f => pr.IsHomLift (𝟙 (pr.obj A)) f ∧ W f := by
    ext A B f
    exact hVW f
  have e₁ : InfinityCat.IsLocalization L {e | W (show ComposableArrows T 1 from e).hom} ↔
      InfinityCat.IsLocalization L
        {e | fstVertical pr W (show ComposableArrows T 1 from e).hom} := by
    have := isLocalizationAt_vertical_iff.{u, u + 1} (p := p₁) (W := W) (fun A c f => ?_)
      (fun A B f hf => ?_) L
    · exact ⟨fun h => isLocalization_of_isLocalizationAt_mem (this.2
          (isLocalizationAt_mem_of_isLocalization h)),
        fun h => isLocalization_of_isLocalizationAt_mem (this.1
          (isLocalizationAt_mem_of_isLocalization h))⟩
    · obtain ⟨B, ψ, hψ⟩ := hp₁ A f
      have : IsIso ((f, 𝟙 _) : pr.obj A ⟶ (c, (pr.obj A).2)).2 := inferInstanceAs (IsIso (𝟙 _))
      exact ⟨B, ψ, (isStronglyCocartesian_comp_fst hψ).1⟩
    · have := hW f hf
      exact (CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}).map_isIso (pr.map f)
  have e₂ (c : C) : {e : (operatorFibre pr c : SSet.{u + 1}) _⦋1⦌ |
      fstVertical pr W (show ComposableArrows T 1 from e.1).hom} =
        {e | W (show ComposableArrows T 1 from e.1).hom} := by
    refine Set.ext fun e => and_iff_right ?_
    let f := (show ComposableArrows (FamilyFibre pr c) 1 from
      (nerveFamilyFibreIso pr c).inv.app _ e).hom
    have hf : p₁.IsHomLift (𝟙 (op c)) f.1 := f.2
    have ha : p₁.obj _ = op c := IsHomLift.domain_eq p₁ (𝟙 (op c)) f.1
    exact ha.symm ▸ hf
  have key (h : ∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
      IsCoCartesianEdge (proj G ≫ toPairs C) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :=
    isLocalization_iff_forall hL' (fun f hf => IsCoCartesianEdge.of_isPullback (t := 𝟙 _)
      (g := toPairs C) (IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩) (h f hf)) hΛ hp₁
        (isStableVertical_comp_fst hp hW hV hVW)
  simp only [e₂] at key
  refine ⟨fun h => ?_, fun h => e₁.2 ((key h.1).2 h.2)⟩
  have hc : ∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
      IsCoCartesianEdge (proj G ≫ toPairs C) (L.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
    intro A B f hf
    refine isCoCartesianEdge_app_mk₁ hp hV hL ?_ f hf
    rw [hV']
    exact (isLocalizationAt_vertical_iff.{u, u + 1} hp hW L).2
      (isLocalizationAt_mem_of_isLocalization h)
  exact ⟨hc, (key hc).1 (e₁.1 h)⟩

end DerivedGeometry.QCohFibration

end
