import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# The homotopy category of a localisation is the localised category

If a map `L : N B ⟶ C` to a quasicategory exhibits `C` as the localisation of the nerve of a
category at a class `W` of morphisms, the functor from `B` to the homotopy category of `C` that
`L` gives is a localisation functor at `W`.

## Main results

* `CobordismGeneral.Localisation.nonempty_iso_of_vertexIso`: an isomorphism between two maps
  into a nerve in the homotopy category of the simplicial set of maps is an isomorphism between
  their functors on the homotopy category of the source.
* `CobordismGeneral.Localisation.isLocalization_of_isLocalizationAt`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace CobordismGeneral.Localisation

open InfinityCat Truncated in
/-- Isomorphic maps from a simplicial set to a nerve give isomorphic functors on its homotopy
category, the functor of a map being recognised by its values on edges. -/
theorem nonempty_iso_of_vertexIso {X : SSet.{u}} {D : Type u} [Category.{u} D]
    {P R : ((truncation 2).obj X).HomotopyCategory ⥤ D} {p r : X ⟶ nerve D}
    (hP : ∀ {x y : X _⦋0⦌} (e : SSet.Edge x y),
      Arrow.mk (P.map (HomotopyCategory.homMk e.toTruncated)) = Arrow.mk (nerve.homEquiv (e.map p)))
    (hR : ∀ {x y : X _⦋0⦌} (e : SSet.Edge x y),
      Arrow.mk (R.map (HomotopyCategory.homMk e.toTruncated)) = Arrow.mk (nerve.homEquiv (e.map r)))
    (ψ : HomotopyCategory.mk (V := (truncation 2).obj ((ihom X).obj (nerve D))) (diagramVertex p) ≅
      HomotopyCategory.mk (diagramVertex r)) :
    Nonempty (P ≅ R) := by
  have hobj : ∀ {Q : ((truncation 2).obj X).HomotopyCategory ⥤ D} {q : X ⟶ nerve D},
      (∀ {x y : X _⦋0⦌} (e : SSet.Edge x y), Arrow.mk (Q.map
        (HomotopyCategory.homMk e.toTruncated)) = Arrow.mk (nerve.homEquiv (e.map q))) →
      ∀ x : X _⦋0⦌, Q.obj (HomotopyCategory.mk x) =
        (valueFunctor x).obj (HomotopyCategory.mk (diagramVertex q)) := fun h x =>
    (congrArg Comma.left (h (SSet.Edge.id x))).trans
      (congrArg nerveEquiv (evalAt_app_diagramVertex _ x)).symm
  refine ⟨HomotopyCategory.mkNatIso (fun x => eqToIso (hobj hP x) ≪≫
    (valueFunctor x).mapIso ψ ≪≫ eqToIso (hobj hR x).symm) fun x y e => ?_⟩
  exact (comp_eq_comp_of_arrowMk (arrowMk_eqToHom_comp (hobj hP x) (hobj hR x).symm _).symm
    ((arrowMk_edgeNatTrans_app r (SSet.Edge.ofTruncated e)).trans (hR _).symm)
    ((arrowMk_edgeNatTrans_app p (SSet.Edge.ofTruncated e)).trans (hP _).symm)
    (arrowMk_eqToHom_comp (hobj hP y) (hobj hR y).symm _).symm
    ((edgeNatTrans (SSet.Edge.ofTruncated e)).naturality ψ.hom)).symm

variable {B : Type (u + 1)} [Category.{u} B]

open InfinityCat in
/-- Two maps between nerves with naturally isomorphic functors are naturally equivalent. -/
theorem natEquiv_of_functorOfMap_iso {D : Type (u + 1)} [Category.{u + 1} D]
    {P R : nerve B ⟶ nerve D} (θ : functorOfMap P ≅ functorOfMap R) : NatEquiv P R := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_of_natTrans θ.hom
  refine natEquiv_of_areNaturallyEquivalent ⟨H, h₀, h₁, fun k => ?_⟩
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective k
  exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk (θ.hom.app b)) (hH b).symm
    (isInvertibleEdge_edgeMk_of_isIso _)

open InfinityCat Truncated in
/-- If `L : N B ⟶ C` is a localisation at `W`, a functor from `B` to the homotopy category of `C`
that sends each morphism to the class of its image under `L` is a localisation at `W`. -/
theorem isLocalization_of_isLocalizationAt (W : MorphismProperty B) {C : SSet.{u + 1}}
    [Quasicategory C] (L : nerve B ⟶ C)
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows B 1).hom) L)
    (G : B ⥤ ((truncation 2).obj C).HomotopyCategory)
    (hG : ∀ {a b : B} (f : a ⟶ b), Arrow.mk (G.map f) =
      Arrow.mk (HomotopyCategory.homMk ((nerve.edgeMk f).map L).toTruncated)) :
    G.IsLocalization W := by
  obtain ⟨η, hη, hmap, hinv⟩ := exists_functor_homotopyCategory hL
  obtain rfl : G = functorOfMap (L ≫ η) :=
    Arrow.functor_ext fun a b f => (hG f).trans (hmap f).symm
  obtain ⟨F, ⟨ψ⟩⟩ := exists_extension_of_isLocalizationAt hL W.Q
    (fun _ _ _ hf => Localization.inverts W.Q W _ hf)
  let Φ := CategoryTheory.Localization.Construction.lift _ hinv
  have hΦ : W.Q ⋙ Φ = functorOfMap (L ≫ η) :=
    CategoryTheory.Localization.Construction.fac _ hinv
  let Ψ : ((truncation 2).obj C).HomotopyCategory ⥤ W.Localization :=
    HomotopyCategory.lift (fun v => nerveEquiv (F.app (op ⦋0⦌) v))
      (fun e => nerve.homEquiv ((SSet.Edge.ofTruncated e).map F))
      (fun v => (congrArg nerve.homEquiv (SSet.Edge.map_id (X := C) v F)).trans
        (nerve.homEquiv_id _))
      (fun h => nerve.homEquiv_comp ((SSet.Edge.CompStruct.ofTruncated h).map F))
  have hΨ : ∀ {x y : C _⦋0⦌} (e : SSet.Edge x y),
      Arrow.mk (Ψ.map (HomotopyCategory.homMk e.toTruncated)) =
        Arrow.mk (nerve.homEquiv (e.map F)) :=
    fun e => congrArg Arrow.mk (HomotopyCategory.lift_map_homMk _ _ _ _ e.toTruncated)
  -- Going to the homotopy category and back is the identity.
  have hGΨ : functorOfMap (L ≫ η) ⋙ Ψ = functorOfMap (L ≫ F) :=
    Arrow.functor_ext fun a b f => (congrArg Ψ.mapArrow.obj (hmap f)).trans
      ((hΨ _).trans (arrowMk_homEquiv_eq_of_edge_eq (((nerve.edgeMk f).map L).map F)
        ((nerve.edgeMk f).map (L ≫ F)) rfl))
  let : CategoryTheory.Localization.Lifting W.Q W (W.Q ⋙ Φ ⋙ Ψ) (Φ ⋙ Ψ) := ⟨Iso.refl _⟩
  let : CategoryTheory.Localization.Lifting W.Q W W.Q (𝟭 W.Localization) :=
    ⟨Functor.rightUnitor _⟩
  let i₁ : Φ ⋙ Ψ ≅ 𝟭 W.Localization :=
    CategoryTheory.Localization.liftNatIso W.Q W (W.Q ⋙ Φ ⋙ Ψ) W.Q _ _
      ((Functor.associator _ _ _).symm ≪≫ eqToIso ((congrArg (· ⋙ Ψ) hΦ).trans hGΨ) ≪≫ ψ)
  -- The other composite and the identity extend isomorphic functors along `L`.
  let K : C ⟶ nerve ((truncation 2).obj C).HomotopyCategory := F ≫ nerveMap Φ
  obtain ⟨⟨κ⟩, -⟩ := exists_iso_functorOfMap_comp_nerveMap (L ≫ F) Φ
  let θ : functorOfMap (L ≫ K) ≅ functorOfMap (L ≫ η) :=
    eqToIso (congrArg functorOfMap (Category.assoc L F (nerveMap Φ)).symm) ≪≫ κ ≪≫
      Functor.isoWhiskerRight ψ Φ ≪≫ eqToIso hΦ
  obtain ⟨hfull, hfaith, -⟩ := hL.2 (nerve ((truncation 2).obj C).HomotopyCategory) inferInstance
  let V := (hoFunctor.map ((pre L).app (nerve ((truncation 2).obj C).HomotopyCategory))).toFunctor
  have : V.Full := hfull
  have : V.Faithful := hfaith
  have hk : ∀ P : C ⟶ nerve ((truncation 2).obj C).HomotopyCategory,
      V.obj (HomotopyCategory.mk (diagramVertex P)) =
        HomotopyCategory.mk (V := (truncation 2).obj ((ihom (nerve B)).obj
          (nerve ((truncation 2).obj C).HomotopyCategory))) (diagramVertex (L ≫ P)) :=
    fun P => congrArg (HomotopyCategory.mk (V := (truncation 2).obj ((ihom (nerve B)).obj
      (nerve ((truncation 2).obj C).HomotopyCategory)))) (pre_app_diagramVertex L P)
  obtain ⟨e⟩ := natEquiv_of_functorOfMap_iso θ
  obtain ⟨i₂⟩ : Nonempty (Ψ ⋙ Φ ≅ 𝟭 _) := nonempty_iso_of_vertexIso (p := K) (r := η)
    (fun e => (congrArg Φ.mapArrow.obj (hΨ e)).trans ((arrowMk_map_nerveMap Φ _).symm.trans
      (arrowMk_homEquiv_eq_of_edge_eq ((e.map F).map (nerveMap Φ)) (e.map K) rfl)))
    (fun e => (hη e).symm)
    (V.preimageIso (eqToIso (hk K) ≪≫ e ≪≫ eqToIso (hk η).symm))
  exact Functor.IsLocalization.of_equivalence_target W.Q W _
    (CategoryTheory.Equivalence.mk Φ Ψ i₁.symm i₂) (eqToIso hΦ)

end CobordismGeneral.Localisation

end
