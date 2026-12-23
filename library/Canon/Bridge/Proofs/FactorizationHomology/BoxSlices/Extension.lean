/-
Extensions from families of boxes to families of opens, with a parameter.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.ActiveColimits
import Canon.Bridge.Proofs.InfinityCat.Rectification.LiftedEdges
import Canon.HomologyTheories.Proofs.Parametrised.Extension
import Canon.HomologyTheories.Proofs.Parametrised.Restriction

/-!
# Extensions from boxes with a parameter

Let `L` be a basis of boxes each of which meets at most one flat. A map over finite pointed sets
from families of boxes of `L`, with a parameter, that sends at each parameter the selections of
boxes and the renumberings that keep flats to coCartesian edges extends to families of opens by a
map whose section has colimit cocones at all families. These are small sifted colimits: the slices
have products of disjoint boxes inside the members as final parts, and the localization of these at
the renumberings is sifted.

## Main results

* `FactorizationHomology.invertsBoxes_liftPartialSection`
* `FactorizationHomology.exists_boxExtension`

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TopologicalSpace
open InfinityCat InfinityCat.Rectification HomologyTheories
open Canon (SegalGamma)
open Canon.RelativeExtension
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {L : Set (RnBox n)} {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))}
  {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A morphism of families of boxes as an edge of the part on boxes. -/
def selectionEdge {U W : (BoxTuple.allIn L).FullSubcategory} (f : U ⟶ W) :
    ((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}).fullSubcomplex_o (IsBoxVertex L) :
      SSet.{u + 1}) _⦋1⦌ :=
  ⟨ComposableArrows.mk₁ ((BoxTuple.toOpens.{u + 1} L).map f),
    mk₁_mem_part _ (isBoxVertex_toOpens U) (isBoxVertex_toOpens W)⟩

/-- The partial section of a lift that sends a class of morphisms of boxes to coCartesian edges
inverts it. -/
theorem invertsBoxes_liftPartialSection (hq : IsSymmetricMonoidal q)
    (l : ((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}).fullSubcomplex_o
      (IsBoxVertex L) : SSet.{u + 1}) ⟶ elements q)
    (hl : l ≫ elementsBase q =
      ((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}).fullSubcomplex_o
        (IsBoxVertex L)).ι ≫ OpenFam.proj _) {W : MorphismProperty (BoxTuple n)}
    (hW : ∀ ⦃U U' : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ U'), W f.hom →
      IsCoCartesianEdge q ((l ≫ elementsToTotal q).app _ (selectionEdge f))) :
    InvertsBoxes (q := q) (liftPartialSection (OpenFam.proj _) l hl) W :=
  fun _ _ f hf _ k ↦ isEquivalenceEdge_liftPartialSection_val l hl hq _ _ (hW f hf) k

variable (hq : IsGood q) (hL : IsBoxBasis L) (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯)

include hq hL honce

/-- A partial section that inverts selections and the renumberings that keep flats has, on the slice
over every family of opens, a colimit cocone kept by all maps of finite pointed sets. -/
theorem exists_isColimitCylinder_boxSlice
    (Φ : PartialSection (nerveProj (openFamIndex (ULift.{u + 1} (Fin n → ℝ))))
      (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {m} σ ↦
        σ ∈ ((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}).fullSubcomplex_o
          (IsBoxVertex L)).obj m)
    (hΦ : InvertsBoxes Φ BoxTuple.IsSelection) (hΦ' : InvertsBoxes Φ (BoxTuple.keepsFlats S 𝒯))
    (x : OpenFam (ULift.{u + 1} (Fin n → ℝ))) :
    ∃ (k : (slice (IsBoxVertex L) (ComposableArrows.mk₀ x :
          (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) _⦋0⦌) : SSet.{u + 1}) ⊗
          Δ[1] ⟶ (FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj ((openFamIndex _).obj x))
      (z : ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj ((openFamIndex _).obj x)) _⦋0⦌),
      SSet.ι₀ ≫ k = sliceDiagram (nerveProj (openFamIndex _)) Φ (ComposableArrows.mk₀ x) (𝟙 _) ∧
        SSet.ι₁ ≫ k = SSet.const z ∧
        ∀ (c : SegalGamma) (h : (openFamIndex _).obj x ⟶ c),
          SSet.IsColimitCylinder (k ≫ (FinPtd.ofSegal.{u + 1} ⋙ straighten q).map h)
            (((FinPtd.ofSegal.{u + 1} ⋙ straighten q).map h).app _ z) := by
  have hqc : ∀ c, SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj c) :=
    (symmetricMonoidal hq.isSymmetricMonoidal).isQuasicategory
  let cs := commaToSlice (BoxTuple.toOpens.{u + 1} L) x (IsBoxVertex L) isBoxVertex_toOpens
  have : IsIso cs := isIso_commaToSlice (BoxTuple.toOpens.{u + 1} L) x (IsBoxVertex L)
    isBoxVertex_toOpens BoxTuple.injective_toOpens_obj fun _ hv ↦ hv
  obtain ⟨k', z, h₀, h₁, hk'⟩ := exists_isColimitCylinder_activeDiagram x Φ hq hL honce hΦ hΦ'
  let dd := sliceDiagram (nerveProj (openFamIndex _)) Φ (P := IsBoxVertex L)
    (ComposableArrows.mk₀ x) (𝟙 ((openFamIndex _).obj x))
  obtain ⟨k, hk₀, hk₁, hk⟩ := SSet.exists_cylinder_extension_final (ActiveBoxes.toComma L x)
    (fun l ↦ ActiveBoxes.isWeakEquivalence_structuredArrow_toComma l) (cs ≫ dd) (k' := k') (z := z)
    (h₀.trans ((congrArg (SSet.uliftFunctor.map (nerveMap (ActiveBoxes.toComma L x)) ≫ ·)
      (commaToSlice_sliceDiagram (BoxTuple.toOpens.{u + 1} L) x (IsBoxVertex L) isBoxVertex_toOpens
        (openFamIndex _) Φ (𝟙 _))).trans rfl).symm) h₁
  refine ⟨inv cs ▷ Δ[1] ≫ k, z, ?_, ?_, fun c h ↦ ?_⟩
  · exact ((SSet.ι₀_comp_assoc _ _).trans (congrArg (inv cs ≫ ·) hk₀)).trans
      (IsIso.inv_hom_id_assoc cs dd)
  · exact ((SSet.ι₁_comp_assoc _ _).trans (congrArg (inv cs ≫ ·) hk₁)).trans (SSet.comp_const _ _)
  · refine (congrArg (fun k' ↦ SSet.IsColimitCylinder k' _) (Category.assoc _ _ _)).mpr
      ((isColimitCylinder_precomp_isIso_iff (inv cs)).2 ?_)
    exact hk _ (hk' c h)

/-- The same for the partial section of a lift on a part of families of boxes. -/
theorem exists_isColimitCylinder_boxSlice_lift
    {π : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ NFin.{u + 1}}
    (hπ : π = OpenFam.proj _)
    (l : ((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}).fullSubcomplex_o
      (IsBoxVertex L) : SSet.{u + 1}) ⟶ elements q)
    (hl : l ≫ elementsBase q =
      ((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}).fullSubcomplex_o
        (IsBoxVertex L)).ι ≫ π)
    (hsel : ∀ ⦃U W : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ W), BoxTuple.IsSelection f.hom →
      IsCoCartesianEdge q ((l ≫ elementsToTotal q).app _ (selectionEdge f)))
    (hre : ∀ ⦃U W : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ W), BoxTuple.keepsFlats S 𝒯 f.hom →
      IsCoCartesianEdge q ((l ≫ elementsToTotal q).app _ (selectionEdge f)))
    (v : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (k : (slice (IsBoxVertex L) v : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (straighten q).obj (FinPtd.ofSegal.obj (vertexObj (π ≫ toSegalNerve) v)))
      (z : ((straighten q).obj (FinPtd.ofSegal.obj (vertexObj (π ≫ toSegalNerve) v))) _⦋0⦌),
      SSet.ι₀ ≫ k = sliceDiagram _ (liftPartialSection π l hl) v (𝟙 _) ∧
        SSet.ι₁ ≫ k = SSet.const z ∧
        ∀ (c : SegalGamma) (h : vertexObj (π ≫ toSegalNerve) v ⟶ c),
          SSet.IsColimitCylinder (k ≫ (straighten q).map (FinPtd.ofSegal.map h))
            (((straighten q).map (FinPtd.ofSegal.map h)).app _ z) := by
  subst hπ
  obtain ⟨x, rfl⟩ : ∃ x, v = ComposableArrows.mk₀ x := ⟨v.obj 0, ComposableArrows.ext₀ rfl⟩
  exact exists_isColimitCylinder_boxSlice hq hL honce (liftPartialSection (OpenFam.proj _) l hl)
    (invertsBoxes_liftPartialSection hq.isSymmetricMonoidal l hl hsel)
    (invertsBoxes_liftPartialSection hq.isSymmetricMonoidal l hl hre) x

/-- **A map on families of boxes with a parameter extends to families of opens with colimit
cocones at all of them**, if at each parameter it sends selections and the renumberings that keep
flats to coCartesian edges. -/
theorem exists_boxExtension {C : SSet.{u + 1}} [SSet.Quasicategory C]
    (g₀ : (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ C).fullSubcomplex_o
      (prodVertices (IsBoxVertex L) C) : SSet.{u + 1}) ⟶ V)
    (hg₀ : g₀ ≫ q = (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗
      C).fullSubcomplex_o (prodVertices (IsBoxVertex L) C)).ι ≫ fst _ C ≫ OpenFam.proj _)
    (hsel : ∀ (c : C _⦋0⦌) ⦃U W : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ W),
      BoxTuple.IsSelection f.hom → IsCoCartesianEdge q ((partMap (atVertex c)
        (prodVertices_atVertex (P := IsBoxVertex L) c) ≫ g₀).app _ (selectionEdge f)))
    (hre : ∀ (c : C _⦋0⦌) ⦃U W : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ W),
      BoxTuple.keepsFlats S 𝒯 f.hom → IsCoCartesianEdge q ((partMap (atVertex c)
        (prodVertices_atVertex (P := IsBoxVertex L) c) ≫ g₀).app _ (selectionEdge f))) :
    ∃ (l : (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ C).fullSubcomplex_o
        (prodVertices (IsBoxVertex L) C) : SSet.{u + 1}) ⟶ elements q)
      (hl : l ≫ elementsBase q = (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗
        C).fullSubcomplex_o (prodVertices (IsBoxVertex L) C)).ι ≫ fst _ C ≫ OpenFam.proj _)
      (Φ : PartialSection ((fst _ C ≫ OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) ≫ toSegalNerve)
        (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ ↦ True)
      (g : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ C ⟶ elements q)
      (hg : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
        fst _ C ≫ OpenFam.proj _),
      (∀ (a : SegalGamma) {m : SimplexCategoryᵒᵖ}
        (y : (Canon.RelativeExtension.over
          ((fst _ C ≫ OpenFam.proj _) ≫ toSegalNerve) a : SSet.{u + 1}).obj m)
        (h : under y ∈ (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗
          C).fullSubcomplex_o (prodVertices (IsBoxVertex L) C)).obj m),
          Φ.val a y trivial = (liftPartialSection (fst _ C ≫ OpenFam.proj _) l hl).val a y h) ∧
      (∀ z, ¬ prodVertices (IsBoxVertex L) C z → ∀ (a : SegalGamma)
        (h : vertexObj ((fst _ C ≫ OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) ≫ toSegalNerve) z ⟶ a),
        SSet.IsColimitCylinder (sliceCocone _ (P := prodVertices (IsBoxVertex L) C) Φ z h)
          (vertexValue _ Φ z h)) ∧
      AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
        (g ≫ elementsToRelativeNerve q) (mapOfSection Φ) ∧
      (g ≫ elementsToTotal q) ≫ q = fst _ C ≫ OpenFam.proj _ ∧
      (∀ z, HasSectionColimit (prodVertices (IsBoxVertex L) C) g hg z) ∧
      AreNaturallyEquivalentOver q ((((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) :
        SSet.{u + 1}) ⊗ C).fullSubcomplex_o (prodVertices (IsBoxVertex L) C)).ι ≫
          g ≫ elementsToTotal q) g₀ ∧
      AreNaturallyEquivalentOver q (l ≫ elementsToTotal q) g₀ := by
  have hqm := hq.isSymmetricMonoidal
  have hc := hqm.isCoCartesianFibration
  have hin := hc.1
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  have hqc : ∀ i, SSet.Quasicategory ((straighten q).obj i) := fun _ ↦
    quasicategory_straightenObj hc _
  have := quasicategory_relativeNerve_finPtd (straighten q) hqc
  have := quasicategory_elements (I := FinPtd.{u + 1}) hc
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hgΦ, hgA⟩ := exists_extension_over hqm g₀ hg₀
    fun l hl el ⟨x, c⟩ _ ↦ by
      let j : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⟶ _ := atVertex c
      have : ∀ a, SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj a) :=
        fun _ ↦ hqc _
      let hP := prodVertices_atVertex (P := IsBoxVertex L) c
      obtain ⟨k, z, hk₀, hk₁, hk⟩ := exists_isColimitCylinder_boxSlice_lift hq hL honce
        (atVertex_fst_comp c) (partMap j hP ≫ l) (partMap_comp_base l hl j hP)
        (fun U W f hf ↦ by
          rw [Category.assoc, el]
          exact hsel c f hf)
        (fun U W f hf ↦ by
          rw [Category.assoc, el]
          exact hre c f hf) x
      have : Mono j := SplitMono.mono ⟨fst _ C, lift_fst _ _⟩
      have := mono_sliceRestrict j hP x
      have hs := rightAnodyne_sliceRestrict_atVertex (P := IsBoxVertex L) c x
      obtain ⟨K, hK₀, hK₁, hK⟩ := SSet.exists_cylinder_extension_rightAnodyne
        (sliceRestrict j hP x) hs
        (sliceDiagram _ (liftPartialSection _ l hl) (j.app _ x) (𝟙 _))
        (hk₀.trans (sliceRestrict_sliceDiagram l hl j hP x (𝟙 _)).symm) hk₁
      have key : ∀ w, w = j.app _ x → ∃ k z, SSet.ι₀ ≫ k =
            sliceDiagram _ (liftPartialSection _ l hl) w (𝟙 _) ∧
          ∀ (a : SegalGamma) (h : vertexObj _ w ⟶ a),
            SSet.IsColimitCylinder (k ≫ (straighten q).map (FinPtd.ofSegal.map h))
              (((straighten q).map (FinPtd.ofSegal.map h)).app _ z) := by
        rintro _ rfl
        refine ⟨K, z, hK₀, fun a h ↦ (SSet.IsColimitCylinder.precomp_iff_rightAnodyne ?_
          (sliceRestrict j hP x) hs).1 ?_⟩
        · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hK₁)).trans
            (SSet.const_comp _ _)
        · exact (congrArg (fun f ↦ SSet.IsColimitCylinder f _) ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) hK))).mpr (hk a h)
      exact key _ (lift_id_const_app_vertex x c).symm
  have hgb : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      fst _ C ≫ OpenFam.proj _ := by
    rw [Category.assoc, elementsToRelativeNerve_base (I := FinPtd.{u + 1}) (p := q)]
    exact (congrArg (g ≫ ·) (elementsToTotal_comp (I := FinPtd.{u + 1}) (p := q))).symm.trans
      ((Category.assoc _ _ _).symm.trans hgq)
  exact ⟨l, hl, Φ, g, hgb, hΦ, hΦc, hgΦ, hgq, hasSectionColimit_of_extension hqm Φ hΦc hgb hgΦ,
    hgA, (AreNaturallyEquivalentOver.symm_of_nerve
      (areNaturallyEquivalentOver_restrict_extension hqm hl Φ hΦ hgΦ)).trans_of_nerve hgA⟩

end FactorizationHomology

end
