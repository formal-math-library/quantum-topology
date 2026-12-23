import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Extension
import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.LocalConstancy
import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Multiplicative
import Canon.HomologyTheories.Proofs.Parametrised.ExtensionComparison

/-!
# Extensions from boxes are factorization algebras

An extension from families of boxes of a basis with a parameter has, at every parameter and every
family of opens, colimit cocones over all maps of finite pointed sets. If the map on boxes sends
selections, and the renumberings that keep the flats which the boxes meet, to coCartesian edges, the
extension is at every parameter a factorization algebra that inverts the inclusions of opens which
are weak equivalences of levels of chains of disjoint boxes.

See more: Lurie, *Higher algebra*, 5.4.5.

## Main results

* `FactorizationHomology.isColimitCylinder_sliceCocone_atVertex`
* `FactorizationHomology.isFactorizationAlgebra_boxExtension`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TopologicalSpace
open InfinityCat InfinityCat.Rectification HomologyTheories
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {L : Set (RnBox n)}

section Cocones

variable {K V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} (hq : IsSymmetricMonoidal q)
  (Φ : PartialSection ((fst _ K ≫ OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) ≫ toSegalNerve)
    (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {_} _ ↦ True)
  (hΦc : ∀ z, ¬ prodVertices (IsBoxVertex L) K z → ∀ (a : SegalGamma)
    (h : vertexObj ((fst _ K ≫ OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) ≫ toSegalNerve) z ⟶ a),
    SSet.IsColimitCylinder (sliceCocone _ (P := prodVertices (IsBoxVertex L) K) Φ z h)
      (vertexValue _ Φ z h))
  (g : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K ⟶ elements q)
  (hg : (g ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
    fst _ K ≫ OpenFam.proj _)
  (hgΦ : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
    (g ≫ elementsToRelativeNerve q) (mapOfSection Φ))

include hq hΦc hg hgΦ

/-- The map of an extension from boxes has colimit cocones over all maps of pointed sets at every
vertex. -/
theorem isColimitCylinder_sliceCocone_boxExtension
    (z : ((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K) _⦋0⦌)
    {a : SegalGamma}
    (h : vertexObj ((fst _ K ≫ OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) ≫ toSegalNerve) z ⟶ a) :
    SSet.IsColimitCylinder
      (sliceCocone _ (P := prodVertices (IsBoxVertex L) K) (sectionOfMap _ hg) z h)
      (vertexValue _ (sectionOfMap _ hg) z h) := by
  have hF : ∀ i, SSet.Quasicategory ((straighten q).obj i) := fun _ ↦
    quasicategory_straightenObj hq.isCoCartesianFibration _
  refine (isColimitCylinder_sliceCocone_iff_of_areNaturallyEquivalentOver hF hg
    (mapOfSection_base Φ) hgΦ z h).2 ?_
  by_cases hz : prodVertices (IsBoxVertex L) K z
  · have : SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj a) := hF _
    exact isColimitCylinder_sliceCocone_of_prop _ hz h
  refine (congrArg₂ SSet.IsColimitCylinder ?_ ?_).mpr (hΦc z hz a h)
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      sectionOfMap_mapOfSection_val Φ _
  · exact sectionOfMap_mapOfSection_val Φ _

/-- The restriction of an extension from boxes at a parameter has colimit cocones over all maps of
pointed sets at every family of opens. -/
theorem isColimitCylinder_sliceCocone_atVertex (c : K _⦋0⦌)
    (hbc : ((atVertex c ≫ g) ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) =
      OpenFam.proj _) (z : OpenFam (ULift.{u + 1} (Fin n → ℝ))) {a : SegalGamma}
    (h : (openFamIndex _).obj z ⟶ a) :
    SSet.IsColimitCylinder
      (sliceCocone (nerveProj (openFamIndex _)) (P := IsBoxVertex L)
        (openSection (atVertex c ≫ g) hbc) (ComposableArrows.mk₀ z) h)
      (vertexValue (nerveProj (openFamIndex _)) (openSection (atVertex c ≫ g) hbc)
        (ComposableArrows.mk₀ z) h) := by
  let X : SSet.{u + 1} := nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ)))
  let π : X ⟶ NFin.{u + 1} := OpenFam.proj _
  let j : X ⟶ X ⊗ K := atVertex c
  let x : X _⦋0⦌ := ComposableArrows.mk₀ z
  have : ∀ i, SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj i) := fun _ ↦
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have : Mono j := SplitMono.mono ⟨fst X K, lift_fst _ _⟩
  have := mono_sliceRestrict j (P := prodVertices (IsBoxVertex L) K) (P' := IsBoxVertex L)
    (prodVertices_atVertex (P := IsBoxVertex L) c) x
  have hπ : j ≫ fst X K ≫ π = π := atVertex_fst_comp c
  have key : ∀ (π' : X ⟶ NFin.{u + 1}) (_ : π' = j ≫ fst X K ≫ π)
      (hb' : ((j ≫ g) ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π')
      (h' : vertexObj (π' ≫ toSegalNerve) x ⟶ a),
      SSet.IsColimitCylinder
        (sliceCocone (π' ≫ toSegalNerve) (P := IsBoxVertex L) (sectionOfMap _ hb') x h')
        (vertexValue (π' ≫ toSegalNerve) (sectionOfMap _ hb') x h') := by
    rintro _ rfl hb' h'
    refine (congrArg₂ SSet.IsColimitCylinder
      (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_) ?_).mpr
      ((isColimitCylinder_sliceCocone_restrictSection_iff (p := (fst X K ≫ π) ≫ toSegalNerve)
        (F := FinPtd.ofSegal.{u + 1} ⋙ straighten q) j
        (prodVertices_atVertex (P := IsBoxVertex L) c) (sectionOfMap _ hg) x h'
        (rightAnodyne_sliceRestrict_atVertex c x)).2
          (isColimitCylinder_sliceCocone_boxExtension hq Φ hΦc g hg hgΦ _ _))
    · exact restrictSection_sectionOfMap_val j _ hg
        ((Category.assoc j _ _).trans (congrArg (j ≫ ·) hg)) _
    · exact restrictSection_sectionOfMap_val j _ hg
        ((Category.assoc j _ _).trans (congrArg (j ≫ ·) hg)) _
  exact key π hπ.symm hbc h

end Cocones

section Algebras

variable {C : SymmetricMonoidalInfinityCategory.{u + 1}} {K : SSet.{u + 1}}
  (g₀ : (((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K).fullSubcomplex_o
    (prodVertices (IsBoxVertex L) K) : SSet.{u + 1}) ⟶ C.total)
  (Φ : PartialSection ((fst _ K ≫ OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) ≫ toSegalNerve)
    (FinPtd.ofSegal.{u + 1} ⋙ straighten C.proj) fun {_} _ ↦ True)
  (hΦc : ∀ z, ¬ prodVertices (IsBoxVertex L) K z → ∀ (a : SegalGamma)
    (h : vertexObj ((fst _ K ≫ OpenFam.proj (ULift.{u + 1} (Fin n → ℝ))) ≫ toSegalNerve) z ⟶ a),
    SSet.IsColimitCylinder (sliceCocone _ (P := prodVertices (IsBoxVertex L) K) Φ z h)
      (vertexValue _ Φ z h))
  (g : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K ⟶ elements C.proj)
  (hg : (g ≫ elementsToRelativeNerve C.proj) ≫ relativeNerveBase (straighten C.proj) =
    fst _ K ≫ OpenFam.proj _)
  (hgΦ : AreNaturallyEquivalentOver (relativeNerveBase (straighten C.proj))
    (g ≫ elementsToRelativeNerve C.proj) (mapOfSection Φ))
  (hgq : (g ≫ elementsToTotal C.proj) ≫ C.proj = fst _ K ≫ OpenFam.proj _)
  (hgA : AreNaturallyEquivalentOver C.proj ((((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) :
    SSet.{u + 1}) ⊗ K).fullSubcomplex_o (prodVertices (IsBoxVertex L) K)).ι ≫
      g ≫ elementsToTotal C.proj) g₀)

include hgA in
/-- What the map on boxes sends to coCartesian edges at a parameter, its extension does too. -/
theorem isCoCartesianEdge_boxExtension (c : K _⦋0⦌) {U W : (BoxTuple.allIn L).FullSubcategory}
    (f : U ⟶ W)
    (hf : IsCoCartesianEdge C.proj ((partMap (atVertex c)
      (prodVertices_atVertex (P := IsBoxVertex L) c) ≫ g₀).app _ (selectionEdge f))) :
    IsCoCartesianEdge C.proj (((atVertex c ≫ g) ≫ elementsToTotal C.proj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((BoxTuple.toOpens.{u + 1} L).map f))) := by
  have hin : SSet.InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory C.total :=
    SSet.quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  exact (AreNaturallyEquivalentOver.symm_of_nerve hgA).isCoCartesianEdge hin hf

include hg in
theorem boxExtension_base (c : K _⦋0⦌) :
    ((atVertex c ≫ g) ≫ elementsToRelativeNerve C.proj) ≫ relativeNerveBase (straighten C.proj) =
      OpenFam.proj _ := by
  refine Eq.trans ?_ (atVertex_fst_comp c)
  exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (atVertex c ≫ ·) hg))

include hgq in
theorem boxExtension_proj (c : K _⦋0⦌) :
    ((atVertex c ≫ g) ≫ elementsToTotal C.proj) ≫ C.proj = OpenFam.proj _ := by
  refine Eq.trans ?_ (atVertex_fst_comp c)
  exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (atVertex c ≫ ·) hgq))

variable (c : K _⦋0⦌)
  (hsel : ∀ ⦃U W : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ W), BoxTuple.IsSelection f.hom →
    IsCoCartesianEdge C.proj ((partMap (atVertex c)
      (prodVertices_atVertex (P := IsBoxVertex L) c) ≫ g₀).app _ (selectionEdge f)))

include hΦc hgΦ hgq hgA hg hsel

/-- **Extensions from boxes are maps of ∞-operads**, multiplicative and with colimit cocones on the
disjoint boxes inside all opens, at every parameter at which the map on boxes sends selections to
coCartesian edges. -/
theorem isOperadMap_boxExtension :
    IsOperadMap (OpenFam.proj _) C.proj ((atVertex c ≫ g) ≫ elementsToTotal C.proj) ∧
      (∀ (U : OpenFam (ULift.{u + 1} (Fin n → ℝ)))
        (hU : Pairwise fun a a' ↦ Disjoint (U.mem a : Set (ULift.{u + 1} (Fin n → ℝ))) (U.mem a')),
        IsCoCartesianEdge C.proj (((atVertex c ≫ g) ≫ elementsToTotal C.proj).app _
          (ComposableArrows.mk₁ (U.toUnion hU)))) ∧
      ∀ W, SSet.IsColimitCylinder (boxesInCocone L _ (boxExtension_base g hg c) W)
        (openValue _ (boxExtension_base g hg c) W) := by
  have hb := boxExtension_base g hg c
  have hq := C.isSymmetricMonoidal
  have hbΦ := areNaturallyEquivalentOver_openSection (atVertex c ≫ g) hb hq
  have hc := fun z a h => isColimitCylinder_sliceCocone_atVertex hq Φ hΦc g hg hgΦ c hb z
    (a := a) h
  have hinv : ∀ ⦃U W : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ W),
      BoxTuple.IsSelection f.hom → ∀ (a : SegalGamma)
      (k : (openFamIndex _).obj ((BoxTuple.toOpens.{u + 1} L).obj W) ⟶ a),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((openSection (atVertex c ≫ g) hb).val a
        (mk (nerveProj (openFamIndex _)) (m := op ⦋1⦌)
          (ComposableArrows.mk₁ ((BoxTuple.toOpens.{u + 1} L).map f)) k) trivial)) :=
    fun _ _ f hf _ k ↦ isEquivalenceEdge_val_of_isCoCartesianEdge (p := OpenFam.proj _) hq
      (Φ := sectionOfMap _ hb) hbΦ (isCoCartesianEdge_boxExtension g₀ g hgA c f (hsel f hf)) k
  exact ⟨isOperadMap_of_boxColimits hq _ hc hinv hbΦ (boxExtension_proj g hgq c),
    fun U hU ↦ isCoCartesianEdge_toUnion_of_boxColimits hq _ hc hinv hbΦ U hU,
    fun W ↦ (hasSectionColimit_single_iff L _ hb hq W).1 (hc (OpenFam.single.obj W) _ (𝟙 _))⟩

/-- **Extensions from boxes are factorization algebras** at every parameter at which the map on
boxes also sends the renumberings that keep flats to coCartesian edges. They invert the inclusions
of opens that are weak equivalences of levels. -/
theorem isFactorizationAlgebra_boxExtension {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))}
    (hL : IsBoxBasis L) (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯)
    (hre : ∀ ⦃U W : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ W), BoxTuple.keepsFlats S 𝒯 f.hom →
      IsCoCartesianEdge C.proj ((partMap (atVertex c)
        (prodVertices_atVertex (P := IsBoxVertex L) c) ≫ g₀).app _ (selectionEdge f))) :
    IsFactorizationAlgebra C ((atVertex c ≫ g) ≫ elementsToTotal C.proj) ∧
      ∀ {U W : Opens (Fin n → ℝ)} (h : U ≤ W),
        (∀ k, Canon.IsWeakEquivalence (BoxesInOne.levelMap S 𝒯 L h k)) →
          IsInvertibleEdge (SSet.Edge.mk' (((atVertex c ≫ g) ≫ elementsToTotal C.proj).app _
            (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE
              ((BoxesIn.liftOpens.{u + 1} n).monotone h)))))) := by
  obtain ⟨hop, hm, hcol⟩ := isOperadMap_boxExtension g₀ Φ hΦc g hg hgΦ hgq hgA c hsel
  have hr : IsFlatInvariant L S 𝒯 (atVertex c ≫ g) := fun _ _ f hf ↦
    isCoCartesianEdge_boxExtension g₀ g hgA c f (hre f hf)
  exact ⟨⟨hop, hm, fun U P hP hfin ↦ weissCodescent_of_isColimitCylinder_boxesInCocone _ _
      (boxExtension_proj g hgq c) (fun _ hs ↦ hm _ hs) hr hcol hL honce U P hP hfin⟩,
    fun h hlev => isInvertibleEdge_of_isColimitCylinder_boxesInCocone _ _
      (boxExtension_proj g hgq c) (fun _ hs ↦ hm _ hs) hr hcol h hlev⟩

end Algebras

end FactorizationHomology

end
