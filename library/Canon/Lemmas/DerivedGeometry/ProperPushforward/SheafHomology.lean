import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSingleHomology
import Canon.Lemmas.InfinityCat.HoProduct

/-!
# Homology of sheaves, as a bifunctor

The values of quasi-coherent sheaves at dg points form a map from the product of the dg points and
the sheaves to the family of single modules.  Followed by homology in one degree this is a
functor of a class of maps of points and a class of maps of sheaves together, so the maps induced
by the two commute.  It turns pullback of sheaves into composition with the map of dg points.

## Main definitions and results

* `DerivedGeometry.Prestack.qcohSingle`: the values as single modules;
* `DerivedGeometry.Prestack.sheafHomologyIn n`: homology in degree `n`, with `sheafHomology` the
  case of degree zero;
* `DerivedGeometry.Prestack.sheafHomology_pullback`: pullback.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The family of modules of quasi-coherent sheaves lies among the single modules. -/
theorem qcohFamily_toNFin (Y : Prestack k) :
    qcohFamily Y ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  have h : qcohFamily Y ≫ moduleFamilyProj k =
      fst _ _ ≫ MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) :=
    MarkedPair.sectionFamily_comp
  have h' := h =≫ snd _ _
  rw [Category.assoc, moduleFamilyProj, lift_snd] at h'
  refine h'.trans ?_
  simp [MarkedPair.baseAt]

/-- The values of quasi-coherent sheaves at dg points, as single modules. -/
def qcohSingle (Y : Prestack k) :
    (dgPoints Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (singleModules k : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (qcohFamily Y) (range_le_fibre _ _ _ (qcohFamily_toNFin Y))

@[reassoc]
theorem qcohSingle_ι (Y : Prestack k) : qcohSingle Y ≫ (singleModules k).ι = qcohFamily Y :=
  SSet.Subcomplex.lift_ι _ _

/-- The values of a pulled back sheaf are those at the images of the points. -/
theorem whiskerLeft_qcohSingle {X Y : Prestack k} (f : X ⟶ Y) :
    (dgPoints X : SSet.{u + 1}) ◁ underlyingPullback f ≫ qcohSingle X =
      dgPointsMap f ▷ (QCoh Y : SSet.{u + 1}) ≫ qcohSingle Y := by
  rw [← cancel_mono (singleModules k).ι, Category.assoc, Category.assoc, qcohSingle_ι,
    qcohSingle_ι, whiskerLeft_underlyingPullback]

/-- Homology in degree `n` of the values of quasi-coherent sheaves at dg points, functorial in
both. -/
def sheafHomologyIn (n : ℤ) (Y : Prestack k) :
    ((SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1})).HomotopyCategory ×
      ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory ⥤ RingModule k :=
  hoPair _ _ ⋙
    mapHomotopyCategory ((SSet.truncation 2).map (qcohSingle Y)) ⋙ singleHomologyIn k n

/-- Homology in degree zero of the values of quasi-coherent sheaves at dg points, functorial in
both. -/
abbrev sheafHomology (Y : Prestack k) :
    ((SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1})).HomotopyCategory ×
      ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory ⥤ RingModule k :=
  sheafHomologyIn 0 Y

variable {n : ℤ}

/-- Homology of pairs of edges is the map on homology of the edge of values. -/
theorem sheafHomology_map_homMk (Y : Prestack k) {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {a b : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (c : SSet.Edge y y') (e : SSet.Edge a b)
    (t : SSet.Edge ((qcohSingle Y).app _ (y, a)) ((qcohSingle Y).app _ (y', b)))
    (ht : (qcohSingle Y).app _ (c.edge, e.edge) = t.edge) :
    (sheafHomologyIn n Y).map (Prod.mkHom (HomotopyCategory.homMk c.toTruncated)
        (HomotopyCategory.homMk e.toTruncated)) =
      SemifreePair.ringHomologyMapIn n (SemifreePair.edgeMap t) := by
  have h₁ : (hoPair (dgPoints Y : SSet.{u + 1}) (QCoh Y : SSet.{u + 1})).map
      (Prod.mkHom (HomotopyCategory.homMk c.toTruncated) (HomotopyCategory.homMk e.toTruncated)) =
        HomotopyCategory.homMk (SSet.Truncated.Edge.tensor c.toTruncated e.toTruncated) :=
    HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_homMk _ _
  have h₂ : (SSet.Truncated.Edge.tensor c.toTruncated e.toTruncated).map
      ((SSet.truncation 2).map (qcohSingle Y)) = t.toTruncated :=
    SSet.Truncated.Edge.ext ht
  have h₃ : (mapHomotopyCategory ((SSet.truncation 2).map (qcohSingle Y))).map
      (HomotopyCategory.homMk (V := (SSet.truncation 2).obj
        ((dgPoints Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1})))
        (SSet.Truncated.Edge.tensor c.toTruncated e.toTruncated)) =
      HomotopyCategory.homMk t.toTruncated :=
    (SSet.Truncated.mapHomotopyCategory_homMk _ _).trans (congrArg _ h₂)
  have h₄ : (singleHomologyIn k n).map (HomotopyCategory.homMk t.toTruncated) =
      SemifreePair.ringHomologyMapIn n (SemifreePair.edgeMap t) :=
    HomotopyCategory.lift_map_homMk (V := (SSet.truncation 2).obj
      (singleModules k : SSet.{u + 1})) (fun v => (SemifreePair.ofVertex v).ringHomologyIn n)
      (fun e => SemifreePair.ringHomologyMapIn n (SemifreePair.edgeMap (SSet.Edge.ofTruncated e)))
      (fun v => SemifreePair.ringHomologyMap_edgeMap_id v)
      (fun h => ringHomologyMap_edgeMap_comp
        (SSet.Edge.CompStruct.ofTruncated h)) t.toTruncated
  exact ((congrArg (fun m => (singleHomologyIn k n).map ((mapHomotopyCategory _).map m)) h₁).trans
    (congrArg (singleHomologyIn k n).map h₃)).trans h₄

/-- **Homology of pulled back sheaves** is that of the sheaves at the images of the points. -/
theorem sheafHomology_pullback {X Y : Prestack k} (f : X ⟶ Y) :
    (mapHomotopyCategory ((SSet.truncation 2).map (𝟙 (dgPoints X : SSet.{u + 1})))).prod
        (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f))) ⋙
          sheafHomologyIn n X =
      (mapHomotopyCategory ((SSet.truncation 2).map (dgPointsMap f))).prod
        (mapHomotopyCategory ((SSet.truncation 2).map (𝟙 (QCoh Y : SSet.{u + 1})))) ⋙
          sheafHomologyIn n Y := by
  have e : ∀ {A B C : SSet.{u + 1}} (g : A ⟶ B) (h : B ⟶ C),
      mapHomotopyCategory ((SSet.truncation 2).map g) ⋙
          mapHomotopyCategory ((SSet.truncation 2).map h) =
        mapHomotopyCategory ((SSet.truncation 2).map (g ≫ h)) := fun g h =>
    (congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp g h)).symm
  have w := whiskerLeft_qcohSingle f
  rw [← id_tensorHom, ← tensorHom_id] at w
  rw [sheafHomologyIn, sheafHomologyIn, ← Functor.assoc, prod_comp_hoPair, ← Functor.assoc _ (hoPair _ _),
    prod_comp_hoPair]
  simp only [Functor.assoc]
  rw [← Functor.assoc (mapHomotopyCategory _), e, w, ← e, Functor.assoc]

end DerivedGeometry.Prestack

end
