import Canon.ClassicalLanglands.BunDeterminant
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedFree
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTwistMap
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackDet

/-!
# Twisted bundles of a trivial representation

For a trivial representation `V` the bundles `V_P ⊗ L` of the families are pulled back from the
point: they are the inverse images of `O^n ⊗ L` on `C`, the bundle in the fixed line `D(V ⊗ L)`.

## Main definitions

* `ClassicalLanglands.Bun.trivialTwistIso`.

## Main results

* `ClassicalLanglands.Bun.trivialTwistIso_natural`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TensorProduct

namespace AlgebraicGeometry

/-- The identification along an equal composite, inverted. -/
theorem Scheme.Modules.congr_trans_comp_symm_inv {X Y Z : Scheme.{u}} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z)
    {g₃ : X ⟶ Z} (e : g₃ = g₁ ≫ g₂) (E : Z.Modules) :
    ((Scheme.Modules.pullbackCongr e).app E ≪≫
        ((Scheme.Modules.pullbackComp g₁ g₂).app E).symm).inv =
      (Scheme.Modules.pullbackCompCongrIso e.symm E).hom := by
  subst e
  rfl

/-- The map to `M ⊗ L_Y` from the inverse image of `O^n ⊗ L_Z`, given `O^n → M` on `Y` and maps
`Y → Z → W` with composite `r_Y`, where `L_Y`, `L_Z` are the inverse images of `L` on `W`. -/
def Scheme.Modules.freeTwistMap {Y Z W : Scheme.{u}} (p : Y ⟶ Z) (r : Z ⟶ W) {rY : Y ⟶ W}
    (eY : p ≫ r = rY) {I : Type u} {MY : Y.Modules} (tY : Scheme.Modules.freeModule Y I ⟶ MY)
    (L : W.Modules) :
    (Scheme.Modules.pullback p).obj (Scheme.Modules.tensorObj (Scheme.Modules.freeModule Z I)
        ((Scheme.Modules.pullback r).obj L)) ⟶
      Scheme.Modules.tensorObj MY ((Scheme.Modules.pullback rY).obj L) :=
  Scheme.Modules.tensorPullback p _ _ ≫
    Scheme.Modules.tensorMap ((Scheme.Modules.freePullback p I).hom ≫ tY)
      (Scheme.Modules.pullbackCompCongrIso eY L).hom

/-- The maps from the inverse images of `O^n ⊗ L_Z` along a composite. The objects and maps are
variables, equal to the standard ones by hypothesis. -/
theorem Scheme.Modules.map_freeTwistMap {X Y Z W : Scheme.{u}} (q : X ⟶ Y)
    (p : Y ⟶ Z) {p' : X ⟶ Z} (h : q ≫ p = p') (r : Z ⟶ W) {rY : Y ⟶ W} (eY : p ≫ r = rY)
    {rX : X ⟶ W} (eX : p' ≫ r = rX) (eq' : q ≫ rY = rX) {I : Type u} (L : W.Modules)
    {MY : Y.Modules} {MX : X.Modules} (tY : Scheme.Modules.freeModule Y I ⟶ MY)
    (tX : Scheme.Modules.freeModule X I ⟶ MX) (n : (Scheme.Modules.pullback q).obj MY ⟶ MX)
    (hn : (Scheme.Modules.pullback q).map tY ≫ n = (Scheme.Modules.freePullback q I).hom ≫ tX)
    {Mz : Z.Modules} {LY Ty : Y.Modules} {LX Tx : X.Modules}
    (hz : Mz = Scheme.Modules.tensorObj (Scheme.Modules.freeModule Z I)
      ((Scheme.Modules.pullback r).obj L))
    (hLY : LY = (Scheme.Modules.pullback rY).obj L) (hLX : LX = (Scheme.Modules.pullback rX).obj L)
    (hy : Ty = Scheme.Modules.tensorObj MY LY) (hx : Tx = Scheme.Modules.tensorObj MX LX)
    (fy : (Scheme.Modules.pullback p).obj Mz ⟶ Ty)
    (hfy : HEq fy (Scheme.Modules.freeTwistMap p r eY tY L))
    (fx : (Scheme.Modules.pullback p').obj Mz ⟶ Tx)
    (hfx : HEq fx (Scheme.Modules.freeTwistMap p' r eX tX L))
    {l : (Scheme.Modules.pullback q).obj LY ⟶ LX}
    (hl : HEq l (Scheme.Modules.pullbackCompCongrIso eq' L).hom)
    (g : (Scheme.Modules.pullback q).obj Ty ⟶ Tx)
    (hg : HEq g (Scheme.Modules.tensorPullback q MY LY ≫ Scheme.Modules.tensorMap n l))
    (c : (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback p).obj Mz) ⟶
      (Scheme.Modules.pullback p').obj Mz)
    (hc : c = (Scheme.Modules.pullbackCompCongrIso h Mz).hom) :
    (Scheme.Modules.pullback q).map fy ≫ g = c ≫ fx := by
  subst hz hLY hLX hy hx
  obtain rfl := eq_of_heq hfy
  obtain rfl := eq_of_heq hfx
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hg
  subst hc
  rw [Scheme.Modules.freeTwistMap, Scheme.Modules.freeTwistMap]
  rw [Functor.map_comp, Category.assoc,
    ← Category.assoc ((Scheme.Modules.pullback q).map (Scheme.Modules.tensorMap _ _)),
    Scheme.Modules.tensorPullback_natural, Category.assoc, ← Scheme.Modules.tensorMap_comp,
    Functor.map_comp, Category.assoc, hn,
    ← Category.assoc ((Scheme.Modules.pullback q).map (Scheme.Modules.freePullback _ _).hom),
    Scheme.Modules.freePullback_comp q p h, Category.assoc,
    Scheme.Modules.pullbackCompCongrIso_assoc q p r h eY eq' eX L,
    Scheme.Modules.tensorMap_comp]
  exact (reassoc_of% (Scheme.Modules.tensorPullback_comp q p h
    (Scheme.Modules.freeModule Z I) _)) _

end AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}

/-- The map of the test scheme of a family to the point. -/
def toPoint (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    a.base ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
  Over.homMk a.base.hom (Category.comp_id _)

variable {V : FDComod.{u, u} k H} (htriv : ∀ v : V, V.coact v = v ⊗ₜ[k] (1 : H))

/-- The free module is the bundle of a trivial representation, for a family. -/
def trivialBundleIso (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Scheme.Modules.freeModule (DetCohomology.Total C.hom a.base)
        (ULift.{u} (Fin (Module.finrank k V))) ≅ a.torsor.associatedBundle V :=
  SquareRoot.trivialFreeIso (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
    a.torsor.schemeAct_proj htriv (Module.finBasis k V) (isTorsorAction a).existsUnique_toTotal

variable {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- The identification with a free module commutes with the comparison maps of families. -/
theorem trivialBundleIso_natural (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (trivialBundleIso htriv b).hom ≫
        associatedBundleMap V φ =
      (Scheme.Modules.freePullback (totalMap C.hom φ.base) _).hom ≫
        (trivialBundleIso htriv a).hom := by
  let c := ((Scheme.Modules.pullbackPushforwardAdjunction (C ◁ φ.base).left).homEquiv _ _).symm
      ((associatedBundleComparison (C ⊗ b.base).hom (C ⊗ a.base).hom b.torsor.proj.left
        a.torsor.proj.left b.torsor.schemeAct b.torsor.schemeAct_proj a.torsor.schemeAct
        a.torsor.schemeAct_proj (C ◁ φ.base).left (Over.w _) φ.map.hom.left
        (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ)).app V)
  have key : ∀ {q : (C ⊗ a.base).left ⟶ (C ⊗ b.base).left} (e : (C ◁ φ.base).left = q),
      (Scheme.Modules.pullback q).map (trivialBundleIso htriv b).hom ≫
          (Scheme.Modules.pullbackCongr e).inv.app _ ≫ c =
        (Scheme.Modules.freePullback q _).hom ≫ (trivialBundleIso htriv a).hom := by
    rintro q rfl
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app]
    erw [Category.id_comp]
    exact SquareRoot.trivialFreeIso_comparison (C ⊗ b.base).hom b.torsor.proj.left
      b.torsor.schemeAct b.torsor.schemeAct_proj htriv (Module.finBasis k V)
      (isTorsorAction b).existsUnique_toTotal (C ⊗ a.base).hom a.torsor.proj.left
      a.torsor.schemeAct a.torsor.schemeAct_proj (isTorsorAction a).existsUnique_toTotal
      (C ◁ φ.base).left (Over.w _) φ.map.hom.left
      (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ)
  exact key (whiskerLeft_left_eq_totalMap φ.base)

variable {L : C.left.Modules}

/-- The bundle `O^n ⊗ L` on `C` seen over the point. -/
abbrev trivialModel (C : Over (Spec (CommRingCat.of k))) (n : ℕ) (L : C.left.Modules) :
    (DetCohomology.Total C.hom (Over.mk (𝟙 (Spec (CommRingCat.of k))))).Modules :=
  Scheme.Modules.tensorObj (Scheme.Modules.freeModule _ (ULift.{u} (Fin n)))
    (fromCurve C.hom (Over.mk (𝟙 (Spec (CommRingCat.of k)))) L)

/-- The fixed line `D(V ⊗ L)` is the determinant of the bundle on the point. -/
theorem trivialDet_eq (V : FDComod.{u, u} k H) (L : C.left.Modules) :
    trivialDet C V L = detCohomology C.hom (Over.mk (𝟙 (Spec (CommRingCat.of k))))
      (trivialModel C (Module.finrank k V) L) :=
  rfl

/-- The map from the inverse image of `O^n ⊗ L` on `C` to `V_P ⊗ L`. -/
def trivialTwistMap (L : C.left.Modules)
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    (Scheme.Modules.pullback (totalMap C.hom (toPoint a))).obj
        (trivialModel C (Module.finrank k V) L) ⟶ twistedBundle V L a :=
  Scheme.Modules.freeTwistMap (totalMap C.hom (toPoint a))
    (pullback.fst C.hom (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom) (totalMap_fst (toPoint a))
    (trivialBundleIso htriv a).hom L

/-- For a trivial representation `V_P ⊗ L` is pulled back from the point. -/
def trivialTwistIso (hL : L.IsVectorBundle)
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    (Scheme.Modules.pullback (totalMap C.hom (toPoint a))).obj
        (trivialModel C (Module.finrank k V) L) ≅ twistedBundle V L a :=
  @asIso _ _ _ _ (trivialTwistMap htriv L a)
    (IsIso.comp_isIso' ((Scheme.Modules.isVectorBundle_freeModule _ _).isIso_tensorPullback _
      (hL.pullback _))
      (Scheme.Modules.tensorMap_isIso _ _ inferInstance inferInstance))

/-- Along a map of families the identifications with the bundle on the point differ by the
identification of the inverse images along the composite. -/
theorem trivialTwistIso_natural (hL : L.IsVectorBundle) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (trivialTwistIso htriv hL b).hom ≫
        twistedBundleComparison V L φ =
      (DetCohomology.totalCompIso C.hom φ.base (toPoint b) (toPoint a)
          (Over.OverMorphism.ext (Over.w φ.base).symm)
          (trivialModel C (Module.finrank k V) L)).inv ≫ (trivialTwistIso htriv hL a).hom := by
  exact Scheme.Modules.map_freeTwistMap (MY := b.torsor.associatedBundle V)
    (MX := a.torsor.associatedBundle V) (Mz := trivialModel C (Module.finrank k V) L)
    (LY := fromCurve C.hom b.base L) (LX := fromCurve C.hom a.base L) (Ty := twistedBundle V L b)
    (Tx := twistedBundle V L a) (totalMap C.hom φ.base) (totalMap C.hom (toPoint b))
    (DetCohomology.totalMap_comp C.hom
      (show toPoint a = φ.base ≫ toPoint b from Over.OverMorphism.ext (Over.w φ.base).symm)).symm
    (pullback.fst C.hom (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom)
    (totalMap_fst (toPoint b)) (totalMap_fst (toPoint a)) (totalMap_fst φ.base) L _ _
    (associatedBundleMap V φ) (trivialBundleIso_natural htriv φ) rfl rfl rfl rfl rfl
    (trivialTwistIso htriv hL b).hom HEq.rfl (trivialTwistIso htriv hL a).hom HEq.rfl HEq.rfl
    (twistedBundleComparison V L φ) (heq_of_eq (twistedBundleComparison_eq_fromCurve V L φ)) _
    (Scheme.Modules.congr_trans_comp_symm_inv _ _ _ _)

end ClassicalLanglands.Bun
