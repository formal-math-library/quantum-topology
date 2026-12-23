import Canon.ClassicalLanglands.Picard.TensorMap
import Canon.ClassicalLanglands.Picard.Maps.Sanity
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.PointCurve
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.DegreeAdd

/-!
# Tests of the tensor product of the Picard stack

* The value at a pair `(L, M)` of line bundles is `L ⊗ M`: the structure sheaf is a unit, the order
  does not matter, each bundle has an inverse, and on a curve degrees add.
* An automorphism `(c, d)` of a pair, for invertible functions `c` and `d`, acts on the value by
  `c * d`.
-/

noncomputable section

namespace FurtherTheory.PicardTensorSanity

universe u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry ClassicalLanglands
open AlgebraicGeometry.LineBundleTensor PicardMapsTests PairProduct
open PicardPrestackTests (baseChange)
open scoped CategoryTheory.Bicategory

section

variable {D : Type u₁} [Category.{v₁} D] {F : LocallyDiscrete D ⥤ᵖ Cat.{v₂, u₂}} {R : D}

/-- A morphism in a fibre, as a morphism over the identity. -/
def overId {x y : F.obj ⟨R⟩} (g : x ⟶ y) :
    (⟨R, x⟩ : Pseudofunctor.Grothendieck F) ⟶ ⟨R, y⟩ where
  base := 𝟙 R
  fiber := (F.mapId ⟨R⟩).hom.toNatTrans.app x ≫ g

set_option backward.isDefEq.respectTransparency false in
attribute [local simp] PrelaxFunctor.map₂_eqToHom in
theorem overId_comp {x y z : F.obj ⟨R⟩} (g : x ⟶ y) (h : y ⟶ z) :
    overId (g ≫ h) = overId g ≫ overId h := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.comp_id _).symm ?_
  simp [overId, F.mapComp_id_right_hom_app, Bicategory.Strict.rightUnitor_eqToIso]

end

section

variable {k : Type u} [CommRing k] {Φ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  (hΦ : ∀ R, IsGroupoid (Φ.obj R)) {R : CommAlgCat.{u} k}

/-- Two points over one algebra, as a pair. -/
def pair (x y : Φ.obj ⟨R⟩) : Pair hΦ where
  fst := (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ)
  snd := (⟨R, y⟩ : Pseudofunctor.Grothendieck Φ)
  iso := Iso.refl R
  isHomLift := IsHomLift.map (𝟭 _) (𝟙 R)

/-- Two morphisms over the identity, as a morphism of pairs. -/
def pairMap {x y x' y' : Φ.obj ⟨R⟩} (g : x ⟶ x') (h : y ⟶ y') : pair hΦ x y ⟶ pair hΦ x' y' where
  fst := (overId g : (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨R, x'⟩)
  snd := (overId h : (⟨R, y⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨R, y'⟩)
  w := rfl

/-- The isomorphism from the second point to the moved one lies over the identity. -/
theorem toMoved_pair (x y : Φ.obj ⟨R⟩) :
    toMoved (pair hΦ x y) = overId ((Φ.mapId ⟨R⟩).inv.toNatTrans.app y) := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  exact (Category.id_comp _).trans ((Cat.Hom.toNatIso (Φ.mapId ⟨R⟩)).hom_inv_id_app y).symm

/-- A natural endomorphism of the points, applied to the second point of a pair. -/
theorem movedMap_pairMap (s : ∀ x : Φ.obj ⟨R⟩, x ⟶ x)
    (hs : ∀ {x y : Φ.obj ⟨R⟩} (g : x ⟶ y), s x ≫ g = g ≫ s y) {x y : Φ.obj ⟨R⟩} (g : x ⟶ x) :
    movedMap (pairMap hΦ g (s y)) = overId (s (moved (pair hΦ x y)).fiber) := by
  refine (cancel_epi (toMoved (pair hΦ x y))).1 ?_
  rw [toMoved_movedMap, toMoved_pair]
  exact (overId_comp _ _).symm.trans ((congrArg overId (hs _)).trans (overId_comp _ _))

theorem overId_id (x : Φ.obj ⟨R⟩) : overId (𝟙 x) = 𝟙 (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ) :=
  Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans (Category.comp_id _))

theorem pairMap_id (x y : Φ.obj ⟨R⟩) : pairMap hΦ (𝟙 x) (𝟙 y) = 𝟙 (pair hΦ x y) := by
  refine ClassicalPrestack.FiberProductPoint.Hom.ext ?_ ?_
  · exact overId_id x
  · exact overId_id y

/-- Natural endomorphisms of the points whose products are known act on the product of a pair. -/
theorem map_pairMap {t : ∀ {R : CommAlgCat.{u} k}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩}
    {th : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
      ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
        ((Φ.map f.toLoc).toFunctor.obj (t x y) ⟶ t x' y')}
    (hth : ∀ {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) {x y : Φ.obj ⟨R⟩}
      {x' y' : Φ.obj ⟨S⟩} {x'' y'' : Φ.obj ⟨T⟩} (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x')
      (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y') (u' : (Φ.map g.toLoc).toFunctor.obj x' ⟶ x'')
      (v' : (Φ.map g.toLoc).toFunctor.obj y' ⟶ y''),
      th (f ≫ g)
          ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x ≫
            (Φ.map g.toLoc).toFunctor.map u ≫ u')
          ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app y ≫
            (Φ.map g.toLoc).toFunctor.map v ≫ v') =
        (Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (t x y) ≫
          (Φ.map g.toLoc).toFunctor.map (th f u v) ≫ th g u' v')
    (s s' s'' : ∀ x : Φ.obj ⟨R⟩, x ⟶ x)
    (hs' : ∀ {x y : Φ.obj ⟨R⟩} (g : x ⟶ y), s' x ≫ g = g ≫ s' y)
    (h : ∀ {x y x' y' : Φ.obj ⟨R⟩} (v : (Φ.map (𝟙 R).toLoc).toFunctor.obj x ⟶ x')
      (w : (Φ.map (𝟙 R).toLoc).toFunctor.obj y ⟶ y'),
      th (𝟙 R) (v ≫ s x') (w ≫ s' y') = th (𝟙 R) v w ≫ s'' (t x' y'))
    (x y : Φ.obj ⟨R⟩) :
    (productMap hΦ hth).map (pairMap hΦ (s x) (s' y)) =
      overId (s'' (t x (moved (pair hΦ x y)).fiber)) := by
  let m : Φ.obj ⟨R⟩ := (moved (pair hΦ x y)).fiber
  let A (g : x ⟶ x) (h : m ⟶ m) : (⟨R, t x m⟩ : Pseudofunctor.Grothendieck Φ) ⟶ ⟨R, t x m⟩ :=
    ⟨𝟙 R, th (𝟙 R) ((Φ.mapId ⟨R⟩).hom.toNatTrans.app x ≫ g)
      ((Φ.mapId ⟨R⟩).hom.toNatTrans.app m ≫ h)⟩
  have key (g : x ⟶ x) (h : m ⟶ m) (μ : pair hΦ x y ⟶ pair hΦ x y) (h₁ : leftMap μ = overId g)
      (h₂ : movedMap μ = overId h) : (productMap hΦ hth).map μ = A g h := by
    refine Eq.trans (b := Pseudofunctor.productArrow th (overId g) (overId h) rfl) ?_ ?_
    · change Pseudofunctor.productArrow th (leftMap μ) (movedMap μ) (movedMap_base μ) = _
      congr 1
    · refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
      exact (Category.id_comp _).trans (congrArg (th (𝟙 R) _) (Category.id_comp _))
  have h0 : A (𝟙 x) (𝟙 m) = 𝟙 _ := (key (𝟙 x) (𝟙 _) (𝟙 _) (overId_id x).symm (by
    rw [← pairMap_id]
    exact movedMap_pairMap hΦ (fun x => 𝟙 x) (fun g => (Category.id_comp g).trans
      (Category.comp_id g).symm) (𝟙 x))).symm.trans ((productMap hΦ hth).map_id _)
  refine (key (s x) (s' m) _ rfl (movedMap_pairMap hΦ s' hs' (s x))).trans ?_
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans ?_)
  refine (h _ _).trans (congrArg (· ≫ s'' (t x m)) ?_)
  have h1 := (Pseudofunctor.Grothendieck.Hom.congr h0).trans (Category.id_comp _)
  refine Eq.trans ?_ h1
  exact congrArg₂ (th (𝟙 R)) (Category.comp_id _).symm (Category.comp_id _).symm

end

section

variable {C : Type (u + 1)} [Category.{u} C] {k : Type u} [CommRing k] {F : C ⥤ Scheme.{u}}
  {H : CommAlgCat.{u} k ⥤ Cᵒᵖ} {R : CommAlgCat.{u} k}

/-- Multiplication of a line bundle by an invertible function. -/
def scale (c : (Γ(F.obj (H.obj R).unop, ⊤))ˣ) (x : (points F H).obj ⟨R⟩) : x ⟶ x :=
  ⟨ObjectProperty.isoMk _
    (Scheme.Modules.scaleIso (Y := F.obj (H.obj R).unop) x.of.obj c ↑c⁻¹ c.mul_inv)⟩

/-- Multiplication by functions commutes with morphisms of line bundles. -/
theorem scale_naturality (c : (Γ(F.obj (H.obj R).unop, ⊤))ˣ) {x y : (points F H).obj ⟨R⟩}
    (g : x ⟶ y) : scale c x ≫ g = g ≫ scale c y :=
  Core.hom_ext (ObjectProperty.hom_ext _
    (Scheme.Modules.scale_naturality (Y := F.obj (H.obj R).unop) (M := x.of.obj) (N := y.of.obj)
      g.iso.hom.hom ↑c))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Functions multiply in a tensor product of morphisms. -/
theorem tensorFiberHom_scale (c d : (Γ(F.obj (H.obj R).unop, ⊤))ˣ)
    {x y x' y' : (points F H).obj ⟨R⟩}
    (v : ((points F H).map (𝟙 R).toLoc).toFunctor.obj x ⟶ x')
    (w : ((points F H).map (𝟙 R).toLoc).toFunctor.obj y ⟶ y') :
    tensorFiberHom (𝟙 R) (v ≫ scale c x') (w ≫ scale d y') =
      tensorFiberHom (𝟙 R) v w ≫ scale (c * d) (tensorFiber x' y') := by
  refine Core.hom_ext (ObjectProperty.hom_ext _ ?_)
  refine (moduleHom_tensorFiberHom (𝟙 R) (v ≫ scale c x') (w ≫ scale d y')).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ Scheme.Modules.scale (Y := F.obj (H.obj R).unop) _ ↑(c * d))
    (moduleHom_tensorFiberHom (𝟙 R) v w)).symm
  rw [Category.assoc]
  refine congrArg (Scheme.Modules.tensorPullback _ _ _ ≫ ·) ?_
  refine (Scheme.Modules.tensorMap_comp (moduleHom v)
    (Scheme.Modules.scale (Y := F.obj (H.obj R).unop) x'.of.obj ↑c) (moduleHom w)
    (Scheme.Modules.scale (Y := F.obj (H.obj R).unop) y'.of.obj ↑d)).trans ?_
  exact congrArg (Scheme.Modules.tensorMap (moduleHom v) (moduleHom w) ≫ ·)
    (Scheme.Modules.tensorMap_scale (Y := F.obj (H.obj R).unop) x'.of.obj y'.of.obj ↑c ↑d)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Functions multiply in the tensor product of a pair. -/
theorem tensorOfPairs_map_scale (hΦ : ∀ R, IsGroupoid ((points F H).obj R))
    (c d : (Γ(F.obj (H.obj R).unop, ⊤))ˣ) (x y : (points F H).obj ⟨R⟩) :
    (tensorOfPairs F H hΦ).map (pairMap hΦ (scale c x) (scale d y)) =
      overId (scale (c * d) (tensorFiber x (moved (pair hΦ x y)).fiber)) :=
  map_pairMap hΦ tensorFiberHom_comp (scale c) (scale d) (scale (c * d))
    (scale_naturality d) (tensorFiberHom_scale c d) x y

end

variable {k : CommRingCat.{u}} (X : Over (Spec k)) {R : CommAlgCat.{u} k}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Functions multiply.**  On the value at a pair of line bundles the automorphism `(c, d)` of the
pair acts by `c * d`. -/
theorem map_scale
    (x y : (points (tensorLeft X ⋙ Over.forget (Spec k)) (algSpec k).rightOp).obj ⟨R⟩)
    (c d : (Γ(baseChange X R, ⊤))ˣ) :
    (picardTensor X).map (pairMap (isGroupoid_picardPoints X) (scale c x) (scale d y)) =
      overId (scale (c * d) (tensorFiber x (moved (pair (isGroupoid_picardPoints X) x y)).fiber)) :=
  tensorOfPairs_map_scale (isGroupoid_picardPoints X) c d x y

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The value at a pair `(L, M)` is `L ⊗ M`. -/
theorem isTensorMap_picardTensor : IsTensorMap (picardTensor X) := fun P => by
  let T := (X ⊗ (algSpec k).obj (op ((picardPrestack X).p.obj P.fst))).left
  exact ⟨Scheme.Modules.tensorMapIso
    (((Scheme.Modules.pullbackId T).app (bundleAt P.fst)).symm ≪≫ (Scheme.Modules.pullbackCongr
      (show 𝟙 T = (X ◁ (algSpec k).map (𝟙 ((picardPrestack X).p.obj P.fst)).op).left by
        simp [T])).app _) (Iso.refl _)⟩

variable {X} in
/-- The bundle of a point is invertible. -/
theorem isInvertible_bundleAt (a : (picardPrestack X).obj) : (bundleAt a).IsInvertible :=
  (a : Pseudofunctor.Grothendieck (picardPoints X)).fiber.of.property

/-- On a curve the degrees of the two bundles add. -/
theorem hasFibreDegree_add {K : Type u} [Field K] [IsAlgClosed K]
    {X : Over (Spec (CommRingCat.of K))} [IsSmoothProjectiveCurve X.hom] (P : (picardSquare X).obj)
    {d e : ℤ} (hd : HasFibreDegree (bundleAt ((picardSquareFst X).obj P)) d)
    (he : HasFibreDegree (bundleAt ((picardSquareSnd X).obj P)) e) :
    HasFibreDegree (bundleAt ((picardTensor X).obj P)) (d + e) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨i⟩ := isTensorMap_picardTensor X P
  exact ((hd.pullback _).tensorObj C (he.pullback _) ((isInvertible_bundleAt _).pullback _)
    ((isInvertible_bundleAt _).pullback _)).of_iso i.symm

variable {X} in
/-- An isomorphism of line bundles on `X_R` is one of points over `R`. -/
theorem nonempty_iso_of_bundles (x y : (picardPoints X).obj ⟨R⟩) (e : x.of.obj ≅ y.of.obj) :
    Nonempty ((⟨R, x⟩ : Pseudofunctor.Grothendieck (picardPoints X)) ≅ ⟨R, y⟩) :=
  have g : x ≅ y := Core.isoMk (ObjectProperty.isoMk _ e)
  ⟨overId g.hom, overId g.inv, by rw [← overId_comp, g.hom_inv_id, overId_id],
    by rw [← overId_comp, g.inv_hom_id, overId_id]⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The structure sheaf is a unit. -/
theorem value_trivial (P : (picardSquare X).obj)
    (h : Nonempty (bundleAt ((picardSquareFst X).obj P) ≅ SheafOfModules.unit _)) :
    Nonempty ((picardTensor X).obj P ≅ (picardSquareSnd X).obj P) := by
  obtain ⟨e⟩ := h
  let p : Pair (isGroupoid_picardPoints X) := P
  obtain ⟨e'⟩ := Scheme.Modules.nonempty_tensorObj_unit_iso (bundleAt (moved p))
  obtain ⟨i⟩ := nonempty_iso_of_bundles (tensorFiber (left p).fiber (moved p).fiber)
    (moved p).fiber (Scheme.Modules.tensorMapIso e (Iso.refl _) ≪≫ e')
  exact ⟨i ≪≫ (asIso (toMoved p)).symm⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
variable {X} in
/-- The value at a pair of line bundles on `X_R` is the point of their tensor product. -/
theorem exists_value (L M : (baseChange X R).LineBundle) :
    ∃ N : (baseChange X R).LineBundle, (picardTensor X).obj (pairOf X R L M) = pointOf X R N ∧
      Nonempty (N.1 ≅ Scheme.Modules.tensorObj L.1 M.1) :=
  let N : (baseChange X R).LineBundle :=
    ((picardTensor X).obj (pairOf X R L M) : Pseudofunctor.Grothendieck (picardPoints X)).fiber.of
  ⟨N, rfl, isTensorMap_pair (isTensorMap_picardTensor X) L M N rfl⟩

/-- The values at `(L, M)` and at `(M, L)` are isomorphic. -/
theorem value_comm (L M : (baseChange X R).LineBundle) :
    Nonempty ((picardTensor X).obj (pairOf X R L M) ≅ (picardTensor X).obj (pairOf X R M L)) := by
  obtain ⟨N, h, ⟨e⟩⟩ := exists_value L M
  obtain ⟨N', h', ⟨e'⟩⟩ := exists_value M L
  obtain ⟨c⟩ := Scheme.LineBundleSanity.nonempty_tensorObj_comm L.1 M.1
  rw [h, h']
  exact nonempty_iso_of_bundles ⟨⟨N.1, N.2⟩⟩ ⟨⟨N'.1, N'.2⟩⟩ (e ≪≫ c ≪≫ e'.symm)

/-- Each line bundle has an inverse. -/
theorem exists_value_trivial (L : (baseChange X R).LineBundle) :
    ∃ M : (baseChange X R).LineBundle, Nonempty ((picardTensor X).obj (pairOf X R L M) ≅
      pointOf X R (Scheme.LineBundle.trivial _)) := by
  obtain ⟨N, h, ⟨e⟩⟩ := exists_value L ⟨Scheme.Modules.dual L.1, L.2.dual⟩
  obtain ⟨c⟩ := (Scheme.Modules.nonempty_tensorObj_dual_iso_unit_iff L.2 L.2).2 ⟨Iso.refl _⟩
  refine ⟨⟨Scheme.Modules.dual L.1, L.2.dual⟩, ?_⟩
  rw [h]
  exact nonempty_iso_of_bundles ⟨⟨N.1, N.2⟩⟩
    ⟨⟨(Scheme.LineBundle.trivial _).1, (Scheme.LineBundle.trivial _).2⟩⟩ (e ≪≫ c)

end FurtherTheory.PicardTensorSanity
end
