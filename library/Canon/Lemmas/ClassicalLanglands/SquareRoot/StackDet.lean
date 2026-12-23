import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.MapComposite
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackClass

/-!
# Determinants of cohomology of families over a stack

A family of modules on `X × S`, given functorially for the points `S → Y` of a stack, has a
determinant of cohomology at each point. Given the base change isomorphisms of determinants,
natural and compatible with identities and composition, these form a line bundle on the stack.
Relations between determinants that respect base change give relations between its classes.

## Main definitions

* `AlgebraicGeometry.DetCohomology.DetBaseChange`: base change isomorphisms of
  determinants.
* `AlgebraicGeometry.DetCohomology.StackFamily`, `StackFamily.detModule`, `StackFamily.detClass`.

## Main results

* `StackFamily.isLineBundle_detModule`, `StackFamily.detClass_eq_of_iso`,
  `StackFamily.detClass_eq_mul`.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- Maps of modules that form a commutative square over a map of schemes. -/
def Scheme.Modules.IsPullbackSquare {X Y : Scheme.{u}} (g : X ⟶ Y) {M N : Y.Modules}
    {M' N' : X.Modules} (u : M ⟶ N) (u' : M' ⟶ N')
    (l : (Scheme.Modules.pullback g).obj M ⟶ M') (r : (Scheme.Modules.pullback g).obj N ⟶ N') :
    Prop :=
  (Scheme.Modules.pullback g).map u ≫ r = l ≫ u'

/-- Identities form a square with any map. -/
theorem Scheme.Modules.isPullbackSquare_id {X Y : Scheme.{u}} (g : X ⟶ Y) {M : Y.Modules}
    {M' : X.Modules} (l : (Scheme.Modules.pullback g).obj M ⟶ M') :
    IsPullbackSquare g (𝟙 M) (𝟙 M') l l := by
  rw [IsPullbackSquare, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

namespace StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}
  {Z : Type w'} [Category.{v'} Z]

/-- Isomorphisms of the values of two modules on a stack that form squares with the comparison maps
give an isomorphism. -/
def isoOfSquare {L M : StackModule π} (e : ∀ y, L.obj y ≅ M.obj y)
    (h : ∀ {a b : Y} (f : a ⟶ b),
      Scheme.Modules.IsPullbackSquare (π.map f).left (e b).hom (e a).hom (L.map f) (M.map f)) :
    L ≅ M :=
  isoMk e h

/-- Inverse image along a map of stacks, on isomorphism classes. -/
def IsoClass.pullback (F : Z ⥤ Y) : IsoClass π →* IsoClass (F ⋙ π) where
  toFun := Quotient.map (fun L => ⟨L.1.pullback F, fun z => L.2 (F.obj z)⟩)
    fun _ _ ⟨e⟩ => ⟨(pullbackFunctor F).mapIso e⟩
  map_one' := mk_eq_mk_iff.2 ⟨isoOfSquare (fun _ => Iso.refl _)
    fun _ => Scheme.Modules.isPullbackSquare_id _ _⟩
  map_mul' := by
    rintro ⟨L⟩ ⟨M⟩
    exact mk_eq_mk_iff.2 ⟨isoOfSquare (fun _ => Iso.refl _)
      fun _ => Scheme.Modules.isPullbackSquare_id _ _⟩

/-- The inverse image of the class of a module is the class of its inverse image. -/
theorem IsoClass.pullback_mk (F : Z ⥤ Y) {L : StackModule π}
    (hL : ∀ y, ClassicalLanglands.CurveBridge.HasFrames (L.obj y)) :
    IsoClass.pullback F (IsoClass.mk L hL) = IsoClass.mk (L.pullback F) fun z => hL (F.obj z) :=
  rfl

end StackModule

namespace DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

theorem totalMap_id {S : Over (Spec (.of k))} {φ : S ⟶ S} (h : φ = 𝟙 S) :
    totalMap f φ = 𝟙 (Total f S) := by
  subst h
  exact pullback.hom_ext (by simp [totalMap]) (by simp [totalMap])

theorem totalMap_comp {S S' S'' : Over (Spec (.of k))} {φ : S'' ⟶ S'} {ψ : S' ⟶ S} {χ : S'' ⟶ S}
    (h : χ = φ ≫ ψ) : totalMap f χ = totalMap f φ ≫ totalMap f ψ := by
  subst h
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc]
    exact (pullback.lift_fst _ _ _).trans
      ((congrArg (totalMap f φ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _)).symm
  · rw [Category.assoc]
    refine (pullback.lift_snd _ _ _).trans
      ((congrArg (totalMap f φ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_).symm
    rw [← Category.assoc, Over.comp_left, ← Category.assoc]
    exact congrArg (· ≫ ψ.left) (pullback.lift_snd _ _ _)

/-- The pullback along the identity of the base. -/
def totalIdIso {S : Over (Spec (.of k))} (φ : S ⟶ S) (h : φ = 𝟙 S) (E : (Total f S).Modules) :
    (Scheme.Modules.pullback (totalMap f φ)).obj E ≅ E :=
  Scheme.Modules.pullbackIdCongrIso (totalMap_id f h) E

/-- The pullback along a composite of maps of bases. -/
def totalCompIso {S S' S'' : Over (Spec (.of k))} (φ : S'' ⟶ S') (ψ : S' ⟶ S) (χ : S'' ⟶ S)
    (h : χ = φ ≫ ψ) (E : (Total f S).Modules) :
    (Scheme.Modules.pullback (totalMap f χ)).obj E ≅
      (Scheme.Modules.pullback (totalMap f φ)).obj
        ((Scheme.Modules.pullback (totalMap f ψ)).obj E) :=
  (Scheme.Modules.pullbackCongr (totalMap_comp f h)).app E ≪≫
    ((Scheme.Modules.pullbackComp (totalMap f φ) (totalMap f ψ)).app E).symm

variable {f}

/-- An isomorphism of modules gives an isomorphism of determinants. -/
theorem isIso_detCohomologyMap {S : Over (Spec (.of k))} {E E' : (Total f S).Modules}
    (e : E ≅ E') : IsIso (detCohomologyMap e) :=
  ⟨detCohomologyMap e.symm, by rw [← detCohomologyMap_comp, Iso.self_symm_id,
      detCohomologyMap_refl],
    by rw [← detCohomologyMap_comp, Iso.symm_self_id, detCohomologyMap_refl]⟩

variable (f)

/-- Base change isomorphisms of determinants of cohomology of the modules with property `P`,
natural in isomorphisms and compatible with identities and composition, the determinants being
invertible. -/
structure DetBaseChange (P : ∀ S : Over (Spec (.of k)), (Total f S).Modules → Prop) where
  /-- The property passes to pullbacks. -/
  prop_pullback {S S' : Over (Spec (.of k))} (φ : S' ⟶ S) {E : (Total f S).Modules} :
    P S E → P S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)
  /-- The determinants are invertible. -/
  isLocallyFree {S : Over (Spec (.of k))} {E : (Total f S).Modules} :
    P S E → Scheme.Modules.IsLocallyFreeOfRank 1 (detCohomology f S E)
  /-- The base change map. -/
  map {S S' : Over (Spec (.of k))} (φ : S' ⟶ S) {E : (Total f S).Modules} (hE : P S E) :
    (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶
      detCohomology f S' ((Scheme.Modules.pullback (totalMap f φ)).obj E)
  isIso_map {S S' : Over (Spec (.of k))} (φ : S' ⟶ S) {E : (Total f S).Modules} (hE : P S E) :
    IsIso (map φ hE)
  natural {S S' : Over (Spec (.of k))} (φ : S' ⟶ S) {E E' : (Total f S).Modules} (hE : P S E)
    (hE' : P S E') (e : E ≅ E') :
    (Scheme.Modules.pullback φ.left).map (detCohomologyMap e) ≫ map φ hE' =
      map φ hE ≫ detCohomologyMap ((Scheme.Modules.pullback (totalMap f φ)).mapIso e)
  map_id {S : Over (Spec (.of k))} (φ : S ⟶ S) (h : φ = 𝟙 S) {E : (Total f S).Modules}
    (hE : P S E) :
    map φ hE ≫ detCohomologyMap (totalIdIso f φ h E) =
      (Scheme.Modules.pullbackCongr (show φ.left = 𝟙 _ by rw [h]; rfl)).hom.app _ ≫
        (Scheme.Modules.pullbackId S.left).hom.app _
  map_comp {S S' S'' : Over (Spec (.of k))} (φ : S'' ⟶ S') (ψ : S' ⟶ S) (χ : S'' ⟶ S)
    (h : χ = φ ≫ ψ) {E : (Total f S).Modules} (hE : P S E) :
    map χ hE ≫ detCohomologyMap (totalCompIso f φ ψ χ h E) =
      (Scheme.Modules.pullbackCongr (show χ.left = φ.left ≫ ψ.left by rw [h]; rfl)).hom.app _ ≫
        (Scheme.Modules.pullbackComp φ.left ψ.left).inv.app _ ≫
          (Scheme.Modules.pullback φ.left).map (map ψ hE) ≫ map φ (prop_pullback ψ hE)

variable {Y : Type w} [Category.{v} Y]

/-- A family of modules on the products of `X` with the bases of the points of a stack. -/
structure StackFamily (π : Y ⥤ Over (Spec (.of k)))
    (P : ∀ S : Over (Spec (.of k)), (Total f S).Modules → Prop) where
  /-- The module at a point. -/
  obj (y : Y) : (Total f (π.obj y)).Modules
  prop (y : Y) : P (π.obj y) (obj y)
  /-- The comparison along an arrow. -/
  map {a b : Y} (g : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap f (π.map g))).obj (obj b) ≅ obj a
  map_id (a : Y) : map (𝟙 a) = totalIdIso f (π.map (𝟙 a)) (π.map_id a) (obj a)
  map_comp {a b c : Y} (g : a ⟶ b) (h : b ⟶ c) :
    map (g ≫ h) = totalCompIso f (π.map g) (π.map h) (π.map (g ≫ h)) (π.map_comp g h) (obj c) ≪≫
      (Scheme.Modules.pullback (totalMap f (π.map g))).mapIso (map h) ≪≫ map g

namespace StackFamily

variable {f} {π : Y ⥤ Over (Spec (.of k))}
  {P : ∀ S : Over (Spec (.of k)), (Total f S).Modules → Prop} (bc : DetBaseChange f P)
  (F G H : StackFamily f π P)

/-- The inverse image of a family along a map of stacks. -/
def pullback {Z : Type w'} [Category.{v'} Z] (Φ : Z ⥤ Y) : StackFamily f (Φ ⋙ π) P where
  obj z := F.obj (Φ.obj z)
  prop z := F.prop (Φ.obj z)
  map g := F.map (Φ.map g)
  map_id z := by
    have key : ∀ (g : Φ.obj z ⟶ Φ.obj z) (hg : g = 𝟙 _) (h : π.map g = 𝟙 _),
        F.map g = totalIdIso f (π.map g) h (F.obj (Φ.obj z)) := by
      rintro g rfl h
      exact F.map_id _
    exact key _ (Φ.map_id z) _
  map_comp {a b c} g g' := by
    have key : ∀ (t : Φ.obj a ⟶ Φ.obj c) (_ : t = Φ.map g ≫ Φ.map g')
        (h : π.map t = π.map (Φ.map g) ≫ π.map (Φ.map g')),
        F.map t = totalCompIso f _ _ _ h (F.obj (Φ.obj c)) ≪≫
          (Scheme.Modules.pullback (totalMap f (π.map (Φ.map g)))).mapIso (F.map (Φ.map g')) ≪≫
            F.map (Φ.map g) := by
      rintro t rfl h
      exact F.map_comp _ _
    exact key _ (Φ.map_comp g g') _

/-- The base change maps of the determinants of a family compose. -/
theorem isPullbackComp_detBaseChange {a b c : Y} (g : a ⟶ b) (h : b ⟶ c)
    (e : (π.map g).left ≫ (π.map h).left = (π.map (g ≫ h)).left) :
    Scheme.Modules.IsPullbackComp _ _ e
      (bc.map (π.map h) (F.prop c) ≫ detCohomologyMap (F.map h))
      (bc.map (π.map g) (F.prop b) ≫ detCohomologyMap (F.map g))
      (bc.map (π.map (g ≫ h)) (F.prop c) ≫ detCohomologyMap (F.map (g ≫ h))) := by
  refine Scheme.Modules.isPullbackComp_iff.2 (FurtherNotions.PullbackCoherence.map_comp_of_eq e ?_)
  rw [F.map_comp, detCohomologyMap_comp, detCohomologyMap_comp,
    ← Category.assoc (bc.map (π.map (g ≫ h)) (F.prop c)), bc.map_comp _ _ _ (π.map_comp g h)]
  simp only [Category.assoc]
  refine congrArg₂ (· ≫ ·) (eq_of_heq (Scheme.Modules.heq_pullbackCongr _ rfl HEq.rfl _ _))
    (congrArg (_ ≫ ·) ?_)
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  rw [← bc.natural (π.map g) (bc.prop_pullback (π.map h) (F.prop c)) (F.prop b) (F.map h)]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (((Scheme.Modules.pullback (π.map g).left).map_comp _ _).symm)))

/-- The determinants of cohomology of a family, as a module on the stack. -/
def detModule : StackModule π :=
  StackModule.ofIsPullbackComp (fun y => detCohomology f (π.obj y) (F.obj y))
    (fun {_ b} g => bc.map (π.map g) (F.prop b) ≫ detCohomologyMap (F.map g))
    (fun {_ b} g =>
      IsIso.comp_isIso' (bc.isIso_map (π.map g) (F.prop b)) (isIso_detCohomologyMap (F.map g)))
    (F.isPullbackComp_detBaseChange bc)
    fun y => (bc.isLocallyFree (F.prop y)).isVectorBundle.isQuasicoherent

/-- The determinants of cohomology of a family form a line bundle on the stack. -/
theorem isLineBundle_detModule : (F.detModule bc).IsLineBundle where
  isLocallyFree y := bc.isLocallyFree (F.prop y)

/-- The class of the determinants of cohomology of a family. -/
def detClass : (StackModule.IsoClass π)ˣ :=
  (F.isLineBundle_detModule bc).class

/-- Two families have equal classes exactly when their line bundles are isomorphic. -/
theorem detClass_eq_iff :
    F.detClass bc = G.detClass bc ↔ Nonempty (F.detModule bc ≅ G.detModule bc) :=
  StackModule.IsLineBundle.class_eq_iff _ _

/-- An isomorphism of families gives an isomorphism of their line bundles. -/
def detModuleIso (e : ∀ y, F.obj y ≅ G.obj y)
    (he : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (totalMap f (π.map g))).mapIso (e b) ≪≫ G.map g =
        F.map g ≪≫ e a) :
    F.detModule bc ≅ G.detModule bc :=
  StackModule.isoMk
    (fun y => @asIso _ _ _ _ (detCohomologyMap (e y)) (isIso_detCohomologyMap (e y)))
    fun {a b} g => by
      show (Scheme.Modules.pullback (π.map g).left).map (detCohomologyMap (e b)) ≫
        bc.map (π.map g) (G.prop b) ≫ detCohomologyMap (G.map g) =
          (bc.map (π.map g) (F.prop b) ≫ detCohomologyMap (F.map g)) ≫ detCohomologyMap (e a)
      rw [← Category.assoc, bc.natural _ (F.prop b) (G.prop b), Category.assoc, Category.assoc,
        ← detCohomologyMap_comp, ← detCohomologyMap_comp, he]

/-- Isomorphic families have equal classes. -/
theorem detClass_eq_of_iso (e : ∀ y, F.obj y ≅ G.obj y)
    (he : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (totalMap f (π.map g))).mapIso (e b) ≪≫ G.map g =
        F.map g ≪≫ e a) :
    F.detClass bc = G.detClass bc :=
  (F.detClass_eq_iff bc G).2 ⟨F.detModuleIso bc G e he⟩

/-- Families with isomorphic modules whose comparison maps form squares have the same class. -/
theorem detClass_eq_of_square (e : ∀ y, F.obj y ≅ G.obj y)
    (he : ∀ {a b : Y} (g : a ⟶ b), Scheme.Modules.IsPullbackSquare (totalMap f (π.map g))
      (e b).hom (e a).hom (F.map g).hom (G.map g).hom) :
    F.detClass bc = G.detClass bc :=
  detClass_eq_of_iso bc F G e fun g => Iso.ext (by
    rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom]
    exact he g)

/-- Isomorphisms of determinants that respect base change give equal classes, as for duality. -/
theorem detClass_eq_of_detIso
    (e : ∀ y, detCohomology f (π.obj y) (F.obj y) ≅ detCohomology f (π.obj y) (G.obj y))
    (he : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (π.map g).left).map (e b).hom ≫ (G.detModule bc).map g =
        (F.detModule bc).map g ≫ (e a).hom) :
    F.detClass bc = G.detClass bc :=
  (F.detClass_eq_iff bc G).2 ⟨StackModule.isoMk e he⟩

/-- Isomorphisms of a determinant with a tensor product of two others that respect base change
give a product of classes, as for short exact sequences. -/
theorem detClass_eq_mul
    (e : ∀ y, detCohomology f (π.obj y) (F.obj y) ≅
      Scheme.Modules.tensorObj (detCohomology f (π.obj y) (G.obj y))
        (detCohomology f (π.obj y) (H.obj y)))
    (he : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (π.map g).left).map (e b).hom ≫
          ((G.detModule bc).tensor (H.detModule bc)).map g =
        (F.detModule bc).map g ≫ (e a).hom) :
    F.detClass bc = G.detClass bc * H.detClass bc :=
  StackModule.IsLineBundle.class_eq_mul _ _ _ (StackModule.isoMk e he)

/-- The class of an inverse image of a family is the inverse image of its class. -/
theorem detClass_pullback {Z : Type w'} [Category.{v'} Z] (Φ : Z ⥤ Y) :
    (F.pullback Φ).detClass bc =
      Units.map (StackModule.IsoClass.pullback Φ) (F.detClass bc) :=
  Units.ext (StackModule.mk_eq_mk_iff.2 ⟨StackModule.isoOfSquare (fun _ => Iso.refl _)
    fun _ => Scheme.Modules.isPullbackSquare_id _ _⟩)

end StackFamily

end DetCohomology

end AlgebraicGeometry
