import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Canon.AlgebraicGeometry.Modules.KaehlerSheaf
import Canon.ClassicalLanglands.Picard.LineBundle
import Canon.ClassicalLanglands.VectorBundle.DualDet
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Duals, determinants and tensor powers of sheaves of modules

The operations on vector bundles that enter determinants of cohomology: the dual `E^∨` with its
evaluation, the exterior powers as functors (the top one is the determinant), tensor products and
powers, and their comparison maps with pullback along a morphism of schemes.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.dualMap`, `dualEval`, `detMap`, on the dual and the determinant
  of `Canon.ClassicalLanglands.VectorBundle.DualDet`.
* `AlgebraicGeometry.Scheme.Modules.tensorPower`.
* `tensorPullback`, `dualPullback`, `detPullback`, `unitPullback`: the comparison maps.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory TensorProduct

namespace PresheafOfModules

variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

local instance sectionsCommRing (U : Cᵒᵖ) : CommRing ((R ⋙ forget₂ _ RingCat).obj U) :=
  inferInstanceAs (CommRing (R.obj U))

/-- The map of exterior powers given by a map of presheaves of modules. -/
def exteriorPowerMap {M N : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (φ : M ⟶ N) (n : ℕ) :
    M.exteriorPower n ⟶ N.exteriorPower n where
  app U := ModuleCat.exteriorPower.map (φ.app U) n
  naturality {U V} i := ModuleCat.exteriorPower.hom_ext (M := M.obj U) <|
    ModuleCat.AlternatingMap.ext fun m => by
      have h : ∀ (P : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (x : Fin n → P.obj U),
          (P.exteriorPower n).map i (ModuleCat.exteriorPower.mk x) =
            ModuleCat.exteriorPower.mk (M := P.obj V) fun j => P.map i (x j) := fun P x =>
        ModuleCat.exteriorPower.desc_mk _ x
      refine (congrArg (ModuleCat.exteriorPower.map (φ.app V) n) (h M m)).trans ?_
      refine (ModuleCat.exteriorPower.map_mk (φ.app V) _).trans ?_
      refine Eq.trans ?_ (congrArg ((N.exteriorPower n).map i)
        (ModuleCat.exteriorPower.map_mk (φ.app U) m).symm)
      refine Eq.trans ?_ (h N _).symm
      exact congrArg (fun x => ModuleCat.exteriorPower.mk (M := N.obj V) x)
        (funext fun j => naturality_apply φ i (m j))

/-- The restriction maps of an exterior power on pure wedges. -/
theorem exteriorPower_map_ιMulti (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (n : ℕ)
    {U V : Cᵒᵖ} (i : U ⟶ V) (m : Fin n → M.obj U) :
    (M.exteriorPower n).map i (_root_.exteriorPower.ιMulti _ n m) =
      _root_.exteriorPower.ιMulti _ n fun j => M.map i (m j) :=
  ModuleCat.exteriorPower.desc_mk _ m

/-- Alternating maps on sections that commute with restriction give a map out of the exterior
power. -/
def exteriorPowerDesc {M Q : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (n : ℕ)
    (φ : ∀ U : Cᵒᵖ, (M.obj U) [⋀^Fin n]→ₗ[(R ⋙ forget₂ _ RingCat).obj U] (Q.obj U))
    (hφ : ∀ (U V : Cᵒᵖ) (i : U ⟶ V) (m : Fin n → M.obj U),
      φ V (fun j => M.map i (m j)) = Q.map i (φ U m)) : M.exteriorPower n ⟶ Q where
  app U := ModuleCat.exteriorPower.desc (φ U)
  naturality {U V} i := ModuleCat.exteriorPower.hom_ext (M := M.obj U) <|
    ModuleCat.AlternatingMap.ext fun m => by
      refine (congrArg (ModuleCat.exteriorPower.desc (φ V)) (exteriorPower_map_ιMulti M n i
          m)).trans ?_
      refine (ModuleCat.exteriorPower.desc_mk (φ V) _).trans ?_
      refine Eq.trans ?_ (congrArg (Q.map i) (ModuleCat.exteriorPower.desc_mk (φ U) m).symm)
      exact hφ U V i m

/-- The exterior power of an identity map is the identity. -/
theorem exteriorPowerMap_id (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (n : ℕ) :
    exteriorPowerMap (𝟙 M) n = 𝟙 _ :=
  hom_ext fun U => (ModuleCat.exteriorPower.functor ((R ⋙ forget₂ _ RingCat).obj U) n).map_id _

/-- The exterior power of a composite is the composite of the exterior powers. -/
theorem exteriorPowerMap_comp {M N P : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} (φ : M ⟶ N)
    (ψ : N ⟶ P) (n : ℕ) :
    exteriorPowerMap (φ ≫ ψ) n = exteriorPowerMap φ n ≫ exteriorPowerMap ψ n :=
  hom_ext fun U =>
    (ModuleCat.exteriorPower.functor ((R ⋙ forget₂ _ RingCat).obj U) n).map_comp _ _

end PresheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- The structure sheaf as a module over itself. -/
abbrev structureModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- Presheaves of modules over the structure sheaf, with their monoidal structure. -/
abbrev Presheaves (X : Scheme.{u}) : Type (u + 1) :=
  _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)

/-- The associated sheaf of a presheaf of modules. -/
abbrev sheafify (P : Presheaves X) : X.Modules :=
  (_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P

/-- A map from a presheaf of modules into a sheaf extends to the associated sheaf. -/
def sheafifyLift {P : Presheaves X} {M : X.Modules} (φ : P ⟶ M.val) : sheafify P ⟶ M :=
  (_root_.PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm φ

/-- The map from a presheaf of modules to the associated sheaf, on sections. -/
def toSheafify (P : Presheaves X) : P ⟶ (sheafify P).val :=
  (_root_.PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)) (𝟙 (sheafify P))

/-! ### Tensor products -/

/-- The map from the tensor product of the modules of sections to the sections of the tensor
product. -/
def tmulLinear (M N : X.Modules) (U : X.Opens) :
    Γ(M, U) ⊗[Γ(X, U)] Γ(N, U) →ₗ[Γ(X, U)] Γ(tensorObj M N, U) :=
  ((toSheafify (MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val)).app (op U)).hom

/-- The image of a pair of sections in the tensor product. -/
def tmul {M N : X.Modules} {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U)) : Γ(tensorObj M N, U) :=
  tmulLinear M N U (m ⊗ₜ[Γ(X, U)] n)

theorem add_tmul_left {M N : X.Modules} {U : X.Opens} (m m' : Γ(M, U)) (n : Γ(N, U)) :
    tmul (m + m') n = tmul m n + tmul m' n :=
  by rw [tmul, TensorProduct.add_tmul, map_add]; rfl

theorem tmul_add_right {M N : X.Modules} {U : X.Opens} (m : Γ(M, U)) (n n' : Γ(N, U)) :
    tmul m (n + n') = tmul m n + tmul m n' :=
  by rw [tmul, TensorProduct.tmul_add, map_add]; rfl

theorem smul_tmul_left {M N : X.Modules} {U : X.Opens} (r : Γ(X, U)) (m : Γ(M, U))
    (n : Γ(N, U)) : tmul (r • m) n = r • tmul m n :=
  by rw [tmul, ← TensorProduct.smul_tmul', LinearMap.map_smul]; rfl

theorem tmul_smul_right {M N : X.Modules} {U : X.Opens} (r : Γ(X, U)) (m : Γ(M, U))
    (n : Γ(N, U)) : tmul m (r • n) = r • tmul m n :=
  by rw [tmul, TensorProduct.tmul_smul, LinearMap.map_smul]; rfl

theorem res_tmul {M N : X.Modules} {U V : X.Opens} (h : V ≤ U) (m : Γ(M, U)) (n : Γ(N, U)) :
    sectionRes (tensorObj M N) h (tmul m n) = tmul (sectionRes M h m) (sectionRes N h n) :=
  (_root_.PresheafOfModules.naturality_apply
    (toSheafify (MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val))
    (homOfLE h).op (m ⊗ₜ[Γ(X, U)] n)).symm

/-- A family of bilinear maps on sections, compatible with restriction, gives a map out of the
tensor product. -/
def tensorDesc {M N Q : X.Modules}
    (b : ∀ U : X.Opens, Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) →ₗ[Γ(X, U)] Γ(Q, U))
    (hb : ∀ (U V : X.Opens) (h : V ≤ U) m n, sectionRes Q h (b U m n) = b V (sectionRes M h m)
        (sectionRes N h n)) :
    tensorObj M N ⟶ Q :=
  sheafifyLift
    { app := fun U => ModuleCat.MonoidalCategory.tensorLift
        (R := Γ(X, U.unop)) (M₁ := M.val.obj U) (M₂ := N.val.obj U) (M₃ := Q.val.obj U)
        (fun m n => b U.unop m n)
        (fun m m' n => LinearMap.map_add₂ (b U.unop) m m' n)
        (fun r m n => LinearMap.map_smul₂ (b U.unop) r m n)
        (fun m n n' => LinearMap.map_add (b U.unop m) n n')
        (fun r m n => LinearMap.map_smul (b U.unop m) r n)
      naturality := fun {U V} i => ModuleCat.MonoidalCategory.tensor_ext fun m n =>
        (hb U.unop V.unop i.unop.le m n).symm }

/-- Evaluation on pullbacks: the canonical map from sections of a module to sections of its
pullback. -/
def pullbackSec (g : X ⟶ Y) (M : Y.Modules) (U : Y.Opens) :
    Γ(M, U) →+ Γ((pullback g).obj M, g ⁻¹ᵁ U) :=
  (((pullbackPushforwardAdjunction g).unit.app M).app U).hom

theorem pullbackSec_smul (g : X ⟶ Y) (M : Y.Modules) (U : Y.Opens) (r : Γ(Y, U)) (m : Γ(M, U)) :
    pullbackSec g M U (r • m) = g.app U r • pullbackSec g M U m :=
  Hom.app_smul ((pullbackPushforwardAdjunction g).unit.app M) r m

theorem res_pullbackSec (g : X ⟶ Y) (M : Y.Modules) {U V : Y.Opens} (h : V ≤ U) (m : Γ(M, U)) :
    sectionRes ((pullback g).obj M) (g.preimage_mono h) (pullbackSec g M U m) =
      pullbackSec g M V (sectionRes M h m) :=
  (ConcreteCategory.congr_hom
    (((pullbackPushforwardAdjunction g).unit.app M).mapPresheaf.naturality (homOfLE h).op) m).symm

/-- The canonical map `g^*(M ⊗ N) → g^*M ⊗ g^*N`.

See more: standard notion (pullback of sheaves of modules and tensor products) -/
def tensorPullback (g : X ⟶ Y) (M N : Y.Modules) :
    (pullback g).obj (tensorObj M N) ⟶ tensorObj ((pullback g).obj M) ((pullback g).obj N) :=
  ((pullbackPushforwardAdjunction g).homEquiv _ _).symm <|
    tensorDesc
      (fun U => LinearMap.mk₂ Γ(Y, U)
        (fun m n => (show Γ((pushforward g).obj (tensorObj ((pullback g).obj M)
            ((pullback g).obj N)), U) from tmul (pullbackSec g M U m) (pullbackSec g N U n)))
        (fun m m' n => by
          change tmul (pullbackSec g M U (m + m')) _ = tmul _ _ + tmul _ _
          rw [map_add]
          exact add_tmul_left _ _ _)
        (fun r m n => by
          change tmul (pullbackSec g M U (r • m)) _ = g.app U r • tmul _ _
          rw [pullbackSec_smul]
          exact smul_tmul_left _ _ _)
        (fun m n n' => by
          change tmul _ (pullbackSec g N U (n + n')) = tmul _ _ + tmul _ _
          rw [map_add]
          exact tmul_add_right _ _ _)
        (fun r m n => by
          change tmul _ (pullbackSec g N U (r • n)) = g.app U r • tmul _ _
          rw [pullbackSec_smul]
          exact tmul_smul_right _ _ _))
      (fun U V h m n => by
        change sectionRes _ (g.preimage_mono h) (tmul _ _) = tmul _ _
        rw [res_tmul, res_pullbackSec, res_pullbackSec])

/-- The canonical map `g^* O_Y → O_X`. -/
def unitPullback (g : X ⟶ Y) :
    (pullback g).obj (structureModule Y) ⟶ structureModule X :=
  haveI : (SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint :=
    (pullbackPushforwardAdjunction g).isRightAdjoint
  SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom

theorem unitPullback_eq (g : X ⟶ Y) : unitPullback g = (pullbackUnitIso g).hom :=
  rfl

/-- The `r`-fold tensor power of a module, `O_X` for `r = 0`.

See more: standard notion (tensor powers) -/
def tensorPower (M : X.Modules) : ℕ → X.Modules
  | 0 => structureModule X
  | r + 1 => tensorObj (tensorPower M r) M

/-- The `r`-fold tensor power of a map. -/
def tensorPowerMap {M N : X.Modules} (φ : M ⟶ N) : (r : ℕ) → (tensorPower M r ⟶ tensorPower N r)
  | 0 => 𝟙 _
  | r + 1 => tensorMap (tensorPowerMap φ r) φ

/-- The canonical map `g^*(M^⊗r) → (g^*M)^⊗r`. -/
def tensorPowerPullback (g : X ⟶ Y) (M : Y.Modules) :
    (r : ℕ) → ((pullback g).obj (tensorPower M r) ⟶ tensorPower ((pullback g).obj M) r)
  | 0 => unitPullback g
  | r + 1 => tensorPullback g (tensorPower M r) M ≫ tensorMap (tensorPowerPullback g M r) (𝟙 _)

/-! ### Duals -/

/-- The transpose `N^∨ → M^∨` of a map of modules `M → N`. -/
def dualMap {M N : X.Modules} (φ : M ⟶ N) : dual N ⟶ dual M :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := (functionalsPresheaf N).obj U) (Y := (functionalsPresheaf M).obj U)
      { toFun := fun ψ : functionals N U.unop => (⟨fun V =>
            { toFun := fun m => ψ.1 V (φ.app V.1 m)
              map_add' := fun m m' => by simp [map_add]
              map_smul' := fun r m => by simp },
          fun V W hV h m => (ψ.2 V W hV h (φ.app V m)).trans (congrArg (ψ.1 ⟨W, _⟩)
            (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) m).symm)⟩ :
          functionals M U.unop)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
     naturality := fun _ => rfl }⟩

/-- The evaluation `M ⊗ M^∨ → O_X`. -/
def dualEval (M : X.Modules) : tensorObj M (dual M) ⟶ structureModule X :=
  tensorDesc
    (fun U => LinearMap.mk₂ Γ(X, U)
      (fun m (φ : functionals M U) => (show Γ(structureModule X, U) from φ.1 ⟨U, le_rfl⟩ m))
      (fun m m' φ => (φ.1 ⟨U, le_rfl⟩).map_add m m')
      (fun r m φ => (φ.1 ⟨U, le_rfl⟩).map_smul r m)
      (fun m φ ψ => rfl)
      (fun r m φ => by
        show resRing le_rfl r * φ.1 ⟨U, le_rfl⟩ m = r * φ.1 ⟨U, le_rfl⟩ m
        congr 1
        exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) r))
    fun U V h m (φ : functionals M U) => φ.2 U V le_rfl h m

/-! ### Exterior powers -/

/-- The map of exterior powers given by a map of modules. -/
def detMap {M N : X.Modules} (φ : M ⟶ N) (r : ℕ) : det M r ⟶ det N r :=
  (_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (_root_.PresheafOfModules.exteriorPowerMap (R := X.presheaf) φ.val r)

/-- The isomorphism of exterior powers given by an isomorphism of modules. -/
def detIso {M N : X.Modules} (e : M ≅ N) (r : ℕ) : det M r ≅ det N r :=
  (_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    { hom := _root_.PresheafOfModules.exteriorPowerMap (R := X.presheaf) e.hom.val r
      inv := _root_.PresheafOfModules.exteriorPowerMap (R := X.presheaf) e.inv.val r
      hom_inv_id := (_root_.PresheafOfModules.exteriorPowerMap_comp (R := X.presheaf) _ _ r).symm
        |>.trans ((congrArg
          (fun φ => _root_.PresheafOfModules.exteriorPowerMap (R := X.presheaf) φ r)
          (congrArg SheafOfModules.Hom.val e.hom_inv_id)).trans
            (_root_.PresheafOfModules.exteriorPowerMap_id (R := X.presheaf) _ r))
      inv_hom_id := (_root_.PresheafOfModules.exteriorPowerMap_comp (R := X.presheaf) _ _ r).symm
        |>.trans ((congrArg
          (fun φ => _root_.PresheafOfModules.exteriorPowerMap (R := X.presheaf) φ r)
          (congrArg SheafOfModules.Hom.val e.inv_hom_id)).trans
            (_root_.PresheafOfModules.exteriorPowerMap_id (R := X.presheaf) _ r)) }

theorem detIso_hom {M N : X.Modules} (e : M ≅ N) (r : ℕ) : (detIso e r).hom = detMap e.hom r :=
  rfl

/-! ### Pullback of duals and determinants -/

/-- The functions on `W ∩ A`, for `A` a fixed open, as a presheaf of abelian groups in `W`. -/
def sectionsWithinAb (A : X.Opens) : TopCat.Presheaf Ab.{u} X where
  obj W := AddCommGrpCat.of Γ(X, W.unop ⊓ A)
  map i := AddCommGrpCat.ofHom (resRing (inf_le_inf_right A i.unop.le)).toAddMonoidHom
  map_id W := AddCommGrpCat.ext fun x =>
    ConcreteCategory.congr_hom (X.presheaf.map_id (op (W.unop ⊓ A))) x
  map_comp i j := AddCommGrpCat.ext fun x =>
    (resRing_resRing (inf_le_inf_right A i.unop.le) (inf_le_inf_right A j.unop.le) x).symm

instance sectionsWithinModule (A : X.Opens) (W : (Opens X)ᵒᵖ) :
    Module Γ(X, W.unop) ((sectionsWithinAb A).obj W) :=
  Module.compHom Γ(X, W.unop ⊓ A) (resRing (inf_le_left : W.unop ⊓ A ≤ W.unop))

theorem isSheaf_sectionsWithinAb (A : X.Opens) :
    TopCat.Presheaf.IsSheaf (sectionsWithinAb A) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  let O : TopCat.Sheaf CommRingCat.{u} X := ⟨X.presheaf, X.IsSheaf⟩
  obtain ⟨g, hg, huniq⟩ := O.existsUnique_gluing' (fun i => U i ⊓ A) (iSup U ⊓ A)
    (fun i => homOfLE (inf_le_inf_right A (le_iSup U i))) (fun x hx => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx.1
      exact Opens.mem_iSup.2 ⟨i, hi, hx.2⟩) s (fun i j => by
      have h : resRing (inf_le_inf_right A (inf_le_left : U i ⊓ U j ≤ U i)) (s i) =
          resRing (inf_le_inf_right A (inf_le_right : U i ⊓ U j ≤ U j)) (s j) := hs i j
      have := congrArg (resRing (show (U i ⊓ A) ⊓ (U j ⊓ A) ≤ (U i ⊓ U j) ⊓ A from
        le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_left.trans inf_le_right))) h
      exact ((resRing_resRing _ _ _).symm.trans this).trans (resRing_resRing _ _ _))
  exact ⟨g, hg, fun t ht => huniq t ht⟩

/-- The module `W ↦ Γ(X, W ∩ A)`. -/
def sectionsWithin (A : X.Opens) : X.Modules where
  val :=
    letI (W : (Opens X)ᵒᵖ) : Module (X.ringCatSheaf.obj.obj W) ((sectionsWithinAb A).obj W) :=
      sectionsWithinModule A W
    _root_.PresheafOfModules.ofPresheaf (R := X.ringCatSheaf.obj) (sectionsWithinAb A)
      fun W W' i r x => by
        show resRing _ (resRing inf_le_left (show Γ(X, W.unop) from r) *
            (show Γ(X, W.unop ⊓ A) from x)) =
          resRing inf_le_left (resRing i.unop.le (show Γ(X, W.unop) from r)) *
            resRing _ (show Γ(X, W.unop ⊓ A) from x)
        refine (map_mul _ _ _).trans (congrArg (· * _) ?_)
        exact (resRing_resRing _ _ _).trans (resRing_resRing _ _ _).symm
  isSheaf := isSheaf_sectionsWithinAb A

theorem inf_preimage_le (g : X ⟶ Y) (V U : Y.Opens) : g ⁻¹ᵁ V ⊓ g ⁻¹ᵁ U ≤ g ⁻¹ᵁ (V ⊓ U) :=
  fun _ h => h

/-- The pullback to `g⁻¹ V ∩ g⁻¹ U` of the value of a functional over `U` at a section over
`V`. -/
def pullbackValue (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (φ : functionals M U) (V : Y.Opens)
    (m : Γ(M, V)) : Γ(X, g ⁻¹ᵁ V ⊓ g ⁻¹ᵁ U) :=
  g.appLE (V ⊓ U) (g ⁻¹ᵁ V ⊓ g ⁻¹ᵁ U) (inf_preimage_le g V U)
    (φ.1 ⟨V ⊓ U, inf_le_right⟩ (sectionRes M inf_le_left m))

theorem pullbackValue_add (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (φ : functionals M U)
    (V : Y.Opens) (m m' : Γ(M, V)) :
    pullbackValue g φ V (m + m') = pullbackValue g φ V m + pullbackValue g φ V m' := by
  rw [pullbackValue, map_add, LinearMap.map_add, map_add]
  rfl

theorem appLE_resRing (g : X ⟶ Y) {V V' : Y.Opens} (h : V' ≤ V) {W : X.Opens}
    (hW : W ≤ g ⁻¹ᵁ V') (r : Γ(Y, V)) :
    g.appLE V' W hW (resRing h r) =
      resRing (hW.trans (g.preimage_mono h)) (g.app V r) :=
  ConcreteCategory.congr_hom ((Scheme.Hom.map_appLE g hW (homOfLE h).op).trans
    (Scheme.Hom.app_eq_appLE g ▸ (Scheme.Hom.appLE_map g le_rfl
      (homOfLE (hW.trans (g.preimage_mono h))).op).symm)) r

theorem pullbackValue_smul (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (φ : functionals M U)
    (V : Y.Opens) (r : Γ(Y, V)) (m : Γ(M, V)) :
    pullbackValue g φ V (r • m) = resRing inf_le_left (g.app V r) * pullbackValue g φ V m := by
  rw [pullbackValue, sectionRes_smul, LinearMap.map_smul, smul_eq_mul, map_mul, appLE_resRing]
  rfl

theorem pullbackValue_res (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (φ : functionals M U)
    {V V' : Y.Opens} (h : V' ≤ V) (m : Γ(M, V)) :
    pullbackValue g φ V' (sectionRes M h m) =
      resRing (inf_le_inf_right _ (g.preimage_mono h)) (pullbackValue g φ V m) := by
  rw [pullbackValue, sectionRes_sectionRes, ← sectionRes_sectionRes M (inf_le_left : V ⊓ U ≤ V)
      (inf_le_inf_right U h) m,
    ← φ.2 _ _ inf_le_right (inf_le_inf_right U h)]
  exact ConcreteCategory.congr_hom ((Scheme.Hom.map_appLE g (inf_preimage_le g V' U)
    (homOfLE (inf_le_inf_right U h)).op).trans (Scheme.Hom.appLE_map g (inf_preimage_le g V U)
      (homOfLE (inf_le_inf_right _ (g.preimage_mono h))).op).symm) _

/-- The map `M → g_* (W ↦ Γ(X, W ∩ g⁻¹ U))` given by a functional on `M` over `U`. -/
def extendFunctional (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (φ : functionals M U) :
    M ⟶ (pushforward g).obj (sectionsWithin (g ⁻¹ᵁ U)) :=
  ⟨{ app := fun V => ModuleCat.ofHom (X := M.val.obj V)
      (Y := ((pushforward g).obj (sectionsWithin (g ⁻¹ᵁ U))).val.obj V)
      { toFun := fun m : Γ(M, V.unop) =>
          (show Γ(X, g ⁻¹ᵁ V.unop ⊓ g ⁻¹ᵁ U) from pullbackValue g φ V.unop m)
        map_add' := fun m m' => pullbackValue_add g φ V.unop m m'
        map_smul' := fun r m => pullbackValue_smul g φ V.unop r m }
     naturality := fun {V _} i => ModuleCat.hom_ext <| LinearMap.ext fun (m : Γ(M, V.unop)) =>
      pullbackValue_res g φ i.unop.le m }⟩

/-- Multiplication of `W ↦ Γ(X, W ∩ A)` by a function on `A`. -/
def mulWithin {A : X.Opens} (c : Γ(X, A)) : sectionsWithin A ⟶ sectionsWithin A :=
  ⟨{ app := fun W => ModuleCat.ofHom (X := (sectionsWithin A).val.obj W)
      (Y := (sectionsWithin A).val.obj W)
      { toFun := fun x : Γ(X, W.unop ⊓ A) =>
          (show Γ(X, W.unop ⊓ A) from resRing inf_le_right c * x)
        map_add' := fun x y => mul_add (resRing inf_le_right c) x y
        map_smul' := fun r (x : Γ(X, W.unop ⊓ A)) => mul_left_comm (resRing inf_le_right c)
          (resRing (inf_le_left : W.unop ⊓ A ≤ W.unop) (show Γ(X, W.unop) from r)) x }
     naturality := fun {W W'} i => ModuleCat.hom_ext <| LinearMap.ext fun (x : Γ(X, W.unop ⊓ A)) =>
         by
      show resRing inf_le_right c * resRing (inf_le_inf_right A i.unop.le) x =
        resRing (inf_le_inf_right A i.unop.le) (resRing inf_le_right c * x)
      rw [map_mul, resRing_resRing] }⟩

/-- Restriction `(W ↦ Γ(X, W ∩ A)) → (W ↦ Γ(X, W ∩ A'))` for `A' ⊆ A`. -/
def restrictWithin {A A' : X.Opens} (h : A' ≤ A) : sectionsWithin A ⟶ sectionsWithin A' :=
  ⟨{ app := fun W => ModuleCat.ofHom (X := (sectionsWithin A).val.obj W)
      (Y := (sectionsWithin A').val.obj W)
      { toFun := fun x : Γ(X, W.unop ⊓ A) =>
          (show Γ(X, W.unop ⊓ A') from resRing (inf_le_inf_left _ h) x)
        map_add' := fun x y => map_add (resRing (inf_le_inf_left W.unop h)) x y
        map_smul' := fun r (x : Γ(X, W.unop ⊓ A)) => by
          show resRing _ (resRing inf_le_left (show Γ(X, W.unop) from r) * x) =
            resRing inf_le_left (show Γ(X, W.unop) from r) * resRing _ x
          refine (map_mul _ _ _).trans (congrArg (· * _) (resRing_resRing _ _ _)) }
     naturality := fun {W W'} i => ModuleCat.hom_ext <| LinearMap.ext fun (x : Γ(X, W.unop ⊓ A)) =>
         by
      show resRing (inf_le_inf_left _ h) (resRing (inf_le_inf_right A i.unop.le) x) =
        resRing (inf_le_inf_right A' i.unop.le) (resRing (inf_le_inf_left _ h) x)
      rw [resRing_resRing, resRing_resRing] }⟩

/-- The functional on `g^*M` over `g⁻¹ U` given by a functional on `M` over `U`. -/
def pullbackFunctional (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (φ : functionals M U) :
    functionals ((pullback g).obj M) (g ⁻¹ᵁ U) :=
  ⟨fun W =>
      { toFun := fun t => resRing (le_inf le_rfl W.2 : W.1 ≤ W.1 ⊓ g ⁻¹ᵁ U)
          ((((pullbackPushforwardAdjunction g).homEquiv _ _).symm (extendFunctional g φ)).app W.1 t)
        map_add' := fun t t' => by
          rw [map_add]
          exact map_add (resRing _) _ _
        map_smul' := fun r t => by
          rw [Hom.app_smul]
          refine (map_mul (resRing _) _ _).trans (congrArg (· * _) ?_)
          refine (resRing_resRing _ _ _).trans ?_
          exact ConcreteCategory.congr_hom (X.presheaf.map_id (op W.1)) r },
    fun W W' hW h t => by
      let ψ := ((pullbackPushforwardAdjunction g).homEquiv _ _).symm (extendFunctional g φ)
      show resRing h (resRing _ (ψ.app W t)) =
        resRing _ (ψ.app W' (sectionRes ((pullback g).obj M) h t))
      refine Eq.trans ?_ (congrArg (resRing _)
        (ConcreteCategory.congr_hom (ψ.mapPresheaf.naturality (homOfLE h).op) t)).symm
      exact (resRing_resRing _ _ _).trans (resRing_resRing _ _ _).symm⟩

theorem extendFunctional_add (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (φ φ' : functionals M U) :
    extendFunctional g (φ + φ') = extendFunctional g φ + extendFunctional g φ' := by
  refine hom_ext _ _ fun V => AddCommGrpCat.ext fun m => ?_
  show g.appLE (V ⊓ U) (g ⁻¹ᵁ V ⊓ g ⁻¹ᵁ U) (inf_preimage_le g V U)
    (φ.1 ⟨V ⊓ U, inf_le_right⟩ (sectionRes M inf_le_left m) +
      φ'.1 ⟨V ⊓ U, inf_le_right⟩ (sectionRes M inf_le_left m)) = _
  rw [map_add]
  rfl

theorem extendFunctional_smul (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (r : Γ(Y, U))
    (φ : functionals M U) :
    extendFunctional g (r • φ) =
      extendFunctional g φ ≫ (pushforward g).map (mulWithin (g.app U r)) := by
  refine hom_ext _ _ fun V => AddCommGrpCat.ext fun m => ?_
  show g.appLE (V ⊓ U) (g ⁻¹ᵁ V ⊓ g ⁻¹ᵁ U) (inf_preimage_le g V U)
      (resRing inf_le_right r * φ.1 ⟨V ⊓ U, inf_le_right⟩ (sectionRes M inf_le_left m)) =
    resRing inf_le_right (g.app U r) * pullbackValue g φ V m
  rw [map_mul, appLE_resRing]
  rfl

theorem extendFunctional_restrict (g : X ⟶ Y) {M : Y.Modules} {U U' : Y.Opens} (h : U' ≤ U)
    (φ : functionals M U) :
    extendFunctional g (restrictFunctionals h φ) =
      extendFunctional g φ ≫ (pushforward g).map (restrictWithin (g.preimage_mono h)) := by
  refine hom_ext _ _ fun V => AddCommGrpCat.ext fun m => ?_
  show g.appLE (V ⊓ U') (g ⁻¹ᵁ V ⊓ g ⁻¹ᵁ U') (inf_preimage_le g V U')
      (φ.1 ⟨V ⊓ U', _⟩ (sectionRes M inf_le_left m)) =
    resRing (inf_le_inf_left _ (g.preimage_mono h)) (pullbackValue g φ V m)
  rw [pullbackValue, ← sectionRes_sectionRes M (inf_le_left : V ⊓ U ≤ V) (inf_le_inf_left V h) m,
    ← φ.2 _ _ inf_le_right (inf_le_inf_left V h)]
  exact ConcreteCategory.congr_hom ((Scheme.Hom.map_appLE g (inf_preimage_le g V U')
    (homOfLE (inf_le_inf_left V h)).op).trans (Scheme.Hom.appLE_map g (inf_preimage_le g V U)
      (homOfLE (inf_le_inf_left _ (g.preimage_mono h))).op).symm) _

theorem pullbackFunctional_add (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens}
    (φ φ' : functionals M U) :
    pullbackFunctional g (φ + φ') = pullbackFunctional g φ + pullbackFunctional g φ' := by
  refine Subtype.ext <| funext fun W => LinearMap.ext fun t => ?_
  show resRing _ ((((pullbackPushforwardAdjunction g).homEquiv _ _).symm
    (extendFunctional g (φ + φ'))).app W.1 t) = _
  rw [extendFunctional_add, Adjunction.homAddEquiv_symm_add]
  exact map_add (resRing _) _ _

theorem pullbackFunctional_smul (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (r : Γ(Y, U))
    (φ : functionals M U) :
    pullbackFunctional g (r • φ) = g.app U r • pullbackFunctional g φ := by
  refine Subtype.ext <| funext fun W => LinearMap.ext fun t => ?_
  show resRing _ ((((pullbackPushforwardAdjunction g).homEquiv _ _).symm
    (extendFunctional g (r • φ))).app W.1 t) = resRing W.2 (g.app U r) * _
  rw [extendFunctional_smul, Adjunction.homEquiv_naturality_right_symm]
  exact (map_mul (resRing _) _ _).trans (congrArg (· * _) (resRing_resRing _ _ _))

theorem pullbackFunctional_restrict (g : X ⟶ Y) {M : Y.Modules} {U U' : Y.Opens} (h : U' ≤ U)
    (φ : functionals M U) :
    pullbackFunctional g (restrictFunctionals h φ) =
      restrictFunctionals (g.preimage_mono h) (pullbackFunctional g φ) := by
  refine Subtype.ext <| funext fun W => LinearMap.ext fun t => ?_
  show resRing _ ((((pullbackPushforwardAdjunction g).homEquiv _ _).symm
      (extendFunctional g (restrictFunctionals h φ))).app W.1 t) =
    resRing _ ((((pullbackPushforwardAdjunction g).homEquiv _ _).symm
      (extendFunctional g φ)).app W.1 t)
  rw [extendFunctional_restrict, Adjunction.homEquiv_naturality_right_symm]
  exact resRing_resRing _ _ _

/-- The canonical map `g^*(M^∨) → (g^*M)^∨`: a functional on `M` acts on pulled back sections by
pulling back its values.

See more: standard notion (pullback of sheaves of modules and duals) -/
def dualPullback (g : X ⟶ Y) (M : Y.Modules) :
    (pullback g).obj (dual M) ⟶ dual ((pullback g).obj M) :=
  ((pullbackPushforwardAdjunction g).homEquiv _ _).symm
    ⟨{ app := fun U => ModuleCat.ofHom (X := (dual M).val.obj U)
        (Y := ((pushforward g).obj (dual ((pullback g).obj M))).val.obj U)
        { toFun := fun φ : functionals M U.unop =>
            (show functionals ((pullback g).obj M) (g ⁻¹ᵁ U.unop) from pullbackFunctional g φ)
          map_add' := fun φ φ' => pullbackFunctional_add g φ φ'
          map_smul' := fun r φ => pullbackFunctional_smul g r φ }
       naturality := fun {U _} i => ModuleCat.hom_ext <| LinearMap.ext
        fun (φ : functionals M U.unop) => pullbackFunctional_restrict g i.unop.le φ }⟩

/-- The image of an element of the exterior power of the module of sections in the determinant. -/
def wedge {M : X.Modules} {r : ℕ} {U : X.Opens} :
    ⋀[Γ(X, U)]^r Γ(M, U) →ₗ[Γ(X, U)] Γ(det M r, U) :=
  ((toSheafify (_root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val r)).app (op U)).hom

theorem res_wedge_ιMulti {M : X.Modules} {r : ℕ} {U V : X.Opens} (h : V ≤ U)
    (m : Fin r → Γ(M, U)) :
    sectionRes (det M r) h (wedge (exteriorPower.ιMulti Γ(X, U) r m)) =
      wedge (exteriorPower.ιMulti Γ(X, V) r fun j => sectionRes M h (m j)) :=
  (_root_.PresheafOfModules.naturality_apply
    (toSheafify (_root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val r))
    (homOfLE h).op (exteriorPower.ιMulti Γ(X, U) r m)).symm.trans
    (congrArg wedge (_root_.PresheafOfModules.exteriorPower_map_ιMulti (R := X.presheaf) M.val r
      (homOfLE h).op m))

/-- The canonical map `g^*(det M) → det (g^*M)`.

See more: standard notion (pullback of sheaves of modules and exterior powers) -/
def detPullback (g : X ⟶ Y) (M : Y.Modules) (r : ℕ) :
    (pullback g).obj (det M r) ⟶ det ((pullback g).obj M) r :=
  ((pullbackPushforwardAdjunction g).homEquiv _ _).symm <| sheafifyLift <|
    _root_.PresheafOfModules.exteriorPowerDesc (R := Y.presheaf) r
      (fun U => ({
           toFun := fun m : Fin r → Γ(M, U.unop) =>
              (show Γ((pushforward g).obj (det ((pullback g).obj M) r), U.unop) from
                wedge (exteriorPower.ιMulti Γ(X, g ⁻¹ᵁ U.unop) r
                  fun j => pullbackSec g M U.unop (m j)))
           map_update_add' := fun m j x y => by
             simp only [Function.apply_update (fun _ => pullbackSec g M U.unop), map_add,
               AlternatingMap.map_update_add]
             rfl
           map_update_smul' := fun m j c x => by
             simp only [Function.apply_update (fun _ => pullbackSec g M U.unop),
               pullbackSec_smul, AlternatingMap.map_update_smul, LinearMap.map_smul]
             rfl
           map_eq_zero_of_eq' := fun m a b h hab => by
             show wedge _ = _
             rw [AlternatingMap.map_eq_zero_of_eq (exteriorPower.ιMulti Γ(X, g ⁻¹ᵁ U.unop) r)
               (fun j => pullbackSec g M U.unop (m j)) (congrArg _ h) hab, LinearMap.map_zero]
             rfl } : Γ(M, U.unop) [⋀^Fin r]→ₗ[Γ(Y, U.unop)]
              Γ((pushforward g).obj (det ((pullback g).obj M) r), U.unop)))
      fun U V i (m : Fin r → Γ(M, U.unop)) =>
        ((res_wedge_ιMulti (g.preimage_mono i.unop.le) _).trans (congrArg
          (fun x => wedge (exteriorPower.ιMulti Γ(X, g ⁻¹ᵁ V.unop) r x))
          (funext fun j => res_pullbackSec g M i.unop.le (m j)))).symm

end AlgebraicGeometry.Scheme.Modules
