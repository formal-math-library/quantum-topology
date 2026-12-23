import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundlePullback
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackDet
import Canon.Lemmas.ClassicalLanglands.StackLineBundle

/-!
# Constant line bundles on a stack

Two modules on a stack with isomorphic values at a point agree on every stack mapping to it through
the point. Tensor products of line bundles are line bundles, and the classes of constant line
bundles are multiplicative in the line.

## Main results

* `AlgebraicGeometry.StackModule.IsLineBundle.tensor`.
* `AlgebraicGeometry.StackModule.isLineBundle_const`.
* `AlgebraicGeometry.StackModule.pullbackIsoOfPoint`, `constTensorIso`, `pullbackConstIso`.
* `AlgebraicGeometry.StackModule.constClass_tensor`, `constClass_dual`.
* `AlgebraicGeometry.StackModule.IsLineBundle.class_pullbackAlong`, `constClass_pullbackAlong`.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits ClassicalLanglands.CurveBridge

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Pullbacks of line bundles are line bundles. -/
theorem isLocallyFreeOfRank_one_pullback (g : X ⟶ Y) {M : Y.Modules}
    (hM : IsLocallyFreeOfRank 1 M) : IsLocallyFreeOfRank 1 ((pullback g).obj M) :=
  isLocallyFreeOfRank_of_frames fun x => by
    have := hM.isVectorBundle.isQuasicoherent
    obtain ⟨U, hx, e, he⟩ := exists_frame_fin hM (g.base x)
    exact ⟨g ⁻¹ᵁ U, _, hx, IsFrame.pullback g he⟩

/-- Tensor products of line bundles are line bundles. -/
theorem isLocallyFreeOfRank_one_tensorObj {M N : X.Modules} (hM : IsLocallyFreeOfRank 1 M)
    (hN : IsLocallyFreeOfRank 1 N) : IsLocallyFreeOfRank 1 (tensorObj M N) :=
  isLocallyFreeOfRank_of_frames fun x => by
    obtain ⟨U, hx, e, he⟩ := exists_frame_fin hM x
    obtain ⟨V, hxV, e', he'⟩ := exists_frame_fin hN x
    exact ⟨U ⊓ V, _, ⟨hx, hxV⟩, ((isFrame_res he inf_le_left).tmul
      (isFrame_res he' inf_le_right)).reindex
        (finProdFinEquiv.symm : Fin (1 * 1) ≃ Fin 1 × Fin 1)⟩

/-- Duals of line bundles are line bundles. -/
theorem isLocallyFreeOfRank_one_dual {M : X.Modules} (hM : IsLocallyFreeOfRank 1 M) :
    IsLocallyFreeOfRank 1 (dual M) :=
  isLocallyFreeOfRank_of_frames fun x => by
    classical
    obtain ⟨U, hx, e, he⟩ := exists_frame_fin hM x
    exact ⟨U, _, hx, he.isFrame_dualFrame⟩

/-- The inverse image along a composite, on pulled back sections. -/
theorem pullbackComp_inv_app_pullbackSec {Z : Scheme.{u}} (g : X ⟶ Y) (g' : Y ⟶ Z) (M : Z.Modules)
    (U : Z.Opens) (x : Γ(M, U)) :
    ((pullbackComp g g').inv.app M).app ((g ≫ g') ⁻¹ᵁ U) (pullbackSec (g ≫ g') M U x) =
      pullbackSec g _ (g' ⁻¹ᵁ U) (pullbackSec g' M U x) := by
  have hsec : ∀ {W W' : Scheme.{u}} (q : W ⟶ W') (N : W'.Modules) (U : W'.Opens) (y : Γ(N, U)),
      pullbackSec q N U y = pullbackSectionHom q N (le_refl (q ⁻¹ᵁ U)) y :=
    fun q N U y => (res_self _).symm
  refine (congrArg (((pullbackComp g g').inv.app M).app _) ((hsec _ _ _ _).trans
    (pullbackComp_hom_pullbackSection g g' M (le_refl (g' ⁻¹ᵁ U))
      (le_refl (g ⁻¹ᵁ (g' ⁻¹ᵁ U))) x).symm)).trans ?_
  refine (congr(($((pullbackComp g g').hom_inv_id_app M)).app _ $(rfl))).trans ?_
  exact ((hsec g _ _ _).trans
    (congrArg (pullbackSectionHom g _ (le_refl (g ⁻¹ᵁ (g' ⁻¹ᵁ U)))) (hsec g' M U x))).symm

/-- The pullback of a product, followed by a tensor product of maps, on products. -/
theorem tensorPullback_tensorMap_pullbackSec (g : X ⟶ Y) {M N : Y.Modules} {M' N' : X.Modules}
    (l : (pullback g).obj M ⟶ M') (m : (pullback g).obj N ⟶ N') {U : Y.Opens} (x : Γ(M, U))
    (y : Γ(N, U)) :
    (tensorPullback g M N ≫ tensorMap l m).app (g ⁻¹ᵁ U) (pullbackSec g _ U (tmul x y)) =
      tmul (l.app _ (pullbackSec g M U x)) (m.app _ (pullbackSec g N U y)) :=
  (congrArg ((tensorMap l m).app (g ⁻¹ᵁ U)) (tensorPullback_pullbackSec g x y)).trans
    (ClassicalLanglands.CurveBridge.tensorMap_app_tmul _ _ _ _)

/-- A map of modules forms a square with the identifications along a composite. -/
theorem isPullbackSquare_pullbackCompCongrIso {Z : Scheme.{u}} {g : X ⟶ Y} {g' : Y ⟶ Z}
    {g'' : X ⟶ Z} (e : g ≫ g' = g'') {M N : Z.Modules} (u : M ⟶ N) :
    IsPullbackSquare g ((pullback g').map u) ((pullback g'').map u)
      (pullbackCompCongrIso e M).hom (pullbackCompCongrIso e N).hom := by
  subst e
  rw [pullbackCompCongrIso_rfl, pullbackCompCongrIso_rfl]
  exact (pullbackComp g g').hom.naturality u

/-- The map out of the inverse image of a tensor product given by maps out of those of the
factors. -/
def tensorPullbackMap (g : X ⟶ Y) {M N : Y.Modules} {M' N' : X.Modules}
    (l : (pullback g).obj M ⟶ M') (m : (pullback g).obj N ⟶ N') :
    (pullback g).obj (tensorObj M N) ⟶ tensorObj M' N' :=
  tensorPullback g M N ≫ tensorMap l m

/-- The comparison maps of tensor products form squares. -/
theorem isPullbackSquare_tensorPullback {Z : Scheme.{u}} {g : X ⟶ Y} {g' : Y ⟶ Z} {g'' : X ⟶ Z}
    (e : g ≫ g' = g'') (M N : Z.Modules) :
    IsPullbackSquare g (tensorPullback g' M N) (tensorPullback g'' M N)
      (pullbackCompCongrIso e (tensorObj M N)).hom
      (tensorPullbackMap g (pullbackCompCongrIso e M).hom (pullbackCompCongrIso e N).hom) :=
  tensorPullback_comp g g' e M N

end Scheme.Modules

namespace StackModule

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- The comparison map of an arrow equal to a composite. -/
theorem map_eq_comp (L : StackModule π) {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c)
    (e : h = f ≫ g) :
    L.map h = (pullbackCongr (show (π.map h).left = (π.map f).left ≫ (π.map g).left by
        rw [e, π.map_comp]; rfl)).hom.app (L.obj c) ≫
      (pullbackComp (π.map f).left (π.map g).left).inv.app (L.obj c) ≫
        (Scheme.Modules.pullback (π.map f).left).map (L.map g) ≫ L.map f := by
  have key : ∀ {h' : a ⟶ c} (_ : f ≫ g = h')
      (w : (π.map h').left = (π.map f).left ≫ (π.map g).left),
      L.map h' = (pullbackCongr w).hom.app (L.obj c) ≫
        (pullbackComp (π.map f).left (π.map g).left).inv.app (L.obj c) ≫
          (Scheme.Modules.pullback (π.map f).left).map (L.map g) ≫ L.map f := by
    rintro _ rfl w
    exact (L.map_comp_eq f g).trans
      (congrArg (· ≫ _) (eq_of_heq (Scheme.Modules.heq_pullbackCongr _ rfl HEq.rfl _ _)))
  exact key e.symm _

/-- A comparison map along a composite, on pulled back sections. -/
theorem comp_map_pullbackSec (N : StackModule π) {a b c : Y} (f : a ⟶ b) (g : b ⟶ c)
    (U : (π.obj c).left.Opens) (z : Γ(N.obj c, U)) :
    ((pullbackCongr (rfl : (π.map f).left ≫ (π.map g).left = _)).hom.app _ ≫
        (pullbackComp (π.map f).left (π.map g).left).inv.app _ ≫
        (Scheme.Modules.pullback (π.map f).left).map (N.map g) ≫ N.map f).app
      (((π.map f).left ≫ (π.map g).left) ⁻¹ᵁ U)
      (pullbackSec ((π.map f).left ≫ (π.map g).left) (N.obj c) U z) =
    (N.map f).app _ (pullbackSec (π.map f).left _ ((π.map g).left ⁻¹ᵁ U)
      ((N.map g).app _ (pullbackSec (π.map g).left _ U z))) :=
  (congrArg (((Scheme.Modules.pullback (π.map f).left).map (N.map g) ≫ N.map f).app
    ((π.map f).left ⁻¹ᵁ ((π.map g).left ⁻¹ᵁ U)))
    (pullbackComp_inv_app_pullbackSec (π.map f).left (π.map g).left _ U z)).trans
    (pullback_map_comp_pullbackSec _ _ _ _)

/-- Tensor products of line bundles on a stack are line bundles. -/
theorem IsLineBundle.tensor {L M : StackModule π} (hL : L.IsLineBundle) (hM : M.IsLineBundle) :
    (L.tensor M).IsLineBundle where
  isLocallyFree y := isLocallyFreeOfRank_one_tensorObj (hL.isLocallyFree y) (hM.isLocallyFree y)

variable (π) in
/-- A constant module with invertible value is a line bundle. -/
theorem isLineBundle_const {M : B.Modules} (hM : IsLocallyFreeOfRank 1 M) :
    haveI := hM.isVectorBundle.isQuasicoherent
    (StackModule.const π M).IsLineBundle :=
  ⟨fun _ => isLocallyFreeOfRank_one_pullback _ hM⟩

/-- The comparison maps of a constant module are the identifications along composites. -/
theorem const_map (M : B.Modules) [M.IsQuasicoherent] {a b : Y} (f : a ⟶ b) :
    (StackModule.const π M).map f = (pullbackCompCongrIso (Over.w (π.map f)) M).hom :=
  (pullbackCompCongrIso_hom _ _).symm

variable (π) in
/-- Isomorphic modules give isomorphic constant modules. -/
def constIso {M N : B.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (e : M ≅ N) :
    StackModule.const π M ≅ StackModule.const π N :=
  isoOfSquare (fun _ => (Scheme.Modules.pullback _).mapIso e) fun f => by
    rw [const_map, const_map]
    exact isPullbackSquare_pullbackCompCongrIso _ e.hom

variable (π) in
/-- The constant module of a tensor product is the tensor product of the constant modules. -/
def constTensorIso (M N : B.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    StackModule.const π (Scheme.Modules.tensorObj M N) ≅
      (StackModule.const π M).tensor (StackModule.const π N) :=
  isoOfSquare (fun y => @asIso _ _ _ _ (tensorPullback (π.obj y).hom M N)
    (Checks.ModulePullback.isIso_tensorPullback _ _ _)) fun f => by
      have h : ((StackModule.const π M).tensor (StackModule.const π N)).map f =
          tensorPullbackMap _ (pullbackCompCongrIso (Over.w (π.map f)) M).hom
            (pullbackCompCongrIso (Over.w (π.map f)) N).hom :=
        congrArg₂ (tensorPullbackMap _) (const_map M f) (const_map N f)
      rw [const_map, h]
      exact isPullbackSquare_tensorPullback _ M N

/-- A square of maps transported along two factorisations. -/
theorem square_of_cancel {C D : Type*} [Category C] [Category D] (p : D ⥤ C) {A A' T T' : C}
    {N N' M M' : D} (Lb : M ⟶ N) [IsIso Lb] (L'b : M' ⟶ N') (Ub : M ⟶ M') (k : T ⟶ p.obj M)
    [IsIso k] (k' : T' ⟶ p.obj M') (Ua : T ⟶ T') (La : T ⟶ A) [IsIso La] (L'a : T' ⟶ A')
    (l : p.obj N ⟶ A) (l' : p.obj N' ⟶ A') (hk : La = k ≫ p.map Lb ≫ l)
    (hk' : L'a = k' ≫ p.map L'b ≫ l') (nat : Ua ≫ k' = k ≫ p.map Ub) :
    p.map (inv Lb ≫ Ub ≫ L'b) ≫ l' = l ≫ inv La ≫ Ua ≫ L'a := by
  rw [← cancel_epi (k ≫ p.map Lb)]
  simp -implicitDefEqProofs only [Category.assoc]
  rw [← reassoc_of% hk, IsIso.hom_inv_id_assoc, hk', reassoc_of% nat,
    ← p.map_comp_assoc Lb, IsIso.hom_inv_id_assoc, p.map_comp, Category.assoc]

variable {Z : Type w'} [Category.{v'} Z]

/-- Two modules with isomorphic values at a point are isomorphic on every stack that maps through
the point. -/
def pullbackIsoOfPoint (L L' : StackModule π) (Φ : Z ⥤ Y) (y₀ : Y) (t : ∀ z, Φ.obj z ⟶ y₀)
    (ht : ∀ {a b : Z} (g : a ⟶ b), Φ.map g ≫ t b = t a) (u : L.obj y₀ ≅ L'.obj y₀) :
    L.pullback Φ ≅ L'.pullback Φ :=
  isoMk (fun z => (asIso (L.map (t z))).symm ≪≫
      (Scheme.Modules.pullback (π.map (t z)).left).mapIso u ≪≫
        @asIso _ _ _ _ _ (L'.isIso_map (t z)))
    fun {a b} g => by
      let k := (pullbackCongr (show (π.map (t a)).left =
          (π.map (Φ.map g)).left ≫ (π.map (t b)).left by
        rw [← ht g, π.map_comp]; rfl)).hom ≫
        (pullbackComp (π.map (Φ.map g)).left (π.map (t b)).left).inv
      exact square_of_cancel (Scheme.Modules.pullback (π.map (Φ.map g)).left)
        (L.map (t b)) (L'.map (t b)) ((Scheme.Modules.pullback (π.map (t b)).left).map u.hom)
        (k.app (L.obj y₀)) (k.app (L'.obj y₀))
        ((Scheme.Modules.pullback (π.map (t a)).left).map u.hom) (L.map (t a)) (L'.map (t a))
        (L.map (Φ.map g)) (L'.map (Φ.map g))
        ((L.map_eq_comp _ _ _ (ht g).symm).trans (Category.assoc _ _ _).symm)
        ((L'.map_eq_comp _ _ _ (ht g).symm).trans (Category.assoc _ _ _).symm)
        (k.naturality u.hom)

variable (π) in
/-- The class of a constant line bundle. -/
def constClass {M : B.Modules} (hM : IsLocallyFreeOfRank 1 M) : (IsoClass π)ˣ :=
  (isLineBundle_const π hM).class

/-- Lines that are isomorphic give constant line bundles of one class. -/
theorem constClass_congr {M N : B.Modules} (hM : IsLocallyFreeOfRank 1 M)
    (hN : IsLocallyFreeOfRank 1 N) (e : M ≅ N) : constClass π hM = constClass π hN :=
  have := hM.isVectorBundle.isQuasicoherent
  have := hN.isVectorBundle.isQuasicoherent
  ((isLineBundle_const π hM).class_eq_iff (isLineBundle_const π hN)).2 ⟨constIso π e⟩

/-- The class of a constant tensor product of lines is the product of their classes. -/
theorem constClass_tensor {M N : B.Modules} (hM : IsLocallyFreeOfRank 1 M)
    (hN : IsLocallyFreeOfRank 1 N) :
    constClass π (isLocallyFreeOfRank_one_tensorObj hM hN) =
      constClass π hM * constClass π hN :=
  have := hM.isVectorBundle.isQuasicoherent
  have := hN.isVectorBundle.isQuasicoherent
  (isLineBundle_const π (isLocallyFreeOfRank_one_tensorObj hM hN)).class_eq_mul
    (isLineBundle_const π hM) (isLineBundle_const π hN) (constTensorIso π M N)

/-- The class of the constant dual line is the inverse class. -/
theorem constClass_dual {M : B.Modules} (hM : IsLocallyFreeOfRank 1 M) :
    constClass π (isLocallyFreeOfRank_one_dual hM) = (constClass π hM)⁻¹ := by
  let hO := isLocallyFreeOfRank_of_frames (X := B) (M := structureModule B) (n := 1) fun x => by
    refine ⟨⊤, fun _ => (1 : Γ(B, ⊤)), trivial, fun V h => ?_⟩
    convert! (Equiv.funUnique (Fin 1) Γ(B, V)).bijective using 1
    funext a
    simp -implicitDefEqProofs only [Fin.sum_univ_one]
    exact (congrArg (a 0 * ·) (map_one (B.presheaf.map (homOfLE h).op).hom)).trans (mul_one _)
  have hone : constClass π hO = 1 := by
    have h := (constClass_tensor (π := π) hO hO).symm.trans
      (constClass_congr _ hO (tensorUnitIso (structureModule B)))
    exact mul_eq_left.1 h
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← constClass_tensor hM (isLocallyFreeOfRank_one_dual hM), ← hone]
  exact constClass_congr _ _
    (@asIso _ _ _ _ (dualEval M) (isIso_dualEval (exists_frame_fin hM)))

variable {π' : Z ⥤ Over B}

/-- Inverse images along equal maps of stacks agree. -/
theorem pullbackAlong_congr (L : StackModule π) {F F' : Z ⥤ Y} (e : F = F') (h : F ⋙ π = π')
    (h' : F' ⋙ π = π') : L.pullbackAlong F h = L.pullbackAlong F' h' := by
  subst e
  rfl

/-- Inverse images of line bundles along maps of stacks over the base are line bundles. -/
theorem IsLineBundle.pullbackAlong {L : StackModule π} (hL : L.IsLineBundle) (F : Z ⥤ Y)
    (h : F ⋙ π = π') : (L.pullbackAlong F h).IsLineBundle := by
  subst h
  exact hL.pullback_coherent F

/-- The class of an inverse image along a map of stacks over the base. -/
theorem IsLineBundle.class_pullbackAlong {L : StackModule π} (hL : L.IsLineBundle) (F : Z ⥤ Y)
    (h : F ⋙ π = π') : (hL.pullbackAlong F h).class =
      Units.map (h ▸ IsoClass.pullback F : IsoClass π →* IsoClass π') hL.class := by
  subst h
  exact Units.ext rfl

/-- The inverse image of a constant module is constant. -/
def pullbackConstIso (M : B.Modules) [M.IsQuasicoherent] (F : Z ⥤ Y) :
    (StackModule.const π M).pullback F ≅ StackModule.const (F ⋙ π) M :=
  isoOfSquare (fun _ => Iso.refl _) fun f => by
    have h : (StackModule.const (F ⋙ π) M).map f = ((StackModule.const π M).pullback F).map f :=
      (const_map M f).trans (const_map M (F.map f)).symm
    rw [h]
    exact isPullbackSquare_id _ _

/-- The inverse image of a constant class is constant. -/
theorem constClass_pullbackAlong {M : B.Modules} (hM : IsLocallyFreeOfRank 1 M) (F : Z ⥤ Y)
    (h : F ⋙ π = π') :
    Units.map (h ▸ IsoClass.pullback F : IsoClass π →* IsoClass π') (constClass π hM) =
      constClass π' hM := by
  subst h
  have := hM.isVectorBundle.isQuasicoherent
  exact ((isLineBundle_const π hM).class_pullbackAlong F rfl).symm.trans
    ((IsLineBundle.class_eq_iff _ (isLineBundle_const _ hM)).2 ⟨pullbackConstIso M F⟩)

end StackModule

end AlgebraicGeometry
