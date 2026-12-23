import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleOperations

/-!
# Pullback of tensor products, duals and exterior powers of vector bundles

A map of modules which carries frames to frames is an isomorphism. So the comparison maps of
pullback with tensor products, duals and exterior powers are isomorphisms for vector bundles.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_of_frames`.
* `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.isIso_tensorPullback`,
  `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.isIso_dualPullback`,
  `AlgebraicGeometry.Scheme.Modules.IsVectorBundle.isIso_detPullback`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry TensorProduct Module

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge

variable {X Y : Scheme.{u}}

/-- The sections of the structure sheaf of rings form a commutative ring. -/
local instance instCommRingSections {Z : Scheme.{u}} (U : (Opens Z)ᵒᵖ) : CommRing (Z.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (CommRing Γ(Z, U.unop))

/-- A map of modules carrying frames to frames around every point is an isomorphism. -/
theorem isIso_of_frames {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (ι : Type) (_ : Fintype ι) (e : ι → Γ(M, U)),
      IsFrame M e ∧ IsFrame N fun i => φ.app U (e i)) : IsIso φ := by
  choose U hxU ι hι e he he' using h
  have hbij : ∀ x (V : X.Opens), V ≤ U x → Function.Bijective (φ.app V) := fun x V hV => by
    refine (Function.Bijective.of_comp_iff _ (he x V hV)).1 ?_
    refine (congrArg Function.Bijective (funext fun a => ?_)).mp (he' x V hV)
    refine Eq.symm ((map_sum (φ.app V).hom _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
    refine (Hom.app_smul φ (a i) _).trans (congrArg (a i • ·) ?_)
    exact ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hV).op) (e x i)
  have hres : ∀ {V W : X.Opens} (hW : W ≤ V) (s : Γ(M, V)),
      φ.app W (M.res hW s) = N.res hW (φ.app V s) := fun hW s =>
    ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hW).op) s
  have hinj : ∀ V : X.Opens, Function.Injective (φ.app V) := fun V s s' hs => by
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun x : X => V ⊓ U x) V
      (fun _ => homOfLE inf_le_left) (fun x hx => Opens.mem_iSup.mpr ⟨x, hx, hxU x⟩) s s' fun x => ?_
    refine (hbij x _ inf_le_right).1 ?_
    exact (hres inf_le_left s).trans ((congrArg (N.res inf_le_left) hs).trans
      (hres inf_le_left s').symm)
  refine Hom.isIso_iff_isIso_app.2 fun V => (ConcreteCategory.isIso_iff_bijective _).2
    ⟨hinj V, fun t => ?_⟩
  choose s hs using fun x : X => (hbij x (V ⊓ U x) inf_le_right).2 (N.res inf_le_left t)
  let F : TopCat.Sheaf Ab.{u} X := ⟨M.presheaf, M.isSheaf⟩
  let s' : ∀ x : X, F.obj.obj (op (V ⊓ U x)) := s
  obtain ⟨σ, hσ, -⟩ := F.existsUnique_gluing' (fun x : X => V ⊓ U x) V
    (fun _ => homOfLE inf_le_left) (fun x hx => Opens.mem_iSup.mpr ⟨x, hx, hxU x⟩) s'
    fun x y => hinj _ <| by
      refine (hres inf_le_left (s x)).trans ?_
      refine Eq.trans ?_ (hres inf_le_right (s y)).symm
      rw [hs, hs, res_res, res_res]
  refine ⟨σ, TopCat.Sheaf.eq_of_locally_eq' ⟨N.presheaf, N.isSheaf⟩ (fun x : X => V ⊓ U x) V
    (fun _ => homOfLE inf_le_left) (fun x hx => Opens.mem_iSup.mpr ⟨x, hx, hxU x⟩) _ _ fun x => ?_⟩
  refine ((hres inf_le_left (σ : Γ(M, V))).symm.trans ?_).trans (hs x)
  exact congrArg (φ.app (V ⊓ U x)) (hσ x)

/-- The pulled back sections of a frame form a frame of the pullback. -/
theorem isFrame_pullbackSec (g : X ⟶ Y) {M : Y.Modules} [M.IsQuasicoherent] {ι : Type}
    [Fintype ι] {U : Y.Opens} {e : ι → Γ(M, U)} (he : IsFrame M e) :
    IsFrame ((Scheme.Modules.pullback g).obj M) fun i => pullbackSec g M U (e i) := by
  convert he.pullback g using 1
  funext i
  exact (res_self (M := (Scheme.Modules.pullback g).obj M) (pullbackSec g M U (e i))).symm

/-- An adjoint map on pulled back sections. -/
theorem homEquiv_symm_app_pullbackSec (g : X ⟶ Y) {E : Y.Modules} {Q : X.Modules}
    (ψ : E ⟶ (pushforward g).obj Q) (U : Y.Opens) (x : Γ(E, U)) :
    (((pullbackPushforwardAdjunction g).homEquiv _ _).symm ψ).app (g ⁻¹ᵁ U)
        (pullbackSec g E U x) = ψ.app U x :=
  congrArg (fun φ : E ⟶ (pushforward g).obj Q => φ.app U x)
    (((pullbackPushforwardAdjunction g).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply ((pullbackPushforwardAdjunction g).homEquiv _ _) ψ))

/-- A map out of an associated sheaf on the images of sections of the presheaf. -/
theorem sheafifyLift_app_section {P : Presheaves X} {Q : X.Modules} (φ : P ⟶ Q.val)
    (U : X.Opens) (x : P.obj (op U)) :
    (sheafifyLift φ).app U ((toSheafify P).app (op U) x) = φ.app (op U) x :=
  congrArg (fun ψ : P ⟶ Q.val => ψ.app (op U) x)
    (Equiv.apply_symm_apply
      (_root_.PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)) φ)

/-- The comparison map of tensor products on products of pulled back sections. -/
theorem tensorPullback_app_tmul (g : X ⟶ Y) (M N : Y.Modules) (U : Y.Opens) (m : Γ(M, U))
    (n : Γ(N, U)) :
    (tensorPullback g M N).app (g ⁻¹ᵁ U) (pullbackSec g (Scheme.Modules.tensorObj M N) U (tmul m n)) =
      tmul (pullbackSec g M U m) (pullbackSec g N U n) := by
  refine (homEquiv_symm_app_pullbackSec g _ U (tmul m n)).trans ?_
  exact sheafifyLift_app_section
    (P := MonoidalCategory.tensorObj (C := Presheaves Y) M.val N.val) _ U (m ⊗ₜ[Γ(Y, U)] n)

/-- The comparison map of duals on pulled back functionals. -/
theorem dualPullback_app_pullbackSec (g : X ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (φ : functionals M U) :
    (dualPullback g M).app (g ⁻¹ᵁ U) (pullbackSec g (Scheme.Modules.dual M) U φ) =
      (show Γ(Scheme.Modules.dual ((Scheme.Modules.pullback g).obj M), g ⁻¹ᵁ U) from
        pullbackFunctional g φ) :=
  homEquiv_symm_app_pullbackSec g (E := Scheme.Modules.dual M) _ U φ

/-- The comparison map of exterior powers on wedges of pulled back sections. -/
theorem detPullback_app_wedge (g : X ⟶ Y) (M : Y.Modules) {r : ℕ} (U : Y.Opens)
    (m : Fin r → Γ(M, U)) :
    (detPullback g M r).app (g ⁻¹ᵁ U)
        (pullbackSec g (Scheme.Modules.det M r) U (wedge (exteriorPower.ιMulti Γ(Y, U) r m))) =
      wedge (exteriorPower.ιMulti Γ(X, g ⁻¹ᵁ U) r fun j => pullbackSec g M U (m j)) := by
  refine (homEquiv_symm_app_pullbackSec g _ U _).trans ?_
  refine (sheafifyLift_app_section
    (P := _root_.PresheafOfModules.exteriorPower (R := Y.presheaf) M.val r) _ U (exteriorPower.ιMulti Γ(Y, U) r m)).trans ?_
  exact ModuleCat.exteriorPower.desc_mk _ m

/-- The value of a pulled back functional at a pulled back section. -/
theorem pullbackFunctional_pullbackSec (g : X ⟶ Y) {M : Y.Modules} {U : Y.Opens}
    (φ : functionals M U) (m : Γ(M, U)) :
    (pullbackFunctional g φ).1 ⟨g ⁻¹ᵁ U, le_rfl⟩ (pullbackSec g M U m) =
      g.app U (φ.1 ⟨U, le_rfl⟩ m) := by
  refine (congrArg (resRing _) (homEquiv_symm_app_pullbackSec g (extendFunctional g φ) U m)).trans ?_
  show resRing _ (pullbackValue g φ U m) = _
  rw [pullbackValue, ← φ.2 U (U ⊓ U) le_rfl inf_le_left m, appLE_resRing, resRing_resRing]
  exact ConcreteCategory.congr_hom (X.presheaf.map_id (op (g ⁻¹ᵁ U))) _

/-- The comparison map of tensor products is an isomorphism for vector bundles. -/
theorem IsVectorBundle.isIso_tensorPullback (g : X ⟶ Y) {M N : Y.Modules}
    (hM : M.IsVectorBundle) (hN : N.IsVectorBundle) : IsIso (tensorPullback g M N) := by
  have := hM.isQuasicoherent
  have := hN.isQuasicoherent
  have := (hM.tensorObj hN).isQuasicoherent
  refine isIso_of_frames _ fun x => ?_
  obtain ⟨U, hxU, n, e, he⟩ := exists_frame_of_isVectorBundle hM (g x)
  obtain ⟨V, hxV, m, e', he'⟩ := exists_frame_of_isVectorBundle hN (g x)
  have h₁ := he.restrict (inf_le_left : U ⊓ V ≤ U)
  have h₂ := he'.restrict (inf_le_right : U ⊓ V ≤ V)
  refine ⟨g ⁻¹ᵁ (U ⊓ V), ⟨hxU, hxV⟩, _, inferInstance, _,
    isFrame_pullbackSec g (h₁.tmul h₂), ?_⟩
  refine (congrArg (IsFrame _) (funext fun p => ?_)).mpr
    ((isFrame_pullbackSec g h₁).tmul (isFrame_pullbackSec g h₂))
  exact tensorPullback_app_tmul g M N (U ⊓ V) _ _

/-- The comparison map of duals is an isomorphism for vector bundles. -/
theorem IsVectorBundle.isIso_dualPullback (g : X ⟶ Y) {M : Y.Modules}
    (hM : M.IsVectorBundle) : IsIso (dualPullback g M) := by
  have := hM.isQuasicoherent
  have := hM.dual.isQuasicoherent
  refine isIso_of_frames _ fun x => ?_
  obtain ⟨U, hxU, n, e, he⟩ := exists_frame_of_isVectorBundle hM (g x)
  refine ⟨g ⁻¹ᵁ U, hxU, _, inferInstance, _, isFrame_pullbackSec g he.isFrame_dualFrame, ?_⟩
  have h' := isFrame_pullbackSec g he
  have heq : ∀ i, pullbackFunctional g (he.dualFrame i) = h'.dualFrame i := fun i =>
    (bijective_functionalsEval_of_isFrame h').1 <| (h'.basis le_rfl).ext fun j => by
      rw [h'.basis_apply]
      refine Eq.trans ?_ (h'.dualFrame_apply i j ⟨g ⁻¹ᵁ U, le_rfl⟩).symm
      refine (congrArg ((pullbackFunctional g (he.dualFrame i)).1 ⟨g ⁻¹ᵁ U, le_rfl⟩)
        (res_self (M := (Scheme.Modules.pullback g).obj M) _)).trans ?_
      refine (pullbackFunctional_pullbackSec g _ (e j)).trans ?_
      have hv := he.dualFrame_apply i j ⟨U, le_rfl⟩
      rw [show sectionRes M le_rfl (e j) = e j from res_self (e j)] at hv
      rw [hv]
      split_ifs <;> simp
  refine (congrArg (IsFrame _) (funext fun i => ?_)).mpr h'.isFrame_dualFrame
  exact (dualPullback_app_pullbackSec g M U (he.dualFrame i)).trans (heq i)

/-- The comparison map of exterior powers is an isomorphism for vector bundles. -/
theorem IsVectorBundle.isIso_detPullback (g : X ⟶ Y) {M : Y.Modules}
    (hM : M.IsVectorBundle) (r : ℕ) : IsIso (detPullback g M r) := by
  have := hM.isQuasicoherent
  have := (hM.det r).isQuasicoherent
  refine isIso_of_frames _ fun x => ?_
  obtain ⟨U, hxU, n, e, he⟩ := exists_frame_of_isVectorBundle hM (g x)
  refine ⟨g ⁻¹ᵁ U, hxU, _, inferInstance, _, isFrame_pullbackSec g (he.exteriorPower r), ?_⟩
  refine (congrArg (IsFrame _) (funext fun t => ?_)).mpr
    ((isFrame_pullbackSec g he).exteriorPower r)
  exact detPullback_app_wedge g M U _

end AlgebraicGeometry.Scheme.Modules
