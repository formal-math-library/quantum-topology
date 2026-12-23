import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# Pullback of modules commutes with tensor products

`AlgebraicGeometry.Scheme.Modules.tensorPullback` is the canonical map `g^*(M ⊗ N) → g^*M ⊗ g^*N`
for a morphism `g` of schemes. It is an isomorphism for all sheaves of modules, without a condition
of quasi-coherence.

A map out of a pullback is the same as a map on pulled back sections. This is applied to one factor
at a time: a section of the other factor over an open `D` turns a bilinear map with values in `Q`
into a map with values in the extension `j_* j^* Q` of `Q` from `D`.

## Main results

* `Checks.ModulePullback.tensor_pullback_hom_ext`, `Checks.ModulePullback.exists_tensor_lift`: maps
  out of `g^*M ⊗ g^*N` are the maps from `M ⊗ N` to a direct image.
* `Checks.ModulePullback.isIso_tensorPullback`: the canonical map is an isomorphism.
-/

universe u

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Checks.ModulePullback

variable {X Y : Scheme.{u}} {g : X ⟶ Y}

/-- Restriction of functions in two steps. -/
theorem map_map {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (r : Γ(X, U)) :
    X.presheaf.map (homOfLE h').op (X.presheaf.map (homOfLE h).op r) =
      X.presheaf.map (homOfLE (h'.trans h)).op r := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- Multiplication by a function on `D` on the extension from `D`. -/
def scale {D : X.Opens} (Q : X.Modules) (r : Γ(X, D)) : extendOpen D Q ⟶ extendOpen D Q :=
  homOfSections
    (fun W => ((extendEquiv D Q W).symm.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _
      (X.presheaf.map (homOfLE (inf_le_left : D ⊓ W ≤ D)).op r))).comp
        (extendEquiv D Q W).toAddMonoidHom)
    (fun {W V} h x => by
      apply (extendEquiv D Q V).injective
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        extendEquiv_res, AddEquiv.apply_symm_apply, DistribSMul.toAddMonoidHom_apply]
      rw [res_smul, map_map])
    (fun W r' x => by
      apply (extendEquiv D Q W).injective
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        extendEquiv_smul, AddEquiv.apply_symm_apply, DistribSMul.toAddMonoidHom_apply]
      exact smul_comm _ _ _)

/-- The values of the multiplication by a function. -/
theorem extendEquiv_scale {D : X.Opens} {Q : X.Modules} (r : Γ(X, D)) (W : X.Opens)
    (x : Γ(extendOpen D Q, W)) :
    extendEquiv D Q W ((scale Q r).app W x) =
      X.presheaf.map (homOfLE (inf_le_left : D ⊓ W ≤ D)).op r • extendEquiv D Q W x :=
  (extendEquiv D Q W).apply_symm_apply _

/-- Semilinear maps from the sections of `M` to those of `Q` over `D` extend to the pullback
of `M`. -/
theorem exists_lift {M : Y.Modules} {Q : X.Modules} {D : X.Opens}
    (h : ∀ V : Y.Opens, Γ(M, V) →+ Γ(Q, D ⊓ g ⁻¹ᵁ V))
    (hres : ∀ {V V' : Y.Opens} (i : V' ≤ V) (m : Γ(M, V)),
      h V' (M.res i m) = Q.res (inf_le_inf_left D (g.preimage_mono i)) (h V m))
    (hsmul : ∀ (V : Y.Opens) (r : Γ(Y, V)) (m : Γ(M, V)), h V (r • m) =
      X.presheaf.map (homOfLE (inf_le_right : D ⊓ g ⁻¹ᵁ V ≤ g ⁻¹ᵁ V)).op (g.app V r) • h V m) :
    ∃ f : (pullback g).obj M ⟶ extendOpen D Q, ∀ (V : Y.Opens) (m : Γ(M, V)),
      extendEquiv D Q (g ⁻¹ᵁ V) (f.app (g ⁻¹ᵁ V) (pullbackSec g M V m)) = h V m := by
  let ψ : M ⟶ (pushforward g).obj (extendOpen D Q) := homOfSections
    (fun V => (extendEquiv D Q (g ⁻¹ᵁ V)).symm.toAddMonoidHom.comp (h V))
    (fun {V V'} i m => by
      apply (extendEquiv D Q (g ⁻¹ᵁ V')).injective
      refine ((extendEquiv D Q (g ⁻¹ᵁ V')).apply_symm_apply _).trans ((hres i m).trans ?_)
      refine Eq.trans ?_ (extendEquiv_res (g.preimage_mono i) _).symm
      exact congrArg _ ((extendEquiv D Q (g ⁻¹ᵁ V)).apply_symm_apply _).symm)
    (fun V r m => by
      apply (extendEquiv D Q (g ⁻¹ᵁ V)).injective
      refine ((extendEquiv D Q (g ⁻¹ᵁ V)).apply_symm_apply _).trans ((hsmul V r m).trans ?_)
      refine Eq.trans ?_ (extendEquiv_smul (g.app V r) _).symm
      exact congrArg _ ((extendEquiv D Q (g ⁻¹ᵁ V)).apply_symm_apply _).symm)
  refine ⟨((pullbackPushforwardAdjunction g).homEquiv _ _).symm ψ, fun V m => ?_⟩
  rw [homEquiv_symm_pullbackSec]
  exact (extendEquiv D Q (g ⁻¹ᵁ V)).apply_symm_apply _

/-- Maps of modules commute with restriction. -/
theorem app_res {A B : X.Modules} (φ : A ⟶ B) {U V : X.Opens} (h : V ≤ U) (a : Γ(A, U)) :
    φ.app V (A.res h a) = B.res h (φ.app U a) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) a

/-- Restriction of pure tensors. -/
theorem res_pure {A B : X.Modules} {U V : X.Opens} (h : V ≤ U) (a : Γ(A, U)) (b : Γ(B, U)) :
    (tensorObj A B).res h (tmul a b) = tmul (A.res h a) (B.res h b) :=
  res_tmul h a b

/-- A map out of a tensor product with the first factor fixed. -/
theorem exists_applyLeft {A B Q : X.Modules} (φ : tensorObj A B ⟶ Q) {D : X.Opens} (a : Γ(A, D)) :
    ∃ f : B ⟶ extendOpen D Q, ∀ (W : X.Opens) (b : Γ(B, W)), extendEquiv D Q W (f.app W b) =
      φ.app (D ⊓ W) (tmul (A.res inf_le_left a) (B.res inf_le_right b)) := by
  refine ⟨homOfSections (fun W => (extendEquiv D Q W).symm.toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun b => φ.app (D ⊓ W)
        (tmul (A.res inf_le_left a) (B.res inf_le_right b)))
      fun b b' => by
        refine Eq.trans (congrArg _ ?_) (map_add _ _ _)
        exact (congrArg _ (map_add _ _ _)).trans (tmul_add_right _ _ _))) ?_ ?_, fun W b =>
    (extendEquiv D Q W).apply_symm_apply _⟩
  · intro W V h b
    apply (extendEquiv D Q V).injective
    refine ((extendEquiv D Q V).apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (extendEquiv_res h _).symm
    refine Eq.trans ?_ (congrArg _ ((extendEquiv D Q W).apply_symm_apply _).symm)
    change φ.app _ _ = Q.res _ (φ.app _ _)
    rw [← app_res, res_pure, res_res, res_res, res_res]
  · intro W r b
    apply (extendEquiv D Q W).injective
    refine ((extendEquiv D Q W).apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (extendEquiv_smul r _).symm
    refine Eq.trans ?_ (congrArg _ ((extendEquiv D Q W).apply_symm_apply _).symm)
    change φ.app _ _ = _ • φ.app _ _
    rw [res_smul, tmul_smul_right, Hom.app_smul]

/-- A map out of a tensor product with the second factor fixed. -/
theorem exists_applyRight {A B Q : X.Modules} (φ : tensorObj A B ⟶ Q) {D : X.Opens} (b : Γ(B, D)) :
    ∃ f : A ⟶ extendOpen D Q, ∀ (W : X.Opens) (a : Γ(A, W)), extendEquiv D Q W (f.app W a) =
      φ.app (D ⊓ W) (tmul (A.res inf_le_right a) (B.res inf_le_left b)) := by
  obtain ⟨f, hf⟩ := exists_applyLeft (tensorSwapHom B A ≫ φ) b
  refine ⟨f, fun W a => (hf W a).trans ?_⟩
  rw [Hom.comp_app, ConcreteCategory.comp_apply, tensorSwapHom_tmul]

/-- **Maps out of the tensor product of two pullbacks** agree when they agree on the products of
pulled back sections. -/
theorem tensor_pullback_hom_ext {M N : Y.Modules} {Q : X.Modules}
    {φ ψ : tensorObj ((pullback g).obj M) ((pullback g).obj N) ⟶ Q}
    (h : ∀ (U : Y.Opens) (m : Γ(M, U)) (n : Γ(N, U)),
      φ.app (g ⁻¹ᵁ U) (tmul (pullbackSec g M U m) (pullbackSec g N U n)) =
        ψ.app (g ⁻¹ᵁ U) (tmul (pullbackSec g M U m) (pullbackSec g N U n))) :
    φ = ψ := by
  have hr : ∀ (L : Y.Modules) {U V : Y.Opens} (i : V ≤ U) (l : Γ(L, U)),
      ((pullback g).obj L).res (g.preimage_mono i) (pullbackSec g L U l) =
        pullbackSec g L V (L.res i l) := fun L _ _ i l => res_pullbackSec g L i l
  -- the second section is pulled back
  have h₁ : ∀ (U : Y.Opens) (n : Γ(N, U)) (W : X.Opens) (x : Γ((pullback g).obj M, W)),
      φ.app (g ⁻¹ᵁ U ⊓ W) (tmul (((pullback g).obj M).res inf_le_right x)
          (((pullback g).obj N).res inf_le_left (pullbackSec g N U n))) =
        ψ.app (g ⁻¹ᵁ U ⊓ W) (tmul (((pullback g).obj M).res inf_le_right x)
          (((pullback g).obj N).res inf_le_left (pullbackSec g N U n))) := by
    intro U n W x
    obtain ⟨f, hf⟩ := exists_applyRight φ (pullbackSec g N U n)
    obtain ⟨f', hf'⟩ := exists_applyRight ψ (pullbackSec g N U n)
    have he : f = f' := pullback_sec_hom_ext fun V m => by
      apply (extendEquiv _ _ _).injective
      rw [hf, hf']
      have := h (U ⊓ V) (M.res inf_le_right m) (N.res inf_le_left n)
      rw [← hr, ← hr] at this
      exact this
    rw [← hf, ← hf', he]
  refine tensorObj_hom_ext fun W x y => ?_
  obtain ⟨f, hf⟩ := exists_applyLeft φ x
  obtain ⟨f', hf'⟩ := exists_applyLeft ψ x
  have he : f = f' := pullback_sec_hom_ext fun U n => by
    apply (extendEquiv _ _ _).injective
    rw [hf, hf']
    have := congrArg (Q.res (inf_comm W (g ⁻¹ᵁ U)).le) (h₁ U n W x)
    rw [← app_res, ← app_res, res_pure, res_res, res_res] at this
    exact this
  have key := congrArg (Q.res (le_inf le_rfl le_rfl : W ≤ W ⊓ W)) ((hf W y).symm.trans
    ((congrArg (fun f => extendEquiv W Q W (f.app W y)) he).trans (hf' W y)))
  rw [← app_res, ← app_res, res_pure, res_res, res_res, res_self, res_self] at key
  exact key

/-- **Maps out of a tensor product extend to the pullbacks of the factors.** -/
theorem exists_tensor_lift {M N : Y.Modules} {Q : X.Modules}
    (c : tensorObj M N ⟶ (pushforward g).obj Q) :
    ∃ φ : tensorObj ((pullback g).obj M) ((pullback g).obj N) ⟶ Q,
      ∀ (U : Y.Opens) (m : Γ(M, U)) (n : Γ(N, U)),
        φ.app (g ⁻¹ᵁ U) (tmul (pullbackSec g M U m) (pullbackSec g N U n)) =
          c.app U (tmul m n) := by
  -- the values on a section of the second factor
  have h₁ : ∀ (U : Y.Opens) (n : Γ(N, U)), ∃ f : (pullback g).obj M ⟶ extendOpen (g ⁻¹ᵁ U) Q,
      ∀ (V : Y.Opens) (m : Γ(M, V)),
        extendEquiv (g ⁻¹ᵁ U) Q (g ⁻¹ᵁ V) (f.app (g ⁻¹ᵁ V) (pullbackSec g M V m)) =
          c.app (U ⊓ V) (tmul (M.res inf_le_right m) (N.res inf_le_left n)) := by
    intro U n
    refine exists_lift (D := g ⁻¹ᵁ U)
      (fun V => AddMonoidHom.mk' (fun m => (show Γ(Q, g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V) from
        c.app (U ⊓ V) (tmul (M.res inf_le_right m) (N.res inf_le_left n)))) ?_) ?_ ?_
    · intro m m'
      refine Eq.trans (congrArg _ ?_) (map_add (c.app (U ⊓ V)).hom _ _)
      exact (congrArg (tmul · _) (map_add _ _ _)).trans (add_tmul_left _ _ _)
    · intro V V' i m
      refine Eq.trans (congrArg (c.app (U ⊓ V')) ?_)
        (app_res c (inf_le_inf_left U i) (tmul (M.res inf_le_right m) (N.res inf_le_left n)))
      rw [res_pure, res_res, res_res, res_res]
    · intro V r m
      refine Eq.trans (congrArg (c.app (U ⊓ V)) ?_) ((Hom.app_smul c
        (Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op r)
          (tmul (M.res inf_le_right m) (N.res inf_le_left n))).trans ?_)
      · rw [res_smul, smul_tmul_left]
      · exact congrArg (· • (show Γ(Q, g ⁻¹ᵁ (U ⊓ V)) from c.app (U ⊓ V)
          (tmul (M.res inf_le_right m) (N.res inf_le_left n))))
            (ConcreteCategory.congr_hom (g.naturality (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) r)
  choose α hα using h₁
  have hα_add : ∀ (U : Y.Opens) (n n' : Γ(N, U)), α U (n + n') = α U n + α U n' := fun U n n' =>
    pullback_sec_hom_ext fun V m => by
      apply (extendEquiv _ _ _).injective
      refine (hα U _ V m).trans (Eq.trans ?_ (map_add (extendEquiv (g ⁻¹ᵁ U) Q (g ⁻¹ᵁ V))
        ((α U n).app _ (pullbackSec g M V m)) ((α U n').app _ (pullbackSec g M V m))).symm)
      rw [hα, hα]
      refine Eq.trans (congrArg (c.app (U ⊓ V)) ?_) (map_add (c.app (U ⊓ V)).hom _ _)
      exact (congrArg (tmul _) (map_add _ _ _)).trans (tmul_add_right _ _ _)
  have hα_smul : ∀ (U : Y.Opens) (r : Γ(Y, U)) (n : Γ(N, U)),
      α U (r • n) = α U n ≫ scale Q (g.app U r) := fun U r n =>
    pullback_sec_hom_ext fun V m => by
      apply (extendEquiv _ _ _).injective
      refine (hα U _ V m).trans (Eq.trans ?_ (extendEquiv_scale (g.app U r) _
        ((α U n).app _ (pullbackSec g M V m))).symm)
      rw [hα]
      refine Eq.trans (congrArg (c.app (U ⊓ V)) ?_) ((Hom.app_smul c
        (Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op r)
          (tmul (M.res inf_le_right m) (N.res inf_le_left n))).trans ?_)
      · rw [res_smul, tmul_smul_right]
      · exact congrArg (· • (show Γ(Q, g ⁻¹ᵁ (U ⊓ V)) from c.app (U ⊓ V)
          (tmul (M.res inf_le_right m) (N.res inf_le_left n))))
            (ConcreteCategory.congr_hom (g.naturality (homOfLE (inf_le_left : U ⊓ V ≤ U)).op) r)
  have hα_res : ∀ {U U' : Y.Opens} (i : U' ≤ U) (n : Γ(N, U)),
      α U' (N.res i n) = α U n ≫ extendMap (g.preimage_mono i) Q := fun {U U'} i n =>
    pullback_sec_hom_ext fun V m => by
      apply (extendEquiv _ _ _).injective
      refine (hα U' _ V m).trans (Eq.trans ?_ (extendEquiv_map (g.preimage_mono i)
        ((α U n).app _ (pullbackSec g M V m))).symm)
      rw [hα]
      refine Eq.trans (congrArg (c.app (U' ⊓ V)) ?_) (app_res c (inf_le_inf_right V i)
        (tmul (M.res inf_le_right m) (N.res inf_le_left n)))
      rw [res_pure, res_res, res_res, res_res]
  -- the values on a section of the first pullback
  have h₂ : ∀ (W : X.Opens) (x : Γ((pullback g).obj M, W)),
      ∃ f : (pullback g).obj N ⟶ extendOpen W Q, ∀ (U : Y.Opens) (n : Γ(N, U)),
        extendEquiv W Q (g ⁻¹ᵁ U) (f.app (g ⁻¹ᵁ U) (pullbackSec g N U n)) =
          Q.res (inf_comm W (g ⁻¹ᵁ U)).le (extendEquiv (g ⁻¹ᵁ U) Q W ((α U n).app W x)) := by
    intro W x
    refine exists_lift (D := W) (fun U => AddMonoidHom.mk' (fun n =>
      Q.res (inf_comm W (g ⁻¹ᵁ U)).le (extendEquiv (g ⁻¹ᵁ U) Q W ((α U n).app W x))) ?_) ?_ ?_
    · intro n n'
      rw [hα_add]
      exact (congrArg _ (map_add (extendEquiv (g ⁻¹ᵁ U) Q W) ((α U n).app W x)
        ((α U n').app W x))).trans (map_add _ _ _)
    · intro U U' i n
      refine (congrArg (Q.res _) ((congrArg (fun f => extendEquiv _ Q W (f.app W x))
        (hα_res i n)).trans (extendEquiv_map (g.preimage_mono i) ((α U n).app W x)))).trans ?_
      exact (res_res _ _ _).trans (res_res _ _ _).symm
    · intro U r n
      refine (congrArg (Q.res _) ((congrArg (fun f => extendEquiv _ Q W (f.app W x))
        (hα_smul U r n)).trans (extendEquiv_scale (g.app U r) W ((α U n).app W x)))).trans ?_
      rw [res_smul, map_map]
      rfl
  choose β hβ using h₂
  have hβ_add : ∀ (W : X.Opens) (x x' : Γ((pullback g).obj M, W)), β W (x + x') = β W x + β W x' :=
    fun W x x' => pullback_sec_hom_ext fun U n => by
      apply (extendEquiv _ _ _).injective
      refine (hβ W _ U n).trans (Eq.trans ?_ (map_add (extendEquiv W Q (g ⁻¹ᵁ U))
        ((β W x).app _ (pullbackSec g N U n)) ((β W x').app _ (pullbackSec g N U n))).symm)
      rw [hβ, hβ]
      exact (congrArg _ ((congrArg _ (map_add ((α U n).app W).hom x x')).trans
        (map_add (extendEquiv (g ⁻¹ᵁ U) Q W) _ _))).trans (map_add _ _ _)
  have hβ_smul : ∀ (W : X.Opens) (s : Γ(X, W)) (x : Γ((pullback g).obj M, W)),
      β W (s • x) = β W x ≫ scale Q s := fun W s x => pullback_sec_hom_ext fun U n => by
    apply (extendEquiv _ _ _).injective
    refine (hβ W _ U n).trans (Eq.trans ?_ (extendEquiv_scale s _
      ((β W x).app _ (pullbackSec g N U n))).symm)
    rw [hβ, Hom.app_smul, extendEquiv_smul, res_smul, map_map]
  have hβ_res : ∀ {W W' : X.Opens} (i : W' ≤ W) (x : Γ((pullback g).obj M, W)),
      β W' (((pullback g).obj M).res i x) = β W x ≫ extendMap i Q := fun {W W'} i x =>
    pullback_sec_hom_ext fun U n => by
      apply (extendEquiv _ _ _).injective
      refine (hβ W' _ U n).trans (Eq.trans ?_ (extendEquiv_map i
        ((β W x).app _ (pullbackSec g N U n))).symm)
      rw [hβ, app_res, extendEquiv_res]
      exact (res_res _ _ _).trans (res_res _ _ _).symm
  have hW : ∀ W : X.Opens, W ≤ W ⊓ W := fun W => le_inf le_rfl le_rfl
  refine ⟨tensorDesc (fun W => LinearMap.mk₂ Γ(X, W)
    (fun x y => Q.res (hW W) (extendEquiv W Q W ((β W x).app W y))) ?_ ?_ ?_ ?_) ?_, ?_⟩
  · intro x x' y
    rw [hβ_add]
    exact (congrArg _ (map_add (extendEquiv W Q W) ((β W x).app W y) ((β W x').app W y))).trans
      (map_add _ _ _)
  · intro s x y
    rw [hβ_smul]
    refine (congrArg (Q.res (hW W)) (extendEquiv_scale s W ((β W x).app W y))).trans ?_
    rw [res_smul, map_map]
    exact congrArg (· • _) (ConcreteCategory.congr_hom (X.presheaf.map_id (op W)) s)
  · intro x y y'
    rw [map_add]
    exact (congrArg _ (map_add (extendEquiv W Q W) _ _)).trans (map_add _ _ _)
  · intro s x y
    rw [Hom.app_smul, extendEquiv_smul, res_smul, map_map]
    exact congrArg (· • _) (ConcreteCategory.congr_hom (X.presheaf.map_id (op W)) s)
  · intro W W' i x y
    change Q.res i (Q.res (hW W) (extendEquiv W Q W ((β W x).app W y))) =
      Q.res (hW W') (extendEquiv W' Q W' ((β W' (((pullback g).obj M).res i x)).app W'
        (((pullback g).obj N).res i y)))
    rw [hβ_res]
    refine Eq.trans ?_ (congrArg (Q.res (hW W')) (extendEquiv_map i ((β W x).app W'
      (((pullback g).obj N).res i y)))).symm
    rw [app_res, extendEquiv_res, res_res, res_res, res_res]
  · intro U m n
    refine (ClassicalLanglands.CurveBridge.tensorDesc_app_tmul _ _ _ _).trans ?_
    change Q.res (hW _) (extendEquiv (g ⁻¹ᵁ U) Q (g ⁻¹ᵁ U)
      ((β (g ⁻¹ᵁ U) (pullbackSec g M U m)).app _ (pullbackSec g N U n))) = _
    rw [hβ, hα, res_res]
    refine (app_res c (le_inf le_rfl le_rfl : U ≤ U ⊓ U) _).symm.trans ?_
    rw [res_pure, res_res, res_res, res_self, res_self]

/-- **Pullback commutes with tensor products**: for all modules `M` and `N` the canonical map
`g^*(M ⊗ N) → g^*M ⊗ g^*N` is an isomorphism. -/
theorem isIso_tensorPullback (g : X ⟶ Y) (M N : Y.Modules) : IsIso (tensorPullback g M N) := by
  obtain ⟨ψ, hψ⟩ := exists_tensor_lift (g := g)
    ((pullbackPushforwardAdjunction g).unit.app (tensorObj M N))
  refine ⟨ψ, ?_, tensor_pullback_hom_ext fun U m n => ?_⟩
  · apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
    refine tensorObj_hom_ext fun U m n => ?_
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact (congrArg (ψ.app (g ⁻¹ᵁ U)) (tensorPullback_pullbackSec g m n)).trans (hψ U m n)
  · exact (congrArg ((tensorPullback g M N).app (g ⁻¹ᵁ U)) (hψ U m n)).trans
      (tensorPullback_pullbackSec g m n)

end Checks.ModulePullback
