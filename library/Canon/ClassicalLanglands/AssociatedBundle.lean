/-
The vector bundle associated with an action of an affine group and a representation.
-/
import Canon.Comodule.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Associated bundles

Let `k` be a field, `G = Spec H` an affine group scheme over `k`, `f : Y ⟶ Spec k` a scheme and
`π : P ⟶ Y` a morphism with a right action `α : P ×ₖ G ⟶ P` over `Y`, for instance a torsor. For a
finite-dimensional representation `V` of `G` the sections over `U` of the associated bundle are
the functions `s : π⁻¹ U → V` with `g • s (p · g) = s p`.

## Main definitions

* `ClassicalLanglands.associatedBundle`: the sheaf of modules of equivariant sections.
* `ClassicalLanglands.associatedBundleFunctor`: its functoriality in the representation.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands

section OverSections

variable {k : Type u} [CommRing k]

/-- The sections over an open of a scheme over `Spec k`, as a `k`-algebra. -/
def overSections {Z : Scheme.{u}} (z : Z ⟶ Spec (.of k)) (W : Z.Opens) : CommAlgCat.{u} k :=
  letI : Algebra k Γ(Z, W) := ((Scheme.ΓSpecIso (.of k)).inv ≫ z.appLE ⊤ W le_top).hom.toAlgebra
  CommAlgCat.of k Γ(Z, W)

variable {Z Z' Z'' : Scheme.{u}} {z : Z ⟶ Spec (.of k)} {z' : Z' ⟶ Spec (.of k)}
  {z'' : Z'' ⟶ Spec (.of k)}

/-- The pullback of functions along a morphism over `Spec k`, as a map of `k`-algebras. -/
def overMap (g : Z' ⟶ Z) (hg : g ≫ z = z') {W : Z.Opens} {W' : Z'.Opens} (e : W' ≤ g ⁻¹ᵁ W) :
    overSections z W →ₐ[k] overSections z' W' :=
  { (g.appLE W W' e).hom with
    commutes' := fun r => by
      subst hg
      change (((Scheme.ΓSpecIso (.of k)).inv ≫ z.appLE ⊤ W le_top) ≫ g.appLE W W' e).hom r = _
      refine (congrArg (fun φ => φ.hom r) ((Category.assoc _ _ _).trans (congrArg
        ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) (Scheme.Hom.appLE_comp_appLE g z _ _ _ _ e)))).trans ?_
      rfl }

lemma overMap_apply (g : Z' ⟶ Z) (hg : g ≫ z = z') {W : Z.Opens} {W' : Z'.Opens}
    (e : W' ≤ g ⁻¹ᵁ W) (x : overSections z W) : overMap g hg e x = (g.appLE W W' e).hom x :=
  rfl

lemma overMap_comp (g : Z' ⟶ Z) (hg : g ≫ z = z') (g' : Z'' ⟶ Z') (hg' : g' ≫ z' = z'')
    {W : Z.Opens} {W' : Z'.Opens} {W'' : Z''.Opens} (e : W' ≤ g ⁻¹ᵁ W)
    (e' : W'' ≤ g' ⁻¹ᵁ W') (x : overSections z W) :
    overMap g' hg' e' (overMap g hg e x) =
      overMap (g' ≫ g) (by rw [Category.assoc, hg, hg'])
        (e'.trans ((Opens.map g'.base).map (homOfLE e)).le) x :=
  congrArg (fun φ => φ.hom x) (Scheme.Hom.appLE_comp_appLE g' g W W' W'' e e')

lemma overMap_congr {g g' : Z' ⟶ Z} (h : g = g') (hg : g ≫ z = z') (hg' : g' ≫ z = z')
    {W : Z.Opens} {W' : Z'.Opens} (e : W' ≤ g ⁻¹ᵁ W) (e' : W' ≤ g' ⁻¹ᵁ W)
    (x : overSections z W) : overMap g hg e x = overMap g' hg' e' x := by
  subst h
  rfl

lemma overMap_square {Z₁ Z₂ : Scheme.{u}} {z₁ : Z₁ ⟶ Spec (.of k)} {z₂ : Z₂ ⟶ Spec (.of k)}
    (g₁ : Z₁ ⟶ Z) (hg₁ : g₁ ≫ z = z₁) (g₁' : Z'' ⟶ Z₁) (hg₁' : g₁' ≫ z₁ = z'')
    (g₂ : Z₂ ⟶ Z) (hg₂ : g₂ ≫ z = z₂) (g₂' : Z'' ⟶ Z₂) (hg₂' : g₂' ≫ z₂ = z'')
    (w : g₁' ≫ g₁ = g₂' ≫ g₂) {W : Z.Opens} {W₁ : Z₁.Opens} {W₂ : Z₂.Opens} {W'' : Z''.Opens}
    (e₁ : W₁ ≤ g₁ ⁻¹ᵁ W) (e₁' : W'' ≤ g₁' ⁻¹ᵁ W₁) (e₂ : W₂ ≤ g₂ ⁻¹ᵁ W)
    (e₂' : W'' ≤ g₂' ⁻¹ᵁ W₂) (x : overSections z W) :
    overMap g₁' hg₁' e₁' (overMap g₁ hg₁ e₁ x) = overMap g₂' hg₂' e₂' (overMap g₂ hg₂ e₂ x) := by
  rw [overMap_comp, overMap_comp]
  exact overMap_congr w _ _ _ _ x

lemma overMap_id {W : Z.Opens} (x : overSections z W) :
    overMap (𝟙 Z) (Category.id_comp z) (le_refl W) x = x := by
  change ((𝟙 Z : Z ⟶ Z).appLE W W le_rfl).hom x = x
  have e : (𝟙 Z : Z ⟶ Z).appLE W W le_rfl = 𝟙 Γ(Z, W) :=
    (Category.id_comp _).trans (Z.presheaf.map_id _)
  rw [e]
  rfl

lemma overMap_res {W W' : Z.Opens} (e : W' ≤ W) (x : overSections z W) :
    overMap (𝟙 Z) (Category.id_comp z) (W' := W') e x = (Z.presheaf.map (homOfLE e).op).hom x := by
  change ((𝟙 Z : Z ⟶ Z).appLE W W' e).hom x = _
  have e' : (𝟙 Z : Z ⟶ Z).appLE W W' e = Z.presheaf.map (homOfLE e).op := Category.id_comp _
  rw [e']

/-- The coordinate ring of an affine scheme over `Spec k` to its global functions. -/
def toSpecSections (H : Type u) [CommRing H] [Algebra k H] :
    H →ₐ[k] overSections (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⊤ :=
  { (Scheme.ΓSpecIso (.of H)).inv.hom with
    commutes' := fun r => by
      have h := congrArg (fun φ => φ.hom r)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k H)))
      refine h.trans ?_
      change _ = ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec.map (CommRingCat.ofHom
        (algebraMap k H))).appLE ⊤ ⊤ le_top).hom r
      have e : (Spec.map (CommRingCat.ofHom (algebraMap k H))).appLE ⊤ ⊤ le_top =
          (Spec.map (CommRingCat.ofHom (algebraMap k H))).appTop := by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        rfl
      rw [e] }

end OverSections

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)

/-- The functions on `P` over the preimage of an open of `Y`. -/
abbrev totalSections (U : Y.Opens) : CommAlgCat.{u} k :=
  overSections (π ≫ f) (π ⁻¹ᵁ U)

/-- The functions on `P × G` over the preimage of an open of `Y`. -/
abbrev productSections (U : Y.Opens) : CommAlgCat.{u} k :=
  overSections (pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ≫ π ≫ f)
    (pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⁻¹ᵁ (π ⁻¹ᵁ U))

/-- Pullback of functions along the projection `P × G → P`. -/
def projMap (U : Y.Opens) :
    totalSections f π U →ₐ[k] productSections (H := H) f π U :=
  overMap (pullback.fst _ _) rfl le_rfl

include hα in
lemma fst_preimage_eq (U : Y.Opens) :
    pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⁻¹ᵁ (π ⁻¹ᵁ U) =
      α ⁻¹ᵁ (π ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hα]

/-- Pullback of functions along the action `P × G → P`. -/
def actMap (U : Y.Opens) :
    totalSections f π U →ₐ[k] productSections (H := H) f π U :=
  overMap α (by rw [← Category.assoc, hα, Category.assoc]) (fst_preimage_eq f π α hα U).le

/-- The functions on `G`, pulled back to `P × G`. -/
def groupMap (U : Y.Opens) : H →ₐ[k] productSections (H := H) f π U :=
  (overMap (pullback.snd _ _) (pullback.condition.symm) le_top).comp (toSpecSections H)

variable (V : FDComod.{u, u} k H)

/-- The coaction evaluated at the group coordinate of a point of `P × G`. -/
def evalCoact (U : Y.Opens) : V →ₗ[k] productSections (H := H) f π U ⊗[k] V :=
  (TensorProduct.comm k V _).toLinearMap ∘ₗ (groupMap f π U).toLinearMap.lTensor V ∘ₗ V.coact

/-- The map sending `s` to `(p, g) ↦ s p`. -/
def constTwist (U : Y.Opens) :
    totalSections f π U ⊗[k] V →ₗ[k] productSections (H := H) f π U ⊗[k] V :=
  (projMap f π U).toLinearMap.rTensor V

/-- The map sending `s` to `(p, g) ↦ g • s (p · g)`. -/
def actTwist (U : Y.Opens) :
    totalSections f π U ⊗[k] V →ₗ[k] productSections (H := H) f π U ⊗[k] V :=
  (LinearMap.mul' k (productSections (H := H) f π U)).rTensor V ∘ₗ
    (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
      TensorProduct.map (actMap f π α hα U).toLinearMap (evalCoact f π V U)

@[simp]
lemma actTwist_tmul (U : Y.Opens) (a : totalSections f π U) (v : V) :
    actTwist f π α hα V U (a ⊗ₜ v) = actMap f π α hα U a • evalCoact f π V U v := by
  simp only [actTwist, LinearMap.comp_apply, TensorProduct.map_tmul]
  induction evalCoact f π V U v using TensorProduct.induction_on with
  | zero => simp
  | tmul b w => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp_all [TensorProduct.tmul_add]

instance (U : Y.Opens) : Module Γ(Y, U) (totalSections f π U ⊗[k] V) :=
  Module.compHom _ (show Γ(Y, U) →+* totalSections f π U from (π.app U).hom)

lemma smul_total (U : Y.Opens) (r : Γ(Y, U)) (s : totalSections f π U ⊗[k] V) :
    r • s = (show totalSections f π U from (π.app U).hom r) • s :=
  rfl

/-- The pullback of a function on `U` to `P × G` is the same along the projection and the
action. -/
lemma actMap_app (U : Y.Opens) (r : Γ(Y, U)) :
    actMap f π α hα U ((π.app U).hom r) = projMap (H := H) f π U ((π.app U).hom r) := by
  have h1 := congrArg (fun φ => φ.hom r) (Scheme.Hom.comp_appLE α π U
    (pullback.fst (π ≫ f) _ ⁻¹ᵁ (π ⁻¹ᵁ U)) (fst_preimage_eq f π α hα U).le)
  have h2 := congrArg (fun φ => φ.hom r) (Scheme.Hom.comp_appLE
    (pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H)))) π U
    (pullback.fst (π ≫ f) _ ⁻¹ᵁ (π ⁻¹ᵁ U)) le_rfl)
  refine h1.symm.trans (Eq.trans ?_ h2)
  simp only [hα]

lemma constTwist_smul (U : Y.Opens) (a : totalSections f π U) (s : totalSections f π U ⊗[k] V) :
    constTwist f π V U (a • s) = projMap (H := H) f π U a • constTwist f π V U s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => simp [constTwist, TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

lemma actTwist_smul (U : Y.Opens) (a : totalSections f π U) (s : totalSections f π U ⊗[k] V) :
    actTwist f π α hα V U (a • s) = actMap f π α hα U a • actTwist f π α hα V U s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => simp [TensorProduct.smul_tmul', mul_smul]
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

/-- The equivariant sections over `U`: the `s` with `g • s (p · g) = s p`.

See more: standard textbooks
Convention: functions on the preimage of U with values in V, as a submodule over the functions on U. -/
def equivariantSections (U : Y.Opens) : Submodule Γ(Y, U) (totalSections f π U ⊗[k] V) where
  carrier := {s | constTwist f π V U s = actTwist f π α hα V U s}
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := by simp [map_add, ha, hb]
  zero_mem' := by simp
  smul_mem' r s (hs : _ = _) := by
    show constTwist f π V U _ = actTwist f π α hα V U _
    rw [smul_total]
    refine (constTwist_smul f π V U _ s).trans (Eq.trans ?_ (actTwist_smul f π α hα V U _ s).symm)
    rw [hs]
    exact congrArg (· • actTwist f π α hα V U s) (actMap_app f π α hα U r).symm

/-- Restriction of functions on `P` to the preimage of a smaller open. -/
def totalRes {U U' : Y.Opens} (h : U' ≤ U) : totalSections f π U →ₐ[k] totalSections f π U' :=
  overMap (𝟙 P) (Category.id_comp _) fun _ hx => h hx

/-- Restriction of functions on `P × G` to the preimage of a smaller open. -/
def productRes {U U' : Y.Opens} (h : U' ≤ U) :
    productSections (H := H) f π U →ₐ[k] productSections (H := H) f π U' :=
  overMap (𝟙 _) (Category.id_comp _) fun _ hx => h hx

lemma projMap_res {U U' : Y.Opens} (h : U' ≤ U) (a : totalSections f π U) :
    projMap (H := H) f π U' (totalRes f π h a) =
      productRes f π h (projMap f π U a) := by
  exact overMap_square (z'' := pullback.fst _ _ ≫ π ≫ f) _ _ _ _ _ _ _ _ (by simp) _ _ _ _ a

lemma actMap_res {U U' : Y.Opens} (h : U' ≤ U) (a : totalSections f π U) :
    actMap f π α hα U' (totalRes f π h a) = productRes f π h (actMap f π α hα U a) := by
  exact overMap_square (z'' := pullback.fst _ _ ≫ π ≫ f) _ _ _ _ _ _ _ _ (by simp) _ _ _ _ a

lemma evalCoact_res {U U' : Y.Opens} (h : U' ≤ U) (v : V) :
    evalCoact f π V U' v = (productRes f π h).toLinearMap.rTensor V (evalCoact f π V U v) := by
  simp only [evalCoact, LinearMap.comp_apply]
  induction V.coact v using TensorProduct.induction_on with
  | zero => simp
  | tmul w b =>
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    congr 1
    refine (Eq.trans (overMap_comp (pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom
      (algebraMap k H)))) pullback.condition.symm (𝟙 _) (Category.id_comp _) le_top
      (fun _ hx => h hx) (toSpecSections H b)) ?_).symm
    exact overMap_congr (Category.id_comp _) _ pullback.condition.symm _ _ _
  | add x y hx hy => simp only [map_add, hx, hy]

lemma constTwist_res {U U' : Y.Opens} (h : U' ≤ U) (s : totalSections f π U ⊗[k] V) :
    constTwist (H := H) f π V U' ((totalRes f π h).toLinearMap.rTensor V s) =
      (productRes f π h).toLinearMap.rTensor V (constTwist f π V U s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [constTwist, projMap_res]
  | add x y hx hy => simp [map_add, hx, hy]

lemma actTwist_res {U U' : Y.Opens} (h : U' ≤ U) (s : totalSections f π U ⊗[k] V) :
    actTwist f π α hα V U' ((totalRes f π h).toLinearMap.rTensor V s) =
      (productRes f π h).toLinearMap.rTensor V (actTwist f π α hα V U s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, actTwist_tmul, actMap_res,
      evalCoact_res f π V h]
    induction evalCoact f π V U v using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp [smul_add, map_add, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Restriction of equivariant sections. -/
def equivariantRes {U U' : Y.Opens} (h : U' ≤ U) :
    equivariantSections f π α hα V U →+ equivariantSections f π α hα V U' where
  toFun s := ⟨(totalRes f π h).toLinearMap.rTensor V s.1, by
    change constTwist f π V U' _ = actTwist f π α hα V U' _
    rw [constTwist_res, actTwist_res, s.2]⟩
  map_zero' := Subtype.ext (map_zero ((totalRes f π h).toLinearMap.rTensor V))
  map_add' a b := Subtype.ext (map_add ((totalRes f π h).toLinearMap.rTensor V) a.1 b.1)

/-- The abelian presheaf of equivariant sections. -/
def equivariantPresheaf : TopCat.Presheaf Ab.{u} Y.toTopCat where
  obj U := AddCommGrpCat.of (equivariantSections f π α hα V U.unop)
  map {U U'} i := AddCommGrpCat.ofHom (equivariantRes f π α hα V i.unop.le)
  map_id U := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s => ?_)
    refine Subtype.ext ?_
    refine (congrArg (fun φ => φ s.1) (?_ : (totalRes f π le_rfl).toLinearMap.rTensor V =
      LinearMap.id)).trans rfl
    rw [← LinearMap.rTensor_id]
    congr 1
    refine LinearMap.ext fun a => ?_
    exact overMap_id a
  map_comp {U U' U''} i j := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s => ?_)
    refine Subtype.ext ?_
    change (totalRes f π (i ≫ j).unop.le).toLinearMap.rTensor V s.1 =
      (totalRes f π j.unop.le).toLinearMap.rTensor V
        ((totalRes f π i.unop.le).toLinearMap.rTensor V s.1)
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    congr 2
    refine LinearMap.ext fun a => ?_
    refine (Eq.trans (overMap_comp (𝟙 P) (Category.id_comp (π ≫ f)) (𝟙 P) (Category.id_comp _)
      (W := π ⁻¹ᵁ U.unop) (W' := π ⁻¹ᵁ U'.unop) (W'' := π ⁻¹ᵁ U''.unop)
      (fun _ hx => i.unop.le hx) (fun _ hx => j.unop.le hx) a) ?_).symm
    exact overMap_congr (Category.id_comp _) _ (Category.id_comp _) _ _ a

lemma totalRes_app {U U' : Y.Opens} (h : U' ≤ U) (r : Γ(Y, U)) :
    totalRes f π h ((π.app U).hom r) = (π.app U').hom ((Y.presheaf.map (homOfLE h).op).hom r) := by
  refine (overMap_res (fun _ hx => h hx : π ⁻¹ᵁ U' ≤ π ⁻¹ᵁ U) _).trans ?_
  exact congrArg (fun φ => φ.hom r) (π.naturality (homOfLE h).op).symm

lemma totalRes_smul {U U' : Y.Opens} (h : U' ≤ U) (a : totalSections f π U)
    (s : totalSections f π U ⊗[k] V) :
    (totalRes f π h).toLinearMap.rTensor V (a • s) =
      totalRes f π h a • (totalRes f π h).toLinearMap.rTensor V s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

instance (U : (Opens Y)ᵒᵖ) :
    Module (Y.ringCatSheaf.obj.obj U) ((equivariantPresheaf f π α hα V).obj U) :=
  inferInstanceAs (Module Γ(Y, U.unop) (equivariantSections f π α hα V U.unop))

/-- The presheaf of modules of equivariant sections. -/
def equivariantModulePresheaf : PresheafOfModules.{u} Y.ringCatSheaf.obj :=
  PresheafOfModules.ofPresheaf (equivariantPresheaf f π α hα V) fun U U' i r s => by
    refine Subtype.ext ?_
    change (totalRes f π i.unop.le).toLinearMap.rTensor V
        ((show totalSections f π U.unop from (π.app U.unop).hom r) • s.1) =
      (show totalSections f π U'.unop from (π.app U'.unop).hom ((Y.presheaf.map i).hom r)) •
        (totalRes f π i.unop.le).toLinearMap.rTensor V s.1
    rw [totalRes_smul]
    exact congrArg (· • _) (totalRes_app f π i.unop.le r)

/-- Coordinates of sections in a basis of the representation commute with maps of the
coefficients. -/
lemma coords_rTensor {κ : Type*} [DecidableEq κ] (b : Module.Basis κ k V) {A B : Type u}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] (g : A →ₗ[k] B) (x : A ⊗[k] V)
    (i : κ) : TensorProduct.equivFinsuppOfBasisRight b (g.rTensor V x) i =
      g (TensorProduct.equivFinsuppOfBasisRight b x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  | add x y hx hy => simp [map_add, hx, hy]

lemma totalRes_eq_map {U U' : Y.Opens} (h : U' ≤ U) (a : totalSections f π U) :
    totalRes f π h a = (P.presheaf.map (homOfLE fun _ hx => h hx :
      π ⁻¹ᵁ U' ⟶ π ⁻¹ᵁ U).op).hom a := by
  exact overMap_res (fun _ hx => h hx : π ⁻¹ᵁ U' ≤ π ⁻¹ᵁ U) a

/-- Sections of `P × V` that agree on a cover are equal. -/
lemma total_eq_of_locally_eq {ι : Type*} (U : ι → Y.Opens) (V' : Y.Opens) (hU : ∀ i, U i ≤ V')
    (hcover : V' ≤ iSup U) (s t : totalSections f π V' ⊗[k] V)
    (h : ∀ i, (totalRes f π (hU i)).toLinearMap.rTensor V s =
      (totalRes f π (hU i)).toLinearMap.rTensor V t) : s = t := by
  classical
  let b := Module.finBasis k V
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext j
  refine P.sheaf.eq_of_locally_eq' (fun i => π ⁻¹ᵁ U i) (π ⁻¹ᵁ V')
    (fun i => homOfLE fun _ hx => hU i hx) ?_ _ _ fun i => ?_
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover hx)
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  · have := congrArg (fun z => TensorProduct.equivFinsuppOfBasisRight b z j) (h i)
    rw [coords_rTensor, coords_rTensor] at this
    exact (totalRes_eq_map f π (hU i) _).symm.trans
      (this.trans (totalRes_eq_map f π (hU i) _))

/-- Functions on `P × G` with values in the representation that agree on a cover are equal. -/
lemma product_eq_of_locally_eq {ι : Type*} (U : ι → Y.Opens) (V' : Y.Opens) (hU : ∀ i, U i ≤ V')
    (hcover : V' ≤ iSup U) (s t : productSections (H := H) f π V' ⊗[k] V)
    (h : ∀ i, (productRes f π (hU i)).toLinearMap.rTensor V s =
      (productRes f π (hU i)).toLinearMap.rTensor V t) : s = t := by
  classical
  let b := Module.finBasis k V
  let q := pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H)))
  have key : ∀ (i : ι) (a : productSections (H := H) f π V'),
      productRes f π (hU i) a = ((pullback (π ≫ f) _).presheaf.map
        (homOfLE fun _ hx => hU i hx : q ⁻¹ᵁ (π ⁻¹ᵁ U i) ⟶ q ⁻¹ᵁ (π ⁻¹ᵁ V')).op).hom a :=
    fun i a => overMap_res (W := q ⁻¹ᵁ (π ⁻¹ᵁ V')) (W' := q ⁻¹ᵁ (π ⁻¹ᵁ U i))
      (fun _ hx => hU i hx) a
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext j
  refine (pullback (π ≫ f) _).sheaf.eq_of_locally_eq' (fun i => q ⁻¹ᵁ (π ⁻¹ᵁ U i))
    (q ⁻¹ᵁ (π ⁻¹ᵁ V')) (fun i => homOfLE fun _ hx => hU i hx) ?_ _ _ fun i => ?_
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover hx)
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  · have := congrArg (fun z => TensorProduct.equivFinsuppOfBasisRight b z j) (h i)
    rw [coords_rTensor, coords_rTensor] at this
    exact (key i _).symm.trans (this.trans (key i _))

/-- Compatible equivariant sections on a cover glue uniquely. -/
theorem equivariantPresheaf_isSheaf : (equivariantPresheaf f π α hα V).IsSheaf := by
  classical
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let b := Module.finBasis k V
  let c (i : ι) (j) : Γ(P, π ⁻¹ᵁ U i) :=
    TensorProduct.equivFinsuppOfBasisRight b (sf i).1 j
  have hle : ∀ i, U i ≤ iSup U := fun i => le_iSup U i
  have hcompat : ∀ j, TopCat.Presheaf.IsCompatible P.sheaf.1 (fun i => π ⁻¹ᵁ U i) (c · j) := by
    intro j i i'
    have h0 : (totalRes f π (inf_le_left : U i ⊓ U i' ≤ U i)).toLinearMap.rTensor V (sf i).1 =
        (totalRes f π (inf_le_right : U i ⊓ U i' ≤ U i')).toLinearMap.rTensor V (sf i').1 :=
      congrArg Subtype.val (hsf i i')
    have h1 := congrArg (fun z => TensorProduct.equivFinsuppOfBasisRight b z j) h0
    simp only [coords_rTensor, AlgHom.toLinearMap_apply] at h1
    exact (totalRes_eq_map f π inf_le_left _).symm.trans
      (h1.trans (totalRes_eq_map f π inf_le_right _))
  have hg : ∀ j, ∃! a : Γ(P, π ⁻¹ᵁ iSup U), ∀ i, P.sheaf.1.map
      (homOfLE fun _ hx => hle i hx : π ⁻¹ᵁ U i ⟶ π ⁻¹ᵁ iSup U).op a = c i j := by
    intro j
    refine P.sheaf.existsUnique_gluing' (fun i => π ⁻¹ᵁ U i) _ _ ?_ _ (hcompat j)
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show π x ∈ iSup U from hx)
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  choose a ha ha' using hg
  let s : totalSections f π (iSup U) ⊗[k] V :=
    (TensorProduct.equivFinsuppOfBasisRight b).symm (Finsupp.equivFunOnFinite.symm a)
  have hs : ∀ i, (totalRes f π (hle i)).toLinearMap.rTensor V s = (sf i).1 := by
    intro i
    apply (TensorProduct.equivFinsuppOfBasisRight b).injective
    ext j
    rw [coords_rTensor, LinearEquiv.apply_symm_apply]
    exact (totalRes_eq_map f π (hle i) _).trans (ha j i)
  have heq : constTwist f π V (iSup U) s = actTwist f π α hα V (iSup U) s := by
    refine product_eq_of_locally_eq f π V U _ hle le_rfl _ _ fun i => ?_
    rw [← constTwist_res, ← actTwist_res, hs i]
    exact (sf i).2
  refine ⟨⟨s, heq⟩, fun i => Subtype.ext (hs i), fun t ht => Subtype.ext ?_⟩
  refine total_eq_of_locally_eq f π V U _ hle le_rfl _ _ fun i => ?_
  rw [hs i]
  exact congrArg Subtype.val (ht i)

/-- The **associated bundle** of a representation: for `π : P ⟶ Y` over `k` with a right action
`α` of `G = Spec H` over `Y` and a finite-dimensional representation `V`, the sheaf of
`O_Y`-modules whose sections over `U` are the `V`-valued functions `s` on `π⁻¹ U` with
`g • s (p · g) = s p`. For a torsor `P` it is the quotient `P ×ᴳ V`.

See more: standard textbooks
Convention: representations are right comodules, `g` sending `v` to `∑ h i (g) • v i` for the coaction `v ↦ ∑ v i ⊗ h i`; `G` acts on `P` on the right; only `π` and `α` are arguments, the action laws of a torsor being unused by the construction. -/
def associatedBundle : Y.Modules :=
  ⟨equivariantModulePresheaf f π α hα V, equivariantPresheaf_isSheaf f π α hα V⟩

variable {V} {W : FDComod.{u, u} k H}

lemma evalCoact_natural (φ : V ⟶ W) (U : Y.Opens) (v : V) :
    evalCoact f π W U (FDComod.Hom.toLinearMap φ v) =
      (FDComod.Hom.toLinearMap φ).lTensor _ (evalCoact f π V U v) := by
  simp only [evalCoact, LinearMap.comp_apply, FDComod.Hom.comm_apply]
  induction V.coact v using TensorProduct.induction_on with
  | zero => simp
  | tmul w b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

lemma twist_natural (φ : V ⟶ W) (U : Y.Opens) (s : totalSections f π U ⊗[k] V) :
    constTwist f π W U ((FDComod.Hom.toLinearMap φ).lTensor _ s) =
        (FDComod.Hom.toLinearMap φ).lTensor _ (constTwist (H := H) f π V U s) ∧
      actTwist f π α hα W U ((FDComod.Hom.toLinearMap φ).lTensor _ s) =
        (FDComod.Hom.toLinearMap φ).lTensor _ (actTwist f π α hα V U s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    refine ⟨by simp [constTwist], ?_⟩
    simp only [LinearMap.lTensor_tmul, actTwist_tmul, evalCoact_natural]
    induction evalCoact f π V U v using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp [smul_add, map_add, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

lemma lTensor_smul (g : V →ₗ[k] W) (U : Y.Opens) (a : totalSections f π U)
    (s : totalSections f π U ⊗[k] V) : g.lTensor _ (a • s) = a • g.lTensor _ s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b w => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, map_add, hx, hy]

/-- The map of equivariant sections induced by a map of representations. -/
def equivariantMap (φ : V ⟶ W) (U : Y.Opens) :
    equivariantSections f π α hα V U →ₗ[Γ(Y, U)] equivariantSections f π α hα W U where
  toFun s := ⟨(FDComod.Hom.toLinearMap φ).lTensor _ s.1, by
    change constTwist f π W U _ = actTwist f π α hα W U _
    rw [(twist_natural f π α hα φ U s.1).1, (twist_natural f π α hα φ U s.1).2, s.2]⟩
  map_add' x y := Subtype.ext (map_add ((FDComod.Hom.toLinearMap φ).lTensor _) x.1 y.1)
  map_smul' r s := by
    refine Subtype.ext ?_
    change (FDComod.Hom.toLinearMap φ).lTensor _
        ((show totalSections f π U from (π.app U).hom r) • s.1) =
      (show totalSections f π U from (π.app U).hom r) •
        (FDComod.Hom.toLinearMap φ).lTensor _ s.1
    exact lTensor_smul f π (FDComod.Hom.toLinearMap φ) U _ s.1

/-- A map of representations induces a map of associated bundles. -/
def associatedBundleMap (φ : V ⟶ W) :
    associatedBundle f π α hα V ⟶ associatedBundle f π α hα W :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (equivariantMap f π α hα φ U.unop).toAddMonoidHom
      naturality := fun U U' i => by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s => Subtype.ext ?_)
        change (FDComod.Hom.toLinearMap φ).lTensor _
            ((totalRes f π i.unop.le).toLinearMap.rTensor V s.1) =
          (totalRes f π i.unop.le).toLinearMap.rTensor W
            ((FDComod.Hom.toLinearMap φ).lTensor _ s.1)
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
          ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply] }
    fun U r s => (equivariantMap f π α hα φ U.unop).map_smul r s⟩

/-- The **associated bundle functor**, from finite-dimensional representations to `O_Y`-modules.

See more: standard textbooks -/
def associatedBundleFunctor : FDComod.{u, u} k H ⥤ Y.Modules where
  obj V := associatedBundle f π α hα V
  map φ := associatedBundleMap f π α hα φ
  map_id V := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext ?_)
    exact LinearMap.congr_fun (LinearMap.lTensor_id _ _) s.1
  map_comp φ ψ := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext ?_)
    exact LinearMap.lTensor_comp_apply _ _ _ s.1

end ClassicalLanglands
