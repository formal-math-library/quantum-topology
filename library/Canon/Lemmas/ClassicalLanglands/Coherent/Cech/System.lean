import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Pushforward

/-!
# The Čech system of a module and a finite family of opens

For opens `U i` and a module `M`, the system sends a finite set `s` of indices to the extension
to `X` of the restriction of `M` to the intersection of the `U i`, `i ∈ s`. Its sections over `W`
are the sections of `M` over the intersection with `W`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}}

/-- A map of modules given by semilinear maps on sections that commute with restriction. -/
def homOfSections {M N : X.Modules} (φ : ∀ W : X.Opens, Γ(M, W) →+ Γ(N, W))
    (hres : ∀ {W V : X.Opens} (h : V ≤ W) (x : Γ(M, W)), φ V (M.res h x) = N.res h (φ W x))
    (hsmul : ∀ (W : X.Opens) (r : Γ(X, W)) (x : Γ(M, W)), φ W (r • x) = r • φ W x) : M ⟶ N :=
  ⟨PresheafOfModules.homMk
    { app := fun W ↦ AddCommGrpCat.ofHom (φ W.unop)
      naturality := fun W V i ↦ by
        ext x
        exact hres i.unop.le x }
    fun W ↦ hsmul W.unop⟩

@[simp]
lemma homOfSections_app {M N : X.Modules} (φ : ∀ W : X.Opens, Γ(M, W) →+ Γ(N, W)) (hres hsmul)
    (W : X.Opens) (x : Γ(M, W)) : (homOfSections φ hres hsmul).app W x = φ W x :=
  rfl

/-- The extension to `X` of the restriction of a module to an open. -/
def extendOpen (D : X.Opens) (M : X.Modules) : X.Modules :=
  (pushforward D.ι).obj (M.restrict D.ι)

lemma image_preimage_ι (D W : X.Opens) : D.ι ''ᵁ (D.ι ⁻¹ᵁ W) = D ⊓ W := by
  simp [Scheme.Hom.image_preimage_eq_opensRange_inf]

/-- The sections of the extension from `D` over `W` are the sections over `D ⊓ W`. -/
def extendEquiv (D : X.Opens) (M : X.Modules) (W : X.Opens) :
    Γ(extendOpen D M, W) ≃+ Γ(M, D ⊓ W) where
  toFun x := M.res (image_preimage_ι D W).ge x
  invFun y := M.res (image_preimage_ι D W).le y
  left_inv _ := (res_res _ _ _).trans (res_self _)
  right_inv _ := (res_res _ _ _).trans (res_self _)
  map_add' x y := map_add (M.presheaf.map (homOfLE (image_preimage_ι D W).ge).op).hom x y

lemma extendEquiv_res {D : X.Opens} {M : X.Modules} {W V : X.Opens} (h : V ≤ W)
    (x : Γ(extendOpen D M, W)) :
    extendEquiv D M V ((extendOpen D M).res h x) =
      M.res (inf_le_inf_left D h) (extendEquiv D M W x) := by
  let x' : Γ(M, D.ι ''ᵁ (D.ι ⁻¹ᵁ W)) := x
  change M.res _ (M.res (Scheme.Hom.image_mono _ (D.ι.preimage_mono h)) x') =
    M.res (inf_le_inf_left D h) (M.res (image_preimage_ι D W).ge x')
  rw [res_res, res_res]

lemma extendEquiv_smul {D : X.Opens} {M : X.Modules} {W : X.Opens} (r : Γ(X, W))
    (x : Γ(extendOpen D M, W)) :
    extendEquiv D M W (r • x) =
      X.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op r • extendEquiv D M W x := by
  let x' : Γ(M, D.ι ''ᵁ (D.ι ⁻¹ᵁ W)) := x
  change M.res (image_preimage_ι D W).ge ((D.ι.appIso (D.ι ⁻¹ᵁ W)).inv (D.ι.app W r) • x') = _
  have e : (D.ι.appIso (D.ι ⁻¹ᵁ W)).inv (D.ι.app W r) =
      X.presheaf.map (homOfLE (D.ι.image_preimage_le W)).op r :=
    congr($(D.ι.app_appIso_inv W) r)
  rw [e, res_smul]
  congr 1
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

/-- The map from a module to its extension from an open. -/
def extendUnit (D : X.Opens) (M : X.Modules) : M ⟶ extendOpen D M :=
  homOfSections
    (fun W ↦ (extendEquiv D M W).symm.toAddMonoidHom.comp
      (M.presheaf.map (homOfLE inf_le_right).op).hom)
    (fun {W V} h x ↦ by
      apply (extendEquiv D M V).injective
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        extendEquiv_res, AddEquiv.apply_symm_apply]
      exact (res_res _ _ x).trans (res_res _ _ x).symm)
    (fun W r x ↦ by
      apply (extendEquiv D M W).injective
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        extendEquiv_smul, AddEquiv.apply_symm_apply]
      exact res_smul _ r x)

lemma extendEquiv_unit {D : X.Opens} {M : X.Modules} {W : X.Opens} (x : Γ(M, W)) :
    extendEquiv D M W ((extendUnit D M).app W x) = M.res inf_le_right x :=
  (extendEquiv D M W).apply_symm_apply _

/-- The transition map between extensions for `D' ≤ D`. -/
def extendMap {D D' : X.Opens} (h : D' ≤ D) (M : X.Modules) :
    extendOpen D M ⟶ extendOpen D' M :=
  homOfSections
    (fun W ↦ ((extendEquiv D' M W).symm.toAddMonoidHom.comp
      (M.presheaf.map (homOfLE (inf_le_inf_right W h)).op).hom).comp
        (extendEquiv D M W).toAddMonoidHom)
    (fun {W V} h' x ↦ by
      apply (extendEquiv D' M V).injective
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        extendEquiv_res, AddEquiv.apply_symm_apply]
      exact (res_res _ _ _).trans (res_res _ _ _).symm)
    (fun W r x ↦ by
      apply (extendEquiv D' M W).injective
      simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        extendEquiv_smul, AddEquiv.apply_symm_apply]
      refine (res_smul _ _ _).trans ?_
      congr 1
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp])

lemma extendEquiv_map {D D' : X.Opens} (h : D' ≤ D) {M : X.Modules} {W : X.Opens}
    (x : Γ(extendOpen D M, W)) :
    extendEquiv D' M W ((extendMap h M).app W x) =
      M.res (inf_le_inf_right W h) (extendEquiv D M W x) :=
  (extendEquiv D' M W).apply_symm_apply _

lemma extendOpen_hom_ext {D : X.Opens} {M N : X.Modules} {φ ψ : N ⟶ extendOpen D M}
    (h : ∀ W x, extendEquiv D M W (φ.app W x) = extendEquiv D M W (ψ.app W x)) : φ = ψ :=
  hom_ext _ _ fun W ↦ by
    ext x
    exact (extendEquiv D M W).injective (h W x)

/-- The extension of a quasi-coherent module from `D` is quasi-coherent if the inclusion of `D`
is quasi-compact. -/
lemma isQuasicoherent_extendOpen (D : X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    [QuasiCompact D.ι] : (extendOpen D M).IsQuasicoherent :=
  isQuasicoherent_pushforward_obj D.ι

/-- On a separated scheme, the extension of a quasi-coherent module from an affine open is
acyclic on every open with affine intersection with it. -/
lemma isAcyclicOn_extendOpen [X.IsSeparated] {D W : X.Opens} (hD : IsAffineOpen D) (M : X.Modules)
    [M.IsQuasicoherent] (hW : IsAffineOpen (D ⊓ W)) : (extendOpen D M).IsAcyclicOn W := by
  have : IsAffine D := hD
  have : IsAffineHom D.ι := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) D.ι (terminal.from X) inferInstance inferInstance
  refine isAcyclicOn_pushforward_of_isAffineOpen D.ι _ ?_
  rwa [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion D.ι, image_preimage_ι]

section System

variable {ι : Type} (U : ι → X.Opens) (M : X.Modules)

/-- The Čech system of `M` for the opens `U i`. -/
def cechSystem : Finset ι ⥤ X.Modules where
  obj s := extendOpen (s.inf U) M
  map {s t} h := extendMap (Finset.inf_mono h.le) M
  map_id s := extendOpen_hom_ext fun W x ↦ by
    rw [extendEquiv_map]
    exact res_self _
  map_comp {s t r} h h' := extendOpen_hom_ext fun W x ↦ by
    rw [Hom.comp_app, ConcreteCategory.comp_apply, extendEquiv_map, extendEquiv_map,
      extendEquiv_map, res_res]

variable [LinearOrder ι] [Fintype ι]

/-- The Čech complex of sheaves. -/
abbrev cechComplex : CochainComplex X.Modules ℕ :=
  FinsetComplex.complex (cechSystem U M)

/-- The augmentation of the Čech complex of sheaves. -/
def cechAugmentation : M ⟶ (cechComplex U M).X 0 :=
  extendUnit ((∅ : Finset ι).inf U) M ≫ FinsetComplex.augmentation (cechSystem U M)

lemma cechAugmentation_comp_d : cechAugmentation U M ≫ (cechComplex U M).d 0 1 = 0 := by
  rw [cechAugmentation, Category.assoc, FinsetComplex.complex_d,
    FinsetComplex.augmentation_comp_d, comp_zero]

end System

end AlgebraicGeometry.Scheme.Modules
