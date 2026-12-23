import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenClassicalPoints
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.FibreTuples
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.TuplePoints
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.KFlatLocalization

/-!
# Inverse images of D-modules at points of the functions on an affine open

Let `W` be an affine open of `X` with functions `R` and `g : Spec A ⟶ X` a map into `W`, so that
pullback of functions is a point of `R` in `A`.  The global sections of the inverse image along `g`
of a complex of D-modules are the complex `A ⊗_R L`, for `L` the sections over `W`, by multiples
of pulled back sections.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.openMap hW z`: the map `Spec A ⟶ W ⟶ X` of a point;
* `DerivedGeometry.SmoothCrystals.openSectionsComplex hW`: sections over `W` of complexes;
* `DerivedGeometry.SmoothCrystals.moduleSectionsAddHom`, bijective: the map for one D-module;
* `DerivedGeometry.SmoothCrystals.pointSections`, bijective, with `pointSections_d`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules (pullbackSectionHom)

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra functionsModule Scheme.functionsAlgebraStructure

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
  (hW : IsAffineOpen W)

section Map

variable (z : ClassicalPoint k Γ(X.left, W))

/-- The map of a point of the functions on an affine open to the scheme. -/
def openMap : (algSpec (CommRingCat.of k)).obj (op z.alg) ⟶ X :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom z.pt).op ≫ openPoint hW

theorem top_le_preimage_openMap : ⊤ ≤ (openMap hW z).left ⁻¹ᵁ W := fun _ _ =>
  hW.fromSpec_preimage_self.ge (Set.mem_univ _)

/-- The functions on the spectrum of the algebra of a point are the algebra. -/
abbrev pointFunctions :
    z.alg ≃ₐ[k] Scheme.functionsAlgebra ((algSpec (CommRingCat.of k)).obj (op z.alg)) :=
  affineFunctionsEquiv k z.alg

/-- Pullback of functions along the map of a point is the point. -/
theorem appLE_openMap (r : Γ(X.left, W)) :
    (openMap hW z).left.appLE W ⊤ (top_le_preimage_openMap hW z) r =
      pointFunctions z (z.pt r) := by
  have e : (openMap hW z).left.appLE W ⊤ (top_le_preimage_openMap hW z) =
      CommRingCat.ofHom z.pt.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of z.alg)).inv := by
    change (Spec.map (CommRingCat.ofHom z.pt.toRingHom) ≫ hW.fromSpec).appLE W ⊤ _ = _
    rw [Scheme.Hom.comp_appLE, IsAffineOpen.fromSpec_app_self, Category.assoc,
      Scheme.Hom.map_appLE]
    exact ((congrArg ((Scheme.ΓSpecIso Γ(X.left, W)).inv ≫ ·)
      (Scheme.Hom.app_eq_appLE (Spec.map (CommRingCat.ofHom z.pt.toRingHom))).symm).trans
        (Scheme.ΓSpecIso_inv_naturality _).symm)
  exact congrArg (fun φ => φ.hom r) e

end Map

section Module

variable (z : ClassicalPoint k Γ(X.left, W)) (g : (algSpec (CommRingCat.of k)).obj (op z.alg) ⟶ X)
  (hg : ⊤ ≤ g.left ⁻¹ᵁ W)
  (hpt : ∀ r, g.left.appLE W ⊤ hg r = pointFunctions z (z.pt r)) (M : DModule X)

/-- The functions on the spectrum, as a map of rings from the algebra. -/
abbrev pointScalar : z.alg →+* Γ(((algSpec (CommRingCat.of k)).obj (op z.alg)).left, ⊤) :=
  (pointFunctions z).toAlgHom.toRingHom

/-- The global sections of the inverse image of a D-module. -/
abbrev pulledModule : Type u :=
  Γ((Scheme.Modules.pullback g.left).obj ((forgetAction X).obj M.obj), ⊤)

/-- The pullback of sections over the open to the spectrum. -/
def pulledSection : (openSections hW).obj M →+ pulledModule z g M :=
  pullbackSectionHom g.left ((forgetAction X).obj M.obj) hg

/-- Functions on the open act on the sections as on those of the underlying module. -/
theorem openSections_smul (r : Γ(X.left, W)) (m : (openSections hW).obj M) :
    r • m = (r • (show Γ((forgetAction X).obj M.obj, W) from m) :
      Γ((forgetAction X).obj M.obj, W)) :=
  congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op W) =>
    P • (show M.obj.val.obj (op W) from m)) (openOperatorsEquiv_symm_mulOperator hW r)

include hpt in
theorem pulledSection_smul (r : Γ(X.left, W)) (m : (openSections hW).obj M) :
    pulledSection hW z g hg M (r • m) =
      pointScalar z (z.pt r) • pulledSection hW z g hg M m := by
  refine ((congrArg (pullbackSectionHom g.left ((forgetAction X).obj M.obj) hg)
    (openSections_smul hW M r m)).trans
      (Scheme.Modules.pullbackSection_smul _ hg r _)).trans ?_
  exact congrArg (fun t => t • pulledSection hW z g hg M m) (hpt r)

/-- Multiples of pulled back sections, bilinearly. -/
def pointSectionsBilinear : z.alg →+ (openSections hW).obj M →+ pulledModule z g M :=
  AddMonoidHom.mk' (fun a => (DistribSMul.toAddMonoidHom (pulledModule z g M)
      (pointScalar z a)).comp (pulledSection hW z g hg M))
    fun a b => AddMonoidHom.ext fun m =>
      (congrArg (· • pulledSection hW z g hg M m) (map_add (pointScalar z) a b)).trans
        (add_smul _ _ _)

include hpt in
theorem pointSectionsBilinear_smul (r : Γ(X.left, W)) (a : z.alg)
    (m : (openSections hW).obj M) :
    pointSectionsBilinear hW z g hg M (r • a) m = pointSectionsBilinear hW z g hg M a (r • m) := by
  change pointScalar z (z.pt r * a) • pulledSection hW z g hg M m =
    pointScalar z a • pulledSection hW z g hg M (r • m)
  rw [pulledSection_smul hW z g hg hpt, map_mul, smul_smul, mul_comm (pointScalar z a)]

/-- Multiples of pulled back sections, on the tensor product. -/
def moduleSectionsAddHom :
    z.alg ⊗[Γ(X.left, W)] (openSections hW).obj M →+ pulledModule z g M :=
  TensorProduct.liftAddHom (pointSectionsBilinear hW z g hg M)
    (pointSectionsBilinear_smul hW z g hg hpt M)

theorem moduleSectionsAddHom_tmul (a : z.alg) (m : (openSections hW).obj M) :
    moduleSectionsAddHom hW z g hg hpt M (a ⊗ₜ[Γ(X.left, W)] m) =
      pointScalar z a • pulledSection hW z g hg M m :=
  rfl

theorem moduleSectionsAddHom_smul (b : z.alg)
    (x : z.alg ⊗[Γ(X.left, W)] (openSections hW).obj M) :
    moduleSectionsAddHom hW z g hg hpt M (b • x) =
      pointScalar z b • moduleSectionsAddHom hW z g hg hpt M x := by
  let F := moduleSectionsAddHom hW z g hg hpt M
  induction x using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg F (smul_zero b)).trans (map_zero F)).trans
      ((congrArg (pointScalar z b • ·) (map_zero F)).trans (smul_zero _)).symm
  | add x y hx hy =>
    exact (((congrArg F (smul_add b x y)).trans (map_add F _ _)).trans
      (congrArg₂ (· + ·) hx hy)).trans
        ((congrArg (pointScalar z b • ·) (map_add F x y)).trans (smul_add _ _ _)).symm
  | tmul a m =>
    exact (congrArg (· • pulledSection hW z g hg M m) (map_mul (pointScalar z) b a)).trans
      (mul_smul _ _ _)

/-- **The sections of the inverse image are the base change.** -/
theorem bijective_moduleSectionsAddHom :
    Function.Bijective (moduleSectionsAddHom hW z g hg hpt M) := by
  have : ((forgetAction X).obj M.obj).IsQuasicoherent := M.property
  have : IsAffine ((algSpec (CommRingCat.of k)).obj (op z.alg)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of z.alg)))
  let : Module z.alg (pulledModule z g M) := Module.compHom _ (pointScalar z)
  have hu : z.pt.toRingHom.IsBaseChangeMap (pulledSection hW z g hg M) := by
    refine (Scheme.Modules.isBaseChangeMap_pullbackSection g.left
      ((forgetAction X).obj M.obj) hW (isAffineOpen_top _) hg).of_addEquiv (RingEquiv.refl _)
      (pointFunctions z).symm.toRingEquiv (fun r => ?_) (AddEquiv.refl _) (AddEquiv.refl _)
      (fun r x => (openSections_smul hW M r x).symm) (fun s y => ?_) fun x => rfl
    · exact ((congrArg (pointFunctions z).symm (hpt r)).trans
        ((pointFunctions z).symm_apply_apply _)).symm
    · exact (congrArg (fun t => t • y) ((pointFunctions z).apply_symm_apply s)).symm
  have hv : z.pt.toRingHom.IsBaseChangeMap
      (TensorProduct.mk Γ(X.left, W) z.alg ((openSections hW).obj M) 1).toAddMonoidHom :=
    .of_isBaseChange (TensorProduct.isBaseChange Γ(X.left, W) ((openSections hW).obj M) z.alg)
      rfl fun _ => rfl
  let w : z.alg ⊗[Γ(X.left, W)] (openSections hW).obj M →ₗ[z.alg] pulledModule z g M :=
    { moduleSectionsAddHom hW z g hg hpt M with
      map_smul' := moduleSectionsAddHom_smul hW z g hg hpt M }
  exact hv.bijective_of_comp hu w fun m =>
    (moduleSectionsAddHom_tmul hW z g hg hpt M 1 m).trans (by rw [map_one, one_smul])

/-- Pulled back sections are natural in the D-module. -/
theorem moduleSectionsAddHom_naturality {N : DModule X} (f : M ⟶ N)
    (x : z.alg ⊗[Γ(X.left, W)] (openSections hW).obj M) :
    moduleSectionsAddHom hW z g hg hpt N
        ((functionsMap ((openSections hW).map f)).lTensor z.alg x) =
      ((Scheme.Modules.pullback g.left).map ((forgetAction X).map f.hom)).app ⊤
        (moduleSectionsAddHom hW z g hg hpt M x) := by
  let F := moduleSectionsAddHom hW z g hg hpt M
  let G := moduleSectionsAddHom hW z g hg hpt N
  let p := ((Scheme.Modules.pullback g.left).map ((forgetAction X).map f.hom)).app
    (⊤ : ((algSpec (CommRingCat.of k)).obj (op z.alg)).left.Opens)
  let q := ((functionsMap ((openSections hW).map f)).lTensor z.alg)
  induction x using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg G (map_zero q)).trans (map_zero G)).trans
      ((congrArg p (map_zero F)).trans (map_zero p.hom)).symm
  | add x y hx hy =>
    exact (((congrArg G (map_add q x y)).trans (map_add G _ _)).trans
      (congrArg₂ (· + ·) hx hy)).trans
        ((congrArg p (map_add F x y)).trans (map_add p.hom _ _)).symm
  | tmul a m =>
    exact ((congrArg (pointScalar z a • ·) (Scheme.Modules.pullbackSection_naturality
      ((forgetAction X).map f.hom) hg m).symm)).trans
        (Scheme.Modules.Hom.app_smul _ (pointScalar z a) _).symm

end Module

/-- The sections over an affine open of K-flat complexes of D-modules. -/
abbrev openSectionsComplex : (isKFlatDModuleComplex X).FullSubcategory ⥤
    CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W))) ℤ :=
  fromKFlat X ⋙ (openSections hW).mapHomologicalComplex _

variable (z : ClassicalPoint k Γ(X.left, W)) (g : (algSpec (CommRingCat.of k)).obj (op z.alg) ⟶ X)
  (hg : ⊤ ≤ g.left ⁻¹ᵁ W)
  (hpt : ∀ r, g.left.appLE W ⊤ hg r = pointFunctions z (z.pt r))
  (K : (isKFlatDModuleComplex X).FullSubcategory)

/-- The global sections of the inverse image of a complex. -/
abbrev pulledComplex : CochainComplex (ModuleCat.{u}
      (Scheme.functionsAlgebra ((algSpec (CommRingCat.of k)).obj (op z.alg)))) ℤ :=
  Scheme.sectionsComplex (CrystalPoint.pulledBack g K) ⊤

/-- Multiples of pulled back sections, semilinearly over the functions. -/
def pointSections (n : ℤ) : (fibreComplex z ((openSectionsComplex hW).obj K)).X n
    →ₛₗ[(pointFunctions z).toAlgHom.toRingHom] (pulledComplex z g K).X n where
  toFun := moduleSectionsAddHom hW z g hg hpt (((fromKFlat X).obj K).X n)
  map_add' := map_add _
  map_smul' := moduleSectionsAddHom_smul hW z g hg hpt (((fromKFlat X).obj K).X n)

/-- **The sections of the inverse image of a complex are the base change.** -/
theorem bijective_pointSections (n : ℤ) : Function.Bijective (pointSections hW z g hg hpt K n) :=
  bijective_moduleSectionsAddHom hW z g hg hpt _

/-- Multiples of pulled back sections commute with the differentials. -/
theorem pointSections_d (i j : ℤ) (x : (fibreComplex z ((openSectionsComplex hW).obj K)).X i) :
    pointSections hW z g hg hpt K j
        (((fibreComplex z ((openSectionsComplex hW).obj K)).d i j).hom x) =
      ((pulledComplex z g K).d i j).hom (pointSections hW z g hg hpt K i x) :=
  moduleSectionsAddHom_naturality hW z g hg hpt _ (((fromKFlat X).obj K).d i j) x

end DerivedGeometry.SmoothCrystals

end
