import Canon.DerivedGeometry.DModulePullback
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Biproduct
import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Canon.Lemmas.LanglandsSatake.InverseImage.TransferLift
import Canon.Lemmas.SatakeTheory.ModuleNotions.ExponentialModule
import Canon.Lemmas.SatakeTheory.ModuleNotions.IdentityMaps
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.ChainRule
import Mathlib.Algebra.Homology.Single

/-!
# Tests for maps of D-modules over maps of schemes

On smooth schemes in characteristic zero the maps over `f : Y ⟶ X` are the maps of D-modules out of
the inverse image `D_{Y→X} ⊗ f⁻¹M`, and over the identity the maps of D-modules. Functions pull back
to functions, and the D-module of `exp h` to that of `exp (h ∘ f)`. A map out of `O_X` sends `1` to
a horizontal section, so none sends `1` to the coordinate of the affine line.
-/

namespace DerivedGeometry.DModulePullbackTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

theorem vectorField_one {U : X.left.Opens} {v : differentialOperatorsOn X U}
    (hv : IsVectorField v) (V : {V : X.left.Opens // V ≤ U}) : v.1 V 1 = 0 := by
  have h := hv V 1 1
  simp only [mul_one, one_mul] at h
  simpa using h

/-- On `O_X`, the covariant derivative of a function `a` is `da ⊗ 1`. -/
theorem representsDerivative_structure (U : X.left.Opens) (a : Γ(X.left, U)) :
    RepresentsDerivative (structureModule X) U a (fun _ : Fin 1 => a)
      (fun _ => (1 : Γ(X.left, U))) := by
  intro U' h v _
  rw [Fin.sum_univ_one]
  show v.1 ⟨U', le_rfl⟩ (restrictSections X h a) =
    restrictSections X le_rfl (v.1 ⟨U', le_rfl⟩ (restrictSections X h a)) *
      restrictSections X h (1 : Γ(X.left, U))
  rw [map_one, mul_one, restrictSections_self]

/-- The covariant derivative of the image of a function `a` is `d (a ∘ f)` times that of `1`. -/
theorem representsDerivative_app_structure (f : Y ⟶ X)
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (φ : DModuleMap f (structureModule X) N)
    (U : X.left.Opens) (a : Γ(X.left, U)) :
    RepresentsDerivative N (f.left ⁻¹ᵁ U) (φ.app U a) (fun _ : Fin 1 => (f.left.app U).hom a)
      (fun _ => φ.app U (1 : Γ(X.left, U))) :=
  φ.app_derivative U a _ _ (representsDerivative_structure U a)

/-- A map out of the structure sheaf over any map of schemes sends `1` to a horizontal section. -/
theorem map_one_horizontal (f : Y ⟶ X) (N : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (φ : DModuleMap f (structureModule X) N) (U' : Y.left.Opens)
    (h : U' ≤ f.left ⁻¹ᵁ ⊤) (v : differentialOperatorsOn Y U') (hv : IsVectorField v) :
    operatorSMul N v (restrictDSection N h (φ.app ⊤ (1 : Γ(X.left, ⊤)))) = 0 := by
  have h1 : RepresentsDerivative (structureModule X) ⊤ (1 : Γ(X.left, ⊤))
      (Fin.elim0 : Fin 0 → Γ(X.left, ⊤)) Fin.elim0 := by
    intro W hW w hw
    rw [Fin.sum_univ_zero]
    show w.1 ⟨W, le_rfl⟩ (restrictSections X hW (1 : Γ(X.left, ⊤))) = (0 : Γ(X.left, W))
    rw [map_one]
    exact vectorField_one hw _
  exact ((φ.app_derivative ⊤ _ _ _ h1) U' h v hv).trans (Fin.sum_univ_zero _)

theorem ofHom_app {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : M ⟶ M')
    (U : X.left.Opens) (m : DSections M U) :
    (DModuleMap.ofHom φ).app U m = (φ.val.app (op U)).hom m :=
  rfl

/-- On every D-module a vector field is a derivation over the functions. -/
theorem vectorField_smul_functionSMul (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {U : X.left.Opens} (v : differentialOperatorsOn X U) (hv : IsVectorField v)
    (a : Γ(X.left, U)) (m : DSections M U) :
    operatorSMul M v (functionSMul M a m) =
      functionSMul M a (operatorSMul M v m) + functionSMul M (v.1 ⟨U, le_rfl⟩ a) m := by
  have e : v * mulOn X U a = mulOn X U a * v + mulOn X U (v.1 ⟨U, le_rfl⟩ a) := by
    refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
    change v.1 V (restrictSections X V.2 a * s) =
      restrictSections X V.2 a * v.1 V s + restrictSections X V.2 (v.1 ⟨U, le_rfl⟩ a) * s
    rw [hv V, v.2.1 ⟨U, le_rfl⟩ V V.2 a, mul_comm s]
  have key : ∀ (P Q : differentialOperatorsOn X U) (z : DSections M U),
      operatorSMul M P (operatorSMul M Q z) = operatorSMul M (P * Q) z := fun P Q z =>
    smul_smul (M := (differentialOperatorSheaf X).obj.obj (op U)) P Q z
  have kadd : ∀ (P Q : differentialOperatorsOn X U) (z : DSections M U),
      operatorSMul M (P + Q) z = operatorSMul M P z + operatorSMul M Q z := fun P Q z =>
    add_smul (R := (differentialOperatorSheaf X).obj.obj (op U)) P Q z
  change operatorSMul M v (operatorSMul M (mulOn X U a) m) =
    operatorSMul M (mulOn X U a) (operatorSMul M v m) +
      operatorSMul M (mulOn X U (v.1 ⟨U, le_rfl⟩ a)) m
  rw [key, key, e, kadd]

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

theorem complexes_comp_base {A B C : DModuleComplexes P} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (φ ≫ ψ).base = ψ.base ≫ φ.base :=
  rfl

theorem complexes_comp_app {A B C : DModuleComplexes P} (φ : A ⟶ B) (ψ : B ⟶ C) (n : ℤ)
    (U : A.base.obj.left.Opens) (m : DSections (A.complex.X n) U) :
    ((φ ≫ ψ).map n).app U m = (ψ.map n).app (φ.base.left ⁻¹ᵁ U) ((φ.map n).app U m) :=
  rfl

theorem proj_obj (A : DModuleComplexes P) : DModuleComplexes.proj.obj A = op A.base :=
  rfl

/-- Every term of an object is quasi-coherent over the functions. -/
theorem complexes_terms_quasicoherent (A : DModuleComplexes P) (n : ℤ) :
    ((forgetAction A.base.obj).obj (A.complex.X n)).IsQuasicoherent :=
  A.quasicoherent n

/-- The structure sheaf in degree zero is an object. -/
theorem structure_complex_exists (X : P.FullSubcategory) :
    ∃ (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X.obj)) ℤ)
      (h : ∀ n, isQuasicoherentDModule X.obj (K.X n)),
      (DModuleComplexes.mk X K h).base = X ∧ Nonempty (K.X 0 ≅ structureModule X.obj) := by
  classical
  refine ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (structureModule X.obj),
    fun n => ?_, rfl, ⟨HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _⟩⟩
  by_cases hn : n = 0
  · subst hn
    exact (SheafOfModules.isQuasicoherent X.obj.left.ringCatSheaf).prop_of_iso
      ((forgetAction X.obj).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _)).symm
      (DModule.structureSheaf X.obj).property
  · have : (forgetAction X.obj).Additive :=
      { map_add := fun {_ _ f g} => by ext1; ext; rfl }
    have hz : Limits.IsZero ((forgetAction X.obj).obj
        (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (structureModule X.obj)).X n)) :=
      (forgetAction X.obj).map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ n hn)
    have hfree :
        Limits.IsZero (SheafOfModules.free (R := X.obj.left.ringCatSheaf) PEmpty.{u + 1}) :=
      (Limits.IsZero.iff_id_eq_zero _).2 (Limits.Sigma.hom_ext _ _ fun i => i.elim)
    exact (SheafOfModules.isQuasicoherent X.obj.left.ringCatSheaf).prop_of_iso (hfree.iso hz)
      (inferInstanceAs
        (SheafOfModules.free (R := X.obj.left.ringCatSheaf) PEmpty.{u + 1}).IsQuasicoherent)

section AffineLine

open DifferentialOperatorSheafTests

variable (k : Type u) [Field k]

/-- The affine line mapped to the point. -/
def toPoint : specOver k (Polynomial k) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))

/-- No map of D-modules sends `1` to the coordinate of the affine line, although a map of
`O`-modules does: the coordinate is not horizontal. -/
theorem no_map_one_to_coordinate
    (φ : DModuleMap (toPoint k) (structureModule (Over.mk (𝟙 (Spec (CommRingCat.of k)))))
      (structureModule (specOver k (Polynomial k)))) :
    φ.app ⊤ (1 : Γ(Spec (CommRingCat.of k), ⊤)) ≠
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X := by
  intro h
  have hd : IsVectorField
      (derivationOperator (k := k) (A := Polynomial k) Polynomial.derivative') :=
    fun V a b => germ_injective fun x => localDerivation_mul _ (germ a x) (germ b x)
  have h0 := map_one_horizontal (toPoint k) _ φ ⊤ le_rfl _ hd
  rw [h] at h0
  have h1 := derivationOperator_apply (k := k) (A := Polynomial k) Polynomial.derivative'
    Polynomial.X
  have h2 : (derivationOperator (k := k) (A := Polynomial k) Polynomial.derivative').1 ⟨⊤, le_rfl⟩
      (restrictSections (specOver k (Polynomial k)) le_rfl
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X)) = 0 := h0
  rw [restrictSections_self, h1] at h2
  have h3 := congrArg (fun f : Γ(Spec (CommRingCat.of (Polynomial k)), ⊤) =>
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom.hom f) h2
  simp at h3

end AffineLine

section Smooth

open ClassicalLanglands SatakeTheory

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- Functions pull back along every map to a smooth scheme. -/
theorem exists_map_functions [Smooth X.hom] (f : Y ⟶ X) :
    ∃ φ : DModuleMap f (structureModule X) (structureModule Y),
      ∀ (U : X.left.Opens) (a : Γ(X.left, U)), φ.app U a = (f.left.app U).hom a :=
  ⟨functionsMap f, fun _ _ => rfl⟩

variable [CharZero k]

/-- On a chart every section has an expression of its covariant derivative, `∑ dxₗ ⊗ ∂ₗ m`. -/
theorem representsDerivative_coordinates {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (m : DSections M U) :
    RepresentsDerivative M U m c.coord
      (fun l => operatorSMul M ((differentialFrameOn X hU c).op l) m) := by
  intro U' h v hv
  refine (congrArg (fun w => operatorSMul M w (restrictDSection M h m))
    (vectorField_eq_sum hU c h hv)).trans ?_
  refine (Finset.sum_smul (R := (differentialOperatorSheaf X).obj.obj (op U'))).trans ?_
  exact Finset.sum_congr rfl fun l _ => (mul_smul _ _ _).trans
    (congrArg (functionSMul M _) (restrictDSection_operatorSMul h _ m).symm)

/-- The chain rule: over a chart with coordinates `xₗ` a vector field `v` sends the image of `m` to
the sum of the functions `v (xₗ ∘ f)` times the images of `∂ₗ m`. -/
theorem vectorField_smul_app (φ : DModuleMap f M N) {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) {W : Y.left.Opens} (h : W ≤ f.left ⁻¹ᵁ U)
    {v : differentialOperatorsOn Y W} (hv : IsVectorField v) (m : DSections M U) :
    operatorSMul N v (restrictDSection N h (φ.app U m)) =
      ∑ l, functionSMul N (v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l)))
        (restrictDSection N h
          (φ.app U (operatorSMul M ((differentialFrameOn X hU c).op l) m))) :=
  φ.operatorSMul_restrict_app f hU c h hv m

variable [Smooth X.hom]

/-- Over the identity the maps are linear over all differential operators. -/
theorem map_id_operatorSMul (φ : DModuleMap (𝟙 X) M M') {U : X.left.Opens}
    (P : differentialOperatorsOn X U) (m : DSections M U) :
    φ.app U (operatorSMul M P m) = operatorSMul M' P (φ.app U m) :=
  app_operatorSMul φ P m

/-- The maps over the identity are the morphisms of D-modules. -/
theorem ofHom_bijective (M M' : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Function.Bijective (DModuleMap.ofHom : (M ⟶ M') → DModuleMap (𝟙 X) M M') :=
  (identityMapEquiv M M').bijective

variable [Smooth Y.hom]

/-- The maps over `f` are the morphisms of D-modules out of the inverse image `D_{Y→X} ⊗ f⁻¹M`,
`g` giving `m ↦ g (1 ⊗ m)`. -/
theorem exists_equiv_inverseImage (f : Y ⟶ X)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ∃ e : (transferPullback f M ⟶ N) ≃ DModuleMap f M N,
      ∀ (g : transferPullback f M ⟶ N) (U : X.left.Opens) (m : DSections M U),
        (e g).app U m = g.val.app (op (f.left ⁻¹ᵁ U)) (transferUnitOn f M le_rfl m) := by
  refine ⟨Equiv.ofBijective (DModuleMap.postHom (transferUnit f M)) ⟨fun g g' h => ?_, fun φ => ?_⟩,
    fun _ _ _ => rfl⟩
  · exact LanglandsSatake.transferPullback_hom_ext f fun U m =>
      DFunLike.congr_fun (congrFun (congrArg DModuleMap.app h) U) m
  · obtain ⟨g, hg, -⟩ := LanglandsSatake.exists_transferLift f φ
    exact ⟨g, DModuleMap.ext (funext fun U => AddMonoidHom.ext fun m =>
      (hg le_rfl m).trans (ConcreteCategory.congr_hom (N.val.presheaf.map_id _) _))⟩

omit [Smooth Y.hom] in
theorem functionSMul_exponentialModule (h : Γ(X.left, ⊤)) {U : X.left.Opens} (a m : Γ(X.left, U)) :
    functionSMul (exponentialModule h) a m = a * m :=
  ((exponentialConnection h).act_mulOn a m).trans (congrArg (· * m) (restrictSections_self X U a))

/-- Pulling functions back is a map from the D-module of `exp h` to that of `exp (h ∘ f)`. -/
theorem exists_map_exponential (f : Y ⟶ X) (h : Γ(X.left, ⊤)) :
    ∃ φ : DModuleMap f (exponentialModule h)
        (exponentialModule (pullbackSections f f.left.preimage_top.ge h)),
      ∀ (U : X.left.Opens) (a : Γ(X.left, U)), φ.app U a = pullbackSections f le_rfl a := by
  refine ⟨mapOfChainRule
    (fun V => (pullbackSections f (le_refl (f.left ⁻¹ᵁ V))).toRingHom.toAddMonoidHom)
    (fun {V V'} i (m : Γ(X.left, V)) => (pullbackSections_restrict f le_rfl i m).symm.trans
      (restrict_pullbackSections f le_rfl (f.left.preimage_mono i) m).symm)
    (fun V a (m : Γ(X.left, V)) => ?_) (fun {V} hV n c {W} i {v} hv (m : Γ(X.left, V)) => ?_),
    fun _ _ => rfl⟩
  · rw [functionSMul_exponentialModule]
    exact (map_mul (pullbackSections f (le_refl (f.left ⁻¹ᵁ V))) a m).trans
      (functionSMul_exponentialModule _ _ _).symm
  let d (l : Fin n) : Γ(X.left, V) := c.deriv l m + c.deriv l (restrictSections X le_top h) * m
  have hM (l : Fin n) :
      operatorSMul (exponentialModule h) ((differentialFrameOn X hV c).op l) m = d l :=
    (operatorSMul_exponentialModule h
      (isVectorField_restrictOperators_op hV c (le_refl V) l) m).trans
        (congrArg₂ (fun a b => a + b * m) (differentialFrameOn_op_apply X hV c l _)
          (differentialFrameOn_op_apply X hV c l _))
  have hh : restrictSections Y (le_top : W ≤ ⊤) (pullbackSections f f.left.preimage_top.ge h) =
      pullbackSections f i (restrictSections X le_top h) := by
    rw [restrict_pullbackSections, pullbackSections_restrict]
  refine (operatorSMul_exponentialModule _ hv _).trans (Eq.trans (b := ∑ l,
    v.1 ⟨W, le_rfl⟩ (pullbackSections f i (c.coord l)) * pullbackSections f i (d l)) ?_
    (Finset.sum_congr rfl fun l _ => ?_))
  · rw [hh]
    change v.1 ⟨W, le_rfl⟩ (restrictSections Y i (pullbackSections f le_rfl m)) +
      v.1 ⟨W, le_rfl⟩ _ * restrictSections Y i (pullbackSections f le_rfl m) = _
    rw [restrict_pullbackSections, vectorField_pullbackSections f c i hv,
      vectorField_pullbackSections f c i hv]
    simp only [d, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  · rw [hM]
    refine Eq.trans ?_ (functionSMul_exponentialModule _ _ _).symm
    exact congrArg (_ * ·) (restrict_pullbackSections f le_rfl i (d l)).symm

end Smooth

end

end DerivedGeometry.DModulePullbackTests
