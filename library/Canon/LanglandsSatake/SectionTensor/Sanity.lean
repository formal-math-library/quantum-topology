import Canon.LanglandsSatake.SectionTensor
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.DModule.PuncturedLineExtension
import Canon.Lemmas.LanglandsSatake.Convolution.GeneratingSections
import Canon.Lemmas.LanglandsSatake.Convolution.PullbackIdentitySections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Associator
import Canon.Lemmas.LanglandsSatake.Fibre.TensorUnit
import Canon.Lemmas.LanglandsSatake.SectionTensor.OperatorPairing
import Canon.Lemmas.LanglandsSatake.SmoothProduct
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.Pairings
import Canon.Lemmas.SatakeTheory.ExternalProducts.Diagonal
import Mathlib.Data.Rat.Defs

/-!
# Tests of tensors of sections

Functions move out of either factor, tensors commute with restriction and with maps of modules, and
vector fields act on them by the Leibniz rule. They are symmetric and associative, they generate the
tensor product, and they are the universal pairing: the maps out of `M ⊗ N` are the pairings of `M`
and `N`. The stalks are the tensor products of the stalks over the functions, and the tensor product
is the external product along the diagonal.

Under `M ⊗ O ≅ M` the tensor `m ⊗ b` is `b m`. A bidifferential operator `Φ` tensored with two
functions `a` and `b` is `Φ (a, b)`, so `a ⊗ b` is `a b`. On the affine line that is zero only if one
of them is, but a function on the punctured line has tensor zero with every section of a module
supported at the origin.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm)

open scoped TensorProduct

namespace LanglandsSatake.SectionTensorTests

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

section Laws

universe u

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)} {W : Z.left.Opens}

/-- A function moves from one factor to the other. -/
theorem sectionTensor_balanced (a : Γ(Z.left, W)) (m : DSections M W) (n : DSections N W) :
    sectionTensor M N W (functionSMul M a m) n = sectionTensor M N W m (functionSMul N a n) :=
  (sectionTensor_functionSMul_left a m n).trans (sectionTensor_functionSMul_right a m n).symm

/-- Tensors commute with restriction. -/
theorem sectionTensor_restriction {W' : Z.left.Opens} (h : W' ≤ W) (m : DSections M W)
    (n : DSections N W) :
    sectionTensor M N W' (restrictDSection M h m) (restrictDSection N h n) =
      restrictDSection _ h (sectionTensor M N W m n) :=
  sectionTensor_restrict h m n

/-- Maps of modules act factor by factor. -/
theorem map_sectionTensor {M' N' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : M ⟶ M')
    (ψ : N ⟶ N') (m : DSections M W) (n : DSections N W) :
    ((tensorModules Z).map ((φ, ψ) : (M, N) ⟶ (M', N'))).val.app (op W) (sectionTensor M N W m n) =
      sectionTensor M' N' W (φ.val.app (op W) m) (ψ.val.app (op W) n) :=
  tensorModules_map_sectionTensor φ ψ m n

/-- Vector fields act by the Leibniz rule. -/
theorem sectionTensor_leibniz {v : differentialOperatorsOn Z W} (hv : IsVectorField v)
    (m : DSections M W) (n : DSections N W) :
    operatorSMul _ v (sectionTensor M N W m n) =
      sectionTensor M N W (operatorSMul M v m) n + sectionTensor M N W m (operatorSMul N v n) :=
  operatorSMul_sectionTensor_of_isVectorField hv m n

/-- The germ of `m ⊗ n` is that of the class of multiplication tensored with the germs of `m` and
`n`. -/
theorem moduleGerm_sectionTensor {x : Z.left} (hx : x ∈ W) (m : DSections M W)
    (n : DSections N W) :
    moduleGerm _ W x hx (sectionTensor M N W m n) =
      stalkTensorMap (singlePair M N).1 (singlePair M N).2 x
        (stalkProductMap (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).inv
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv x
          (moduleGerm M.val W x hx m ⊗ₜ moduleGerm N.val W x hx n)) :=
  LanglandsSatake.moduleGerm_sectionTensor M N hx m n

variable [CharZero k] [Smooth Z.hom]

/-- `M ⊗ O` is `M`, the tensor of `m` and a function `b` going to `b m`. -/
theorem exists_iso_sectionTensor_structureModule
    (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ e : ((tensorFunctor Z).obj M).obj (structureModule Z) ≅ M,
      ∀ (W : Z.left.Opens) (m : DSections M W) (b : Γ(Z.left, W)),
        e.hom.val.app (op W) (sectionTensor M (structureModule Z) W m b) = functionSMul M b m := by
  refine ⟨((tensorFunctorUnit (X := Z)).app M).symm, fun W m b => ?_⟩
  have hb : functionSMul (structureModule Z) b
      (show DSections (structureModule Z) W from (1 : Γ(Z.left, W))) = b := by
    show restrictSections Z le_rfl b * 1 = b
    rw [restrictSections_self, mul_one]
  have h : sectionTensor M (structureModule Z) W m b =
      ((tensorFunctorUnit (X := Z)).hom.app M).val.app (op W) (functionSMul M b m) :=
    ((congrArg (sectionTensor M (structureModule Z) W m) hb.symm).trans
      (sectionTensor_functionSMul_right b m _)).trans (sectionTensor_functionSMul_left b m _).symm
  refine (congrArg _ h).trans ?_
  exact congrArg (fun g : M ⟶ M => g.val.app (op W) (functionSMul M b m))
    ((tensorFunctorUnit (X := Z)).hom_inv_id_app M)

/-- **Symmetry**: `M ⊗ N` is `N ⊗ M`, by `m ⊗ n ↦ n ⊗ m`. -/
theorem exists_swap_sectionTensor (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ σ : tensorOverFunctions M N ≅ tensorOverFunctions N M,
      ∀ (W : Z.left.Opens) (m : DSections M W) (n : DSections N W),
        σ.hom.val.app (op W) (sectionTensor M N W m n) = sectionTensor N M W n m :=
  ⟨tensorSwapIso M N, fun _ m n => tensorSwapIso_sectionTensor M N m n⟩

/-- **Associativity**: `L ⊗ (M ⊗ N)` is `(L ⊗ M) ⊗ N`, by `l ⊗ (m ⊗ n) ↦ (l ⊗ m) ⊗ n`. -/
theorem exists_associator_sectionTensor
    (L M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ α : tensorOverFunctions L (tensorOverFunctions M N) ≅
        tensorOverFunctions (tensorOverFunctions L M) N,
      ∀ (W : Z.left.Opens) (l : DSections L W) (m : DSections M W) (n : DSections N W),
        α.hom.val.app (op W) (sectionTensor L _ W l (sectionTensor M N W m n)) =
          sectionTensor _ N W (sectionTensor L M W l m) n :=
  ⟨tensorAssociator L M N, fun _ l m n => tensorAssociator_sectionTensor L M N l m n⟩

/-- The tensors of sections generate the tensor product. -/
theorem isGeneratedBy_sectionTensor (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    IsGeneratedBy ((bidifferentialBimodule Z).sheafTensorOnSheaves.obj (externalModuleOfPair M N))
      {s | ∃ m n, s.2 = sectionTensor M N s.1 m n} := fun x => by
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨t, rfl⟩ := (bijective_tensorStalkMap M N x).2 y
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul a b =>
    obtain ⟨U₁, h₁, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf a
    obtain ⟨U₂, h₂, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf b
    have h : x ∈ U₁ ⊓ U₂ := ⟨h₁, h₂⟩
    rw [← TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
        x h m,
      ← TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
        x h n]
    exact Submodule.subset_span ⟨⟨U₁ ⊓ U₂, _⟩, h, ⟨_, _, rfl⟩,
      (tensorStalkMap_germ M N h _ _).symm⟩

/-- **The universal property**: every pairing `ψ` of `M` and `N` gives exactly one map of D-modules
out of `M ⊗ N`, by `m ⊗ n ↦ ψ (m, n)`. -/
theorem isExternalProduct_sectionTensor
    (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ φ : DModulePairing (𝟙 Z) (𝟙 Z) M N (tensorOverFunctions M N),
      φ.IsExternalProduct ∧ ∀ (U V : Z.left.Opens) (m : DSections M U) (n : DSections N V),
        φ.app U V m n = sectionTensor M N (U ⊓ V) (restrictDSection M inf_le_left m)
          (restrictDSection N inf_le_right n) := by
  refine ⟨tensorPairing M N, fun E ψ => ?_, fun U V m n => rfl⟩
  obtain ⟨g, hg, -⟩ := SatakeTheory.isExternalProduct_pairingOfMaps (𝟙 Z) (𝟙 Z) M N E ψ
  let τ := (tensorModules Z).map ((transferIdUnit M, transferIdUnit N) :
    (M, N) ⟶ (transferPullback (𝟙 Z) M, transferPullback (𝟙 Z) N))
  have hu (L : SheafOfModules.{u} (differentialOperatorSheaf Z)) {U W : Z.left.Opens} (h : W ≤ U)
      (l : DSections L U) : (transferIdUnit L).val.app (op W) (restrictDSection L h l) =
        restrictDSection _ h (transferUnitOn (𝟙 Z) L le_rfl l) :=
    PresheafOfModules.naturality_apply (transferIdUnit L).val (homOfLE h).op l
  have key (U V : Z.left.Opens) (m : DSections M U) (n : DSections N V) :
      (τ ≫ g).val.app (op (U ⊓ V)) ((tensorPairing M N).app U V m n) = ψ.app U V m n :=
    (congrArg (g.val.app (op (U ⊓ V))) ((map_sectionTensor _ _ _ _).trans
      (congrArg₂ (fun s t => sectionTensor _ _ (U ⊓ V) s t) (hu M inf_le_left m)
        (hu N inf_le_right n)))).trans (hg U V m n)
  refine ⟨_, key, fun g' hg' => (isGeneratedBy_tensorPairing M N).hom_ext ?_⟩
  rintro _ ⟨⟨U, m⟩, -, ⟨V, n⟩, -, rfl⟩
  exact (hg' U V m n).trans (key U V m n).symm

/-- The stalk of the tensor product is the tensor product of the stalks over the local ring, the
germ of `m ⊗ n` being the tensor of the germs. -/
theorem exists_stalkEquiv_sectionTensor (M N : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (x : Z.left) :
    ∃ e : StalkProduct M N x ≃+ stalkObj ((bidifferentialBimodule Z).sheafTensorOnSheaves.obj
        (externalModuleOfPair M N)).val x,
      ∀ (U : Z.left.Opens) (hx : x ∈ U) (m : DSections M U) (n : DSections N U),
        e (moduleGerm M.val U x hx m ⊗ₜ moduleGerm N.val U x hx n) =
          moduleGerm _ U x hx (sectionTensor M N U m n) :=
  ⟨AddEquiv.ofBijective (tensorStalkMap M N x) (bijective_tensorStalkMap M N x),
    fun _ hx m n => tensorStalkMap_germ M N hx m n⟩

attribute [local instance] smooth_prod in
/-- The tensor product is the inverse image of the external product along the diagonal, `m ⊠ n`
going to `m ⊗ n`. -/
theorem exists_diagonalIso_sectionTensor (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ θ : (modulePullback (diag Z)).obj (((externalProduct Z Z).obj M).obj N) ≅
        (bidifferentialBimodule Z).sheafTensorOnSheaves.obj (externalModuleOfPair M N),
      ∀ (U V : Z.left.Opens) (m : DSections M U) (n : DSections N V),
        Carries (diag Z) θ.hom ((externalPairing Z Z M N).app U V m n)
          (sectionTensor M N (U ⊓ V) (restrictDSection M inf_le_left m)
            (restrictDSection N inf_le_right n)) :=
  SatakeTheory.exists_diagonalPullbackIso M N

/-- **Evaluation**: a bidifferential operator `Φ` tensored with functions `a` and `b` goes to
`Φ (a, b)` under an isomorphism `O ⊗ O ≅ O`, and `a ⊗ b` goes to `a b`. -/
theorem exists_evaluation_sectionTensor (Z : Over (Spec (CommRingCat.of k))) [Smooth Z.hom] :
    ∃ e : (tensorModules Z).obj (structureModule Z, structureModule Z) ≅ structureModule Z,
      (∀ (W : Z.left.Opens) (Φ : Bidifferential Z W) (a b : Γ(Z.left, W)),
        e.hom.val.app (op W) (operatorPairing (M := structureModule Z) (N := structureModule Z)
          Φ a b) = Φ.1 ⟨W, le_rfl⟩ a b) ∧
      ∀ (W : Z.left.Opens) (a b : Γ(Z.left, W)),
        e.hom.val.app (op W) (sectionTensor (structureModule Z) (structureModule Z) W a b) =
          a * b := by
  obtain ⟨e, he⟩ := exists_iso_sectionTensor_structureModule (structureModule Z)
  have hmul (W : Z.left.Opens) (a b : Γ(Z.left, W)) :
      e.hom.val.app (op W) (sectionTensor (structureModule Z) (structureModule Z) W a b) =
        a * b := (he W a b).trans (by
    show restrictSections Z le_rfl b * a = a * b
    rw [restrictSections_self, mul_comm])
  have hclass (V : Z.left.Opens) (a b : DSections (structureModule Z) V) :
      operatorPairing (bidifferentialMul Z V) a b = sectionTensor _ _ V a b :=
    congrArg (fun t => toSheafTensor _ V ((bidifferentialBimodule Z).tmul (U := V) ⟨V, le_rfl⟩ t
      (sectionPair a b))) ((bidifferentialBimodule Z).res_id _).symm
  have hpre {V : Z.left.Opens} (E : BiOperators Z V) (a b : Γ(Z.left, V)) :
      e.hom.val.app (op V) (operatorPairing (M := structureModule Z) (N := structureModule Z)
        (mulPrecomp V E) a b) = (mulPrecomp V E).1 ⟨V, le_rfl⟩ a b := by
    induction E using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, operatorPairing_zero]
      exact map_zero (e.hom.val.app (op V)).hom
    | add E E' h h' =>
      rw [map_add, operatorPairing_add]
      exact (map_add (e.hom.val.app (op V)).hom _ _).trans (congrArg₂ (· + ·) h h')
    | tmul P Q =>
      refine (congrArg (e.hom.val.app (op V)).hom
        ((operatorPairing_precomp (bidifferentialMul Z V) P Q _ _).trans (hclass V _ _))).trans ?_
      exact (hmul V (P.1 ⟨V, le_rfl⟩ a) (Q.1 ⟨V, le_rfl⟩ b)).trans
        (mulPrecomp_tmul_apply P Q ⟨V, le_rfl⟩ a b).symm
  refine ⟨e, fun W Φ a b => SheafOfModules.eq_of_moduleGerm_eq fun x hx => ?_, hmul⟩
  obtain ⟨V, hxV, hVW, hV, n, ⟨c⟩⟩ := exists_coordinateSystem_le (Y := Z) hx
  obtain ⟨E, hE⟩ := mulPrecomp_surjective hV c (restrictBidifferential hVW Φ)
  rw [← DerivedTensor.moduleGerm_res hVW hxV, ← DerivedTensor.moduleGerm_res hVW hxV
    (show (structureModule Z).val.obj (op W) from Φ.1 ⟨W, le_rfl⟩ a b)]
  refine congrArg _ ?_
  refine (PresheafOfModules.naturality_apply e.hom.val (homOfLE hVW).op _).symm.trans ?_
  refine (congrArg (e.hom.val.app (op V)).hom (operatorPairing_restrict hVW Φ _ _)).trans ?_
  rw [← hE]
  refine (hpre E _ _).trans ?_
  rw [hE]
  exact (Φ.2.1 ⟨W, le_rfl⟩ ⟨V, hVW⟩ hVW a b).symm

/-- Under `O ⊗ O ≅ O`, maps `φ` and `ψ` from a module to the functions take `m ⊗ n` to
`φ (m) ψ (n)`. -/
theorem exists_product_sectionTensor (Z : Over (Spec (CommRingCat.of k))) [Smooth Z.hom] :
    ∃ e : (tensorModules Z).obj (structureModule Z, structureModule Z) ≅ structureModule Z,
      ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) (φ ψ : M ⟶ structureModule Z)
        (W : Z.left.Opens) (m n : DSections M W) (a b : Γ(Z.left, W)),
        φ.val.app (op W) m = a → ψ.val.app (op W) n = b →
          e.hom.val.app (op W) (((tensorModules Z).map ((φ, ψ) :
            (M, M) ⟶ (structureModule Z, structureModule Z))).val.app (op W)
              (sectionTensor M M W m n)) = a * b := by
  obtain ⟨e, -, he⟩ := exists_evaluation_sectionTensor Z
  refine ⟨e, fun M φ ψ W m n a b hm hn => ?_⟩
  rw [map_sectionTensor, hm, hn]
  exact he W a b

end Laws

/-- The point over `ℚ`. -/
abbrev point : Over (Spec (CommRingCat.of ℚ)) := Over.mk (𝟙 _)

instance : Smooth point.hom := inferInstanceAs (Smooth (𝟙 _))

/-- On the point `1 ⊗ 1` is not zero. -/
theorem sectionTensor_one_one_ne_zero :
    sectionTensor (structureModule point) (structureModule point) ⊤
        (1 : Γ(point.left, ⊤)) (1 : Γ(point.left, ⊤)) ≠ 0 := fun h => by
  obtain ⟨e, he⟩ := exists_iso_sectionTensor_structureModule (structureModule point)
  have : Nonempty (⊤ : point.left.Opens) :=
    ⟨⟨(show point.left from (inferInstance : Nonempty (Spec (CommRingCat.of ℚ))).some), trivial⟩⟩
  have h₁ := ((congrArg (e.hom.val.app (op ⊤)).hom h).trans
    (map_zero (e.hom.val.app (op ⊤)).hom)).symm.trans (he ⊤ (1 : Γ(point.left, ⊤)) 1)
  refine one_ne_zero (α := Γ(point.left, ⊤)) ?_
  refine (h₁.trans ?_).symm
  show restrictSections point le_rfl (1 : Γ(point.left, ⊤)) * 1 = 1
  rw [map_one, mul_one]

section Line

/-- The affine line over `ℚ` is smooth. -/
local instance : Smooth (affineLineOver ℚ).hom := smooth_affineLineOver ℚ

/-- On the affine line the tensor of two functions goes to their product under `O ⊗ O ≅ O`. -/
theorem exists_iso_sectionTensor_line :
    ∃ e : ((tensorFunctor (affineLineOver ℚ)).obj (structureModule (affineLineOver ℚ))).obj
        (structureModule (affineLineOver ℚ)) ≅ structureModule (affineLineOver ℚ),
      ∀ a b : Γ((affineLineOver ℚ).left, ⊤),
        e.hom.val.app (op ⊤) (sectionTensor (structureModule (affineLineOver ℚ))
          (structureModule (affineLineOver ℚ)) ⊤ a b) = a * b := by
  obtain ⟨e, he⟩ := exists_iso_sectionTensor_structureModule (structureModule (affineLineOver ℚ))
  refine ⟨e, fun a b => (he ⊤ a b).trans ?_⟩
  show restrictSections (affineLineOver ℚ) le_rfl b * a = a * b
  rw [restrictSections_self, mul_comm]

/-- On the affine line the tensor of two functions is zero only if one of them is. -/
theorem sectionTensor_line_eq_zero_iff (a b : Γ((affineLineOver ℚ).left, ⊤)) :
    sectionTensor (structureModule (affineLineOver ℚ)) (structureModule (affineLineOver ℚ)) ⊤
      a b = 0 ↔ a = 0 ∨ b = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨e, he⟩ := exists_iso_sectionTensor_line
    have : IsDomain Γ((affineLineOver ℚ).left, ⊤) :=
      (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (Fin 1) ℚ))).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
    exact mul_eq_zero.1 ((he a b).symm.trans
      ((congrArg (e.hom.val.app (op ⊤)).hom h).trans (map_zero (e.hom.val.app (op ⊤)).hom)))
  · rintro (rfl | rfl)
    · exact congrArg (fun f : _ →+ _ => f b) (sectionTensor (structureModule (affineLineOver ℚ))
        (structureModule (affineLineOver ℚ)) ⊤).map_zero
    · exact (sectionTensor (structureModule (affineLineOver ℚ))
        (structureModule (affineLineOver ℚ)) ⊤ a).map_zero

/-- On the affine line the functions on the punctured line have zero tensor product with a module
supported at the origin, though neither is zero. -/
theorem exists_sectionTensor_eq_zero :
    ∃ N : SheafOfModules.{0} (differentialOperatorSheaf (affineLineOver ℚ)),
      (∃ (W : (affineLineOver ℚ).left.Opens) (m : DSections (puncturedLineExtension ℚ) W)
        (n : DSections N W), m ≠ 0 ∧ n ≠ 0) ∧
      ∀ (W : (affineLineOver ℚ).left.Opens) (m : DSections (puncturedLineExtension ℚ) W)
        (n : DSections N W), sectionTensor (puncturedLineExtension ℚ) N W m n = 0 := by
  obtain ⟨N, g, hN, h₀, hg⟩ := exists_ne_zero_map_extendFromOpen ℚ
  refine ⟨N, ?_, fun W m n => SheafOfModules.eq_of_moduleGerm_eq fun x hx => ?_⟩
  · by_contra! h
    refine hg (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun ⟨V⟩ =>
      ModuleCat.hom_ext (LinearMap.ext fun s => ?_)))
    by_cases hs : s = 0
    · rw [hs]; simp
    · exact h V s _ hs
  obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset hx
  let t : Γ((affineLineOver ℚ).left, V) :=
    restrictSections _ le_top ((affineLineCoordinate ℚ).coord 0)
  have hle : puncturedLine ℚ ⊓ V ≤ (affineLineOver ℚ).left.basicOpen t :=
    ((Scheme.basicOpen_res _ _ (homOfLE le_top).op).trans (inf_comm _ _)).ge
  obtain ⟨j, hj⟩ := exists_pow_smul_eq_zero hN hV t (restrictDSection N hVW n)
    ((h₀ _ ((Scheme.basicOpen_res _ _ (homOfLE le_top).op).le.trans inf_le_right)).elim _ _)
  obtain ⟨w, hw⟩ := exists_mul_pow_restrictSections_eq_one hV t j
  let m' : Γ((affineLineOver ℚ).left, puncturedLine ℚ ⊓ V) := restrictDSection _ hVW m
  have hm : functionSMul (puncturedLineExtension ℚ) (t ^ j)
      (show DSections (puncturedLineExtension ℚ) V from restrictSections _ hle w * m') =
        restrictDSection _ hVW m := by
    change restrictSections _ (inf_le_right : puncturedLine ℚ ⊓ V ≤ V) (t ^ j) *
      (restrictSections _ hle w * m') = m'
    rw [← restrictSections_restrictSections _ (Scheme.basicOpen_le _ t) hle, ← mul_assoc,
      ← map_mul, map_pow, mul_comm _ w, hw, map_one, one_mul]
  have h : sectionTensor (puncturedLineExtension ℚ) N V (restrictDSection _ hVW m)
      (restrictDSection N hVW n) = 0 := by
    rw [← hm, sectionTensor_balanced]
    exact (congrArg _ hj).trans (map_zero _)
  exact (DerivedTensor.moduleGerm_res hVW hxV _).symm.trans ((congrArg (moduleGerm _ V x hxV)
    ((sectionTensor_restriction hVW m n).symm.trans h)).trans
      ((map_zero _).trans (map_zero _).symm))

end Line

end LanglandsSatake.SectionTensorTests

end
