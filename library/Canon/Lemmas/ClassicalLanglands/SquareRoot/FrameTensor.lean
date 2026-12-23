import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DetFibre
import Canon.Lemmas.ClassicalLanglands.CurveBridge.EvalTensor
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.TensorSections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.LocallyBijective

/-!
# Tensor products of modules with local frames

Maps out of a tensor product of sheaves of modules are compared on products of sections. For
modules with local frames the tensor product is associative, and a module with frames of one
member is inverted by its dual.

## Main results

* `AlgebraicGeometry.Scheme.Modules.tensorAssocOfFrames`, `tensorSwap`, `tensorUnitIso`.
* `AlgebraicGeometry.Scheme.Modules.isIso_dualEval`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory TensorProduct
open ClassicalLanglands.CurveBridge (IsFrame HasFrames frameMap combination isFrame_toSheafify)

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Maps out of a pullback agree if they agree on pulled back sections. -/
theorem pullback_sec_hom_ext {g : X ⟶ Y} {M : Y.Modules} {N : X.Modules}
    {φ ψ : (pullback g).obj M ⟶ N}
    (h : ∀ (U : Y.Opens) (x : Γ(M, U)), φ.app (g ⁻¹ᵁ U) (pullbackSec g M U x) =
      ψ.app (g ⁻¹ᵁ U) (pullbackSec g M U x)) : φ = ψ := by
  refine ((pullbackPushforwardAdjunction g).homEquiv _ _).injective (hom_ext _ _ fun U => ?_)
  ext x
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h U x

/-- The pullback of a map on pulled back sections. -/
theorem pullback_map_pullbackSec (g : X ⟶ Y) {M N : Y.Modules} (φ : M ⟶ N) {U : Y.Opens}
    (x : Γ(M, U)) :
    ((pullback g).map φ).app (g ⁻¹ᵁ U) (pullbackSec g M U x) = pullbackSec g N U (φ.app U x) :=
  congr(($((pullbackPushforwardAdjunction g).unit.naturality φ)).app U x).symm

/-- The adjoint of a map into a direct image on pulled back sections. -/
theorem homEquiv_symm_pullbackSec (g : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (φ : M ⟶ (pushforward g).obj N) {U : Y.Opens} (x : Γ(M, U)) :
    (((pullbackPushforwardAdjunction g).homEquiv _ _).symm φ).app (g ⁻¹ᵁ U) (pullbackSec g M U x) =
      φ.app U x := by
  conv_rhs => rw [← ((pullbackPushforwardAdjunction g).homEquiv _ _).apply_symm_apply φ,
    Adjunction.homEquiv_unit]
  rfl

/-- The comparison map of a tensor product on pulled back products. -/
theorem tensorPullback_pullbackSec (g : X ⟶ Y) {M N : Y.Modules} {U : Y.Opens} (m : Γ(M, U))
    (n : Γ(N, U)) :
    (tensorPullback g M N).app (g ⁻¹ᵁ U) (pullbackSec g (tensorObj M N) U (tmul m n)) =
      tmul (pullbackSec g M U m) (pullbackSec g N U n) :=
  (homEquiv_symm_pullbackSec g _ _).trans
    (ClassicalLanglands.CurveBridge.tensorDesc_app_tmul _ _ m n)

/-! ### Frames -/

/-- Frames restrict. -/
theorem isFrame_res {M : X.Modules} {ι : Type*} [Fintype ι] {U V : X.Opens} {e : ι → Γ(M, U)}
    (he : IsFrame M e) (h : V ≤ U) : IsFrame M fun i => sectionRes M h (e i) := fun W hW => by
  convert! he W (hW.trans h) using 1
  funext a
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (sectionRes_sectionRes M h hW (e i))

/-- A map taking a frame to a frame is bijective on the sections over smaller opens. -/
theorem bijective_app_of_isFrame {M N : X.Modules} (φ : M ⟶ N) {ι : Type*} [Fintype ι]
    {U : X.Opens} {e : ι → Γ(M, U)} (he : IsFrame M e) (hφ : IsFrame N fun i => φ.app U (e i))
    {V : X.Opens} (h : V ≤ U) : Function.Bijective (φ.app V).hom := by
  refine (Function.Bijective.of_comp_iff _ (he V h)).1 ?_
  convert! hφ V h using 1
  funext a
  refine (map_sum (φ.app V).hom _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (Hom.app_smul φ (a i) _).trans (congrArg (a i • ·)
    (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) (e i)))

/-- A tensor product of modules with frames has frames. -/
theorem _root_.ClassicalLanglands.CurveBridge.HasFrames.tensorObj {M N : X.Modules} (hM : HasFrames M) (hN : HasFrames N) :
    HasFrames (tensorObj M N) := fun x => by
  obtain ⟨U, hx, n, e, he⟩ := hM x
  obtain ⟨V, hxV, m, e', he'⟩ := hN x
  exact ⟨U ⊓ V, ⟨hx, hxV⟩, n * m, _, ((isFrame_res he inf_le_left).tmul
    (isFrame_res he' inf_le_right)).reindex finProdFinEquiv.symm⟩

/-- The structure sheaf has frames. -/
theorem hasFrames_structureModule (X : Scheme.{u}) : HasFrames (structureModule X) := fun _ => by
  refine ⟨⊤, trivial, 1, fun _ => (1 : Γ(X, ⊤)), fun V h => ?_⟩
  convert! (Equiv.funUnique (Fin 1) Γ(X, V)).bijective using 1
  funext a
  change ∑ i : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  change a 0 * resRing h 1 = a default
  rw [map_one, mul_one]
  rfl

/-! ### The isomorphisms -/

/-- The exchange of the factors of a tensor product. -/
def tensorSwapHom (M N : X.Modules) : tensorObj M N ⟶ tensorObj N M :=
  tensorDesc (fun U => LinearMap.mk₂ Γ(X, U) (fun m n => tmul n m)
    (fun m m' n => tmul_add_right n m m') (fun r m n => tmul_smul_right r n m)
    (fun m n n' => add_tmul_left n n' m) fun r m n => smul_tmul_left r n m)
    fun _ _ h m n => res_tmul h n m

theorem tensorSwapHom_tmul {M N : X.Modules} {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U)) :
    (tensorSwapHom M N).app U (tmul m n) = tmul n m :=
  ClassicalLanglands.CurveBridge.tensorDesc_app_tmul _ _ m n

/-- The tensor product is commutative. -/
def tensorSwap (M N : X.Modules) : tensorObj M N ≅ tensorObj N M where
  hom := tensorSwapHom M N
  inv := tensorSwapHom N M
  hom_inv_id := tensorObj_hom_ext fun U m n => by
    simp [tensorSwapHom_tmul]
  inv_hom_id := tensorObj_hom_ext fun U m n => by
    simp [tensorSwapHom_tmul]

/-- Multiplication by functions, out of the tensor product with the structure sheaf. -/
def tensorUnitHom (M : X.Modules) : tensorObj (structureModule X) M ⟶ M :=
  tensorDesc (fun U => (show Γ(structureModule X, U) →ₗ[Γ(X, U)] Γ(M, U) →ₗ[Γ(X, U)] Γ(M, U) from
      LinearMap.lsmul Γ(X, U) Γ(M, U)))
    fun _ _ h r m => sectionRes_smul M h r m

theorem tensorUnitHom_tmul {M : X.Modules} {U : X.Opens} (r : Γ(structureModule X, U))
    (m : Γ(M, U)) :
    (tensorUnitHom M).app U (tmul r m) = (show Γ(X, U) from r) • m :=
  ClassicalLanglands.CurveBridge.tensorDesc_app_tmul _ _ r m

/-- The product with the unit function. -/
def tensorUnitInv (M : X.Modules) : M ⟶ tensorObj (structureModule X) M :=
  ⟨{ app := fun U => ModuleCat.ofHom (X := M.val.obj U)
      (Y := (Scheme.Modules.tensorObj (structureModule X) M).val.obj U)
      { toFun := fun m : Γ(M, U.unop) => tmul (M := structureModule X) (1 : Γ(X, U.unop)) m
        map_add' := fun m m' => tmul_add_right _ m m'
        map_smul' := fun r m => tmul_smul_right r _ m }
     naturality := fun {U V} i => ModuleCat.hom_ext <| LinearMap.ext fun (m : Γ(M, U.unop)) => by
      refine Eq.trans ?_ (res_tmul (M := structureModule X) i.unop.le (1 : Γ(X, U.unop)) m).symm
      exact congrArg (tmul (M := structureModule X) · _) (map_one (resRing i.unop.le)).symm }⟩

/-- The structure sheaf is a unit for the tensor product. -/
def tensorUnitIso (M : X.Modules) : tensorObj (structureModule X) M ≅ M where
  hom := tensorUnitHom M
  inv := tensorUnitInv M
  hom_inv_id := tensorObj_hom_ext fun U (r : Γ(structureModule X, U)) m => by
    refine (congrArg ((tensorUnitInv M).app U) (tensorUnitHom_tmul r m)).trans ?_
    refine (tmul_smul_right (show Γ(X, U) from r) _ m).trans ?_
    refine (smul_tmul_left (M := structureModule X) (show Γ(X, U) from r) _ m).symm.trans ?_
    exact congrArg (tmul (M := structureModule X) · m) (mul_one (show Γ(X, U) from r))
  inv_hom_id := hom_ext _ _ fun U => by
    ext m
    exact (tensorUnitHom_tmul (1 : Γ(X, U)) m).trans (one_smul _ m)

/-- Restriction of a product of sections in a tensor product of presheaves. -/
theorem presheaf_map_tmul (P Q : Presheaves X) {U V : X.Opens} (h : V ≤ U) (p : P.obj (op U))
    (q : Q.obj (op U)) :
    ((MonoidalCategory.tensorObj (C := Presheaves X) P Q).map (homOfLE h).op
        (p ⊗ₜ[Γ(X, U)] q) : _) =
      (show P.obj (op V) from P.map (homOfLE h).op p) ⊗ₜ[Γ(X, V)]
        (show Q.obj (op V) from Q.map (homOfLE h).op q) :=
  PresheafOfModules.Monoidal.tensorObj_map_tmul (homOfLE h).op p q

/-- The sections of a presheaf of modules over a smaller open are a module over its functions. -/
local instance (P : Presheaves X) (V : X.Opens) : Module Γ(X, V) (P.obj (op V)) :=
  (P.obj (op V)).isModule

/-- Combinations of sections as a linear map. -/
def combinationLinear (P : Presheaves X) {ι : Type*} [Fintype ι] {U V : X.Opens}
    (e : ι → P.obj (op U)) (h : V ≤ U) : (ι → Γ(X, V)) →ₗ[Γ(X, V)] P.obj (op V) where
  toFun := combination P e h
  map_add' a b :=
    (Finset.sum_congr rfl fun i _ => add_smul (a i) (b i)
      (show P.obj (op V) from P.map (homOfLE h).op (e i))).trans Finset.sum_add_distrib
  map_smul' r a :=
    (Finset.sum_congr rfl fun i _ => mul_smul r (a i)
      (show P.obj (op V) from P.map (homOfLE h).op (e i))).trans Finset.smul_sum.symm

/-- The basis given by bijective combinations. -/
def combinationBasis {P : Presheaves X} {ι : Type*} [Fintype ι] {U V : X.Opens}
    {e : ι → P.obj (op U)} (h : V ≤ U) (he : Function.Bijective (combination P e h)) :
    Module.Basis ι Γ(X, V) (P.obj (op V)) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (combinationLinear P e h) he).symm

theorem combinationBasis_apply {P : Presheaves X} {ι : Type*} [Fintype ι] {U V : X.Opens}
    {e : ι → P.obj (op U)} (h : V ≤ U) (he : Function.Bijective (combination P e h)) (i : ι) :
    combinationBasis h he i = P.map (homOfLE h).op (e i) := by
  classical
  rw [combinationBasis, Module.Basis.coe_ofEquivFun]
  change ∑ j, (Pi.single i (1 : Γ(X, V)) : ι → Γ(X, V)) j •
    (show P.obj (op V) from P.map (homOfLE h).op (e j)) = _
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp),
    Pi.single_eq_same, one_smul]

/-- Products of bases on all smaller opens are bases of the tensor product of presheaves. -/
theorem bijective_combination_tmul {P Q : Presheaves X} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {U : X.Opens} {e : ι → P.obj (op U)} {e' : κ → Q.obj (op U)}
    (he : ∀ (V : X.Opens) (h : V ≤ U), Function.Bijective (combination P e h))
    (he' : ∀ (V : X.Opens) (h : V ≤ U), Function.Bijective (combination Q e' h)) (V : X.Opens)
    (h : V ≤ U) :
    Function.Bijective (combination (MonoidalCategory.tensorObj (C := Presheaves X) P Q)
      (fun i : ι × κ => e i.1 ⊗ₜ[Γ(X, U)] e' i.2) h) := by
  let B := (combinationBasis h (he V h)).tensorProduct (combinationBasis h (he' V h))
  have hB : ∀ i : ι × κ, B i = (show P.obj (op V) from P.map (homOfLE h).op (e i.1)) ⊗ₜ[Γ(X, V)]
      (show Q.obj (op V) from Q.map (homOfLE h).op (e' i.2)) := fun i => by
    simp only [B, Module.Basis.tensorProduct_apply']
    exact congrArg₂ (· ⊗ₜ[Γ(X, V)] ·) (combinationBasis_apply h _ _) (combinationBasis_apply h _ _)
  convert! B.equivFun.symm.bijective using 1
  funext a
  rw [Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (a i • ·) ?_
  rw [hB]
  exact presheaf_map_tmul P Q h _ _

/-- A frame gives bases of the underlying presheaf. -/
theorem bijective_combination_of_isFrame {M : X.Modules} {ι : Type*} [Fintype ι] {U : X.Opens}
    {e : ι → Γ(M, U)} (he : IsFrame M e) (V : X.Opens) (h : V ≤ U) :
    Function.Bijective (combination (P := (M.val : Presheaves X))
      (fun i => (show (M.val : Presheaves X).obj (op U) from e i)) h) :=
  he V h

/-- From the sheafified triple tensor product to `(M ⊗ N) ⊗ P`. -/
def tensorLeftComparison (M N P : X.Modules) :
    sheafify (MonoidalCategory.tensorObj (C := Presheaves X)
        (MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val) P.val) ⟶
      tensorObj (Scheme.Modules.tensorObj M N) P :=
  sheafifyHom
    (MonoidalCategory.whiskerRight (C := Presheaves X)
      (toSheafify (MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val)) P.val)

/-- From the sheafified triple tensor product to `M ⊗ (N ⊗ P)`. -/
def tensorRightComparison (M N P : X.Modules) :
    sheafify (MonoidalCategory.tensorObj (C := Presheaves X) M.val
        (MonoidalCategory.tensorObj (C := Presheaves X) N.val P.val)) ⟶
      tensorObj M (Scheme.Modules.tensorObj N P) :=
  sheafifyHom
    (MonoidalCategory.whiskerLeft (C := Presheaves X) M.val
      (toSheafify (MonoidalCategory.tensorObj (C := Presheaves X) N.val P.val)))

theorem tensorLeftComparison_tmul {M N P : X.Modules} {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U))
    (p : Γ(P, U)) :
    (tensorLeftComparison M N P).app U
        ((toSheafify _).app (op U) ((m ⊗ₜ[Γ(X, U)] n) ⊗ₜ[Γ(X, U)] p)) =
      tmul (tmul m n) p :=
  map_toSheafify _ U _

theorem tensorRightComparison_tmul {M N P : X.Modules} {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U))
    (p : Γ(P, U)) :
    (tensorRightComparison M N P).app U
        ((toSheafify _).app (op U) (m ⊗ₜ[Γ(X, U)] (n ⊗ₜ[Γ(X, U)] p))) =
      tmul m (tmul n p) :=
  map_toSheafify _ U _

/-- The map to `(M ⊗ N) ⊗ P` is an isomorphism for modules with frames. -/
theorem isIso_tensorLeftComparison {M N P : X.Modules} (hM : HasFrames M) (hN : HasFrames N)
    (hP : HasFrames P) : IsIso (tensorLeftComparison M N P) := by
  refine isIso_of_locally_bijective _ fun x => ?_
  obtain ⟨U₁, h₁, _, e₁, he₁⟩ := hM x
  obtain ⟨U₂, h₂, _, e₂, he₂⟩ := hN x
  obtain ⟨U₃, h₃, _, e₃, he₃⟩ := hP x
  let U := U₁ ⊓ U₂ ⊓ U₃
  have f₁ := isFrame_res he₁ (inf_le_left.trans inf_le_left : U ≤ U₁)
  have f₂ := isFrame_res he₂ (inf_le_left.trans inf_le_right : U ≤ U₂)
  have f₃ := isFrame_res he₃ (inf_le_right : U ≤ U₃)
  have hsrc := isFrame_toSheafify (bijective_combination_tmul
    (bijective_combination_tmul (bijective_combination_of_isFrame f₁)
      (bijective_combination_of_isFrame f₂)) (bijective_combination_of_isFrame f₃))
  refine ⟨U, ⟨⟨h₁, h₂⟩, h₃⟩, fun V h => bijective_app_of_isFrame _ hsrc ?_ h⟩
  refine (congrArg (IsFrame _) (funext fun i => ?_)).mpr ((f₁.tmul f₂).tmul f₃)
  exact (tensorLeftComparison_tmul _ _ _)

/-- The map to `M ⊗ (N ⊗ P)` is an isomorphism for modules with frames. -/
theorem isIso_tensorRightComparison {M N P : X.Modules} (hM : HasFrames M) (hN : HasFrames N)
    (hP : HasFrames P) : IsIso (tensorRightComparison M N P) := by
  refine isIso_of_locally_bijective _ fun x => ?_
  obtain ⟨U₁, h₁, _, e₁, he₁⟩ := hM x
  obtain ⟨U₂, h₂, _, e₂, he₂⟩ := hN x
  obtain ⟨U₃, h₃, _, e₃, he₃⟩ := hP x
  let U := U₁ ⊓ U₂ ⊓ U₃
  have f₁ := isFrame_res he₁ (inf_le_left.trans inf_le_left : U ≤ U₁)
  have f₂ := isFrame_res he₂ (inf_le_left.trans inf_le_right : U ≤ U₂)
  have f₃ := isFrame_res he₃ (inf_le_right : U ≤ U₃)
  have hsrc := isFrame_toSheafify (bijective_combination_tmul
    (bijective_combination_of_isFrame f₁) (bijective_combination_tmul
      (bijective_combination_of_isFrame f₂) (bijective_combination_of_isFrame f₃)))
  refine ⟨U, ⟨⟨h₁, h₂⟩, h₃⟩, fun V h => bijective_app_of_isFrame _ hsrc ?_ h⟩
  refine (congrArg (IsFrame _) (funext fun i => ?_)).mpr (f₁.tmul (f₂.tmul f₃))
  exact (tensorRightComparison_tmul _ _ _)

/-- Associativity of the tensor product of modules with frames. -/
def tensorAssocOfFrames {M N P : X.Modules} (hM : HasFrames M) (hN : HasFrames N)
    (hP : HasFrames P) :
    tensorObj (Scheme.Modules.tensorObj M N) P ≅ tensorObj M (Scheme.Modules.tensorObj N P) :=
  haveI := isIso_tensorLeftComparison hM hN hP
  haveI := isIso_tensorRightComparison hM hN hP
  (asIso (tensorLeftComparison M N P)).symm ≪≫
    (_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (MonoidalCategory.associator (C := Presheaves X) M.val N.val P.val) ≪≫
    asIso (tensorRightComparison M N P)

theorem tensorAssocOfFrames_tmul {M N P : X.Modules} (hM : HasFrames M) (hN : HasFrames N)
    (hP : HasFrames P) {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U)) (p : Γ(P, U)) :
    (tensorAssocOfFrames hM hN hP).hom.app U (tmul (tmul m n) p) = tmul m (tmul n p) := by
  have := isIso_tensorLeftComparison hM hN hP
  have := isIso_tensorRightComparison hM hN hP
  rw [← tensorLeftComparison_tmul]
  have h : tensorLeftComparison M N P ≫ (tensorAssocOfFrames hM hN hP).hom =
      sheafifyHom (MonoidalCategory.associator (C := Presheaves X) M.val N.val P.val).hom ≫
          tensorRightComparison M N P :=
    (asIso (tensorLeftComparison M N P)).hom_inv_id_assoc _
  refine (congr(($h).app U ((toSheafify _).app (op U)
    ((m ⊗ₜ[Γ(X, U)] n) ⊗ₜ[Γ(X, U)] p)))).trans ?_
  refine (congrArg ((tensorRightComparison M N P).app U) (map_toSheafify _ U _)).trans ?_
  exact tensorRightComparison_tmul m n p

/-- Maps out of a triple tensor product of modules with frames agree if they agree on products of
sections. -/
theorem tensorObj_hom_ext₃ {M N P Q : X.Modules} (hM : HasFrames M) (hN : HasFrames N)
    (hP : HasFrames P) {φ ψ : tensorObj (Scheme.Modules.tensorObj M N) P ⟶ Q}
    (h : ∀ (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)) (p : Γ(P, U)),
      φ.app U (tmul (tmul m n) p) = ψ.app U (tmul (tmul m n) p)) : φ = ψ := by
  have := isIso_tensorLeftComparison hM hN hP
  rw [← cancel_epi (tensorLeftComparison M N P)]
  refine sheafify_hom_ext fun U x => ?_
  let t := ((toSheafify (MonoidalCategory.tensorObj (C := Presheaves X)
    (MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val) P.val)).app
      (op U)).hom.toAddMonoidHom
  let a := ((tensorLeftComparison M N P ≫ φ).app U).hom.comp t
  let b := ((tensorLeftComparison M N P ≫ ψ).app U).hom.comp t
  show a x = b x
  induction x using TensorProduct.induction_on with
  | zero => exact a.map_zero.trans b.map_zero.symm
  | tmul y p =>
    induction y using TensorProduct.induction_on with
    | zero =>
      exact (congrArg a (TensorProduct.zero_tmul _ p)).trans
        (a.map_zero.trans (b.map_zero.symm.trans (congrArg b (TensorProduct.zero_tmul _ p)).symm))
    | tmul m n =>
      exact ((congrArg (φ.app U) (tensorLeftComparison_tmul m n p)).trans (h U m n p)).trans
        (congrArg (ψ.app U) (tensorLeftComparison_tmul m n p)).symm
    | add y z hy hz =>
      exact (congrArg a (TensorProduct.add_tmul y z p)).trans ((a.map_add _ _).trans
        ((congrArg₂ (· + ·) hy hz).trans ((b.map_add _ _).symm.trans
          (congrArg b (TensorProduct.add_tmul y z p)).symm)))
  | add x y hx hy =>
    exact (a.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (b.map_add x y).symm)

/-- The evaluation on products of sections. -/
theorem dualEval_app_tmul {M : X.Modules} {U : X.Opens} (m : Γ(M, U)) (φ : Γ(dual M, U)) :
    (dualEval M).app U (tmul m φ) = (show functionals M U from φ).1 ⟨U, le_rfl⟩ m :=
  ClassicalLanglands.CurveBridge.tensorDesc_app_tmul _ _ m φ

/-- A module with frames of one member is inverted by its dual. -/
theorem isIso_dualEval {M : X.Modules}
    (hM : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (e : Fin 1 → Γ(M, U)), IsFrame M e) :
    IsIso (dualEval M) := by
  classical
  let : Unique (Fin 1 × Fin 1) := ⟨⟨(0, 0)⟩, fun p => Subsingleton.elim _ _⟩
  refine isIso_of_locally_bijective _ fun x => ?_
  obtain ⟨U, hx, e, he⟩ := hM x
  refine ⟨U, hx, fun V h => bijective_app_of_isFrame _ (he.tmul he.isFrame_dualFrame) ?_ h⟩
  intro W hW
  convert! (Equiv.funUnique (Fin 1 × Fin 1) Γ(X, W)).bijective using 1
  funext a
  change ∑ p : Fin 1 × Fin 1, _ = _
  rw [Fintype.sum_unique]
  have h1 : (dualEval M).app U (tmul (e default)
      (show Γ(dual M, U) from he.dualFrame default)) = (1 : Γ(X, U)) := by
    refine (dualEval_app_tmul _ _).trans ?_
    have h2 := he.dualFrame_apply default default ⟨U, le_rfl⟩
    rw [if_pos rfl] at h2
    refine Eq.trans ?_ h2
    exact congrArg _ (ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) (e default)).symm
  show a default * resRing hW _ = a default
  refine (congrArg (fun t => a default * resRing hW t) h1).trans ?_
  rw [map_one, mul_one]

/-- The unit comparison map is the pullback of functions. -/
theorem unitPullback_pullbackSec (g : X ⟶ Y) {U : Y.Opens} (r : Γ(structureModule Y, U)) :
    (unitPullback g).app (g ⁻¹ᵁ U) (pullbackSec g (structureModule Y) U r) =
      g.app U (show Γ(Y, U) from r) :=
  homEquiv_symm_pullbackSec g
    (SheafOfModules.unitToPushforwardObjUnit.{u} g.toRingCatSheafHom) r

end AlgebraicGeometry.Scheme.Modules
