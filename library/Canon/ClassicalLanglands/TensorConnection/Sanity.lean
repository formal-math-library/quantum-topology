import Canon.ClassicalLanglands.TensorConnection
import Canon.ClassicalLanglands.ConnectionAlong.Sanity
import Canon.Lemmas.ClassicalLanglands.Connection.TrivialFamily

/-!
# Tests for the connection on the tensor product with a D-module

Tensoring with the D-module `O_X` gives back the module with its connection, tensoring with zero
gives zero, and on the tangent point both summands of the product rule are seen to be nonzero.
On the presheaf tensor product the action obeys the product rule for functions, and the covariant
derivative is its only extension to the sheaf. On the multiplicative group the action is computed
for the exponential connection `d + dT` and for the D-module `D_X`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry Limits

namespace ClassicalLanglands.TensorConnectionSanity

open ConnectionAlong

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- A section of `O_X` with its action of differential operators, as a function. -/
abbrev asFunction {U : X.left.Opens} (a : DSections (structureModule X) U) : Γ(X.left, U) := a

/-- A function as a section of `O_X` with its action of differential operators. -/
abbrev asDSection {U : X.left.Opens} (a : Γ(X.left, U)) : DSections (structureModule X) U := a

lemma asFunction_smul {U : X.left.Opens} (a : Γ(X.left, U))
    (m : DSections (structureModule X) U) :
    asFunction (functionSMul (structureModule X) a m) = a * asFunction m := by
  change restrictSections X le_rfl a * asFunction m = _
  rw [restrictSections_self]

lemma asFunction_vectorFieldSMul {U : X.left.Opens} (v : vectorFields X U)
    (m : DSections (structureModule X) U) :
    asFunction (vectorFieldSMul (structureModule X) v m) = vectorFieldApply v (asFunction m) :=
  rfl

lemma restrictVectorField_self {U : X.left.Opens} (v : vectorFields X U) :
    restrictVectorField le_rfl v = v :=
  Subtype.ext (Subtype.ext (funext fun _ => rfl))

variable {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules}

/-- `t ⊗ a ↦ a t` on the generators over one open. -/
def contractPair {V : Z.left.Opens} (U : RelativeBimodule.Nhds p.left.base V) :
    Γ(P, V) →+ DSections (structureModule X) U.1 →+ Γ(P, V) :=
  AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun a => pullSection p U.2 (asFunction a) • t)
      fun a b => (congrArg (fun r : Γ(Z.left, V) => r • t)
        (map_add (pullSection p U.2) (asFunction a) (asFunction b))).trans (add_smul _ _ t))
    fun t t' => AddMonoidHom.ext fun _ => smul_add _ t t'

/-- `t ⊗ a ↦ a t` on the presheaf tensor product. -/
def preContract (p : Z ⟶ X) (P : Z.left.Modules) (V : Z.left.Opens) :
    (moduleBimodule p P).TensorObj ((forgetAction X).obj (structureModule X)).val V →+ Γ(P, V) :=
  (moduleBimodule p P).additiveLift contractPair
    (fun U (r : Γ(X.left, U.1)) (t : Γ(P, V)) (m : DSections (structureModule X) U.1) =>
      (((smul_smul (pullSection p U.2 (asFunction m)) (pullSection p U.2 r) t).trans
        (congrArg (fun c : Γ(Z.left, V) => c • t) (mul_comm _ _))).trans
        (congrArg (fun c : Γ(Z.left, V) => c • t)
          (map_mul (pullSection p U.2) r (asFunction m)).symm)).trans
        (congrArg (fun c : Γ(X.left, U.1) => pullSection p U.2 c • t)
          (asFunction_smul r m).symm))
    fun _ U' j (t : Γ(P, V)) m => (congrArg (fun r : Γ(Z.left, V) => r • t)
      (pullSection_restrict (p := p) j.le U'.2 (asFunction m))).symm

lemma preContract_pair {V : Z.left.Opens} {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (t : Γ(P, V)) (a : DSections (structureModule X) U) :
    preContract p P V (pair (structureModule X) h t a) =
      pullSection p h (asFunction a) • t :=
  (moduleBimodule p P).additiveLift_tmul (M := underlyingModule (structureModule X)) contractPair
    _ _ ⟨U, h⟩ t a

/-- The abelian sheaf underlying a module. -/
abbrev moduleAb (P : Z.left.Modules) : TopCat.Sheaf AddCommGrpCat.{u} Z.left.toTopCat :=
  (SheafOfModules.toSheaf _).obj P

/-- `t ⊗ a ↦ a t` as a map of presheaves. -/
def preContractHom (p : Z ⟶ X) (P : Z.left.Modules) :
    (preTensor (p := p) (P := P) (structureModule X)).presheaf ⟶ (moduleAb P).obj where
  app V := AddCommGrpCat.ofHom (preContract p P V.unop)
  naturality V V' i := by
    ext x
    exact DFunLike.congr_fun ((moduleBimodule p P).tensor_ext
      (φ := (preContract p P V'.unop).comp
        ((moduleBimodule p P).restrict i.unop).toAddMonoidHom)
      (ψ := (restrictModuleSection P i.unop.le).comp (preContract p P V.unop))
      fun U t m =>
        ((congrArg (preContract p P V'.unop)
          ((moduleBimodule p P).restrict_tmul i.unop U t m)).trans
            (preContract_pair (i.unop.le.trans U.2) _ m)).trans
          ((congrArg (restrictModuleSection P i.unop.le) (preContract_pair U.2 t m)).trans
            (restrict_pullSection_smul U.2 i.unop.le (asFunction m) t)).symm) x

/-- `t ⊗ a ↦ a t`, from `p^* O_X ⊗ P` to `P`. -/
def contract (p : Z ⟶ X) (P : Z.left.Modules) (V : Z.left.Opens) :
    Γ(tensorSheaf p P (structureModule X), V) →+ Γ(P, V) :=
  ((CategoryTheory.sheafifyLift (Opens.grothendieckTopology Z.left) (preContractHom p P)
    (moduleAb P).property).app (op V)).hom

lemma contract_tensorSection {V : Z.left.Opens} {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (t : Γ(P, V)) (a : DSections (structureModule X) U) :
    contract p P V (tensorSection h t a) = pullSection p h (asFunction a) • t :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.toSheafify_sheafifyLift
    (Opens.grothendieckTopology Z.left) (preContractHom p P) (moduleAb P).property) (op V))
      (pair (structureModule X) h t a)).trans (preContract_pair h t a)

lemma restrict_contract {V V' : Z.left.Opens} (i : V' ≤ V)
    (s : Γ(tensorSheaf p P (structureModule X), V)) :
    restrictModuleSection P i (contract p P V s) =
      contract p P V' (restrictModuleSection (tensorSheaf p P (structureModule X)) i s) :=
  (ConcreteCategory.congr_hom ((CategoryTheory.sheafifyLift (Opens.grothendieckTopology Z.left)
    (preContractHom p P) (moduleAb P).property).naturality (homOfLE i).op) s).symm

lemma le_preimage_top (p : Z ⟶ X) (V : Z.left.Opens) : V ≤ p.left ⁻¹ᵁ ⊤ := fun _ _ => trivial

/-- `t ↦ t ⊗ 1`. -/
def insertOne (p : Z ⟶ X) (P : Z.left.Modules) (V : Z.left.Opens) :
    Γ(P, V) →+ Γ(tensorSheaf p P (structureModule X), V) :=
  AddMonoidHom.mk' (fun t => tensorSection (le_preimage_top p V) t (asDSection 1))
    fun t t' => add_tensorSection _ t t' _

lemma insertOne_contract {V : Z.left.Opens} (s : Γ(tensorSheaf p P (structureModule X), V)) :
    insertOne p P V (contract p P V s) = s :=
  tensorSheaf_hom_ext (M := structureModule X) (G := tensorAb p P (structureModule X))
    (le_preimage_top p V)
    (a := fun W _ => (insertOne p P W).comp (contract p P W))
    (b := fun W _ => AddMonoidHom.id _)
    (fun W W' _ i s => (restrict_tensorSection i _ _ _).trans
      (congrArg (insertOne p P W') (restrict_contract i s)))
    (fun _ _ _ _ _ => rfl)
    (fun W _ U _ hU t m => by
      refine ((congrArg (insertOne p P W) (contract_tensorSection hU t m)).trans
        (tensorSection_restrict le_top hU _ (asDSection 1)).symm).trans ?_
      refine (pullSection_tensorSection hU (asFunction m) t _).trans
        (congrArg (tensorSection hU t) ?_)
      refine (asFunction_smul (asFunction m) _).trans ?_
      exact (congrArg (asFunction m * ·) (map_one (restrictSections X le_top))).trans
        (mul_one _))
    le_rfl s

lemma contract_injective (V : Z.left.Opens) : Function.Injective (contract p P V) :=
  Function.LeftInverse.injective insertOne_contract

/-- Tensoring with the D-module `O_X` gives back the module: `t ↦ t ⊗ 1` is bijective. -/
theorem insertOne_bijective (V : Z.left.Opens) : Function.Bijective (insertOne p P V) := by
  refine Function.bijective_iff_has_inverse.2 ⟨contract p P V, fun t => ?_, insertOne_contract⟩
  refine (contract_tensorSection _ t _).trans ?_
  change pullSection p _ (1 : Γ(X.left, ⊤)) • t = t
  rw [map_one, one_smul]

lemma contract_act_tensorSection (C : ConnectionAlong p q P) {U₀ U : X.left.Opens}
    {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U₀) (hU₀ : U ≤ U₀) (hU : W ≤ p.left ⁻¹ᵁ U)
    (v : vectorFields X U₀) (t : Γ(P, W)) (m : DSections (structureModule X) U) :
    contract p P W (C.tensorAct (structureModule X) v h (tensorSection hU t m)) =
      C.act h v (contract p P W (tensorSection hU t m)) :=
  have e := ((congrArg (contract p P W) (C.tensorAct_tensorSection _ v h hU hU₀ t m)).trans
    ((map_add (contract p P W) _ _).trans (congrArg₂ (· + ·) (contract_tensorSection hU _ m)
      (contract_tensorSection hU t _)))).trans
        ((add_comm _ _).trans
          (C.act_leibniz hU (asFunction m) (restrictVectorField hU₀ v) t).symm)
  e.trans ((C.act_restrict hU₀ hU v _).trans
    (congrArg (C.act h v) (contract_tensorSection hU t m)).symm)

/-- On `p^* O_X ⊗ P = P` the connection is that of `P`. -/
theorem contract_act (C : ConnectionAlong p q P) {U₀ : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U₀) (v : vectorFields X U₀)
    (s : Γ(tensorSheaf p P (structureModule X), V)) :
    contract p P V ((C.tensor (structureModule X)).act h v s) =
      C.act h v (contract p P V s) :=
  tensorSheaf_hom_ext (M := structureModule X) (G := moduleAb P) h
    (a := fun W hW => (contract p P W).comp (C.tensorAct (structureModule X) v (hW.trans h)))
    (b := fun W hW => (C.act (hW.trans h) v).comp (contract p P W))
    (fun _ _ hW i s => (restrict_contract i _).trans
      (congrArg (contract p P _) (C.restrict_tensorAct _ v (hW.trans h) i s)))
    (fun _ _ hW i s => (C.act_map (hW.trans h) i v _).trans
      (congrArg (C.act _ v) (restrict_contract i s)))
    (fun _ hW _ hU₀ hU t m => contract_act_tensorSection C (hW.trans h) hU₀ hU v t m)
    le_rfl s

/-- On `p^* O_X ⊗ P = P` the covariant derivative is that of `P`. -/
theorem contract_tensorAct (C : ConnectionAlong p q P) {U₀ : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U₀) (v : vectorFields X U₀)
    (s : Γ(tensorSheaf p P (structureModule X), V)) :
    contract p P V (C.tensorAct (structureModule X) v h s) = C.act h v (contract p P V s) :=
  contract_act C h v s

lemma tensor_act (C : ConnectionAlong p q P)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U : X.left.Opens}
    {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (v : vectorFields X U)
    (s : Γ(tensorSheaf p P M, V)) : (C.tensor M).act h v s = C.tensorAct M v h s :=
  rfl

set_option maxHeartbeats 1000000 in
-- comparing the two restrictions of a vector field is slow
/-- The product rule on a section `t ⊗ m`. -/
theorem tensor_act_tensorSection (C : ConnectionAlong p q P)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U : X.left.Opens}
    {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (v : vectorFields X U) (t : Γ(P, V))
    (m : DSections M U) :
    (C.tensor M).act h v (tensorSection h t m) =
      tensorSection h (C.act h v t) m + tensorSection h t (vectorFieldSMul M v m) :=
  ((tensor_act C M h v _).trans (C.tensorAct_tensorSection M v h h le_rfl t m)).trans
    (congrArg (fun w => tensorSection h (C.act h w t) m + tensorSection h t (vectorFieldSMul M w m))
      (restrictVectorField_self v))

lemma tensorSection_eq_zero {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (t : Γ(P, V))
    (m : DSections M U) (hm : m = 0) : tensorSection h t m = 0 := by
  have e := tensorSection_add h t m m
  have e₀ : tensorSection h t (m + m) = tensorSection h t m :=
    congrArg (tensorSection h t) (by rw [hm, add_zero])
  exact left_eq_add.1 (e₀.symm.trans e)

set_option maxHeartbeats 1000000 in
-- unfolding the sections of the sheafification is slow
/-- Tensoring with a D-module without nonzero sections gives zero. -/
theorem subsingleton_tensorSheaf (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hM : ∀ U, Subsingleton (DSections M U)) (V : Z.left.Opens) :
    Subsingleton Γ(tensorSheaf p P M, V) := by
  refine subsingleton_of_forall_eq 0 fun s => ?_
  exact tensorSheaf_hom_ext (M := M) (G := tensorAb p P M) (le_preimage_top p V)
    (a := fun W _ => AddMonoidHom.id Γ(tensorSheaf p P M, W))
    (b := fun W _ => (0 : Γ(tensorSheaf p P M, W) →+ Γ(tensorSheaf p P M, W)))
    (fun _ W' _ i _ => rfl)
    (fun _ _ _ i _ => map_zero (restrictModuleSection (tensorSheaf p P M) i))
    (fun W _ U _ hU t m => tensorSection_eq_zero hU t m (@Subsingleton.elim _ (hM U) _ _))
    le_rfl s

set_option maxHeartbeats 1000000 in
-- unfolding the presheaf tensor product is slow
/-- Before sheafifying, contracting `t ⊗ a ↦ a t` is horizontal. -/
theorem preContract_preAct (C : ConnectionAlong p q P) {U₀ U : X.left.Opens}
    {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U₀) (hU₀ : U ≤ U₀) (hU : V ≤ p.left ⁻¹ᵁ U)
    (v : vectorFields X U₀) (t : Γ(P, V)) (a : DSections (structureModule X) U) :
    preContract p P V (C.preAct (structureModule X) v h (pair (structureModule X) hU t a)) =
      C.act h v (pullSection p hU (asFunction a) • t) :=
  ((congrArg (preContract p P V) (C.preAct_pair _ v h hU hU₀ t a)).trans
    ((map_add (preContract p P V) _ _).trans (congrArg₂ (· + ·) (preContract_pair hU _ a)
      (preContract_pair hU t _)))).trans
    (((add_comm _ _).trans
      (C.act_leibniz hU (asFunction a) (restrictVectorField hU₀ v) t).symm).trans
        (C.act_restrict hU₀ hU v _))

/-- The functions on `Z` act on the presheaf tensor product. -/
abbrev scale (p : Z ⟶ X) (P : Z.left.Modules) (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {V : Z.left.Opens} (a : Γ(Z.left, V)) :
    (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val V →+
      (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val V :=
  DistribSMul.toAddMonoidHom _ (show Z.left.ringCatSheaf.obj.obj (op V) from a)

lemma scale_pair (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {V : Z.left.Opens}
    {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (a : Γ(Z.left, V)) (t : Γ(P, V))
    (m : DSections M U) : scale p P M a (pair M h t m) = pair M h (a • t) m :=
  (moduleBimodule p P).smul_tmul (M := underlyingModule M) (V := ⟨U, h⟩) a t m

/-- The product rule for a function on `X` and any element of the presheaf tensor product. -/
theorem preAct_scale (C : ConnectionAlong p q P)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U₀ : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U₀) (v : vectorFields X U₀) (a : Γ(X.left, U₀))
    (x : (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val V) :
    C.preAct M v h (scale p P M (pullSection p h a) x) =
      scale p P M (pullSection p h (vectorFieldApply v a)) x +
        scale p P M (pullSection p h a) (C.preAct M v h x) :=
  DFunLike.congr_fun (exists_pair_le M h
    (φ := (C.preAct M v h).comp (scale p P M (pullSection p h a)))
    (ψ := scale p P M (pullSection p h (vectorFieldApply v a)) +
      (scale p P M (pullSection p h a)).comp (C.preAct M v h))
    fun U hU₀ hU t m => by
      have ea : pullSection p h a = pullSection p hU (restrictSections X hU₀ a) :=
        (pullSection_restrict hU₀ hU a).symm
      have ev : pullSection p h (vectorFieldApply v a) = pullSection p hU
          (vectorFieldApply (restrictVectorField hU₀ v) (restrictSections X hU₀ a)) :=
        (pullSection_restrict hU₀ hU _).symm.trans
          (congrArg (pullSection p hU) (restrictSections_vectorFieldApply hU₀ v a))
      refine (congrArg (C.preAct M v h) (scale_pair M hU _ t m)).trans
        ((C.preAct_pair M v h hU hU₀ _ m).trans ?_)
      refine Eq.trans ?_ (congrArg₂ (· + ·) (scale_pair M hU _ t m).symm
        ((congrArg (scale p P M _) (C.preAct_pair M v h hU hU₀ t m)).trans
          ((map_add (scale p P M _) _ _).trans (congrArg₂ (· + ·) (scale_pair M hU _ _ m)
            (scale_pair M hU _ t _)))).symm)
      rw [ea, ev]
      refine (congrArg (· + _) ((congrArg (pair M hU · m) (C.act_leibniz hU _ _ t)).trans
        (add_pair hU _ _ m))).trans (add_assoc _ _ _)) x

/-- On the presheaf tensor product the covariant derivative is the presheaf action. -/
theorem tensorAct_toTensorSheaf (C : ConnectionAlong p q P)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U₀ : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U₀) (v : vectorFields X U₀)
    (x : (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val V) :
    C.tensorAct M v h ((toTensorSheaf p P M).app (op V) x) =
      (toTensorSheaf p P M).app (op V) (C.preAct M v h x) :=
  LocalEnd.extend_app (C.preActLocalEnd M v) h x

/-- The covariant derivative is the only extension of the presheaf action to the sheaf that
commutes with restriction. -/
theorem eq_tensorAct (C : ConnectionAlong p q P)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U₀ : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U₀) (v : vectorFields X U₀)
    (b : ∀ W : Z.left.Opens, W ≤ V → (Γ(tensorSheaf p P M, W) →+ Γ(tensorSheaf p P M, W)))
    (hb : ∀ (W W' : Z.left.Opens) (hW : W ≤ V) (i : W' ≤ W) (s : Γ(tensorSheaf p P M, W)),
      restrictModuleSection (tensorSheaf p P M) i (b W hW s) =
        b W' (i.trans hW) (restrictModuleSection (tensorSheaf p P M) i s))
    (hx : ∀ (W : Z.left.Opens) (hW : W ≤ V)
      (x : (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val W),
      b W hW ((toTensorSheaf p P M).app (op W) x) =
        (toTensorSheaf p P M).app (op W) (C.preAct M v (hW.trans h) x)) :
    b V le_rfl = C.tensorAct M v h :=
  AddMonoidHom.ext fun s => tensorSheaf_hom_ext (M := M) (G := tensorAb p P M) h (a := b)
    (b := fun _ hW => C.tensorAct M v (hW.trans h)) hb
    (fun _ _ hW i s => C.restrict_tensorAct M v (hW.trans h) i s)
    (fun W hW _ _ hU t m => (hx W hW (pair M hU t m)).trans
      (tensorAct_toTensorSheaf C M (hW.trans h) v (pair M hU t m)).symm) le_rfl s

/-- The sections over `W` of the tensor product sheaf of `P` with the module `M`. -/
abbrev TensorSections (p : Z ⟶ X) (P : Z.left.Modules)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (W : Z.left.Opens) : Type u :=
  Γ(tensorSheaf p P M, W)

/-- The section of the tensor product sheaf given by an element of the presheaf tensor product. -/
def sectionOf (p : Z ⟶ X) (P : Z.left.Modules)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (W : Z.left.Opens) :
    (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val W →+ TensorSections p P M W :=
  ((toTensorSheaf p P M).app (op W)).hom

/-- The same with the condition on the presheaf tensor product as an equation of maps. -/
theorem eq_tensorAct_of_comp (C : ConnectionAlong p q P)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U₀ : X.left.Opens} {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U₀) (v : vectorFields X U₀)
    (b : ∀ W : Z.left.Opens, W ≤ V → (TensorSections p P M W →+ TensorSections p P M W))
    (hb : ∀ (W W' : Z.left.Opens) (hW : W ≤ V) (i : W' ≤ W) (s : TensorSections p P M W),
      restrictModuleSection (tensorSheaf p P M) i (b W hW s) =
        b W' (i.trans hW) (restrictModuleSection (tensorSheaf p P M) i s))
    (hx : ∀ (W : Z.left.Opens) (hW : W ≤ V), (b W hW).comp (sectionOf p P M W) =
      (sectionOf p P M W).comp (C.preAct M v (hW.trans h))) :
    b V le_rfl = C.tensorAct M v h :=
  eq_tensorAct C M h v b hb fun W hW x => DFunLike.congr_fun (hx W hW) x

/-- `D_X` as a left module over itself. -/
abbrev regularModule (X : Over (Spec (CommRingCat.of k))) :
    SheafOfModules.{u} (differentialOperatorSheaf X) :=
  SheafOfModules.unit (differentialOperatorSheaf X)

/-- A differential operator as a section of `D_X`. -/
abbrev asOperator {U : X.left.Opens} (D : (differentialOperatorSheaf X).obj.obj (op U)) :
    DSections (regularModule X) U := D

/-- The map `D ↦ D(f)` from `D_X` to `O_X`. -/
def applyTo (f : Γ(X.left, ⊤)) : regularModule X ⟶ structureModule X :=
  (structureModule X).unitHomEquiv.symm ⟨fun U => restrictSections X (le_top : U.unop ≤ ⊤) f,
    fun {_ _} i => restrictSections_restrictSections X le_top i.unop.le f⟩

lemma applyTo_vectorField (f : Γ(X.left, ⊤)) {U : X.left.Opens} (v : vectorFields X U) :
    asFunction (((applyTo f).val.app (op U)).hom (asOperator v.1)) =
      vectorFieldApply v (restrictSections X le_top f) :=
  rfl

lemma zero_tensorSection {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (m : DSections M U) :
    tensorSection h (0 : Γ(P, V)) m = 0 :=
  left_eq_add.1 ((congrArg (fun t => tensorSection h t m) (add_zero (0 : Γ(P, V)))).symm.trans
    (add_tensorSection h 0 0 m))

section MultiplicativeGroup

open MonoidalCategory CartesianMonoidalCategory TrivialFamily LaurentPolynomial

variable (K : Type u) [Field K]

lemma top_le_fst : (⊤ : (gm K ⊗ point K).left.Opens) ≤ (fst (gm K) (point K)).left ⁻¹ᵁ ⊤ := le_top

/-- The generator `1` of the functions on the multiplicative group. -/
abbrev generator : Γ(functionsModule (gm K ⊗ point K), ⊤) := (1 : Γ((gm K ⊗ point K).left, ⊤))

/-- In the connection `d + df` the Euler field sends the generator to `T f'(T)` times itself. -/
lemma connection_generator (f : Γ((gm K).left, ⊤)) :
    (connection f).act (top_le_fst K) (euler K) (generator K) =
      pullSection (fst (gm K) (point K)) (top_le_fst K) (vectorFieldApply (euler K) f) •
        generator K := by
  refine ((push_one_gauge (gm K) f (top_le_fst K) (euler K)).trans ?_).trans
    (mul_one (pullSection (fst (gm K) (point K)) (top_le_fst K) (vectorFieldApply (euler K) f))).symm
  rw [restrictSections_self]

lemma euler_T (n : ℤ) : vectorFieldApply (euler K) (laurentEquiv K (T n)) =
    laurentEquiv K ((n : K) • T n) := by
  rw [euler_apply]
  refine congrArg (laurentEquiv K) ((eulerLinear_single K n 1).trans ?_)
  rw [← smul_eq_mul, ← AddMonoidAlgebra.smul_single]
  rfl

lemma coord_mul_T (n : ℤ) : coord K * laurentEquiv K (T n) = laurentEquiv K (T (n + 1)) := by
  rw [← map_mul, ← T_add, add_comm]

/-- In the exponential connection `d + dT` the generator `e` has `T d/dT e = T e`. -/
lemma exponential_generator : (connection (coord K)).act (top_le_fst K) (euler K) (generator K) =
    pullSection (fst (gm K) (point K)) (top_le_fst K) (coord K) • generator K := by
  rw [connection_generator, euler_coord, map_one, one_mul]

/-- In the exponential connection `d + dT` with generator `e`, before sheafifying,
`T d/dT (e ⊗ T ^ n) = e ⊗ (n T ^ n + T ^ (n + 1))`. -/
theorem preAct_exponential (n : ℤ) :
    (connection (coord K)).preAct (structureModule (gm K)) (euler K) (top_le_fst K)
        (pair _ (top_le_fst K) (generator K) (asDSection (laurentEquiv K (T n)))) =
      pair _ (top_le_fst K) (generator K)
        (asDSection (laurentEquiv K ((n : K) • T n + T (n + 1)))) := by
  have h₁ : functionSMul (structureModule (gm K)) (coord K) (asDSection (laurentEquiv K (T n))) =
      asDSection (laurentEquiv K (T (n + 1))) := (asFunction_smul _ _).trans (coord_mul_T K n)
  have h₂ : vectorFieldSMul (structureModule (gm K)) (restrictVectorField le_rfl (euler K))
      (asDSection (laurentEquiv K (T n))) = asDSection (laurentEquiv K ((n : K) • T n)) :=
    euler_T K n
  have h₃ := ((congrArg (fun t => pair _ (top_le_fst K) t (asDSection (laurentEquiv K (T n))))
    (exponential_generator K)).trans (pullSection_pair (top_le_fst K) (coord K) (generator K) _)).trans
      (congrArg (pair _ (top_le_fst K) (generator K)) h₁)
  refine (preAct_pair _ _ _ _ (top_le_fst K) le_rfl _ _).trans ((congrArg₂ (· + ·) h₃
    (congrArg (pair _ (top_le_fst K) (generator K)) h₂)).trans ((add_comm _ _).trans
      ((pair_add (top_le_fst K) (generator K) _ _).symm.trans
        (congrArg (pair _ (top_le_fst K) (generator K)) (map_add (laurentEquiv K) _ _).symm))))

/-- In the exponential connection `d + dT` with generator `e`,
`T d/dT (e ⊗ T ^ n) = e ⊗ (n T ^ n + T ^ (n + 1))`. -/
theorem tensorAct_exponential (n : ℤ) :
    (connection (coord K)).tensorAct (structureModule (gm K)) (euler K) (top_le_fst K)
        (tensorSection (top_le_fst K) (generator K) (asDSection (laurentEquiv K (T n)))) =
      tensorSection (top_le_fst K) (generator K)
        (asDSection (laurentEquiv K ((n : K) • T n + T (n + 1)))) :=
  (tensorAct_toTensorSheaf _ _ _ _ _).trans
    (congrArg ((toTensorSheaf _ _ _).app (op ⊤)) (preAct_exponential K n))

lemma pullSection_coord_smul_ne_zero :
    pullSection (fst (gm K) (point K)) (top_le_fst K) (coord K) • generator K ≠ 0 := fun e => by
  have e₁ : push (pullSection (fst (gm K) (point K)) (top_le_fst K) (coord K)) = 0 :=
    (congrArg push (mul_one _).symm).trans
      ((congrArg (fun s => push (toFun s)) e).trans (map_zero push))
  exact coord_ne_zero K ((restrictSections_self _ _ _).symm.trans
    ((push_fst (top_le_fst K) (coord K)).symm.trans e₁))

/-- The section `1 ⊗ D` of the pullback of `D_X`. -/
abbrev oneTmul (D : (differentialOperatorSheaf (gm K)).obj.obj (op ⊤)) :
    Γ(tensorSheaf (fst (gm K) (point K)) (functionsModule (gm K ⊗ point K))
      (regularModule (gm K)), ⊤) :=
  tensorSection (top_le_fst K) (generator K) (asOperator D)

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
lemma oneTmul_euler_ne_zero : oneTmul K (euler K).1 ≠ 0 := fun e => by
  have e' := congrArg ((tensorSheafMap (fst (gm K) (point K)) (functionsModule (gm K ⊗ point K))
    (applyTo (coord K))).app ⊤).hom e
  rw [tensorSheafMap_tensorSection, map_zero] at e'
  have e₁ := (contract_tensorSection (top_le_fst K) (generator K) _).symm.trans
    ((congrArg (contract _ _ _) e').trans (map_zero _))
  rw [applyTo_vectorField, restrictSections_self, euler_coord, map_one, one_mul] at e₁
  exact pullSection_coord_smul_ne_zero K e₁

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- On the pullback of `D_X`, with the trivial connection, the Euler field `v` sends `1 ⊗ 1` to
`1 ⊗ v`, which is not zero. -/
theorem tensorAct_oneTmul_one :
    (connection 0).tensorAct (regularModule (gm K)) (euler K) (top_le_fst K) (oneTmul K 1) =
      oneTmul K (euler K).1 ∧ oneTmul K (euler K).1 ≠ 0 := by
  refine ⟨?_, oneTmul_euler_ne_zero K⟩
  have h₁ : (connection 0).act (top_le_fst K) (euler K) (generator K) = 0 := by
    rw [connection_generator, map_zero, map_zero, zero_smul]
  have h₂ : vectorFieldSMul (regularModule (gm K)) (euler K) (asOperator 1) =
    asOperator (euler K).1 := mul_one (euler K).1
  refine (tensorAct_tensorSection _ _ _ _ (top_le_fst K) le_rfl _ _).trans ?_
  rw [restrictVectorField_self, h₁, h₂, zero_tensorSection, zero_add]

end MultiplicativeGroup

section TangentPoint

open ConnectionAlongSanity

variable (K : Type u) [Field K]

/-- The section `1` of the functions on the tangent point. -/
abbrev oneSection : Γ(functionsModule (tangentPoint K), ⊤) := (1 : Γ((tangentPoint K).left, ⊤))

lemma pullSection_one_smul (a : Γ((tangentPoint K).left, ⊤)) :
    toFun (pullSection (𝟙 (tangentPoint K)) top_le a • oneSection K) = a := by
  change pullSection (𝟙 (tangentPoint K)) top_le a * 1 = a
  rw [mul_one, pullSection_id top_le, restrictSections_self]

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The D-module is differentiated: with the trivial connection `ε d/dε` sends `1 ⊗ ε` to itself,
which is not zero. -/
theorem trivial_one_tmul_eps : ∃ v : vectorFields (tangentPoint K) ⊤,
    let s : Γ(tensorSheaf (𝟙 (tangentPoint K)) (functionsModule (tangentPoint K))
      (structureModule (tangentPoint K)), ⊤) :=
      tensorSection top_le (oneSection K) (asDSection (eps K))
    ((trivialConnection K).tensor _).act top_le v s = s ∧ s ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_euler K
  have hcs : toFun (contract _ _ _ (tensorSection top_le (oneSection K) (asDSection (eps K)))) =
      eps K :=
    (congrArg toFun (contract_tensorSection top_le _ _)).trans (pullSection_one_smul K (eps K))
  refine ⟨v, contract_injective _ ?_, fun e => ?_⟩
  · refine (contract_act _ top_le v _).trans ?_
    change toFun ((trivialConnection K).act top_le v _) = toFun _
    rw [hcs, gauge_act, hcs, gaugeApply, apply_restrict_self, apply_restrict_self, map_zero,
      map_zero, zero_mul, add_zero, hv]
  · rw [e, map_zero] at hcs
    exact eps_ne_zero K hcs.symm

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The connection of the module is used: in `d + dε` tensored with `O` the section `1 ⊗ 1` goes
to a nonzero one, although `1` in `O` is horizontal. -/
theorem twisted_one_tmul_one : ∃ v : vectorFields (tangentPoint K) ⊤,
    let s : Γ(tensorSheaf (𝟙 (tangentPoint K)) (functionsModule (tangentPoint K))
      (structureModule (tangentPoint K)), ⊤) :=
      tensorSection top_le (oneSection K) (asDSection 1)
    vectorFieldSMul (structureModule (tangentPoint K)) v (asDSection 1) = 0 ∧
      ((twistedConnection K).tensor _).act top_le v s =
        tensorSection top_le (oneSection K) (asDSection (eps K)) ∧
      ((twistedConnection K).tensor _).act top_le v s ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_euler K
  have hc : ∀ a, toFun (contract _ _ _ (tensorSection top_le (oneSection K) (asDSection a))) =
      a := fun a =>
    (congrArg toFun (contract_tensorSection top_le _ _)).trans (pullSection_one_smul K a)
  have he : toFun (contract _ _ _ (((twistedConnection K).tensor _).act top_le v
      (tensorSection top_le (oneSection K) (asDSection 1)))) = eps K := by
    refine (congrArg toFun (contract_act _ top_le v _)).trans ?_
    rw [gauge_act, hc, gaugeApply, apply_restrict_self, apply_restrict_self,
      restrictSections_self, hv, apply_one, zero_add, mul_one]
  refine ⟨v, apply_one v, contract_injective _ (he.trans (hc _).symm), fun e => ?_⟩
  rw [e, map_zero] at he
  exact eps_ne_zero K he.symm

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- Nothing is added to the product rule: with the trivial connection every vector field kills
`1 ⊗ 1`. -/
theorem trivial_one_tmul_one (v : vectorFields (tangentPoint K) ⊤) :
    ((trivialConnection K).tensor _).act top_le v
      (tensorSection top_le (oneSection K) (asDSection 1)) = 0 := by
  refine contract_injective _ (((contract_act _ top_le v _).trans ?_).trans
    (map_zero (contract _ _ _)).symm)
  change toFun ((trivialConnection K).act top_le v _) = 0
  rw [contract_tensorSection, gauge_act, pullSection_one_smul, gaugeApply, apply_restrict_self,
    apply_restrict_self, apply_one, map_zero, map_zero, zero_mul, add_zero]

set_option maxHeartbeats 1000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- Before sheafifying, `ε d/dε` sends `1 ⊗ ε` to a pair which is not zero. -/
theorem preAct_one_tmul_eps : ∃ v : vectorFields (tangentPoint K) ⊤,
    (trivialConnection K).preAct (structureModule (tangentPoint K)) v top_le
      (pair _ top_le (oneSection K) (asDSection (eps K))) ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_euler K
  refine ⟨v, fun e => eps_ne_zero K ?_⟩
  have h := congrArg toFun ((preContract_preAct (trivialConnection K) top_le le_rfl top_le v
    (oneSection K) (asDSection (eps K))).symm.trans ((congrArg (preContract _ _ _) e).trans
      (map_zero _)))
  rw [gauge_act, pullSection_one_smul, gaugeApply, apply_restrict_self, apply_restrict_self,
    map_zero, map_zero, zero_mul, add_zero, hv] at h
  exact h

end TangentPoint

end ClassicalLanglands.TensorConnectionSanity

end
