import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.DModule.ExternalTensor
import Canon.Lemmas.ClassicalLanglands.DModule.ExternalTensorFree
import Canon.Lemmas.ClassicalLanglands.SixOperations.BidifferentialStalk

/-!
# The stalks of the tensor product over the base

For quasi-coherent D-modules in degree zero the stalk at a point of the sheaf of their tensor
product over `k` is, up to multiples by `g ⊗ g` with `g` invertible at the point, the tensor
product of their sections on an affine open around it.

## Main results

* `ClassicalLanglands.exists_externalPairSection_eq`
* `ClassicalLanglands.exists_pow_map_eq_zero_of_externalPairSection`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex TensorProduct

namespace LinearMap

variable {k M M' N N' : Type*} [CommSemiring k] [AddCommMonoid M] [Module k M] [AddCommMonoid M']
  [Module k M'] [AddCommMonoid N] [Module k N] [AddCommMonoid N'] [Module k N']
  (r : M →ₗ[k] M') (r' : N →ₗ[k] N') (a : Module.End k M) (a' : Module.End k M')
  (b : Module.End k N) (b' : Module.End k N')

/-- Tensors lift up to powers if the factors do. -/
theorem exists_map_eq_pow (ha : r ∘ₗ a = a' ∘ₗ r) (hb : r' ∘ₗ b = b' ∘ₗ r')
    (hr : ∀ y, ∃ j m, r m = (a' ^ j) y) (hr' : ∀ y, ∃ j m, r' m = (b' ^ j) y)
    (t : M' ⊗[k] N') :
    ∃ j z, TensorProduct.map r r' z = (TensorProduct.map a' b' ^ j) t := by
  have hpow : ∀ i z, TensorProduct.map r r' ((TensorProduct.map a b ^ i) z) =
      (TensorProduct.map a' b' ^ i) (TensorProduct.map r r' z) := fun i z => by
    induction i generalizing z with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      exact congrArg _ (LinearMap.congr_fun ((TensorProduct.map_comp r r' a b).symm.trans
        ((congrArg₂ TensorProduct.map ha hb).trans (TensorProduct.map_comp a' b' r r'))) z)
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by rw [map_zero, map_zero]⟩
  | tmul x y =>
    obtain ⟨i, m, hm⟩ := hr x
    obtain ⟨j, m', hm'⟩ := hr' y
    have hr₁ : ∀ i z, r ((a ^ i) z) = (a' ^ i) (r z) := fun i z => by
      induction i generalizing z with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
        exact congrArg _ (LinearMap.congr_fun ha z)
    have hr₂ : ∀ i z, r' ((b ^ i) z) = (b' ^ i) (r' z) := fun i z => by
      induction i generalizing z with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
        exact congrArg _ (LinearMap.congr_fun hb z)
    refine ⟨i + j, (a ^ j) m ⊗ₜ (b ^ i) m', ?_⟩
    rw [TensorProduct.map_tmul, TensorProduct.map_pow, TensorProduct.map_tmul, hr₁, hr₂, hm, hm',
      ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm j i]
  | add s t hs ht =>
    obtain ⟨i, z, hz⟩ := hs
    obtain ⟨j, w, hw⟩ := ht
    refine ⟨i + j, (TensorProduct.map a b ^ j) z + (TensorProduct.map a b ^ i) w, ?_⟩
    rw [map_add, map_add, hpow, hpow, hz, hw, ← Module.End.mul_apply, ← Module.End.mul_apply,
      ← pow_add, ← pow_add, add_comm j i]

end LinearMap

namespace ClassicalLanglands

section LinearAlgebra

variable {k M M' N N' : Type u} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M']
  [Module k M'] [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']

/-- The kernel of a tensor product of maps over a field is killed by powers if those of the
factors are. -/
theorem exists_pow_map_eq_zero (r : M →ₗ[k] M') (r' : N →ₗ[k] N') (a : Module.End k M)
    (b : Module.End k N) (ha : ∀ m, r m = 0 → ∃ j, (a ^ j) m = 0)
    (hb : ∀ m, r' m = 0 → ∃ j, (b ^ j) m = 0) {z : M ⊗[k] N}
    (hz : TensorProduct.map r r' z = 0) : ∃ j, (TensorProduct.map a b ^ j) z = 0 := by
  refine map_eq_zero_induction r r' (P := fun z => ∃ j, (TensorProduct.map a b ^ j) z = 0)
    ⟨0, map_zero _⟩ ?_ (fun m m' hm => ?_) (fun m m' hm' => ?_) hz
  · rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    rw [map_add]
    nth_rw 1 [add_comm i j]
    rw [pow_add, pow_add, Module.End.mul_apply, Module.End.mul_apply, hi, hj, map_zero, map_zero,
      add_zero]
  · obtain ⟨j, hj⟩ := ha m hm
    exact ⟨j, by rw [TensorProduct.map_pow, TensorProduct.map_tmul, hj, zero_tmul]⟩
  · obtain ⟨j, hj⟩ := hb m' hm'
    exact ⟨j, by rw [TensorProduct.map_pow, TensorProduct.map_tmul, hj, tmul_zero]⟩

end LinearAlgebra

attribute [local instance] sectionsAlgebra
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing OneMemClass.one

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
  (hK : ∀ p : ℤ, p ≠ 0 → IsZero (K.X p))

/-- The tensor product of the sections in degree zero. -/
abbrev sectionsPair (U : X.left.Opens) : Type u :=
  (linearSections X U).obj (K.X 0) ⊗[k] (linearSections X U).obj (L.X 0)

/-- The summand of degree `(0, 0)`. -/
def pairSummand (U : X.left.Opens) : sectionsPair K L U →ₗ[k] (externalSections K L U).X 0 :=
  (ιTensorObj (linearComplex K U) (linearComplex L U) 0 0 0 (add_zero 0)).hom

theorem pairSummand_tmul {U : X.left.Opens} (a : (K.X 0).val.obj (op U))
    (b : (L.X 0).val.obj (op U)) :
    pairSummand K L U ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
        (show (linearSections X U).obj (L.X 0) from b)) =
      externalTmul K L (add_zero 0) a b :=
  rfl

include hK in
/-- For complexes in degree zero there is only this summand. -/
theorem bijective_pairSummand (U : X.left.Opens) : Function.Bijective (pairSummand K L U) := by
  let C := linearComplex K U
  let C' := linearComplex L U
  let F : ∀ p q : ℤ, ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (p, q) = (0 : ℤ) →
      (((MonoidalCategory.curriedTensor (ModuleCat.{u} k)).obj (C.X p)).obj (C'.X q) ⟶
        ModuleCat.of k (sectionsPair K L U)) := fun p q _ =>
    if hp : p = 0 then if hq : q = 0 then
      ModuleCat.ofHom (TensorProduct.map (eqToHom (congrArg C.X hp)).hom
        (eqToHom (congrArg C'.X hq)).hom) else 0 else 0
  let r : (externalSections K L U).X 0 ⟶ ModuleCat.of k (sectionsPair K L U) :=
    mapBifunctorDesc (K₁ := C) (K₂ := C') (F := MonoidalCategory.curriedTensor (ModuleCat.{u} k))
      (c := ComplexShape.up ℤ) F
  have hr : ∀ z, r (pairSummand K L U z) = z := fun z => by
    have e := ι_mapBifunctorDesc (K₁ := C) (K₂ := C')
      (F := MonoidalCategory.curriedTensor (ModuleCat.{u} k)) (c := ComplexShape.up ℤ)
      F (0 : ℤ) (0 : ℤ) (add_zero 0)
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) z).trans ?_
    simp [F]
    exact LinearMap.congr_fun TensorProduct.map_id z
  refine ⟨Function.LeftInverse.injective hr, fun z => ⟨r z, ?_⟩⟩
  refine DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
    (f := r ≫ ModuleCat.ofHom (pairSummand K L U)) (g := 𝟙 _) fun p q h a b => ?_)) z
  by_cases hp : p = 0
  · subst hp
    obtain rfl : q = 0 := by omega
    exact congrArg (pairSummand K L U) (hr _)
  · have hz := externalTmul_eq_zero h a b (Or.inl (hK p hp))
    exact (congrArg _ hz).trans ((map_zero _).trans hz.symm)

/-- Restriction of tensors of sections. -/
abbrev restrictSectionsPair {U V : X.left.Opens} (h : V ≤ U) :
    sectionsPair K L U →ₗ[k] sectionsPair K L V :=
  TensorProduct.map ((linearRestrict h).app (K.X 0)).hom ((linearRestrict h).app (L.X 0)).hom

theorem pairSummand_restrictSectionsPair {U V : X.left.Opens} (h : V ≤ U)
    (z : sectionsPair K L U) :
    pairSummand K L V (restrictSectionsPair K L h z) =
      (externalRestrict K L h).f 0 (pairSummand K L U z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b => exact (externalRestrict_tmul h (add_zero 0) a b).symm

/-- The tensor product of two operators on sections. -/
abbrev pairOperator {U : X.left.Opens} (P Q : (differentialOperatorSheaf X).obj.obj (op U)) :
    Module.End k (sectionsPair K L U) :=
  TensorProduct.map ((linearOperator P).app (K.X 0)).hom ((linearOperator Q).app (L.X 0)).hom

theorem pairSummand_pairOperator {U : X.left.Opens}
    (P Q : differentialOperatorsOn X U) (z : sectionsPair K L U) :
    pairSummand K L U (pairOperator K L P Q z) =
      externalAction K L U 0 (P ⊗ₜ[k] Q) (pairSummand K L U z) := by
  rw [externalAction_tmul]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b => exact (externalPair_tmul (K := K) (L := L) P Q (add_zero 0) a b).symm

variable {U : X.left.Opens}

/-- Restricting twice. -/
theorem externalRestrict_apply {A B C : X.left.Opens} (h : B ≤ A) (h' : C ≤ B)
    (z : (externalSections K L A).X 0) :
    (externalRestrict K L h').f 0 ((externalRestrict K L h).f 0 z) =
      (externalRestrict K L (h'.trans h)).f 0 z :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (externalRestrict_trans h h' 0)) z

section Sheafify

variable (Q : PresheafOfModules.{u} (biOperatorPresheaf X))

/-- The sections of a presheaf of modules over the pairs of operators into those of its sheaf. -/
def toBiModuleSheafify (U : X.left.Opens) :
    Q.obj (op U) →+ ((biModuleSheafify X).obj Q).val.obj (op U) :=
  ((toSheafify (Opens.grothendieckTopology X.left) Q.presheaf).app (op U)).hom

variable {Q}

theorem toBiModuleSheafify_smul (E : BiOperators X U) (z : Q.obj (op U)) :
    toBiModuleSheafify Q U ((show (biOperatorPresheaf X).obj (op U) from E) • z) =
      (show (biOperatorSheaf X).obj.obj (op U) from (toBiOperatorSheaf X).app (op U) E) •
        toBiModuleSheafify Q U z :=
  ((PresheafOfModules.toSheafify (R₀ := biOperatorPresheaf X) (R := biOperatorSheaf X)
    (toBiOperatorSheaf X) (M₀ := Q)
    (toSheafify (Opens.grothendieckTopology X.left) Q.presheaf)).app
      (op U)).hom.map_smul (show (biOperatorPresheaf X).obj (op U) from E) z

theorem toBiModuleSheafify_map {V : X.left.Opens} (h : V ≤ U) (z : Q.obj (op U)) :
    toBiModuleSheafify Q V (Q.map (homOfLE h).op z) =
      ((biModuleSheafify X).obj Q).val.map (homOfLE h).op (toBiModuleSheafify Q U z) :=
  ConcreteCategory.congr_hom ((toSheafify (Opens.grothendieckTopology X.left)
    Q.presheaf).naturality (homOfLE h).op) z

/-- Near a point every section of the sheaf comes from the presheaf. -/
theorem exists_toBiModuleSheafify_eq {x : X.left} (hx : x ∈ U)
    (s : ((biModuleSheafify X).obj Q).val.obj (op U)) :
    ∃ (V : X.left.Opens) (h : V ≤ U) (z : Q.obj (op V)), x ∈ V ∧
      toBiModuleSheafify Q V z = ((biModuleSheafify X).obj Q).val.map (homOfLE h).op s := by
  obtain ⟨V, i, ⟨z, hz⟩, hxV⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X.left)
    (toSheafify (Opens.grothendieckTopology X.left) Q.presheaf) s x hx
  exact ⟨V, i.le, z, hxV, hz⟩

/-- Sections that vanish in the sheaf vanish near each point. -/
theorem exists_map_eq_zero {x : X.left} (hx : x ∈ U) {z : Q.obj (op U)}
    (h : toBiModuleSheafify Q U z = 0) :
    ∃ (V : X.left.Opens) (h : V ≤ U), x ∈ V ∧ Q.map (homOfLE h).op z = 0 := by
  obtain ⟨V, i, hV, hxV⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X.left)
    (toSheafify (Opens.grothendieckTopology X.left) Q.presheaf) (X := op U) z 0
    (h.trans (map_zero (toBiModuleSheafify Q U)).symm) x hx
  exact ⟨V, i.le, hxV, hV.trans (map_zero _)⟩

end Sheafify

/-- The tensor product of the complexes of sections into the sections of its sheaf. -/
def toExternalTensor (U : X.left.Opens) :
    (externalSections K L U).X 0 →+ (((externalTensor X).obj (K, L)).X 0).val.obj (op U) :=
  toBiModuleSheafify (externalObj K L 0) U

theorem toExternalTensor_restrict {V : X.left.Opens} (h : V ≤ U)
    (z : (externalSections K L U).X 0) :
    toExternalTensor K L V ((externalRestrict K L h).f 0 z) =
      (((externalTensor X).obj (K, L)).X 0).val.map (homOfLE h).op (toExternalTensor K L U z) :=
  toBiModuleSheafify_map (Q := externalObj K L 0) h z

theorem exists_toExternalTensor_eq {x : X.left} (hx : x ∈ U)
    (s : (((externalTensor X).obj (K, L)).X 0).val.obj (op U)) :
    ∃ (V : X.left.Opens) (h : V ≤ U) (z : (externalSections K L V).X 0), x ∈ V ∧
      toExternalTensor K L V z = (((externalTensor X).obj (K, L)).X 0).val.map (homOfLE h).op s :=
  exists_toBiModuleSheafify_eq (Q := externalObj K L 0) hx s

theorem exists_externalRestrict_eq_zero {x : X.left} (hx : x ∈ U)
    {z : (externalSections K L U).X 0} (h : toExternalTensor K L U z = 0) :
    ∃ (V : X.left.Opens) (h : V ≤ U), x ∈ V ∧ (externalRestrict K L h).f 0 z = 0 :=
  exists_map_eq_zero (Q := externalObj K L 0) hx h

/-- The tensor product of sections into the sections of the sheaf of the tensor product. -/
def externalPairSection (U : X.left.Opens) :
    sectionsPair K L U →+ (((externalTensor X).obj (K, L)).X 0).val.obj (op U) :=
  ((toSheafify (Opens.grothendieckTopology X.left) (externalPresheaf K L 0)).app
    (op U)).hom.comp (pairSummand K L U).toAddMonoidHom

/-- The map to the sheaf is semilinear. -/
theorem externalPairSection_action (E : BiOperators X U) (z w : sectionsPair K L U)
    (h : externalAction K L U 0 E (pairSummand K L U z) = pairSummand K L U w) :
    externalPairSection K L U w =
      (show (biOperatorSheaf X).obj.obj (op U) from (toBiOperatorSheaf X).app (op U) E) •
        externalPairSection K L U z := by
  exact (congrArg (toExternalTensor K L U) h).symm.trans (toBiModuleSheafify_smul
    (Q := externalObj K L 0) E (pairSummand K L U z))

theorem externalPairSection_restrict {V : X.left.Opens} (h : V ≤ U) (z : sectionsPair K L U) :
    externalPairSection K L V (restrictSectionsPair K L h z) =
      (((externalTensor X).obj (K, L)).X 0).val.map (homOfLE h).op (externalPairSection K L U z) :=
  (congrArg (toExternalTensor K L V) (pairSummand_restrictSectionsPair K L h z)).trans
    (toExternalTensor_restrict K L h (pairSummand K L U z))

/-- A function as a section of the sheaf of operators. -/
abbrev functionOperator {U : X.left.Opens} (f : Γ(X.left, U)) :
    (differentialOperatorSheaf X).obj.obj (op U) :=
  mulOn X U f

/-- A point where a function is invertible is one where its powers are. -/
theorem mem_basicOpen_pow (f : Γ(X.left, U)) {x : X.left} (hxf : x ∈ X.left.basicOpen f) (j : ℕ) :
    x ∈ X.left.basicOpen (f ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero, X.left.basicOpen_of_isUnit isUnit_one]
    exact X.left.basicOpen_le f hxf
  | succ j ih => rw [pow_succ, X.left.basicOpen_mul]; exact ⟨ih, hxf⟩

theorem linearOperator_pow (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (f : Γ(X.left, U)) (j : ℕ) :
    (((linearOperator (functionOperator f)).app M).hom ^ j :
      Module.End k ((linearSections X U).obj M)) =
        ((linearOperator (functionOperator (f ^ j))).app M).hom := by
  induction j with
  | zero =>
    refine LinearMap.ext fun a => ?_
    rw [pow_zero, pow_zero, Module.End.one_apply]
    exact ((congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op U) =>
      r • (show M.val.obj (op U) from a)) (map_one (mulOn X U))).trans (one_smul _ _)).symm
  | succ j ih =>
    refine LinearMap.ext fun a => ?_
    rw [pow_succ', pow_succ', Module.End.mul_apply, ih]
    exact (mul_smul _ _ (show M.val.obj (op U) from a)).symm.trans
      (congrArg (fun r : (differentialOperatorSheaf X).obj.obj (op U) =>
        r • (show M.val.obj (op U) from a)) (map_mul (mulOn X U) f (f ^ j)).symm)

/-- Sections of a quasi-coherent module on a basic open lift up to powers. -/
theorem exists_linearRestrict_eq_pow {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) (hU : IsAffineOpen U) (g : Γ(X.left, U))
    (a : (linearSections X (X.left.basicOpen g)).obj M) :
    ∃ (j : ℕ) (m : (linearSections X U).obj M),
      (linearRestrict (X.left.basicOpen_le g)).app M m =
        (((linearOperator (functionOperator (restrictSections X (X.left.basicOpen_le g) g))).app
          M).hom ^ j) a := by
  obtain ⟨j, t, ht⟩ := exists_restrictModule_eq_pow_smul hM hU g a
  exact ⟨j, t, ht.trans (LinearMap.congr_fun (linearOperator_pow M _ j) a).symm⟩

/-- Sections of a quasi-coherent module vanishing on a basic open are killed by powers. -/
theorem exists_pow_linearOperator_eq_zero {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) (hU : IsAffineOpen U) (g : Γ(X.left, U))
    (a : (linearSections X U).obj M) (ha : (linearRestrict (X.left.basicOpen_le g)).app M a = 0) :
    ∃ j : ℕ, (((linearOperator (functionOperator g)).app M).hom ^ j) a = 0 := by
  obtain ⟨j, hj⟩ := exists_pow_smul_eq_zero hM hU g a ha
  exact ⟨j, (LinearMap.congr_fun (linearOperator_pow M _ j) a).trans hj⟩

variable {x : X.left} (hx : x ∈ U) (hU : IsAffineOpen U)

/-- The germ of a tensor of sections. -/
abbrev externalPairGerm : sectionsPair K L U →+
    DerivedTensor.stalkObj (((externalTensor X).obj (K, L)).X 0).val x :=
  (DerivedTensor.moduleGerm _ U x hx).comp (externalPairSection K L U)

/-- Multiplication by a function on both factors. -/
abbrev pairMulOn (f : Γ(X.left, U)) : Module.End k (sectionsPair K L U) :=
  pairOperator K L (functionOperator f) (functionOperator f)

theorem pairMulOn_pow (f : Γ(X.left, U)) (j : ℕ) :
    pairMulOn K L f ^ j = pairMulOn K L (f ^ j) :=
  (TensorProduct.map_pow _ _ j).trans (congrArg₂ TensorProduct.map
    (linearOperator_pow (K.X 0) f j) (linearOperator_pow (L.X 0) f j))

omit hx in
/-- A function of a larger open acts on germs as its square on both factors. -/
theorem externalPairGerm_pairMulOn {V : X.left.Opens} (h : V ≤ U) (hxV : x ∈ V)
    (f : Γ(X.left, U)) (t : sectionsPair K L V) :
    externalPairGerm K L hxV (pairMulOn K L (restrictSections X h f) t) =
      (show DerivedTensor.ringStalk (biOperatorSheaf X).obj x from
          biGerm x U (h hxV) (mulOn X U f ⊗ₜ[k] mulOn X U f)) •
        externalPairGerm K L hxV t := by
  have e : biGerm x V hxV
      (mulOn X V (restrictSections X h f) ⊗ₜ[k] mulOn X V (restrictSections X h f)) =
      biGerm x U (h hxV) (mulOn X U f ⊗ₜ[k] mulOn X U f) :=
    (congrArg (biGerm x V hxV) ((restrictBiOperators_tmul X h (mulOn X U f) (mulOn X U f)).trans
      (congrArg₂ (· ⊗ₜ[k] ·) (restrictOperators_mulOn h f)
        (restrictOperators_mulOn h f))).symm).trans (biGerm_res h hxV _)
  have hact := externalPairSection_action K L
    (mulOn X V (restrictSections X h f) ⊗ₜ[k] mulOn X V (restrictSections X h f)) t
    (pairMulOn K L (restrictSections X h f) t)
    (pairSummand_pairOperator K L _ _ t).symm
  refine (congrArg (DerivedTensor.moduleGerm _ V x hxV) hact).trans ?_
  exact (DerivedTensor.moduleGerm_smul hxV _ _).trans (congrArg (· • _) e)

include hU hK in
/-- **Every germ of the tensor product is, up to `g ⊗ g`, a tensor of sections.** -/
theorem exists_externalPairSection_eq (hM : isQuasicoherentDModule X (K.X 0))
    (hN : isQuasicoherentDModule X (L.X 0))
    (y : DerivedTensor.stalkObj (((externalTensor X).obj (K, L)).X 0).val x) :
    ∃ (f : Γ(X.left, U)) (z : sectionsPair K L U), x ∈ X.left.basicOpen f ∧
      externalPairGerm K L hx z =
        (show DerivedTensor.ringStalk (biOperatorSheaf X).obj x from
          biGerm x U hx (mulOn X U f ⊗ₜ[k] mulOn X U f)) • y := by
  obtain ⟨V, hxV, s, rfl⟩ := DerivedTensor.exists_moduleGerm_eq y
  obtain ⟨W, i, w, hxW, hw⟩ := exists_toExternalTensor_eq K L hxV s
  obtain ⟨g, hgW, (hxg : x ∈ X.left.basicOpen g)⟩ :=
    hU.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hx
  have hg := X.left.basicOpen_le g
  obtain ⟨t, ht⟩ := (bijective_pairSummand K L hK _).2 ((externalRestrict K L hgW).f 0 w)
  obtain ⟨j, z, hz⟩ := LinearMap.exists_map_eq_pow
    ((linearRestrict hg).app (K.X 0)).hom ((linearRestrict hg).app (L.X 0)).hom
    ((linearOperator (functionOperator g)).app (K.X 0)).hom
    ((linearOperator (functionOperator (restrictSections X hg g))).app (K.X 0)).hom
    ((linearOperator (functionOperator g)).app (L.X 0)).hom
    ((linearOperator (functionOperator (restrictSections X hg g))).app (L.X 0)).hom
    (LinearMap.ext fun a => ((K.X 0).val.map_smul (homOfLE hg).op (mulOn X U g) a).trans
      (congrArg (· • _) (restrictOperators_mulOn hg g)))
    (LinearMap.ext fun a => ((L.X 0).val.map_smul (homOfLE hg).op (mulOn X U g) a).trans
      (congrArg (· • _) (restrictOperators_mulOn hg g)))
    (fun a => exists_linearRestrict_eq_pow hM hU g a)
    (fun a => exists_linearRestrict_eq_pow hN hU g a) t
  refine ⟨g ^ j, z, mem_basicOpen_pow g hxg j, ?_⟩
  have e₁ : DerivedTensor.moduleGerm (((externalTensor X).obj (K, L)).X 0).val V x hxV s =
      externalPairGerm K L hxg t := by
    rw [← DerivedTensor.moduleGerm_res i hxW s, ← hw, ← DerivedTensor.moduleGerm_res hgW hxg,
      ← toExternalTensor_restrict, ← ht]
    rfl
  have e₂ : externalPairGerm K L hx z =
      externalPairGerm K L hxg (pairMulOn K L (restrictSections X hg (g ^ j)) t) := by
    refine ((DerivedTensor.moduleGerm_res hg hxg _).symm.trans (congrArg _
      (externalPairSection_restrict K L hg z).symm)).trans ?_
    exact congrArg (externalPairGerm K L hxg)
      ((hz.trans (LinearMap.congr_fun (pairMulOn_pow K L (restrictSections X hg g) j) t)).trans
        (congrArg (fun f => pairMulOn K L f t) (map_pow (restrictSections X hg) g j).symm))
  have e₃ := externalPairGerm_pairMulOn K L hg hxg (g ^ j) t
  exact (e₂.trans e₃).trans (congrArg (fun v => (show DerivedTensor.ringStalk
    (biOperatorSheaf X).obj x from
      biGerm x U hx (mulOn X U (g ^ j) ⊗ₜ[k] mulOn X U (g ^ j))) • v) e₁).symm

include hU hK in
/-- **A tensor of sections with zero germ is killed by some `g ⊗ g`.** -/
theorem exists_pow_map_eq_zero_of_externalPairSection (hM : isQuasicoherentDModule X (K.X 0))
    (hN : isQuasicoherentDModule X (L.X 0)) (z : sectionsPair K L U)
    (hz : externalPairGerm K L hx z = 0) :
    ∃ f : Γ(X.left, U), x ∈ X.left.basicOpen f ∧ pairMulOn K L f z = 0 := by
  obtain ⟨W₁, hxW₁, i₁, i₂, e₁⟩ := TopCat.Presheaf.germ_eq
    (((externalTensor X).obj (K, L)).X 0).val.presheaf x hx hx (externalPairSection K L U z) 0
    (hz.trans (map_zero (DerivedTensor.moduleGerm
      (((externalTensor X).obj (K, L)).X 0).val U x hx)).symm)
  obtain ⟨W₂, i₃, hxW₂, hW₂⟩ := exists_externalRestrict_eq_zero K L hxW₁
    (z := (externalRestrict K L i₁.le).f 0 (pairSummand K L U z))
    ((toExternalTensor_restrict K L i₁.le _).trans (e₁.trans (map_zero _)))
  obtain ⟨g, hgW, (hxg : x ∈ X.left.basicOpen g)⟩ :=
    hU.exists_basicOpen_le (V := W₂) ⟨x, hxW₂⟩ hx
  have hg := X.left.basicOpen_le g
  have h0 : restrictSectionsPair K L hg z = 0 := by
    refine (bijective_pairSummand K L hK _).1
      ((pairSummand_restrictSectionsPair K L hg z).trans (Eq.trans ?_ (map_zero _).symm))
    rw [← externalRestrict_apply K L i₁.le (hgW.trans i₃), ← externalRestrict_apply K L i₃ hgW,
      hW₂, map_zero]
  obtain ⟨j, hj⟩ := exists_pow_map_eq_zero _ _
    ((linearOperator (functionOperator g)).app (K.X 0)).hom
    ((linearOperator (functionOperator g)).app (L.X 0)).hom
    (fun m hm => exists_pow_linearOperator_eq_zero hM hU g m hm)
    (fun m hm => exists_pow_linearOperator_eq_zero hN hU g m hm) h0
  exact ⟨g ^ j, mem_basicOpen_pow g hxg j, by rw [← pairMulOn_pow]; exact hj⟩

end ClassicalLanglands

end
