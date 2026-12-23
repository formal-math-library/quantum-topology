import Canon.ClassicalLanglands.DModule.OperatorFamily
import Canon.Lemmas.SatakeTheory.DModuleFoundations.PresheafInverseImage
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for differential operators along a continuous map

Over a point, between one algebra and itself, they are the differential operators of Grothendieck:
the derivative of polynomials is one, translation of the variable is not.  In every setting the
functions act on the operators, and an operator does not see a shrinking around the image.  The
modules on the source are modules over the presheaf inverse image of the algebras, in exactly one
way, and all presheaves of modules over the algebras and over their inverse image form a setting.
Along a continuous map the continuous real functions form one, in which pulling back is an operator;
constants are no module over them.
-/

namespace ClassicalLanglands.OperatorFamilyTests

noncomputable section

universe u

open CategoryTheory TopologicalSpace DerivedGeometry Opposite Polynomial

section Point

variable {k : Type u} [CommRing k]

/-- The one-point space. -/
abbrev point : TopCat.{u} := TopCat.of PUnit.{u + 1}

variable (k) (R : Type u) [CommRing R] [Algebra k R]

/-- The setting of one algebra on a point, acting on itself. -/
def algebraSetting : OperatorSetting (𝟙 point.{u}) k where
  A _ := R
  M _ := R
  N _ := R
  qM _ := Algebra.lmul k R
  qN _ := Algebra.lmul k R
  resA _ := AlgHom.id k R
  resM _ := LinearMap.id
  resN _ := LinearMap.id
  resM_smul _ _ _ := rfl
  qN_res _ _ _ := rfl
  resN_smul _ _ _ _ := rfl
  resA_id _ := rfl
  resA_res _ _ _ := rfl
  resM_id _ := rfl
  resM_res _ _ _ := rfl
  resN_id _ := rfl
  resN_res _ _ _ := rfl

variable {k R}

/-- For the multiplications the order is that of Grothendieck. -/
theorem isOrderLE_lmul_iff (n : ℕ) (P : R →ₗ[k] R) :
    IsOrderLE (Algebra.lmul k R) (Algebra.lmul k R) n P ↔ IsDifferentialOperatorLE R n P := by
  induction n generalizing P with
  | zero => exact Iff.rfl
  | succ n ih => exact forall_congr' fun a => ih _

/-- Over a point the operators from an algebra to itself are its differential operators. -/
theorem const_mem_operators_iff (P : R →ₗ[k] R) :
    ((fun _ => P) : (algebraSetting k R).Family ⊤) ∈ (algebraSetting k R).operators ⊤ ↔
      ∃ n, IsDifferentialOperatorLE R n P := by
  refine ⟨fun h => ?_, fun ⟨n, hn⟩ => ⟨fun _ _ _ _ _ => rfl,
    fun _ _ => ⟨⊤, trivial, n, fun _ _ => (isOrderLE_lmul_iff n P).2 hn⟩⟩⟩
  obtain ⟨W, hW, n, hn⟩ := h.2 PUnit.unit trivial
  exact ⟨n, (isOrderLE_lmul_iff n P).1
    (hn ⟨(⊤, ⊥), bot_le, bot_le⟩ (bot_le : (⊥ : Opens point) ≤ W))⟩

/-- The derivative of polynomials is an operator of order one. -/
theorem isOrderLE_derivative :
    IsOrderLE (Algebra.lmul ℚ ℚ[X]) (Algebra.lmul ℚ ℚ[X]) 1 derivative := fun a b m => by
  change derivative (a * (b * m)) - a * derivative (b * m) =
    b * (derivative (a * m) - a * derivative m)
  rw [derivative_mul, derivative_mul, derivative_mul]
  ring

/-- The derivative of polynomials is an operator on the point. -/
theorem derivative_mem_operators :
    ((fun _ => derivative) : (algebraSetting ℚ ℚ[X]).Family ⊤) ∈
      (algebraSetting ℚ ℚ[X]).operators ⊤ :=
  (const_mem_operators_iff _).2 ⟨1, (isOrderLE_lmul_iff 1 _).1 isOrderLE_derivative⟩

/-- It is not of order zero. -/
theorem not_isOrderLE_zero_derivative :
    ¬ IsOrderLE (Algebra.lmul ℚ ℚ[X]) (Algebra.lmul ℚ ℚ[X]) 0 derivative := fun h => by
  have e : derivative (X * 1 : ℚ[X]) = X * derivative (1 : ℚ[X]) := h X 1
  simp at e

/-- Translation of the variable is no operator on the point. -/
theorem translation_notMem_operators :
    ((fun _ => (aeval (X + 1 : ℚ[X])).toLinearMap) : (algebraSetting ℚ ℚ[X]).Family ⊤) ∉
      (algebraSetting ℚ ℚ[X]).operators ⊤ := fun h => by
  obtain ⟨n, hn⟩ := (const_mem_operators_iff _).1 h
  induction n with
  | zero =>
    have e := hn X 1
    simp at e
  | succ n ih =>
    refine ih ?_
    convert hn X using 1
    refine LinearMap.ext fun p => ?_
    change aeval (X + 1 : ℚ[X]) p = aeval (X + 1 : ℚ[X]) (X * p) - X * aeval (X + 1 : ℚ[X]) p
    rw [map_mul, aeval_X]
    ring

end Point

/-- A function on `V` times an operator on an open inside `f⁻¹V` is an operator. -/
theorem smul_mem_operators {X Y : TopCat.{u}} {f : X ⟶ Y} {k : Type u} [CommRing k]
    (S : OperatorSetting f k) {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (a : S.A V) (φ : S.operators U) :
    ((fun p => S.qN (p.2.1.trans h) a ∘ₗ φ.1 p) : S.Family U) ∈ S.operators U := by
  refine ⟨fun p q hV hU m => ?_, fun x hx => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, S.resN_smul, φ.2.1 p q hV hU]
  · obtain ⟨W, hW, n, hn⟩ := φ.2.2 x hx
    refine ⟨W, hW, 0 + n, fun p hp => IsOrderLE.comp (isOrderLE_zero_iff.2 fun b z => ?_) (hn p hp)⟩
    have hV : p.1.2 ≤ (Opens.map f).obj (V ⊓ p.1.1) := le_inf (p.2.1.trans h) p.2.2
    have e₁ : S.qN (p.2.1.trans h) a = S.qN hV (S.resA inf_le_left a) := S.qN_res hV inf_le_left a
    have e₂ : S.qN p.2.2 b = S.qN hV (S.resA inf_le_right b) := S.qN_res hV inf_le_right b
    rw [e₁, e₂, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]

/-- An operator is unchanged by first restricting to an open around the image. -/
theorem apply_restriction {X Y : TopCat.{u}} {f : X ⟶ Y} {k : Type u} [CommRing k]
    (S : OperatorSetting f k) {U : Opens X} {V₀ : Opens Y} (h₀ : U ≤ (Opens.map f).obj V₀)
    (φ : S.operators U) (p : OperatorIndex f U) (m : S.M p.1.1) :
    φ.1 (OperatorSetting.shrink h₀ p) (S.resM inf_le_left m) = φ.1 p m :=
  OperatorSetting.apply_shrink φ h₀ p m fun z => S.resN_id z

section Modules

open SatakeTheory

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {k : Type u} [CommRing k] (S : OperatorSetting f k)

/-- The rings of a setting, as a presheaf. -/
def rings : Y.Presheaf RingCat.{u} where
  obj V := RingCat.of (S.A V.unop)
  map i := RingCat.ofHom (S.resA i.unop.le).toRingHom
  map_id _ := RingCat.hom_ext (RingHom.ext fun a => S.resA_id a)
  map_comp i j := RingCat.hom_ext (RingHom.ext fun a => (S.resA_res i.unop.le j.unop.le a).symm)

/-- The modules on `X` are modules over the presheaf inverse image of the rings: exactly one action
of it lets a section over `V` act as in the setting, and it commutes with restriction. -/
theorem existsUnique_action : ∃! μ : ∀ U : Opens X,
    (inverseImage f (rings S)).obj (op U) →+* Module.End k (S.N U),
      (∀ (U : Opens X) (V : Opens Y) (h : U ≤ (Opens.map f).obj V) (a : S.A V),
        μ U (toInverseImage f (rings S) h a) = S.qN h a) ∧
      ∀ (U U' : Opens X) (h : U' ≤ U) (b : (inverseImage f (rings S)).obj (op U)) (n : S.N U),
        S.resN h (μ U b n) = μ U' ((inverseImage f (rings S)).map (homOfLE h).op b)
          (S.resN h n) := by
  choose μ hμ _ using fun U : Opens X => existsUnique_ringHom (f := f) (A := rings S) (U := U)
    (fun V h => (S.qN h).toRingHom) fun V V' hV h a => (S.qN_res h hV a).symm
  refine ⟨μ, ⟨hμ, fun U U' h b n => ?_⟩, fun ν hν => funext fun U => RingHom.ext fun b => ?_⟩
  · obtain ⟨V, hV, a, rfl⟩ := exists_toInverseImage_eq b
    refine (congrArg (fun φ : Module.End k (S.N U) => S.resN h (φ n)) (hμ U V hV a)).trans ?_
    refine (S.resN_smul hV h a n).trans (LinearMap.congr_fun ?_ _)
    exact ((congrArg (μ U') (map_toInverseImage h hV a)).trans (hμ U' V (h.trans hV) a)).symm
  · obtain ⟨V, h, a, rfl⟩ := exists_toInverseImage_eq b
    exact (hν.1 U V h a).trans (hμ U V h a).symm

end Modules

section PresheafOfModules

open SatakeTheory

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {k : Type u} [CommRing k]

/-- The rings underlying a presheaf of commutative algebras. -/
abbrev ringsOf (A : (Opens Y)ᵒᵖ ⥤ CommAlgCat.{u} k) : Y.Presheaf RingCat.{u} :=
  A ⋙ forget₂ (CommAlgCat k) CommRingCat ⋙ forget₂ CommRingCat RingCat

variable (A : (Opens Y)ᵒᵖ ⥤ CommAlgCat.{u} k)

/-- The constants in the inverse image. -/
def constant (U : Opens X) : k →+* (inverseImage f (ringsOf A)).obj (op U) :=
  (toInverseImage f (ringsOf A) (le_top : U ≤ (Opens.map f).obj ⊤)).comp
    (algebraMap k (A.obj (op ⊤)))

variable {f A} in
theorem toInverseImage_algebraMap {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (c : k) : toInverseImage f (ringsOf A) h (algebraMap k (A.obj (op V)) c) = constant f A U c :=
  (congrArg (toInverseImage f (ringsOf A) h)
    ((A.map (homOfLE le_top).op).hom.commutes c).symm).trans
      (toInverseImage_map (A := ringsOf A) le_top h _)

variable {f A} in
theorem constant_mul_comm {U : Opens X} (c : k) (b : (inverseImage f (ringsOf A)).obj (op U)) :
    constant f A U c * b = b * constant f A U c := by
  obtain ⟨V, h, a, rfl⟩ := exists_toInverseImage_eq b
  rw [← toInverseImage_algebraMap h c, ← map_mul, ← map_mul]
  exact congrArg _ (mul_comm (algebraMap k (A.obj (op V)) c) (show A.obj (op V) from a))

/-- The action of a ring on a module, linear over central constants. -/
def scalarsEnd {k B N : Type*} [CommRing k] [Ring B] [AddCommGroup N] [Module B N] (σ : k →+* B)
    (hσ : ∀ c b, σ c * b = b * σ c) : letI := Module.compHom N σ; B →+* Module.End k N :=
  letI := Module.compHom N σ
  { toFun := fun b =>
      { toFun := fun n => b • n
        map_add' := smul_add b
        map_smul' := fun c n => by
          change b • σ c • n = σ c • b • n
          rw [← mul_smul, ← mul_smul, hσ] }
    map_one' := LinearMap.ext (one_smul B)
    map_mul' := fun b c => LinearMap.ext (mul_smul b c)
    map_zero' := LinearMap.ext (zero_smul B)
    map_add' := fun b c => LinearMap.ext (add_smul b c) }

variable (M : PresheafOfModules.{u} (ringsOf A))
  (N : PresheafOfModules.{u} (inverseImage f (ringsOf A)))

/-- Presheaves of modules over a presheaf of algebras and over its inverse image are a setting. -/
def ofModules : OperatorSetting f k where
  A V := A.obj (op V)
  M V := M.obj (op V)
  moduleM V := Module.compHom (M.obj (op V)) (algebraMap k (A.obj (op V)))
  N U := N.obj (op U)
  moduleN U := Module.compHom (N.obj (op U)) (constant f A U)
  qM V := letI := Module.compHom (M.obj (op V)) (algebraMap k (A.obj (op V)))
    { scalarsEnd (N := M.obj (op V)) (algebraMap k (A.obj (op V))) Algebra.commutes with
      commutes' := fun _ => rfl }
  qN {_ U} h := letI := Module.compHom (N.obj (op U)) (constant f A U)
    { (scalarsEnd (N := N.obj (op U)) (constant f A U) constant_mul_comm).comp
        (toInverseImage f (ringsOf A) h) with
      commutes' := fun c => LinearMap.ext fun n =>
        congrArg (fun b : (inverseImage f (ringsOf A)).obj (op U) => b • n)
          (toInverseImage_algebraMap (f := f) (A := A) h c) }
  resA h := (A.map (homOfLE h).op).hom
  resM {V V'} h :=
    letI := Module.compHom (M.obj (op V)) (algebraMap k (A.obj (op V)))
    letI := Module.compHom (M.obj (op V')) (algebraMap k (A.obj (op V')))
    { toFun := fun m => M.map (homOfLE h).op m
      map_add' := fun m m' => map_add (M.map (homOfLE h).op).hom m m'
      map_smul' := fun c m => (M.map_smul (homOfLE h).op (algebraMap k (A.obj (op V)) c) m).trans
        (congrArg (fun a : A.obj (op V') => a • (M.map (homOfLE h).op m : M.obj (op V')))
          ((A.map (homOfLE h).op).hom.commutes c)) }
  resN {U U'} h :=
    letI := Module.compHom (N.obj (op U)) (constant f A U)
    letI := Module.compHom (N.obj (op U')) (constant f A U')
    { toFun := fun n => N.map (homOfLE h).op n
      map_add' := fun n n' => map_add (N.map (homOfLE h).op).hom n n'
      map_smul' := fun c n => (N.map_smul (homOfLE h).op (constant f A U c) n).trans
        (congrArg (fun b : (inverseImage f (ringsOf A)).obj (op U') =>
            b • (N.map (homOfLE h).op n : N.obj (op U')))
          (map_toInverseImage (A := ringsOf A) h le_top _)) }
  resM_smul h a m := M.map_smul (homOfLE h).op a m
  qN_res {_ _ U} h hV a :=
    letI := Module.compHom (N.obj (op U)) (constant f A U)
    LinearMap.ext fun n => congrArg (fun b : (inverseImage f (ringsOf A)).obj (op U) => b • n)
      (toInverseImage_map (A := ringsOf A) hV h a).symm
  resN_smul {_ _ U'} h hU a n :=
    (N.map_smul (homOfLE hU).op (toInverseImage f (ringsOf A) h a) n).trans
      (congrArg (fun b : (inverseImage f (ringsOf A)).obj (op U') =>
        b • (N.map (homOfLE hU).op n : N.obj (op U')))
          (map_toInverseImage (A := ringsOf A) hU h a))
  resA_id a := congrArg (fun φ => φ.hom a) (A.map_id _)
  resA_res h h' a := (congrArg (fun φ => φ.hom a) (A.map_comp (homOfLE h).op (homOfLE h').op)).symm
  resM_id m := congrArg (fun φ => φ.hom m) (M.presheaf.map_id _)
  resM_res h h' m := (M.map_comp_apply (homOfLE h).op (homOfLE h').op m).symm
  resN_id n := congrArg (fun φ => φ.hom n) (N.presheaf.map_id _)
  resN_res h h' n := (N.map_comp_apply (homOfLE h).op (homOfLE h').op n).symm

/-- In the setting of two presheaves of modules a section acts by its products. -/
theorem ofModules_apply {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (a : A.obj (op V)) (m : M.obj (op V)) (n : N.obj (op U)) :
    (ofModules f A M N).qM V a m = a • m ∧
      (ofModules f A M N).qN h a n = toInverseImage f (ringsOf A) h a • n :=
  ⟨rfl, rfl⟩

end PresheafOfModules

section Continuous

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- Pulling back functions on `V` to an open inside `f⁻¹V`. -/
def pullback {V : Opens Y} {U : Opens X} (h : U ≤ (Opens.map f).obj V) :
    C(V, ℝ) →ₐ[ℝ] C(U, ℝ) :=
  ContinuousMap.compRightAlgHom ℝ ℝ
    ⟨fun x => ⟨f x.1, h x.2⟩, (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Restricting functions to a smaller open. -/
def restriction {Z : TopCat.{0}} {U U' : Opens Z} (h : U' ≤ U) : C(U, ℝ) →ₐ[ℝ] C(U', ℝ) :=
  ContinuousMap.compRightAlgHom ℝ ℝ ⟨Set.inclusion h, continuous_inclusion h⟩

/-- The continuous real functions along a continuous map. -/
def continuousSetting : OperatorSetting f ℝ where
  A V := C(V, ℝ)
  M V := C(V, ℝ)
  N U := C(U, ℝ)
  qM V := Algebra.lmul ℝ C(V, ℝ)
  qN h := (Algebra.lmul ℝ _).comp (pullback f h)
  resA h := restriction h
  resM h := (restriction h).toLinearMap
  resN h := (restriction h).toLinearMap
  resM_smul h a m := map_mul (restriction h) a m
  qN_res _ _ _ := rfl
  resN_smul _ hU _ n := map_mul (restriction hU) _ n
  resA_id _ := rfl
  resA_res _ _ _ := rfl
  resM_id _ := rfl
  resM_res _ _ _ := rfl
  resN_id _ := rfl
  resN_res _ _ _ := rfl

/-- A function on `V` acts on one on `U ⊆ f⁻¹V` by `(a n)(x) = a (f x) n x`. -/
theorem continuousSetting_qN_apply {V : Opens Y} {U : Opens X} (h : U ≤ (Opens.map f).obj V)
    (a : C(V, ℝ)) (n : C(U, ℝ)) (x : U) :
    (show C(U, ℝ) from (continuousSetting f).qN h a n) x = a ⟨f x.1, h x.2⟩ * n x :=
  rfl

/-- Pulling back is an operator, of order zero. -/
theorem pullback_mem_operators (U : Opens X) :
    ((fun p => (pullback f p.2.2).toLinearMap) : (continuousSetting f).Family U) ∈
      (continuousSetting f).operators U :=
  ⟨fun _ _ _ _ _ => rfl,
    fun _ _ => ⟨⊤, trivial, 0, fun p _ a m => map_mul (pullback f p.2.2) a m⟩⟩

/-- Constants are no module over the continuous functions on the line: a module all of whose
sections are determined on every non-empty open is zero. -/
theorem subsingleton_of_injective_restriction (S : OperatorSetting (𝟙 (TopCat.of ℝ)) ℝ)
    (c : ∀ V : Opens (TopCat.of ℝ), C(V, ℝ) →+* S.A V)
    (hc : ∀ {V V' : Opens (TopCat.of ℝ)} (h : V' ≤ V) (a : C(V, ℝ)),
      S.resA h (c V a) = c V' (restriction h a))
    (hN : ∀ U : Opens (TopCat.of ℝ), (U : Set (TopCat.of ℝ)).Nonempty →
      Function.Injective (S.resN (le_top : U ≤ ⊤))) : Subsingleton (S.N ⊤) := by
  let a : C((⊤ : Opens (TopCat.of ℝ)), ℝ) :=
    ⟨fun x => max 0 (min 1 (show ℝ from x.1)), by fun_prop⟩
  have hid : ∀ U : Opens (TopCat.of ℝ), U ≤ (Opens.map (𝟙 (TopCat.of ℝ))).obj U := fun U x hx => hx
  have key : ∀ (U : Opens (TopCat.of ℝ)) (n : S.N ⊤),
      S.resN (le_top : U ≤ ⊤) (S.qN (hid ⊤) (c ⊤ a) n) =
        S.qN (hid U) (c U (restriction le_top a)) (S.resN le_top n) := fun U n => by
    rw [S.resN_smul (hid ⊤) le_top, ← hc le_top a]
    exact LinearMap.congr_fun (S.qN_res (hid U) le_top (c ⊤ a)) _
  have h0 : restriction (le_top : (⟨Set.Iio 0, isOpen_Iio⟩ : Opens (TopCat.of ℝ)) ≤ ⊤) a = 0 :=
    ContinuousMap.ext fun x => max_eq_left ((min_le_right _ _).trans x.2.le)
  have h1 : restriction (le_top : (⟨Set.Ioi 1, isOpen_Ioi⟩ : Opens (TopCat.of ℝ)) ≤ ⊤) a = 1 :=
    ContinuousMap.ext fun x =>
      (congrArg (max 0) (min_eq_left x.2.le)).trans (max_eq_right zero_le_one)
  have e0 : ∀ n, S.qN (hid ⊤) (c ⊤ a) n = 0 := fun n =>
    hN ⟨Set.Iio 0, isOpen_Iio⟩ ⟨-1, by norm_num⟩
      (by rw [key, h0, map_zero, map_zero, map_zero]; rfl)
  have e1 : ∀ n, S.qN (hid ⊤) (c ⊤ a) n = n := fun n =>
    hN ⟨Set.Ioi 1, isOpen_Ioi⟩ ⟨2, by norm_num⟩ (by rw [key, h1, map_one, map_one]; rfl)
  exact ⟨fun n n' => (e1 n).symm.trans ((e0 n).trans ((e0 n').symm.trans (e1 n')))⟩

end Continuous

end

end ClassicalLanglands.OperatorFamilyTests
