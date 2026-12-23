/-
The braiding and the twist of the R-matrix of the restricted quantum group in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.CommutorUnique
import Canon.Bridge.Proofs.QuantumGroup.Modules
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.Tilting.Linkage.TwistMaximal
import Canon.Lemmas.Tilting.Ribbon.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule

/-!
# The braiding and the twist of the R-matrix in the two parts of the library

Let `C` be a Cartan datum of finite type with a symmetrizer `1`, `w` a reduced word of the
longest element, `D` the determinant of the Cartan matrix and `L` the denominator of the form.
At the parameter `s` of this library the parameter of the other part of the library is `s ^ (D / L)`, a root
of order `L` of `s ^ D`. On finite-dimensional modules of type one the braiding of this library
is the commutor of the R-matrix of the other one, and the twist is its inverse ribbon action.
The root vectors of the two product formulas are not compared: both braidings are natural,
satisfy the hexagon and agree on the highest weight vectors of Weyl modules, and both twists are
natural, balanced and agree on these vectors.

## Main statements

* `QuantumGroup.RestrictedUq.otherRep_tensor`
* `QuantumGroup.RestrictedUq.braiding_otherRep`
* `QuantumGroup.RestrictedUq.isRMatrixCommutor_iff_eq_braiding`
* `QuantumGroup.RestrictedUq.isInverseRibbonAction_iff_eq_twist`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct

namespace QuantumGroup

open Canon (LusztigSpecialisation FinDimModule)
open Canon.LusztigSpecialisation (rMatrixCommutor IsRMatrixCommutor IsInverseRibbonAction
  weylVector)

universe u

variable {I : Type}

/-- The weights of the root lattice agree in the two parts of the library. -/
theorem CartanDatum.rootHom_weightLattice_toOther [Fintype I] (C : CartanDatum I) (x : I →₀ ℤ) :
    C.toOther.weightLattice.rootHom x = C.toWeight x := by
  classical
  funext i
  rw [Canon.CartanDatum.weightLattice_rootHom_apply, coroot_rootLattice_toOther,
    simpleCoroot_eq_sum, toWeight_apply]

namespace RestrictedUq

variable {C : CartanDatum I} {k : Type u} [Field k] [CharZero k] [Algebra ℚ k]

/-- The representation of a tensor product of modules is the tensor product of the
representations. -/
theorem otherRep_tensor {ζ : kˣ} (X Y : FinDimModule k (LusztigSpecialisation C.toOther ζ)) :
    otherRep C ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation C.toOther ζ)) =
      Hopf.tensorRep (otherRep C ζ X) (otherRep C ζ Y) := by
  refine AlgHom.ext fun u => LinearMap.ext fun t => ?_
  show FinDimModule.tensorAction X Y (otherEquiv C k ζ u) t =
    Hopf.tensorRep (otherRep C ζ X) (otherRep C ζ Y) u t
  have h := AlgHom.congr_fun (comul_comp_otherEquiv C k ζ) u
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at h
  simp only [FinDimModule.tensorAction, Hopf.tensorRep, AlgHom.comp_apply, h]
  generalize Bialgebra.comulAlgHom k (RestrictedUq (RootDatum.rootLattice C) k ζ) u = c
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, LinearMap.add_apply, hc, hc']
  | tmul p q => rfl

/-- A morphism of modules is a homomorphism of the representations. -/
theorem isRepHom_otherRep {ζ : kˣ} {X Y : FinDimModule k (LusztigSpecialisation C.toOther ζ)}
    (f : X ⟶ Y) : Hopf.IsRepHom (otherRep C ζ X) (otherRep C ζ Y) f.hom.hom.hom := fun u =>
  LinearMap.ext fun x => FinDimModule.comm_apply f (otherEquiv C k ζ u) x

variable [Fintype I] [DecidableEq I] {s : kˣ} {w : List I}

omit [CharZero k] [Algebra ℚ k] in
variable (C s) in
/-- The parameter of the other part of the library is a root of the parameter of the quantum group. -/
theorem zpow_index_div_pow_weightDenominator (hC : C.IsFiniteType) (hd : ∃ i, C.d i = 1) :
    (s ^ (C.index / C.toOther.weightDenominator)) ^ C.toOther.weightDenominator =
      s ^ C.index := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, C.weightDenominator_mul_eq_index hC hd]

omit [DecidableEq I] in
/-- No weight of a Weyl module lies above its highest weight. -/
theorem eq_of_sub_mem_closure_weylModule (hC : C.IsFiniteType) {ζ : kˣ} (n : I → ℕ) (y : I → ℤ)
    (hy : weightSpace (otherRep C ζ (Canon.LusztigSpecialisation.WeylModule C.toOther ζ n)) y ≠ ⊥)
    (hle : y - (fun i => (n i : ℤ)) ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    y = fun i => (n i : ℤ) := by
  rw [weightSpace_otherRep] at hy
  obtain ⟨z, hz, hzy⟩ := (Canon.LusztigSpecialisation.isGreatestWeight_weylModule (ζ := ζ) (n := n)
    (C.isFiniteType_toOther hC)).2.2 y hy
  obtain ⟨β, hβ, hβy⟩ := C.mem_closure_range_simpleRoot_iff.1 hle
  rw [C.rootHom_weightLattice_toOther] at hzy
  obtain ⟨rfl, -⟩ := C.eq_zero_of_toWeight_add_eq_zero hC (γ := ⇑z) hβ hz
    (by rw [← hβy, hzy]; abel)
  rw [C.toWeight_zero, sub_eq_zero] at hβy
  exact hβy

/-- The value of the braiding on a highest weight vector of a Weyl module. -/
theorem braiding_weylVector_tmul (hd : ∃ i, C.d i = 1) (hw : C.IsLongestWord w) (n : I → ℕ)
    [FiniteDimensional k (Canon.LusztigSpecialisation.WeylModule C.toOther (s ^ C.index) n)]
    (Z : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index)))
    (hZ : Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) Z) {ν : I → ℤ} {z : Z}
    (hz : z ∈ Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index) Z ν) :
    braiding C s (otherRep C (s ^ C.index)
        (Canon.LusztigSpecialisation.WeylModule C.toOther (s ^ C.index) n))
      (otherRep C (s ^ C.index) Z) w (weylVector C.toOther (s ^ C.index) n ⊗ₜ[k] z) =
      (((s ^ (C.index / C.toOther.weightDenominator)) ^
          ((C.toOther.symmetriserGcd : ℤ) *
            C.toOther.weightExponent (fun i => (n i : ℤ)) ν) : kˣ) : k) •
        (z ⊗ₜ[k] weylVector C.toOther (s ^ C.index) n) := by
  have hC := hw.isFiniteType
  have hm : weylVector C.toOther (s ^ C.index) n ∈ weightSpace (otherRep C (s ^ C.index)
      (Canon.LusztigSpecialisation.WeylModule C.toOther (s ^ C.index) n)) fun i => (n i : ℤ) := by
    rw [weightSpace_otherRep]
    exact Canon.LusztigSpecialisation.weylVector_mem_weightSpace
  have hu : z ∈ weightSpace (otherRep C (s ^ C.index) Z) ν := by rwa [weightSpace_otherRep]
  have h := endTensorEnd_rMatrixAlong_apply_tmul_sub_mem_higherPart hC
    ((isTypeOne_otherRep C _ _).2 (Canon.LusztigSpecialisation.isTypeOne_weylModule C.toOther _ n))
    ((isTypeOne_otherRep C _ _).2 hZ) hw.1
    (fun r t _ _ hu' => braidConjugate_E_apply_mem_weightSpace w r t hu') hm hu
  rw [Tilting.higherPart_eq_bot_of_maximal hC Z (eq_of_sub_mem_closure_weylModule hC n),
    Submodule.mem_bot, sub_eq_zero] at h
  rw [braiding, LinearMap.comp_apply, rMatrix_eq_rMatrixAlong s _ _ hw, h, map_smul,
    ← C.weightExponent_mul_index_div hC hd, zpow_mul]
  rfl

/-- **The braiding of the R-matrix in the two parts of the library.** -/
theorem braiding_otherRep (hd : ∃ i, C.d i = 1) (hw : C.IsLongestWord w)
    (X Y : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index)))
    (hX : Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) X)
    (hY : Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) Y) :
    braiding C s (otherRep C (s ^ C.index) X) (otherRep C (s ^ C.index) Y) w =
      rMatrixCommutor w (s ^ (C.index / C.toOther.weightDenominator)) hX hY := by
  have hC := hw.isFiniteType
  have h1 : ∀ {Z : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index))},
      Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) Z →
        IsTypeOne (otherRep C (s ^ C.index) Z) := fun h => (isTypeOne_otherRep C _ _).2 h
  refine Canon.LusztigSpecialisation.eq_rMatrixCommutor_of_natural (C.isFiniteType_toOther hC)
    (C.isLongestWord_toOther hw) (zpow_index_div_pow_weightDenominator C s hC hd)
    (fun X Z _ _ => braiding C s (otherRep C (s ^ C.index) X) (otherRep C (s ^ C.index) Z) w)
    (fun X Z hX hZ a t => ?_) (fun X X' Z hX hX' hZ f t => ?_) (fun X Y Z hX hY hZ t => ?_)
    (fun n _ Z hZ ν z hz => braiding_weylVector_tmul hd hw n Z hZ hz) X Y hX hY
  · obtain ⟨u, rfl⟩ := (otherEquiv C k (s ^ C.index)).surjective a
    have h := LinearMap.congr_fun (isRepHom_braiding C s (h1 hX) (h1 hZ) hw u) t
    rw [← otherRep_tensor, ← otherRep_tensor] at h
    exact h
  · exact LinearMap.congr_fun (braiding_naturality C s (h1 hX) (h1 hZ) (h1 hX') (h1 hZ) w
      (isRepHom_otherRep f) (Hopf.IsRepHom.id (otherRep C (s ^ C.index) Z))) t
  · have h := LinearMap.congr_fun (braiding_tensorRep_left C s (h1 hX) (h1 hY) (h1 hZ) hw) t
    rw [← otherRep_tensor] at h
    exact (congrArg (TensorProduct.assoc k Z X Y).symm h).trans (by simp)

/-- The commutor of the R-matrix of the other part of the library is the braiding. -/
theorem isRMatrixCommutor_iff_eq_braiding (hd : ∃ i, C.d i = 1) (hw : C.IsLongestWord w)
    (X Y : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index)))
    (hX : Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) X)
    (hY : Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) Y)
    {c : X ⊗[k] Y →ₗ[k] Y ⊗[k] X} :
    IsRMatrixCommutor C.toOther (s ^ C.index) (s ^ (C.index / C.toOther.weightDenominator)) w
        X Y c ↔
      c = braiding C s (otherRep C (s ^ C.index) X) (otherRep C (s ^ C.index) Y) w := by
  have hC := hw.isFiniteType
  have hR := Canon.LusztigSpecialisation.isRMatrixCommutor_rMatrixCommutor hX hY
    (C.isFiniteType_toOther hC) (C.isLongestWord_toOther hw)
    (zpow_index_div_pow_weightDenominator C s hC hd)
  rw [braiding_otherRep hd hw X Y hX hY]
  refine ⟨fun ⟨R, hR', hc⟩ => ?_, fun h => h ▸ hR⟩
  obtain ⟨R₀, hR₀, hc₀⟩ := hR
  rw [hc, hc₀, Canon.LusztigSpecialisation.IsRMatrixAction.unique hR' hR₀]

omit [CharZero k] in
/-- The twist of a tensor product is the double braiding followed by the twists. -/
theorem twist_tensorRep {U V : Type u} [AddCommGroup U] [Module k U] [Module.Finite k U]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
    {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (hw : C.IsLongestWord w) :
    twist C s (Hopf.tensorRep ρ σ) w = TensorProduct.map (twist C s ρ w) (twist C s σ w) ∘ₗ
      braiding C s σ ρ w ∘ₗ braiding C s ρ σ w := by
  have : Fact C.IsFiniteType := ⟨hw.isFiniteType⟩
  let := braidedCategoryOfIsLongestWord C s (typeOne C (s ^ C.index)) (fun _ h => h) hw
  exact twist_tensorRep_of_braidedCategory C s (typeOne C (s ^ C.index)) w (fun _ _ => rfl)
    ⟨⟨U, ρ⟩, hρ⟩ ⟨⟨V, σ⟩, hσ⟩

omit [CharZero k] in
/-- The twist is a homomorphism of modules. -/
theorem isRepHom_twist {U : Type u} [AddCommGroup U] [Module k U] [Module.Finite k U]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
    (hρ : IsTypeOne ρ) (hw : C.IsLongestWord w) : Hopf.IsRepHom ρ ρ (twist C s ρ w) := by
  have : Fact C.IsFiniteType := ⟨hw.isFiniteType⟩
  let := braidedCategoryOfIsLongestWord C s (typeOne C (s ^ C.index)) (fun _ h => h) hw
  rw [← pivotalTwist_hom_app_hom_val C s (typeOne C (s ^ C.index)) w (fun _ => rfl) ⟨⟨U, ρ⟩, hρ⟩]
  exact ((TensorCat.pivotalTwist (typeOne C (s ^ C.index)).FullSubcategory
    CategoryTheory.PivotalCategoryB.pivotalIso
    CategoryTheory.PivotalCategoryB.pivotalIso_naturality).hom.app _).hom.2

/-- The exponent of the twist of a Weyl module in the two parts of the library. -/
theorem index_div_mul_weylTwistExponent (hC : C.IsFiniteType) (hd : ∃ i, C.d i = 1)
    (n : I → ℕ) :
    (C.index / C.toOther.weightDenominator) *
        Canon.LusztigSpecialisation.weylTwistExponent C.toOther n =
      C.scaledWeightForm (fun i => (n i : ℤ)) (fun i => (n i : ℤ)) +
        2 * C.scaledWeightForm (fun i => (n i : ℤ)) C.rho := by
  have hD := C.isFiniteType_toOther hC
  rw [Canon.LusztigSpecialisation.weylTwistExponent, ← hD.gcd_mul_weightExponent_rootHom,
    C.rootHom_weightLattice_toOther, C.twoRho_toOther hC, mul_add,
    C.weightExponent_mul_index_div hC hd, C.weightExponent_mul_index_div hC hd,
    hC.toWeight_twoRho, show (2 • C.rho : I → ℤ) = (2 : ℤ) • C.rho from (natCast_zsmul _ _).symm,
    C.scaledWeightForm_smul_right]

/-- The twist of the R-matrix is the balancing of the pivotal element in the other part of the library. -/
theorem twist_otherRep_eq_pivotalTwist (hd : ∃ i, C.d i = 1) (hw : C.IsLongestWord w) :
    letI := Canon.LusztigSpecialisation.rMatrixBraided (C.isFiniteType_toOther hw.isFiniteType)
      (C.isLongestWord_toOther hw) (zpow_index_div_pow_weightDenominator C s hw.isFiniteType hd)
      (Canon.LusztigSpecialisation.typeOneModules C.toOther (s ^ C.index)) (fun _ h => h)
    ∀ X : (Canon.LusztigSpecialisation.typeOneModules C.toOther (s ^ C.index)).FullSubcategory,
      twist C s (otherRep C (s ^ C.index) X.obj) w =
        Canon.LusztigSpecialisation.subMap (Canon.LusztigSpecialisation.pivotalTwist
          (Canon.LusztigSpecialisation.typeOneModules C.toOther (s ^ C.index))
          (C.isFiniteType_toOther hw.isFiniteType) X).hom := by
  have hC := hw.isFiniteType
  have hD := C.isFiniteType_toOther hC
  have hword := C.isLongestWord_toOther hw
  have hs := zpow_index_div_pow_weightDenominator C s hC hd
  let P := Canon.LusztigSpecialisation.typeOneModules C.toOther (s ^ C.index)
  let := Canon.LusztigSpecialisation.rMatrixBraided hD hword hs P (fun _ h => h)
  intro X
  have hone : ∀ Z : P.FullSubcategory, IsTypeOne (otherRep C (s ^ C.index) Z.obj) := fun Z =>
    (isTypeOne_otherRep C _ _).2 Z.property
  -- on Weyl modules, by the value on the highest weight vector
  have hweyl : ∀ n : I → ℕ,
      twist C s (otherRep C (s ^ C.index)
          (Canon.LusztigSpecialisation.weylTypeOneObject (s ^ C.index) hD n).obj) w =
        Canon.LusztigSpecialisation.subMap (Canon.LusztigSpecialisation.pivotalTwist P hD
          (Canon.LusztigSpecialisation.weylTypeOneObject (s ^ C.index) hD n)).hom := fun n =>
    LinearMap.ext fun x => by
    have := Canon.LusztigSpecialisation.finiteDimensional_weylModule (k := k)
      (ζ := s ^ C.index) (n := n) hD
    let W := Canon.LusztigSpecialisation.weylTypeOneObject (k := k) (s ^ C.index) hD n
    let v : W.obj := weylVector C.toOther (s ^ C.index) n
    have hv : v ∈ weightSpace (otherRep C (s ^ C.index) W.obj) fun i => (n i : ℤ) := by
      rw [weightSpace_otherRep]
      exact Canon.LusztigSpecialisation.weylVector_mem_weightSpace
    obtain ⟨a, rfl⟩ := Canon.LusztigSpecialisation.WeylModule.mk_surjective
      (D := C.toOther) (ζ := (s ^ C.index)) (n := n) x
    rw [Canon.LusztigSpecialisation.WeylModule.mk_eq_smul]
    show twist C s (otherRep C (s ^ C.index) W.obj) w (W.obj.action a v) =
      Canon.LusztigSpecialisation.subMap
        (Canon.LusztigSpecialisation.pivotalTwist P hD W).hom (W.obj.action a v)
    refine Eq.trans ?_ (FinDimModule.comm_apply
      (Canon.LusztigSpecialisation.pivotalTwist P hD W).hom.hom a v).symm
    rw [Canon.LusztigSpecialisation.pivotalTwist_of_highest P hD hword (fun _ h => h)
      (Canon.LusztigSpecialisation.isRMatrixCommutor_rMatrixBraided hD hword hs P (fun _ h => h))
      hs W (y := v) Canon.LusztigSpecialisation.weylVector_mem_weightSpace
      fun i r hr => Canon.LusztigSpecialisation.dividedE_smul_weylVector i hr]
    obtain ⟨u, rfl⟩ := (otherEquiv C k (s ^ C.index)).surjective a
    have hnat := isRepHom_twist (hone W) hw
    refine (LinearMap.congr_fun (hnat u) v).trans (congrArg (W.obj.action _) ?_)
    rw [← zpow_mul, index_div_mul_weylTwistExponent hC hd n]
    exact Tilting.twist_apply_of_maximal C s hC hw
      (M := ⟨W.obj, otherRep C (s ^ C.index) W.obj⟩) (hone W) hv
      (eq_of_sub_mem_closure_weylModule hC n)
  -- on all modules, generated by images of tensor products of two Weyl modules
  refine LinearMap.ext fun x => ?_
  induction (show x ∈ ⨆ μ, Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index)
      X.obj μ by
      rw [show ⨆ μ, Canon.LusztigSpecialisation.weightSpace C.toOther (s ^ C.index) X.obj μ = ⊤ from
        X.property]
      trivial)
    using Submodule.iSup_induction' with
  | zero => simp
  | add y y' _ _ h h' => simp only [map_add, h, h']
  | mem μ x hx =>
    obtain ⟨a, m, f, η, hf⟩ :=
      Canon.LusztigSpecialisation.exists_hom_of_weylTensor hD X.obj hx
    let A := Canon.LusztigSpecialisation.weylTypeOneObject (k := k) (s ^ C.index) hD a
    let B := Canon.LusztigSpecialisation.weylTypeOneObject (k := k) (s ^ C.index) hD m
    let F : A ⊗ B ⟶ X := ObjectProperty.homMk f
    let v : A.obj := weylVector C.toOther (s ^ C.index) a
    let η' : B.obj := η
    have hf' : Canon.LusztigSpecialisation.subMap F (v ⊗ₜ[k] η') = x := hf
    rw [← hf']
    refine (LinearMap.congr_fun (twist_naturality (hone (A ⊗ B)) (hone X) w
      (isRepHom_otherRep F.hom)) (v ⊗ₜ[k] η')).trans ?_
    refine Eq.trans (congrArg (Canon.LusztigSpecialisation.subMap F) ?_)
      (congrArg (fun g => Canon.LusztigSpecialisation.subMap g (v ⊗ₜ[k] η'))
        (Canon.LusztigSpecialisation.pivotalTwist_naturality P hD F)).symm
    have h₁ : twist C s (otherRep C (s ^ C.index) (A ⊗ B).obj) w (v ⊗ₜ[k] η') =
        TensorProduct.map (twist C s (otherRep C (s ^ C.index) A.obj) w)
            (twist C s (otherRep C (s ^ C.index) B.obj) w)
          (braiding C s (otherRep C (s ^ C.index) B.obj) (otherRep C (s ^ C.index) A.obj) w
            (braiding C s (otherRep C (s ^ C.index) A.obj) (otherRep C (s ^ C.index) B.obj) w
              (v ⊗ₜ[k] η'))) := by
      rw [show otherRep C (s ^ C.index) (A ⊗ B).obj =
        Hopf.tensorRep (otherRep C (s ^ C.index) A.obj) (otherRep C (s ^ C.index) B.obj) from
          otherRep_tensor A.obj B.obj,
        twist_tensorRep (hone A) (hone B) hw]
      rfl
    refine h₁.trans ?_
    rw [braiding_otherRep hd hw A.obj B.obj A.property B.property,
      braiding_otherRep hd hw B.obj A.obj B.property A.property,
      hweyl a, hweyl m,
      Canon.LusztigSpecialisation.pivotalTwist_tensor P hD A B]
    rfl

/-- The inverse ribbon action of the other part of the library is the twist. -/
theorem isInverseRibbonAction_iff_eq_twist (hd : ∃ i, C.d i = 1) (hw : C.IsLongestWord w)
    (X : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index)))
    (hX : Canon.LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) X)
    {θ : X →ₗ[k] X} :
    IsInverseRibbonAction C.toOther (s ^ C.index) (s ^ (C.index / C.toOther.weightDenominator)) w
        X θ ↔
      θ = twist C s (otherRep C (s ^ C.index) X) w := by
  have hC := hw.isFiniteType
  have hD := C.isFiniteType_toOther hC
  have hword := C.isLongestWord_toOther hw
  have hs := zpow_index_div_pow_weightDenominator C s hC hd
  let := Canon.LusztigSpecialisation.rMatrixBraided hD hword hs
    (Canon.LusztigSpecialisation.typeOneModules C.toOther (s ^ C.index)) (fun _ h => h)
  have h := Canon.LusztigSpecialisation.isInverseRibbonAction_pivotalTwist
    (Canon.LusztigSpecialisation.typeOneModules C.toOther (s ^ C.index)) hD hword (fun _ h => h)
    (Canon.LusztigSpecialisation.isRMatrixCommutor_rMatrixBraided hD hword hs
      (Canon.LusztigSpecialisation.typeOneModules C.toOther (s ^ C.index)) (fun _ h => h))
    hs (⟨X, hX⟩ :
      (Canon.LusztigSpecialisation.typeOneModules C.toOther (s ^ C.index)).FullSubcategory)
  have e := twist_otherRep_eq_pivotalTwist hd hw
    (⟨X, hX⟩ : (Canon.LusztigSpecialisation.typeOneModules C.toOther
      (s ^ C.index)).FullSubcategory)
  refine ⟨fun hθ => (hθ.unique h).trans e.symm, ?_⟩
  rintro rfl
  exact e ▸ h

end RestrictedUq

end QuantumGroup

end
