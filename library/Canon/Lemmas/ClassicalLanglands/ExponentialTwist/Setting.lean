import Canon.ClassicalLanglands.DModule.OperatorFamily
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.LocalExponential
import Mathlib.Topology.NoetherianSpace

/-!
# The bracket of operators along a map with a function

The differential operators `f⁻¹M → N` have a bracket with every global section of the algebra on
the target. It lowers the order, so on a noetherian space it is locally nilpotent.

## Main definitions

* `ClassicalLanglands.OperatorSetting.bracket`: the bracket `φ ↦ φ a - a φ`.

## Main results

* `ClassicalLanglands.OperatorSetting.exists_bracket_pow_eq_zero`.
-/

universe u

noncomputable section

open DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

/-- Bounds near the points of an open of a noetherian space may be chosen uniformly. -/
theorem exists_uniform_nhds {T : Type*} [TopologicalSpace T] [NoetherianSpace T] (U : Opens T)
    {B : ℕ → Opens T → Prop} (hB : ∀ {m n W}, m ≤ n → B m W → B n W)
    (h : ∀ x ∈ U, ∃ W : Opens T, x ∈ W ∧ ∃ n, B n W) :
    ∃ n, ∀ x ∈ U, ∃ W : Opens T, x ∈ W ∧ B n W := by
  choose W hW n hn using fun x : U => h x x.2
  obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact (U : Set T)).elim_finite_subcover
    (fun x => (W x : Set T)) (fun x => (W x).isOpen) fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hW _⟩
  refine ⟨t.sup n, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact ⟨W y, hxy, hB (Finset.le_sup hy) (hn y)⟩

namespace IsOrderLE

variable {k A M N : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] {qM : A →ₐ[k] Module.End k M} {qN : A →ₐ[k] Module.End k N}

/-- Commutators with a scalar kill an operator of finite order. -/
theorem iterate_commutator (a : A) {n : ℕ} {φ : M →ₗ[k] N} (h : IsOrderLE qM qN n φ) :
    (fun ψ : M →ₗ[k] N => ψ ∘ₗ qM a - qN a ∘ₗ ψ)^[n + 1] φ = 0 := by
  induction n generalizing φ with
  | zero => exact LinearMap.ext fun m => sub_eq_zero.2 (isOrderLE_zero_iff.1 h a m)
  | succ n ih => exact ih (isOrderLE_succ_iff.1 h a)

theorem smul (c : k) {n : ℕ} {φ : M →ₗ[k] N} (hφ : IsOrderLE qM qN n φ) :
    IsOrderLE qM qN n (c • φ) :=
  letI := Module.compHom M qM.toRingHom
  letI := Module.compHom N qN.toRingHom
  haveI : IsScalarTower k A M := ⟨fun c a x => LinearMap.congr_fun (map_smul qM c a) x⟩
  haveI : IsScalarTower k A N := ⟨fun c a x => LinearMap.congr_fun (map_smul qN c a) x⟩
  IsDifferentialOperatorLE.smul c hφ

end IsOrderLE

namespace OperatorSetting

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {k : Type u} [CommRing k] (S : OperatorSetting f k)

/-- The operators are closed under the constants. -/
def operatorsSubmodule (U : Opens X) : Submodule k (S.Family U) where
  __ := S.operators U
  smul_mem' c φ hφ := ⟨fun p q hV hU m => (map_smul (S.resN hU) c _).trans
    (congrArg (c • ·) (hφ.1 p q hV hU m)), fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := hφ.2 x hx
      exact ⟨W, hW, n, fun p hp => (hn p hp).smul c⟩⟩

/-- The constants act on the operators. -/
@[implicit_reducible]
def operatorsModule (U : Opens X) : Module k (S.operators U) :=
  inferInstanceAs (Module k (S.operatorsSubmodule U))

attribute [local instance] operatorsModule

/-- The bracket `φ ↦ φ a - a φ` of operators with a global section of the algebra. -/
def bracket (a : S.A ⊤) (U : Opens X) : Module.End k (S.operators U) where
  toFun φ := ⟨fun p => φ.1 p ∘ₗ S.qM p.1.1 (S.resA le_top a) -
      S.qN p.2.2 (S.resA le_top a) ∘ₗ φ.1 p, fun p q hV hU m => by
        rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, φ.2.1 p q hV hU,
          S.resM_smul, S.resA_res, S.resN_smul, φ.2.1 p q hV hU, ← S.resA_res le_top hV,
          ← S.qN_res q.2.2 hV], fun x hx => by
        obtain ⟨W, hW, n, hn⟩ := φ.2.2 x hx
        exact ⟨W, hW, n, fun p hp => isOrderLE_succ_iff.1 (hn p hp).succ _⟩⟩
  map_add' φ ψ := Subtype.ext (funext fun p => by
    change (φ.1 p + ψ.1 p) ∘ₗ _ - _ ∘ₗ (φ.1 p + ψ.1 p) =
      (φ.1 p ∘ₗ _ - _ ∘ₗ φ.1 p) + (ψ.1 p ∘ₗ _ - _ ∘ₗ ψ.1 p)
    rw [LinearMap.add_comp, LinearMap.comp_add]
    abel)
  map_smul' c φ := Subtype.ext (funext fun p => by
    change (c • φ.1 p) ∘ₗ _ - _ ∘ₗ (c • φ.1 p) = c • (φ.1 p ∘ₗ _ - _ ∘ₗ φ.1 p)
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_sub])

theorem bracket_apply_apply (a : S.A ⊤) {U : Opens X} (φ : S.operators U) (p : OperatorIndex f U) :
    (S.bracket a U φ).1 p = φ.1 p ∘ₗ S.qM p.1.1 (S.resA le_top a) -
      S.qN p.2.2 (S.resA le_top a) ∘ₗ φ.1 p :=
  rfl

theorem bracket_pow_apply (a : S.A ⊤) {U : Opens X} (φ : S.operators U) (n : ℕ)
    (p : OperatorIndex f U) : ((S.bracket a U ^ n) φ).1 p =
      (fun ψ : S.M p.1.1 →ₗ[k] S.N p.1.2 => ψ ∘ₗ S.qM p.1.1 (S.resA le_top a) -
        S.qN p.2.2 (S.resA le_top a) ∘ₗ ψ)^[n] (φ.1 p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, bracket_apply_apply, ih, Function.iterate_succ_apply']

/-- **On a noetherian space the bracket is locally nilpotent**, if sections that agree near every
point are equal. -/
theorem exists_bracket_pow_eq_zero [NoetherianSpace X] (hN : ∀ {U : Opens X} {n : S.N U},
      (∀ x ∈ U, ∃ (W : Opens X) (h : W ≤ U), x ∈ W ∧ S.resN h n = 0) → n = 0)
    (a : S.A ⊤) {U : Opens X} (φ : S.operators U) : ∃ n, (S.bracket a U ^ n) φ = 0 := by
  obtain ⟨n, hn⟩ := exists_uniform_nhds U (B := fun n W => ∀ p : OperatorIndex f U,
      p.1.2 ≤ W → IsOrderLE (S.qM p.1.1) (S.qN p.2.2) n (φ.1 p))
    (fun hmn h p hp => (h p hp).mono hmn) φ.2.2
  refine ⟨n + 1, operators_ext fun p m => hN fun x hx => ?_⟩
  obtain ⟨W, hxW, hW⟩ := hn x (p.2.1 hx)
  let q : OperatorIndex f U :=
    ⟨⟨p.1.1, p.1.2 ⊓ W⟩, inf_le_left.trans p.2.1, inf_le_left.trans p.2.2⟩
  refine ⟨p.1.2 ⊓ W, inf_le_left, ⟨hx, hxW⟩, ?_⟩
  rw [((S.bracket a U ^ (n + 1)) φ).2.1 p q le_rfl inf_le_left, bracket_pow_apply,
    (hW q inf_le_right).iterate_commutator, LinearMap.zero_apply]

end OperatorSetting

end ClassicalLanglands

end
