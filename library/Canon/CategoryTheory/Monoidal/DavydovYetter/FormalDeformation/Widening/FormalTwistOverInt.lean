import Canon.CategoryTheory.Monoidal.DavydovYetter.FormalDeformation
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.Basic

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory Finset

namespace CategoryTheory.FormalTwistWidening

/-- No field `k` makes the category of abelian groups `k`-linear. On the endomorphisms of `ℤ`,
either `2 = 0` in `k`, and then twice the identity would vanish, or `2` is invertible in `k`,
and then the identity would be twice an endomorphism, so that `1` would be even. -/
theorem isEmpty_linear_moduleCat_int (k : Type w) [Field k] :
    IsEmpty (Linear k (ModuleCat.{0} ℤ)) := by
  refine ⟨fun L => ?_⟩
  let _ := L
  have ev : ∀ (n : ℤ) (f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ),
      ModuleCat.Hom.hom (n • f) (1 : ℤ) = n * ModuleCat.Hom.hom f (1 : ℤ) := fun _ _ => rfl
  have ev1 : ModuleCat.Hom.hom (𝟙 (ModuleCat.of ℤ ℤ)) (1 : ℤ) = 1 := rfl
  by_cases h2 : (2 : k) = 0
  · have h : (2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ) = 0 := by
      rw [← Int.cast_smul_eq_zsmul k, Int.cast_ofNat, h2, zero_smul]
    have e : ModuleCat.Hom.hom ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) (1 : ℤ) =
        ModuleCat.Hom.hom (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) (1 : ℤ) := by
      rw [h]
    rw [ev, ev1] at e
    change (2 : ℤ) * 1 = 0 at e
    omega
  · have h : (2 : ℤ) • ((2 : k)⁻¹ • 𝟙 (ModuleCat.of ℤ ℤ)) = 𝟙 (ModuleCat.of ℤ ℤ) := by
      rw [← Int.cast_smul_eq_zsmul k, Int.cast_ofNat, smul_smul, mul_inv_cancel₀ h2, one_smul]
    have e := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ =>
      ModuleCat.Hom.hom f (1 : ℤ)) h
    simp only [ev, ev1] at e
    omega

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- The identity twist `g_h = 1`: constant term the identity, higher terms zero. -/
def idTwist : FormalTwist C where
  g
    | 0, X, Y => 𝟙 (X ⊗ Y)
    | _ + 1, _, _ => 0
  g_zero _ _ := rfl
  naturality n := by
    cases n with
    | zero => intros; simp
    | succ n => intros; simp

/-- The constant term of the identity twist is the identity. -/
@[simp] theorem idTwist_g_zero (X Y : C) : (idTwist C).g 0 X Y = 𝟙 (X ⊗ Y) := rfl

/-- The higher terms of the identity twist vanish. -/
@[simp] theorem idTwist_g_succ (n : ℕ) (X Y : C) : (idTwist C).g (n + 1) X Y = 0 := rfl

variable [MonoidalPreadditive C]

/-- The identity twist is a gauge from the constant series to itself. -/
theorem idTwist_isGaugeFrom_constant :
    (idTwist C).IsGaugeFrom (FormalAssociator.constant C) (FormalAssociator.constant C) := by
  intro n X Y Z
  cases n with
  | zero => simp
  | succ n =>
    refine (sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_).trans
      (sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_).symm
    all_goals
      obtain ⟨i, j⟩ := p
      obtain ⟨l, m⟩ := q
      rw [mem_antidiagonal] at hp hq
      dsimp only at hp hq ⊢
      rcases i with _ | i <;> rcases l with _ | l <;> rcases m with _ | m <;>
        first | omega | simp

/-- The declarations at the probe: on the category of abelian groups the identity twist is a
gauge from the constant series to itself, so the constant series is trivial; and that category
is linear over no field, so it is no multifusion category over any field. -/
theorem idTwist_isGaugeFrom_and_isEmpty_linear :
    (idTwist (ModuleCat.{0} ℤ)).IsGaugeFrom (FormalAssociator.constant (ModuleCat.{0} ℤ))
        (FormalAssociator.constant (ModuleCat.{0} ℤ)) ∧
      (FormalAssociator.constant (ModuleCat.{0} ℤ)).IsTrivial ∧
      ∀ (k : Type w) [Field k], IsEmpty (Linear k (ModuleCat.{0} ℤ)) :=
  ⟨idTwist_isGaugeFrom_constant _, ⟨idTwist _, idTwist_isGaugeFrom_constant _⟩,
    fun k _ => isEmpty_linear_moduleCat_int k⟩

/-- The identity twist on the category of abelian groups, evaluated at `ℤ, ℤ`: its constant
term is the identity of `ℤ ⊗ ℤ`, its first-order term is zero. -/
theorem idTwist_moduleCat_int_g :
    (idTwist (ModuleCat.{0} ℤ)).g 0 (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) =
      𝟙 (ModuleCat.of ℤ ℤ ⊗ ModuleCat.of ℤ ℤ) ∧
    (idTwist (ModuleCat.{0} ℤ)).g 1 (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) = 0 :=
  ⟨rfl, rfl⟩

end CategoryTheory.FormalTwistWidening
