import Canon.AlgebraicTopology.KTheory.AdamsOperations
import Canon.AlgebraicTopology.KTheory.AdamsOperations.Sanity
import Mathlib.Data.ZMod.Basic

noncomputable section

open CategoryTheory

namespace HT.Witnesses.AlgebraicTopology.KTheory.AdamsOperations

open _root_.KTheory _root_.KTheory.AdamsOperationsSanity

/-- The complex Adams operation `ψ^q` on `KU⁰(S²) = ℤ[ε]` (Hopf line class `H = 1 + ε`):
`a + b ε ↦ a + q b ε`, so `ψ^q H = 1 + q ε = H^q`. -/
def adamsOperationKuS2 (q : ℕ) : AdamsOperation kuS2 hopfLine q where
  hom := (Functor.const _).map
    (CommRingCat.ofHom (TrivSqZeroExt.map ((q : ℤ) • LinearMap.id)).toRingHom)
  app_line X L hL := by
    have hL' : L = 1 + DualNumber.eps := hL
    subst hL'
    show TrivSqZeroExt.map ((q : ℤ) • LinearMap.id) (1 + DualNumber.eps) =
      (1 + DualNumber.eps) ^ q
    rw [one_add_pow_of_mul_self_eq_zero _ DualNumber.eps_mul_eps]
    ext <;> simp

/-- The complex Adams operation `ψ²` on `KU⁰(S²) = ℤ[ε]`: `a + b ε ↦ a + 2 b ε`,
`ψ² H = 1 + 2ε = H²`, so `ψ² = 2` on `K̃U(S²) = ℤ ε`. -/
def adamsOperationTwoKuS2 : AdamsOperation kuS2 hopfLine 2 :=
  adamsOperationKuS2 2

/-- `ℤᵐᵒᵖ` acts on `ℤ/2` through `ℤ` (needed for the ring `ℤ ⊕ ℤ/2 · x`). -/
instance moduleIntMopZModTwo : Module ℤᵐᵒᵖ (ZMod 2) :=
  Module.compHom (ZMod 2) (RingEquiv.toOpposite ℤ).symm.toRingHom

instance isCentralScalarIntZModTwo : IsCentralScalar ℤ (ZMod 2) :=
  ⟨fun _ _ => rfl⟩

/-- `KO⁰(S¹) = ℤ ⊕ ℤ/2 · x`, `x = M - 1`, as the trivial square-zero extension. -/
abbrev KOS1Ring : Type := TrivSqZeroExt ℤ (ZMod 2)

/-- The Möbius class `M = 1 + x` in `KO⁰(S¹)`. -/
def mobius : KOS1Ring := 1 + TrivSqZeroExt.inr 1

/-- The constant functor at `KO⁰(S¹)` on the one-point category. -/
abbrev koS1 : (Discrete PUnit.{1})ᵒᵖ ⥤ CommRingCat.{0} :=
  (Functor.const _).obj (CommRingCat.of KOS1Ring)

/-- The constant functor at `KU⁰(S¹) = ℤ` on the one-point category. -/
abbrev kuS1 : (Discrete PUnit.{1})ᵒᵖ ⥤ CommRingCat.{0} :=
  (Functor.const _).obj (CommRingCat.of ℤ)

/-- Real line-bundle classes on `S¹`: the trivial bundle `1` and the Möbius bundle `M`. -/
def realLineS1 : ∀ X, Set (koS1.obj X) := fun _ => {1, mobius}

/-- Complex line-bundle classes on `S¹`: only the trivial bundle `1`. -/
def complexLineS1 : ∀ X, Set (kuS1.obj X) := fun _ => {1}

/-- Complexification `c : KO⁰(S¹) → KU⁰(S¹)`, the rank `a + b x ↦ a`. -/
def complexifyS1 : koS1 ⟶ kuS1 :=
  (Functor.const _).map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℤ ℤ (ZMod 2)).toRingHom)

/-- `M ^ q = 1 + q x` in `KO⁰(S¹)`. -/
theorem mobius_pow (q : ℕ) : mobius ^ q = 1 + TrivSqZeroExt.inr ((q : ℤ) • (1 : ZMod 2)) := by
  rw [mobius, one_add_pow_of_mul_self_eq_zero _ (TrivSqZeroExt.inr_mul_inr _ _ _)]
  ext <;> simp

/-- The real Adams operation `ψ^q` on `KO⁰(S¹)`, `a + b x ↦ a + q b x`, over the complex `ψ^q`
(the identity) on `KU⁰(S¹) = ℤ`, commuting with complexification. -/
def realAdamsOperationS1 (q : ℕ) :
    RealAdamsOperation koS1 kuS1 realLineS1 complexLineS1 complexifyS1 q where
  hom := (Functor.const _).map
    (CommRingCat.ofHom (TrivSqZeroExt.map ((q : ℤ) • LinearMap.id)).toRingHom)
  app_line X L hL := by
    rcases hL with rfl | rfl
    · simp
    · show TrivSqZeroExt.map ((q : ℤ) • LinearMap.id) mobius = mobius ^ q
      rw [mobius_pow, mobius]
      ext <;> simp
  complex := ⟨𝟙 _, fun X L hL => by
    have hL' : L = 1 := hL
    subst hL'
    simp⟩
  hom_comp := by
    ext X x
    simp [complexifyS1]

/-- The real Adams operation `ψ³` on `KO⁰(S¹)` (`ψ³ M = M³ = M`, `ψ³(M - 1) = 3(M - 1)`),
compatible with complexification to `KU⁰(S¹)`. -/
def realAdamsOperationThreeS1 :
    RealAdamsOperation koS1 kuS1 realLineS1 complexLineS1 complexifyS1 3 :=
  realAdamsOperationS1 3

end HT.Witnesses.AlgebraicTopology.KTheory.AdamsOperations

