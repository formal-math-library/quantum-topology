import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.Double
import Canon.CategoryTheory.Monoidal.Fusion.GroupTheoretical
import Canon.CategoryTheory.Monoidal.Fusion.FusionCat
import Canon.CategoryTheory.Monoidal.Fusion.Gauging
import Canon.Algebra.QuadraticForm.MetricGroup
import Canon.Analysis.VonNeumannAlgebra.Subfactor.TensorCategory
import Canon.RingTheory.HopfAlgebra.Integral.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.Algebra.Group.Subgroup.Pointwise


universe w v₁ u₁ v₂ u₂ v₃ u v

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction BimoduleAction
  Functor.LaxLeftLinear Functor.LaxRightLinear Limits Filter Topology Pointwise

open scoped InnerProductSpace ComplexOrder

def Group.Isocategorical (k : Type u) [Field k] (G₁ G₂ : Type u) [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] : Prop :=
  ∃ (F : FDRep k G₁ ⥤ FDRep k G₂) (_ : F.Monoidal) (_ : F.Additive) (_ : F.Linear k),
    F.IsEquivalence

def Group.IsDirectlyIndecomposable (G : Type u) [Group G] : Prop :=
  ∀ H K : Subgroup G, H.Normal → K.Normal → H.IsComplement' K → H = ⊥ ∨ K = ⊥

noncomputable def PreMetricGroup.sqrtNegOne {k : Type v} [Field k] (i : k) (hi : i ^ 2 = -1) :
    PreMetricGroup.{0} kˣ where
  carrier := ZMod 2
  form := QuadraticMap.ofMul
    (fun n : ZMod 2 => Units.mk0 i (by
      rintro rfl
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_eq_neg,
        one_ne_zero] at hi) ^ (n.val ^ 2))
    (fun n => by rw [ZMod.neg_eq_self_mod_two]) (by
      set u : kˣ := Units.mk0 i (by
        rintro rfl
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_eq_neg,
          one_ne_zero] at hi)
      have h2 : ∀ n : ZMod 2, n = 0 ∨ n = 1 := by decide
      have hq : ∀ n : ZMod 2, u ^ (n.val ^ 2) = if n = 0 then 1 else u := by
        intro n; rcases h2 n with rfl | rfl
        · simp only [ZMod.val_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            pow_zero, ↓reduceIte]
        · simp only [show (1 : ZMod 2).val = 1 from rfl, one_pow, pow_one, one_ne_zero,
            ↓reduceIte]
      have hu4 : u * u * (u * u) = 1 := by
        ext; simp only [Units.val_mul, Units.val_one, u, Units.val_mk0]
        linear_combination (i ^ 2 - 1) * hi
      have e : (1 + 1 : ZMod 2) = 0 := by decide
      intro g₁ g₂ h
      simp only [hq]
      rcases h2 g₁ with rfl | rfl <;> rcases h2 g₂ with rfl | rfl <;> rcases h2 h with rfl | rfl <;>
        simp only [add_zero, zero_add, e, ↓reduceIte, one_ne_zero, one_div, mul_inv_rev, one_mul,
          mul_one, div_self']
      rw [← mul_inv, ← mul_inv, hu4, inv_one])

/-- The subgroup `L^g = L ∩ gLg⁻¹`. -/
def Subgroup.conjInter {G : Type u} [Group G] (L : Subgroup G) (g : G) : Subgroup G :=
  L ⊓ MulAut.conj g • L

/-- The function `ψ^g` on pairs of elements of `L^g = L ∩ gLg⁻¹`, by the formula in Example 9.7.4 of
Etingof–Gelaki–Nikshych–Ostrik, Tensor categories. It is a 2-cocycle if the 3-cocycle `ω` is the
coboundary of `ψ` on `L` in the usual sign, `ω(a,b,c) = ψ(b,c) ψ(a,bc) / (ψ(ab,c) ψ(a,b))`. The
cochain of a `TwistedGroupAlgebraObject` for `ω` has the inverse sign: for it the 2-cocycle on `L^g`
is the function `ψ^g` for `ω⁻¹`. -/
def Subgroup.twistedCocycle {k G : Type u} [Field k] [Group G] (ω : G × G × G → kˣ)
    (L : Subgroup G) (ψ : L × L → kˣ) (g : G) : L.conjInter g × L.conjInter g → kˣ :=
  fun p =>
    have hc : ∀ x : L.conjInter g, g⁻¹ * (x : G)⁻¹ * g ∈ L := fun x => by
      have hx := (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp x.2.2)
      simpa only [mul_assoc, MulAut.smul_def, MulAut.inv_apply, MulAut.conj_symm_apply,
        mul_inv_rev, inv_inv] using L.inv_mem hx
    ψ (⟨p.1, p.1.2.1⟩, ⟨p.2, p.2.2.1⟩) * ψ (⟨_, hc p.2⟩, ⟨_, hc p.1⟩) *
      (ω (p.1 * p.2 * g, g⁻¹ * (p.2 : G)⁻¹ * g, g⁻¹ * (p.1 : G)⁻¹ * g))⁻¹ * ω (p.1, p.2, g) *
        ω (p.1, p.2 * g, g⁻¹ * (p.2 : G)⁻¹ * g)

def TwistedGroupAlgebraObject.IsNondegenerate {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    (T : TwistedGroupAlgebraObject k (1 : G × G × G → kˣ)) : Prop :=
  ∀ I : Submodule k (T.H →₀ k), (∀ a, ∀ x ∈ I, T.mul a x ∈ I ∧ T.mul x a ∈ I) → I = ⊥ ∨ I = ⊤

def Group.IsOfCentralType (k L : Type u) [Field k] [IsAlgClosed k] [Group L] [Finite L] : Prop :=
  ∃ T : TwistedGroupAlgebraObject k (1 : L × L × L → kˣ), T.H = ⊤ ∧ T.IsNondegenerate

namespace HopfAlgebra

variable {R A : Type u} [CommRing R] [Ring A] [HopfAlgebra R A]

noncomputable def fourier (μ : Module.Dual R A) : A →ₗ[R] Module.Dual R A :=
  ((LinearMap.mul R A).compl₂ (antipode R)).compr₂ μ

noncomputable def dualFourier [Module.IsReflexive R A] (Λ : A) : Module.Dual R A →ₗ[R] A :=
  (Module.evalEquiv R A).symm.toLinearMap ∘ₗ
    ((((TensorProduct.mk R _ _).compr₂ (TensorProduct.dualDistrib R A A)).compr₂
      (LinearMap.applyₗ (Coalgebra.comul Λ))) ∘ₗ LinearMap.lcomp R R (antipode R)).flip

noncomputable def integralFourier {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (μ : leftIntegrals k H)
    (_hμr : ∀ x : H, secondLegs (Coalgebra.comul x) (μ : Module.Dual k H) =
      (μ : Module.Dual k H) x • (1 : H))
    (_hμ : (μ : Module.Dual k H) ≠ 0) : H →ₗ[k] Module.Dual k H :=
  fourier (μ : Module.Dual k H)

noncomputable def integralDualFourier [Module.IsReflexive R A]
    (Λ : ↥((Bialgebra.counitAlgHom R A).leftIntegrals ⊓
      (Bialgebra.counitAlgHom R A).rightIntegrals)) (_hΛ : (Λ : A) ≠ 0) :
    Module.Dual R A →ₗ[R] A :=
  dualFourier (Λ : A)

end HopfAlgebra
