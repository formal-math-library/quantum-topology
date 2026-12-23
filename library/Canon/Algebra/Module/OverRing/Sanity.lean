import Canon.Algebra.Module.OverRing
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Tests for modules over a commutative ring

The four laws of the definition give a module and hold in every module. Examples built from the
laws: the Gaussian integers acting on `ℤ × ℤ` by rotation and dilation, a ring acting on itself,
on its ideals and on pairs. Non-examples: a scalar multiplication that kills everything, and the
abelian groups `ℤ/2` and `ℤ`, which carry no module structure over `ℚ` and over `ℤ/2`. First
properties: `0 • α = 0`, `c • 0 = 0`, `(-c) • α = -(c • α)`, and uniqueness over `ℤ`.
-/

namespace RingModule

section Laws

variable {R M : Type*} [CommRing R] [AddCommGroup M]

/-- The scalar multiplication map `μ : R → M → M` of a module structure. -/
def μ (m : RingModule R M) (c : R) (α : M) : M :=
  c • α

/-- A map `μ₀ : R → M → M` satisfying the four laws (i)–(iv) makes the abelian group `M` an
`R`-module. -/
@[reducible]
def ofLaws (μ₀ : R → M → M) (mul_μ : ∀ c d α, μ₀ c (μ₀ d α) = μ₀ (c * d) α)
    (add_μ : ∀ c d α, μ₀ (c + d) α = μ₀ c α + μ₀ d α)
    (μ_add : ∀ c α β, μ₀ c (α + β) = μ₀ c α + μ₀ c β) (one_μ : ∀ α, μ₀ 1 α = α) :
    RingModule R M :=
  letI : SMul R M := ⟨μ₀⟩
  Module.ofMinimalAxioms μ_add add_μ (fun c d α => (mul_μ c d α).symm) one_μ

/-- The scalar multiplication of `ofLaws μ₀` is `μ₀`. -/
theorem μ_ofLaws (μ₀ : R → M → M) (mul_μ : ∀ c d α, μ₀ c (μ₀ d α) = μ₀ (c * d) α)
    (add_μ : ∀ c d α, μ₀ (c + d) α = μ₀ c α + μ₀ d α)
    (μ_add : ∀ c α β, μ₀ c (α + β) = μ₀ c α + μ₀ c β) (one_μ : ∀ α, μ₀ 1 α = α) :
    (ofLaws μ₀ mul_μ add_μ μ_add one_μ).μ = μ₀ :=
  rfl

/-- Every module structure satisfies the four laws (i)–(iv). -/
theorem laws (m : RingModule R M) :
    (∀ c d α, m.μ c (m.μ d α) = m.μ (c * d) α) ∧ (∀ c d α, m.μ (c + d) α = m.μ c α + m.μ d α) ∧
      (∀ c α β, m.μ c (α + β) = m.μ c α + m.μ c β) ∧ ∀ α, m.μ 1 α = α :=
  ⟨fun c d α => smul_smul c d α, add_smul, smul_add, one_smul R⟩

/-- A module structure is determined by its scalar multiplication, so `RingModule R M` is the
set of maps `R → M → M` that satisfy the four laws. -/
theorem ext_μ (m₁ m₂ : RingModule R M) (h : m₁.μ = m₂.μ) : m₁ = m₂ :=
  Module.ext' m₁ m₂ fun c α => congrFun (congrFun h c) α

/-- In a module `0 • α = 0`, `c • 0 = 0`, `(-c) • α = -(c • α)` and `c • (-α) = -(c • α)`. -/
theorem μ_zero_neg (m : RingModule R M) (c : R) (α : M) :
    m.μ 0 α = 0 ∧ m.μ c 0 = 0 ∧ m.μ (-c) α = -m.μ c α ∧ m.μ c (-α) = -m.μ c α :=
  ⟨zero_smul R α, smul_zero c, neg_smul c α, smul_neg c α⟩

/-- Scalar multiplication by the image of an integer is repeated addition. -/
theorem μ_intCast (m : RingModule R M) (n : ℤ) (α : M) : m.μ (n : R) α = n • α :=
  Int.cast_smul_eq_zsmul R n α

end Laws

section Examples

/-- The Gaussian integers act on `ℤ × ℤ`: `(a + b i) • (x, y) = (a x - b y, b x + a y)`. -/
def gaussSMul (z : GaussianInt) (v : ℤ × ℤ) : ℤ × ℤ :=
  (z.re * v.1 - z.im * v.2, z.im * v.1 + z.re * v.2)

/-- The action of the Gaussian integers on `ℤ × ℤ` is a module structure. -/
@[reducible]
def gaussModule : RingModule GaussianInt (ℤ × ℤ) :=
  ofLaws gaussSMul
    (fun c d α => by
      ext <;> simp only [gaussSMul, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring)
    (fun c d α => by
      ext <;> simp only [gaussSMul, Zsqrtd.re_add, Zsqrtd.im_add, Prod.fst_add, Prod.snd_add] <;>
        ring)
    (fun c α β => by
      ext <;> simp only [gaussSMul, Prod.fst_add, Prod.snd_add] <;> ring)
    (fun α => by
      ext <;> simp [gaussSMul])

/-- In this module `i • (1, 0) = (0, 1)` and `i • (0, 1) = (-1, 0)`: the unit `i` acts as a
quarter turn, so `i • i • v = -v`. -/
theorem gaussModule_μ_I :
    gaussModule.μ ⟨0, 1⟩ (1, 0) = (0, 1) ∧ gaussModule.μ ⟨0, 1⟩ (0, 1) = (-1, 0) ∧
      ∀ v : ℤ × ℤ, gaussModule.μ ⟨0, 1⟩ (gaussModule.μ ⟨0, 1⟩ v) = -v := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · show gaussSMul _ _ = _
    ext <;> simp [gaussSMul]
  · show gaussSMul _ _ = _
    ext <;> simp [gaussSMul]
  · show gaussSMul _ (gaussSMul _ v) = _
    ext <;> simp [gaussSMul]

/-- A value: `(2 + 3 i) • (1, 1) = (-1, 5)`. -/
theorem gaussModule_μ_value : gaussModule.μ ⟨2, 3⟩ (1, 1) = (-1, 5) := by
  show gaussSMul _ _ = _
  ext <;> simp [gaussSMul]

/-- A commutative ring is a module over itself by multiplication. -/
@[reducible]
def self (R : Type*) [CommRing R] : RingModule R R :=
  ofLaws (fun c α => c * α) (fun c d α => (mul_assoc c d α).symm) (fun c d α => add_mul c d α)
    (fun c α β => mul_add c α β) one_mul

/-- Pairs form a module, with scalars acting on both entries. -/
@[reducible]
def pair (R : Type*) [CommRing R] : RingModule R (R × R) :=
  ofLaws (fun c α => (c * α.1, c * α.2))
    (fun c d α => by ext <;> exact (mul_assoc c d _).symm)
    (fun c d α => by ext <;> exact add_mul c d _)
    (fun c α β => by ext <;> exact mul_add c _ _) (fun α => by ext <;> exact one_mul _)

/-- An ideal is a module over the ring, by multiplication. -/
@[reducible]
def ideal {R : Type*} [CommRing R] (I : Ideal R) : RingModule R I :=
  ofLaws (fun c α => ⟨c * α, I.mul_mem_left c α.2⟩)
    (fun c d α => Subtype.ext (mul_assoc c d α).symm)
    (fun c d α => Subtype.ext (add_mul c d α)) (fun c α β => Subtype.ext (mul_add c α β))
    fun α => Subtype.ext (one_mul (α : R))

/-- The ring as a module over itself, pairs and ideals are Mathlib's instances. -/
theorem self_pair_ideal_eq {R : Type*} [CommRing R] (I : Ideal R) :
    self R = Semiring.toModule ∧ pair R = Prod.instModule ∧ ideal I = I.module :=
  ⟨ext_μ _ _ rfl, ext_μ _ _ rfl, ext_μ _ _ rfl⟩

/-- Over `ℤ` an abelian group has exactly one module structure. -/
theorem int_eq (M : Type*) [AddCommGroup M] (m₁ m₂ : RingModule ℤ M) : m₁ = m₂ :=
  ext_μ m₁ m₂ (funext fun c => funext fun α =>
    (m₁.μ_intCast c α).trans (m₂.μ_intCast c α).symm)

end Examples

section NonExamples

/-- The map `μ₀ c α = 0` on `ℤ` satisfies laws (i)–(iii) and fails law (iv). -/
theorem zero_map_laws :
    (∀ c d α : ℤ, (fun _ _ => 0 : ℤ → ℤ → ℤ) c ((fun _ _ => 0 : ℤ → ℤ → ℤ) d α) =
        (fun _ _ => 0 : ℤ → ℤ → ℤ) (c * d) α) ∧
      (∀ c d α : ℤ, (fun _ _ => 0 : ℤ → ℤ → ℤ) (c + d) α =
        (fun _ _ => 0 : ℤ → ℤ → ℤ) c α + (fun _ _ => 0 : ℤ → ℤ → ℤ) d α) ∧
      (∀ c α β : ℤ, (fun _ _ => 0 : ℤ → ℤ → ℤ) c (α + β) =
        (fun _ _ => 0 : ℤ → ℤ → ℤ) c α + (fun _ _ => 0 : ℤ → ℤ → ℤ) c β) ∧
      ¬∀ α : ℤ, (fun _ _ => 0 : ℤ → ℤ → ℤ) 1 α = α :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun h => absurd (h 1) (by decide)⟩

/-- No module structure on `ℤ` has `μ c α = 0`. -/
theorem μ_ne_zero_map (m : RingModule ℤ ℤ) : m.μ ≠ fun _ _ => 0 := fun h =>
  absurd (((m.laws.2.2.2 1).symm.trans (congrFun (congrFun h 1) 1)) : (1 : ℤ) = 0) (by decide)

/-- The group `ℤ/2` is not a module over `ℚ`: otherwise `1 = 2⁻¹ • 1 + 2⁻¹ • 1 = 0`. -/
theorem isEmpty_rat_zmod_two : IsEmpty (RingModule ℚ (ZMod 2)) :=
  ⟨fun m => by
    have h : (1 : ZMod 2) = (2⁻¹ : ℚ) • (1 : ZMod 2) + (2⁻¹ : ℚ) • (1 : ZMod 2) := by
      rw [← add_smul]
      norm_num
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [h2] at h
    exact absurd h (by decide)⟩

/-- The group `ℤ` is not a module over `ℤ/2`: otherwise `2 = (1 + 1) • 1 = 0`. -/
theorem isEmpty_zmod_two_int : IsEmpty (RingModule (ZMod 2) ℤ) :=
  ⟨fun m => by
    have h : (1 : ℤ) + 1 = ((1 : ZMod 2) + 1) • (1 : ℤ) := by rw [add_smul, one_smul]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, zero_smul] at h
    exact absurd h (by decide)⟩

end NonExamples

end RingModule
