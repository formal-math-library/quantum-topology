import Canon.Algebra.Vertex.Super.Enveloping
import Canon.Lemmas.LieSuper.Enveloping
import Canon.LieSuper.EnvelopingSuperalgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Tests for the enveloping algebra of a Lie superalgebra

The universal property, the super-commutation rule, the identification with the two other
enveloping algebras of the library, and the smallest Lie superalgebra with a nonzero bracket:
an odd `v` and an even central `c` with `[v, v] = 2c`, where `v² = c ≠ 0` in `U(g)`.
-/

noncomputable section

namespace SuperEnvelopingSanity

open DirectSum LieSuperalgebra LieSuperalgebra.UniversalEnvelopingAlgebra

section General

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [Decomposition 𝓛] (g : LieSuperalgebra 𝓛)

/-- The supercommutator of two homogeneous elements of `g` in `U(g)` is their bracket. -/
theorem ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ 𝓛 i) (hy : y ∈ 𝓛 j) :
    ι g x * ι g y - (-1 : k) ^ (i.val * j.val) • (ι g y * ι g x) = ι g (g.bracket x y) := by
  have h := RingQuot.mkAlgHom_rel k (EnvelopingRel.lie_compat (g := g) i j x y hx hy)
  simp only [map_mul, map_add, map_smul] at h
  simp only [ι, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
  rw [h, add_sub_cancel_left]

/-- A linear map of `g` into an algebra extends to an algebra map on `U(g)`, uniquely, exactly
when it carries the bracket to the supercommutator of homogeneous elements. -/
theorem existsUnique_lift_iff {A : Type*} [Ring A] [Algebra k A] (f : L →ₗ[k] A) :
    (∃! F : g.UniversalEnvelopingAlgebra →ₐ[k] A, ∀ x, F (ι g x) = f x) ↔
      ∀ (i j : ZMod 2) (x y : L), x ∈ 𝓛 i → y ∈ 𝓛 j →
        f x * f y - (-1 : k) ^ (i.val * j.val) • (f y * f x) = f (g.bracket x y) := by
  constructor
  · rintro ⟨F, hF, -⟩ i j x y hx hy
    rw [← hF (g.bracket x y), ← ι_mul_ι g hx hy, map_sub, map_smul, map_mul, map_mul, hF, hF]
  · intro hf
    refine ⟨RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k f, ?_⟩, fun x => ?_, fun F hF => ?_⟩
    · rintro _ _ ⟨i, j, x, y, hx, hy⟩
      simp only [map_mul, map_add, map_smul, TensorAlgebra.lift_ι_apply]
      rw [← hf i j x y hx hy, add_sub_cancel]
    · change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k x)) = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]
    · refine RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext fun x => ?_))
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]
      exact hF x

end General

section Twins

variable {k L : Type} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [Decomposition 𝓛] (g : LieSuperalgebra 𝓛)

/-- `U(g)` is the algebra `LieSuper.UniversalEnveloping h` of a Lie superalgebra `h` with the
same parts and bracket, and the algebra of the superalgebra `LieSuper.EnvelopingSuperalgebra h`,
compatibly with the maps from `g`. -/
theorem exists_algEquiv_twins (h : LieSuperalgebraB k L) (hp : h.part = 𝓛)
    (hb : h.bracket = g.bracket) :
    (∃ e : g.UniversalEnvelopingAlgebra ≃ₐ[k] LieSuper.UniversalEnveloping h,
        ∀ x, e (ι g x) = LieSuper.UniversalEnveloping.ι h x) ∧
      ∃ e : g.UniversalEnvelopingAlgebra ≃ₐ[k] LieSuper.EnvelopingSuperalgebra.Carrier h,
        ∀ x, e (ι g x) = LieSuper.EnvelopingSuperalgebra.ι h x := by
  subst hp
  have hg : ∀ (i j : ZMod 2) (x y : L), x ∈ h.part i → y ∈ h.part j →
      ι g x * ι g y = (-1 : k) ^ (i.val * j.val) • (ι g y * ι g x) + ι g (h.bracket x y) := by
    intro i j x y hx hy
    rw [hb, ← ι_mul_ι g hx hy, add_sub_cancel]
  have ext_g {A : Type} [Ring A] [Algebra k A] {F G : g.UniversalEnvelopingAlgebra →ₐ[k] A}
      (hFG : ∀ x, F (ι g x) = G (ι g x)) : F = G :=
    RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext hFG))
  constructor
  · have hh : ∀ (i j : ZMod 2) (x y : L), x ∈ h.part i → y ∈ h.part j →
        LieSuper.UniversalEnveloping.ι h x * LieSuper.UniversalEnveloping.ι h y -
          (-1 : k) ^ (i.val * j.val) • (LieSuper.UniversalEnveloping.ι h y *
            LieSuper.UniversalEnveloping.ι h x) =
          LieSuper.UniversalEnveloping.ι h (g.bracket x y) := by
      intro i j x y hx hy
      rw [LieSuper.UniversalEnveloping.ι_mul_ι hx hy, add_sub_cancel_left, hb]
    obtain ⟨F, hF, -⟩ := (existsUnique_lift_iff g (LieSuper.UniversalEnveloping.ι h)).2 hh
    refine ⟨AlgEquiv.ofAlgHom F (LieSuper.UniversalEnveloping.lift (ι g) hg) ?_ ?_, hF⟩
    · refine LieSuper.UniversalEnveloping.hom_ext (LinearMap.ext fun x => ?_)
      simp [LieSuper.UniversalEnveloping.lift_ι, hF]
    · exact ext_g fun x => by simp [LieSuper.UniversalEnveloping.lift_ι, hF]
  · let R' := LieSuper.EnvelopingSuperalgebra.Rel h
    have hι : ∀ x, LieSuper.EnvelopingSuperalgebra.ι h x =
        RingQuot.mkAlgHom k R' (TensorAlgebra.ι k x) := fun _ => rfl
    have hh : ∀ (i j : ZMod 2) (x y : L), x ∈ h.part i → y ∈ h.part j →
        LieSuper.EnvelopingSuperalgebra.ι h x * LieSuper.EnvelopingSuperalgebra.ι h y -
          (-1 : k) ^ (i.val * j.val) • (LieSuper.EnvelopingSuperalgebra.ι h y *
            LieSuper.EnvelopingSuperalgebra.ι h x) =
          LieSuper.EnvelopingSuperalgebra.ι h (g.bracket x y) := by
      intro i j x y hx hy
      have hr := RingQuot.mkAlgHom_rel k (s := R') ⟨i, j, x, y, hx, hy, rfl, rfl⟩
      simp only [map_mul, map_add, map_smul, ← hι, hb] at hr
      rw [hr, add_sub_cancel_left]
    obtain ⟨F, hF, -⟩ := (existsUnique_lift_iff g (LieSuper.EnvelopingSuperalgebra.ι h)).2 hh
    let G : LieSuper.EnvelopingSuperalgebra.Carrier h →ₐ[k] g.UniversalEnvelopingAlgebra :=
      RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k (ι g), by
        rintro _ _ ⟨i, j, x, y, hx, hy, rfl, rfl⟩
        simp only [map_mul, map_add, map_smul, TensorAlgebra.lift_ι_apply, hg i j x y hx hy]⟩
    have hG : ∀ x, G (LieSuper.EnvelopingSuperalgebra.ι h x) = ι g x := fun x => by
      change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k R' (TensorAlgebra.ι k x)) = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]
    refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_, hF⟩
    · refine RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext fun x => ?_))
      change F (G (LieSuper.EnvelopingSuperalgebra.ι h x)) = _
      rw [hG, hF]
      rfl
    · exact ext_g fun x => by simp [hF, hG]

end Twins

section Example

/-- The parts of `ℚc ⊕ ℚv`: the first axis is even and the second is odd. -/
def lineParts (i : ZMod 2) : Submodule ℚ (ℚ × ℚ) :=
  if i = 0 then (LinearMap.inl ℚ ℚ ℚ).range else (LinearMap.inr ℚ ℚ ℚ).range

theorem mem_lineParts_zero {x : ℚ × ℚ} : x ∈ lineParts 0 ↔ x.2 = 0 := by
  simp [lineParts, LinearMap.range_inl]

theorem mem_lineParts_one {x : ℚ × ℚ} : x ∈ lineParts 1 ↔ x.1 = 0 := by
  simp [lineParts, LinearMap.range_inr]

/-- The two axes decompose the plane. -/
instance decompositionLineParts : Decomposition lineParts :=
  DirectSum.IsInternal.chooseDecomposition _
    ((DirectSum.isInternal_submodule_iff_isCompl _ (zero_ne_one (α := ZMod 2))
      (Set.ext fun x => by
        simpa using (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) x)).mpr (by
      simpa [lineParts] using LinearMap.isCompl_range_inl_inr (R := ℚ) (M := ℚ) (M₂ := ℚ)))

/-- `c = (1, 0)` and `v = (0, 1)` with `[v, v] = 2c`, all other brackets zero. -/
def oddHeisenberg : LieSuperalgebra lineParts where
  bracket := LinearMap.mk₂ ℚ (fun x y => (2 * x.2 * y.2, 0))
    (by intros; simp [Prod.ext_iff]; ring) (by intros; simp [Prod.ext_iff]; ring)
    (by intros; simp [Prod.ext_iff]; ring) (by intros; simp [Prod.ext_iff]; ring)
  bracket_mem i j x y hx hy := by
    rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) i with rfl | rfl <;>
      rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) j with rfl | rfl <;>
      simp_all [mem_lineParts_zero, mem_lineParts_one, show (1 + 1 : ZMod 2) = 0 by decide]
  skew i j x y hx hy := by
    rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) i with rfl | rfl <;>
      rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) j with rfl | rfl <;>
      simp_all [mem_lineParts_zero, mem_lineParts_one, ZMod.val_one, mul_comm, mul_left_comm]
  jacobi i j l x y z _ _ _ := by simp [Prod.ext_iff]

/-- The algebra map `U(g) → ℚ[X]` with `c ↦ X²` and `v ↦ X`. -/
theorem exists_algHom_polynomial :
    ∃ F : oddHeisenberg.UniversalEnvelopingAlgebra →ₐ[ℚ] Polynomial ℚ,
      ∀ a b : ℚ, F (ι oddHeisenberg (a, b)) =
        a • Polynomial.X ^ 2 + b • Polynomial.X := by
  let f : ℚ × ℚ →ₗ[ℚ] Polynomial ℚ :=
    (LinearMap.toSpanSingleton ℚ _ (Polynomial.X ^ 2)).coprod
      (LinearMap.toSpanSingleton ℚ _ Polynomial.X)
  refine ((existsUnique_lift_iff oddHeisenberg f).2 ?_).exists.imp
    fun F hF a b => (hF (a, b)).trans (by simp [f])
  rintro i j ⟨a, b⟩ ⟨a', b'⟩ hx hy
  rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) i with rfl | rfl <;>
    rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) j with rfl | rfl <;>
    simp only [mem_lineParts_zero, mem_lineParts_one] at hx hy <;>
    subst hx hy <;>
    simp [f, oddHeisenberg, ZMod.val_one, Polynomial.smul_eq_C_mul, map_ofNat] <;>
    ring

/-- The map `g → U(g)` of the example is injective. -/
theorem ι_injective_oddHeisenberg : Function.Injective (ι oddHeisenberg) := by
  obtain ⟨F, hF⟩ := exists_algHom_polynomial
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h' := congrArg F h
  rw [hF, hF] at h'
  have h1 := congrArg (fun p => Polynomial.coeff p 2) h'
  have h2 := congrArg (fun p => Polynomial.coeff p 1) h'
  simp [Polynomial.coeff_X, Polynomial.coeff_X_pow] at h1 h2
  exact Prod.ext h1 h2

/-- In `U(g)` the odd generator has the nonzero square `v² = c`: the supercommutator `2v²` is
`[v, v] = 2c`, so the algebra is neither zero nor exterior. -/
theorem odd_generator_sq :
    ι oddHeisenberg (0, 1) * ι oddHeisenberg (0, 1) = ι oddHeisenberg (1, 0) ∧
      ι oddHeisenberg (1, 0) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · have hv : ((0 : ℚ), (1 : ℚ)) ∈ lineParts 1 := by simp [mem_lineParts_one]
    have h := ι_mul_ι oddHeisenberg hv hv
    have hb : oddHeisenberg.bracket (0, 1) (0, 1) = (2 : ℚ) • ((1 : ℚ), (0 : ℚ)) := by
      simp [oddHeisenberg]
    rw [hb, map_smul, ZMod.val_one, one_mul, pow_one] at h
    have hn (u : oddHeisenberg.UniversalEnvelopingAlgebra) : (-1 : ℚ) • u = -u := by
      exact neg_one_smul ℚ u
    rw [hn, sub_neg_eq_add, ← two_smul ℚ] at h
    exact smul_right_injective _ (two_ne_zero (α := ℚ)) h
  · exact one_ne_zero (congrArg Prod.fst
      (ι_injective_oddHeisenberg (h.trans (map_zero (ι oddHeisenberg)).symm)))

/-- `h = (1, 0)` and `v = (0, 1)` with `[h, v] = v = -[v, h]` and all other brackets zero: the
Borel subalgebra of a diagonal element and an odd root vector of `gl(1|1)`. -/
def oddWeight : LieSuperalgebra lineParts where
  bracket := LinearMap.mk₂ ℚ (fun x y => (0, x.1 * y.2 - x.2 * y.1))
    (by intros; simp [Prod.ext_iff]; ring) (by intros; simp [Prod.ext_iff]; ring)
    (by intros; simp [Prod.ext_iff]; ring) (by intros; simp [Prod.ext_iff]; ring)
  bracket_mem i j x y hx hy := by
    rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) i with rfl | rfl <;>
      rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) j with rfl | rfl <;>
      simp_all [mem_lineParts_zero, mem_lineParts_one, show (1 + 1 : ZMod 2) = 0 by decide]
  skew i j x y hx hy := by
    rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) i with rfl | rfl <;>
      rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) j with rfl | rfl <;>
      simp_all [mem_lineParts_zero, mem_lineParts_one, Prod.ext_iff, ZMod.val_one, mul_comm]
  jacobi i j l x y z hx hy hz := by
    rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) i with rfl | rfl <;>
      rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) j with rfl | rfl <;>
      rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) l with rfl | rfl <;>
      simp_all [mem_lineParts_zero, mem_lineParts_one, Prod.ext_iff, ZMod.val_one] <;>
      ring

/-- The algebra map `U(g) → M₂(ℚ)` with `h ↦ E₁₁` and `v ↦ E₁₂`. -/
theorem exists_algHom_matrix :
    ∃ F : oddWeight.UniversalEnvelopingAlgebra →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      ∀ a b : ℚ, F (ι oddWeight (a, b)) = !![a, b; 0, 0] := by
  let f : ℚ × ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    (LinearMap.toSpanSingleton ℚ _ !![1, 0; 0, 0]).coprod
      (LinearMap.toSpanSingleton ℚ _ !![0, 1; 0, 0])
  have hf : ∀ a b : ℚ, f (a, b) = !![a, b; 0, 0] := fun a b => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f]
  refine ((existsUnique_lift_iff oddWeight f).2 ?_).exists.imp
    fun F hF a b => (hF (a, b)).trans (hf a b)
  rintro i j ⟨a, b⟩ ⟨a', b'⟩ hx hy
  rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) i with rfl | rfl <;>
    rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) j with rfl | rfl <;>
    simp only [mem_lineParts_zero, mem_lineParts_one] at hx hy <;>
    subst hx hy <;>
    ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [hf, oddWeight, ZMod.val_one, mul_comm]

/-- An even element acts on an odd one by the commutator: `h v - v h = v`, and `v` is nonzero. -/
theorem weight_commutator :
    ι oddWeight (1, 0) * ι oddWeight (0, 1) - ι oddWeight (0, 1) * ι oddWeight (1, 0) =
        ι oddWeight (0, 1) ∧
      ι oddWeight (0, 1) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · have hh : ((1 : ℚ), (0 : ℚ)) ∈ lineParts 0 := by simp [mem_lineParts_zero]
    have hv : ((0 : ℚ), (1 : ℚ)) ∈ lineParts 1 := by simp [mem_lineParts_one]
    have h := ι_mul_ι oddWeight hh hv
    have hb : oddWeight.bracket (1, 0) (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [oddWeight]
    rw [hb, ZMod.val_zero, zero_mul, pow_zero] at h
    have hn (u : oddWeight.UniversalEnvelopingAlgebra) : (1 : ℚ) • u = u := one_smul ℚ u
    rwa [hn] at h
  · obtain ⟨F, hF⟩ := exists_algHom_matrix
    have h' := congrArg (fun u => F u 0 1) h
    simp [hF] at h'

/-- `U(g)` is not supercommutative when the bracket is nonzero: the even element does not
commute with the odd one. -/
theorem weight_not_commute :
    ι oddWeight (1, 0) * ι oddWeight (0, 1) ≠ ι oddWeight (0, 1) * ι oddWeight (1, 0) := fun h =>
  weight_commutator.2 (by rw [← weight_commutator.1, h, sub_self])

end Example

section Lines

variable {K : Type} [Field K]

/-- The parts of the line over `K` placed in parity `p`. -/
def parityParts (K : Type) [Field K] (p i : ZMod 2) : Submodule K K :=
  if i = p then ⊤ else ⊥

theorem mem_parityParts {p i : ZMod 2} {x : K} :
    x ∈ parityParts K p i ↔ i = p ∨ x = 0 := by
  by_cases h : i = p <;> simp [parityParts, h]

/-- The line is the sum of its two parts. -/
instance decompositionParityParts (K : Type) [Field K] (p : ZMod 2) :
    Decomposition (parityParts K p) :=
  DirectSum.IsInternal.chooseDecomposition _
    ((DirectSum.isInternal_submodule_iff_isCompl _ (zero_ne_one (α := ZMod 2))
      (Set.ext fun x => by
        simpa using (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) x)).mpr (by
      rcases (show ∀ s : ZMod 2, s = 0 ∨ s = 1 by decide) p with rfl | rfl <;>
        simp [parityParts, isCompl_top_bot, isCompl_bot_top]))

/-- The one-dimensional abelian Lie superalgebra over `K` of parity `p`. -/
def abelianLine (K : Type) [Field K] (p : ZMod 2) : LieSuperalgebra (parityParts K p) where
  bracket := 0
  bracket_mem i j x y _ _ := by simp
  skew i j x y _ _ := by simp
  jacobi i j l x y z _ _ _ := by simp

/-- The enveloping algebra of an odd line is the exterior algebra of the line: over a field with
`q` elements and `2 ≠ 0` it has `q²` elements. -/
theorem card_envelope_oddLine (h2 : (2 : K) ≠ 0) :
    Nat.card (UniversalEnvelopingAlgebra (abelianLine K 1)) = Nat.card K ^ 2 := by
  let D := TrivSqZeroExt K K
  let f : K →ₗ[K] D := TrivSqZeroExt.inrHom K K
  obtain ⟨F, hF, -⟩ := (existsUnique_lift_iff (abelianLine K 1) f).2 (fun i j x y _ _ => by
    simp [f, D, abelianLine])
  let a := ι (abelianLine K 1)
  have h1 : (1 : K) ∈ parityParts K 1 1 := mem_parityParts.2 (Or.inl rfl)
  have ha : a 1 * a 1 = 0 := by
    have h := ι_mul_ι (abelianLine K 1) h1 h1
    have hn (u : (abelianLine K 1).UniversalEnvelopingAlgebra) : (-1 : K) • u = -u := by
      exact neg_one_smul K u
    rw [ZMod.val_one, one_mul, pow_one, hn, sub_neg_eq_add, ← two_smul K] at h
    have hb : (abelianLine K 1).bracket 1 1 = 0 := by simp [abelianLine]
    rw [hb, map_zero] at h
    exact smul_right_injective _ h2 (h.trans (smul_zero (2 : K)).symm)
  have hsq : ∀ x y : K, a x * a y = 0 := fun x y => by
    have hs : ∀ z : K, a z = z • a 1 := fun z => by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hs x, hs y, smul_mul_smul_comm, ha, smul_zero]
  let G : D →ₐ[K] (abelianLine K 1).UniversalEnvelopingAlgebra :=
    TrivSqZeroExt.lift (Algebra.ofId _ _) a hsq
      (fun r x => by rw [map_smul, Algebra.smul_def]; rfl)
      (fun r x => by
        rw [op_smul_eq_smul, map_smul, Algebra.smul_def, Algebra.commutes]
        rfl)
  have e : (abelianLine K 1).UniversalEnvelopingAlgebra ≃ D :=
    { toFun := F
      invFun := G
      left_inv := fun u => by
        have : G.comp F = AlgHom.id _ _ := RingQuot.ringQuot_ext' _ _ _
          (TensorAlgebra.hom_ext (LinearMap.ext fun x => by
            change G (F (ι (abelianLine K 1) x)) = ι (abelianLine K 1) x
            rw [hF]
            exact (TrivSqZeroExt.lift_apply_inr _ a hsq _ _ x)))
        exact DFunLike.congr_fun this u
      right_inv := fun d => by
        have : F.comp G = AlgHom.id _ _ :=
          TrivSqZeroExt.algHom_ext (fun x => by
            change F (G (TrivSqZeroExt.inr x)) = TrivSqZeroExt.inr x
            rw [show G (TrivSqZeroExt.inr x) = a x from
              TrivSqZeroExt.lift_apply_inr _ a hsq _ _ x, hF]
            rfl)
        exact DFunLike.congr_fun this d }
  rw [Nat.card_congr e]
  simp [D, TrivSqZeroExt, Nat.card_prod, sq]

/-- The enveloping algebra of an even line is a polynomial ring, hence infinite, also over a
finite field. -/
theorem infinite_envelope_evenLine :
    Infinite (UniversalEnvelopingAlgebra (abelianLine K 0)) := by
  let f : K →ₗ[K] Polynomial K :=
    LinearMap.toSpanSingleton K _ Polynomial.X
  obtain ⟨F, hF, -⟩ := (existsUnique_lift_iff (abelianLine K 0) f).2 (fun i j x y hx hy => by
    rcases mem_parityParts.1 hx with rfl | rfl <;> rcases mem_parityParts.1 hy with rfl | rfl <;>
      simp [f, abelianLine, mul_comm])
  let G := Polynomial.aeval (R := K) (ι (abelianLine K 0) 1)
  refine Infinite.of_surjective F fun q => ⟨G q, ?_⟩
  have : F.comp G = AlgHom.id _ _ := Polynomial.algHom_ext (by simp [G, hF, f])
  exact DFunLike.congr_fun this q

end Lines

end SuperEnvelopingSanity

end
