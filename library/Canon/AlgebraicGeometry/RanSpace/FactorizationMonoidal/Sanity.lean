import Canon.AlgebraicGeometry.RanSpace.FactorizationMonoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.Nat.Prime.Int
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

universe v w u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry

namespace FactorizationMonoidalCategory

variable {P : Type} [DecidableEq P]

/-- Restriction `(T → G) →* (S → G)` of a `G`-valued function on `T` to `S ⊆ T`.
Catalogue: rt-def-factorization-monoidal-category. -/
def restrictHom (G : Type) [Monoid G] {S T : Finset P} (h : S ⊆ T) : (T → G) →* (S → G) where
  toFun f i := f ⟨i.1, h i.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [DecidableEq P] in
/-- Restrictions compose.
Catalogue: rt-def-factorization-monoidal-category. -/
@[simp]
lemma restrictHom_restrictHom (G : Type) [Monoid G] {S T U : Finset P} (h : S ⊆ T) (h' : T ⊆ U)
    (g : U → G) : restrictHom G h (restrictHom G h' g) = restrictHom G (h.trans h') g := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Inflation (restriction of actions along a monoid map) is strictly monoidal.
Catalogue: rt-def-factorization-monoidal-category. -/
instance resMonoidal {H K : Type} [Monoid H] [Monoid K] (f : H →* K) :
    (Action.res (ModuleCat.{0} ℚ) f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _)
      μIso := fun _ _ => Action.mkIso (Iso.refl _) }

open Functor.LaxMonoidal in
/-- The unit of inflation is the identity.
Catalogue: rt-def-factorization-monoidal-category. -/
@[simp]
lemma res_ε_hom {H K : Type} [Monoid H] [Monoid K] (f : H →* K) :
    (ε (Action.res (ModuleCat.{0} ℚ) f)).hom = 𝟙 _ := rfl

open Functor.LaxMonoidal in
/-- The tensorator of inflation is the identity.
Catalogue: rt-def-factorization-monoidal-category. -/
@[simp]
lemma res_μ_hom {H K : Type} [Monoid H] [Monoid K] (f : H →* K)
    (X Y : Action (ModuleCat.{0} ℚ) K) : (μ (Action.res (ModuleCat.{0} ℚ) f) X Y).hom = 𝟙 _ :=
  rfl

/-- `H` acts on `X ⊗ Y` diagonally.
Catalogue: rt-def-factorization-monoidal-category. -/
lemma action_tensor_ρ {H : Type} [Monoid H] (X Y : Action (ModuleCat.{0} ℚ) H) (g : H) :
    (X ⊗ Y).ρ g = X.ρ g ⊗ₘ Y.ρ g := rfl

/-- The underlying map of `tensorμ` in `Action`.
Catalogue: rt-def-factorization-monoidal-category. -/
@[simp]
lemma action_tensorμ_hom {H : Type} [Monoid H] (A B C D : Action (ModuleCat.{0} ℚ) H) :
    (tensorμ A B C D).hom = tensorμ A.V B.V C.V D.V := by
  simp [tensorμ]

end FactorizationMonoidalCategory

end AlgebraicGeometry

namespace Submodule

/-- The ideal `(2) ⊆ ℤ`, the point `x = 2` of `Spec ℤ`.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
abbrev idealTwo : Ideal ℤ := Ideal.span {2}

/-- The dyadic lattice `ℤ[½] = ⋃ₙ ℤ·2⁻ⁿ ⊆ ℚ`.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
noncomputable abbrev dyadic : Submodule ℤ ℚ := ⨆ n : ℕ, span ℤ {((2 : ℚ) ^ n)⁻¹}

/-- `3` does not divide a power of `2` in `ℤ`.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
theorem not_three_mul_eq_two_pow (a : ℤ) (k : ℕ) : a * 3 ≠ 2 ^ k := by
  intro h
  obtain ⟨c, hc⟩ := Int.prime_three.dvd_of_dvd_pow (n := k) ⟨a, by rw [← h, mul_comm]⟩
  omega

/-- `2 ^ k ∈ (2) ^ k`.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
theorem two_pow_mem (k : ℕ) : (2 : ℤ) ^ k ∈ idealTwo ^ k :=
  Ideal.pow_mem_pow (Ideal.mem_span_singleton_self 2) k

/-- `ℤ·⅓` is not a modification of `ℤ` at `2`: no power of `2` carries `⅓` into `ℤ`.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
theorem not_isModificationAt_third :
    ¬ IsModificationAt (RingHom.id ℤ) idealTwo (span ℤ {1}) (span ℤ {(1 / 3 : ℚ)}) := by
  rintro ⟨h, -⟩
  obtain ⟨k, hk⟩ := h _ (mem_span_singleton_self _)
  obtain ⟨a, ha⟩ := mem_span_singleton.mp (hk _ (two_pow_mem k))
  simp only [RingHom.id_apply, zsmul_eq_mul, mul_one] at ha
  have : ((a * 3 : ℤ) : ℚ) = ((2 ^ k : ℤ) : ℚ) := by push_cast [ha]; ring
  exact not_three_mul_eq_two_pow a k (by exact_mod_cast this)

/-- `3ℤ` is not a modification of `ℤ` at `2`: no power of `2` carries `1` into `3ℤ`.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
theorem not_isModificationAt_three :
    ¬ IsModificationAt (RingHom.id ℤ) idealTwo (span ℤ {1}) (span ℤ {(3 : ℚ)}) := by
  rintro ⟨-, h⟩
  obtain ⟨k, hk⟩ := h _ (mem_span_singleton_self _)
  obtain ⟨a, ha⟩ := mem_span_singleton.mp (hk _ (two_pow_mem k))
  simp only [RingHom.id_apply, zsmul_eq_mul, mul_one] at ha
  exact not_three_mul_eq_two_pow a k (by exact_mod_cast ha)

/-- An element of `ℤ·2⁻ᵐ` is carried into `ℤ` by `(2)ᵐ`.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
theorem isGenericallyIn_of_mem_inv_two_pow (m : ℕ) {n : ℚ}
    (hn : n ∈ span ℤ {((2 : ℚ) ^ m)⁻¹}) :
    IsGenericallyIn (RingHom.id ℤ) idealTwo (span ℤ {1}) n := by
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hn
  refine ⟨m, fun r hr => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hr
  obtain ⟨b, rfl⟩ := hr
  refine mem_span_singleton.mpr ⟨b * a, ?_⟩
  have h2 : (2 : ℚ) ^ m ≠ 0 := by positivity
  simp only [RingHom.id_apply, zsmul_eq_mul, mul_one]
  push_cast
  rw [mul_assoc, mul_left_comm ((2 : ℚ) ^ m), mul_inv_cancel₀ h2, mul_one]

/-- `M'` lies generically in `M` everywhere: the span of its generic part is `M'`.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
theorem span_generic_eq {M M' : Submodule ℤ ℚ}
    (h : ∀ n ∈ M', IsGenericallyIn (RingHom.id ℤ) idealTwo M n) :
    span ℤ {n | n ∈ M' ∧ IsGenericallyIn (RingHom.id ℤ) idealTwo M n} = M' :=
  le_antisymm (span_le.mpr fun _ hn => hn.1) fun n hn => subset_span ⟨hn, h n hn⟩

/-- `ℤ·¼` is a quasi-finitely generated modification of `ℤ` at `2` (`M_i = ℤ` for one index).
Catalogue: rt-def-quasi-finitely-generated-modification. -/
theorem isQuasiFGModification_quarter :
    IsQuasiFGModification (RingHom.id ℤ) idealTwo (fun _ : Unit => span ℤ {(1 : ℚ)})
      (span ℤ {((2 : ℚ) ^ 2)⁻¹}) := by
  have hgen := fun n (hn : n ∈ span ℤ {((2 : ℚ) ^ 2)⁻¹}) =>
    isGenericallyIn_of_mem_inv_two_pow 2 hn
  refine ⟨⟨by simpa only [iSup_const] using hgen, fun n hn => ⟨0, fun r _ => ?_⟩⟩,
    fun _ => ?_⟩
  · rw [iSup_const] at hn
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hn
    refine mem_span_singleton.mpr ⟨r * a * 4, ?_⟩
    simp only [RingHom.id_apply, zsmul_eq_mul, mul_one]
    push_cast
    ring
  · rw [span_generic_eq hgen]
    exact fg_span_singleton _

/-- The chain `ℤ·2⁻ⁿ` is increasing.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
theorem monotone_span_inv_two_pow :
    Monotone fun n : ℕ => span ℤ {((2 : ℚ) ^ n)⁻¹} := by
  refine monotone_nat_of_le_succ fun n => span_singleton_le_iff_mem _ _ |>.mpr ?_
  refine mem_span_singleton.mpr ⟨2, ?_⟩
  rw [zsmul_eq_mul, pow_succ, mul_inv]
  push_cast
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]

/-- `ℤ[½]` is a modification of `ℤ` at `2` that is not quasi-finitely generated: its part lying
generically in `ℤ` is all of `ℤ[½]`, which is not finitely generated.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
theorem isModificationAt_dyadic_and_not_isQuasiFGModification :
    IsModificationAt (RingHom.id ℤ) idealTwo (⨆ _ : Unit, span ℤ {(1 : ℚ)}) dyadic ∧
      ¬ IsQuasiFGModification (RingHom.id ℤ) idealTwo (fun _ : Unit => span ℤ {(1 : ℚ)})
        dyadic := by
  have hgen : ∀ n ∈ dyadic, IsGenericallyIn (RingHom.id ℤ) idealTwo (span ℤ {1}) n := by
    intro n hn
    refine iSup_induction _ (motive := fun n =>
      IsGenericallyIn (RingHom.id ℤ) idealTwo (span ℤ {1}) n) hn
      (fun m n hn => isGenericallyIn_of_mem_inv_two_pow m hn) ⟨0, fun r _ => by simp⟩ ?_
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, fun r hr => ?_⟩
    rw [smul_add]
    exact add_mem (hk r (Ideal.pow_le_pow_right (Nat.le_add_right k l) hr))
      (hl r (Ideal.pow_le_pow_right (Nat.le_add_left l k) hr))
  have hmod : IsModificationAt (RingHom.id ℤ) idealTwo (⨆ _ : Unit, span ℤ {(1 : ℚ)})
      dyadic := by
    refine ⟨by simpa only [iSup_const] using hgen, fun n hn => ⟨0, fun r _ => ?_⟩⟩
    rw [iSup_const] at hn
    refine smul_mem _ _ (le_iSup (fun n : ℕ => span ℤ {((2 : ℚ) ^ n)⁻¹}) 0 ?_)
    simpa using hn
  refine ⟨hmod, fun ⟨_, hfg⟩ => ?_⟩
  have hc := (fg_iff_compact _).mp (span_generic_eq hgen ▸ hfg ())
  obtain ⟨_, ⟨m, rfl⟩, hle⟩ :=
    (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le _ _).mp hc _
      (Set.range_nonempty _) (monotone_span_inv_two_pow.directed_le.directedOn_range)
      (by rw [sSup_range])
  obtain ⟨a, ha⟩ := mem_span_singleton.mp
    (hle (le_iSup (fun n : ℕ => span ℤ {((2 : ℚ) ^ n)⁻¹}) (m + 1)
      (mem_span_singleton_self _)))
  have e : ((2 : ℚ) ^ (m + 1))⁻¹ * 2 = ((2 : ℚ) ^ m)⁻¹ := by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
  have key : ((a : ℚ) * 2 - 1) * ((2 : ℚ) ^ (m + 1))⁻¹ = 0 := by
    calc ((a : ℚ) * 2 - 1) * ((2 : ℚ) ^ (m + 1))⁻¹
        = a * (((2 : ℚ) ^ (m + 1))⁻¹ * 2) - ((2 : ℚ) ^ (m + 1))⁻¹ := by ring
      _ = 0 := by rw [e, ← zsmul_eq_mul, ha, sub_self]
  rcases mul_eq_zero.mp key with h | h
  · have : (a * 2 - 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  · exact absurd h (by positivity)

end Submodule
