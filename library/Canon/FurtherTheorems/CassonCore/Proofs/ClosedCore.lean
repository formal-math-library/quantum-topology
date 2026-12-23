/-
The core of the Casson invariant on the Johnson kernel of a closed surface: existence, invariance
and its place among the invariant homomorphisms.
-/
import Canon.Casson.Morita.Proofs.CoreCassonInvariant
import Canon.FiniteTypeFoundations.MoritaCore
import Canon.Lemmas.FurtherTheory.CassonCore.SeparatingAnnuli

/-!
# The core on a closed surface

On a closed surface of genus at least two there is a homomorphism of the Johnson kernel to the
integers with the values of the core, a non-zero constant times `h h'` on the twists about curves
of type `(h, h')`, and each such homomorphism has a non-zero power in common with the homomorphism
`d₁` of Morita's theorem `Surface.morita_coreCassonInvariant`.  So each is invariant under
conjugation, commensurable with every invariant homomorphism, not trivial on the third term of the
Johnson filtration and trivial on the third term of the lower central series of the Torelli group.

## Main results

* `FurtherTheorems.CassonCore.exists_isCassonCore`: existence.
* `FurtherTheorems.CassonCore.mem_conjInvariantHoms_of_isCassonCore`: invariance.
* `FurtherTheorems.CassonCore.exists_zpow_eq_zpow_of_isCassonCore`: commensurability.
* `FurtherTheorems.CassonCore.exists_ne_one_of_isCassonCore`: the third term of the Johnson
  filtration.
* `FurtherTheorems.CassonCore.eq_one_of_isCassonCore`: the third term of the lower central series.
* `FurtherTheorems.CassonCore.isCassonCore_iff`: the cores are the invariant homomorphisms that
  are not trivial.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.CassonCore

open FiniteTypeFoundations (IsCassonCore)
open Surface (IsOfType IsSeparatingCurveOfType IsPositiveDehnTwist separatingTwistSubgroup)

/-- Non-trivial powers in the integers are injective. -/
theorem eq_of_zpow_eq {x y : Multiplicative ℤ} {m : ℤ} (hm : m ≠ 0) (h : x ^ m = y ^ m) :
    x = y := by
  refine Multiplicative.toAdd.injective (mul_left_cancel₀ hm ?_)
  simpa using congrArg Multiplicative.toAdd h

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}
  {d : separatingTwistSubgroup o →* Multiplicative ℤ}

/-- **The core exists.** -/
theorem exists_isCassonCore (hg : 2 ≤ g) (hS : IsOfType S g 0 0) :
    ∃ d : separatingTwistSubgroup o →* Multiplicative ℤ, IsCassonCore o d := by
  have := hS.connectedSpace
  obtain ⟨-, -, d₁, -, -, ⟨C, hC, hval⟩, -⟩ :=
    (Surface.morita_coreCassonInvariant_proved g hg).2 S o hS (Classical.arbitrary S)
  refine ⟨d₁, g, hS, C, Int.cast_ne_zero.2 hC, fun h h' c a hc ha => ?_⟩
  obtain rfl := hc.add_eq hS
  rw [hval h c a (by omega) (by simpa using hc) ha]
  simp

/-- A core has a non-zero power in common with every homomorphism that has the values of the core
and for which the values characterise the homomorphism. -/
theorem exists_zpow_eq_of_isCassonCore (hg : 2 ≤ g) (hS : IsOfType S g 0 0) (hd : IsCassonCore o d)
    {d₁ : separatingTwistSubgroup o →* Multiplicative ℤ}
    (hchar : ∀ (f : separatingTwistSubgroup o →* Multiplicative ℤ) (C : ℚ),
      (∀ (h : ℕ) (c : Set S) (a : separatingTwistSubgroup o), h ≤ g →
        IsSeparatingCurveOfType c h (g - h) → IsPositiveDehnTwist o ∅ c a →
        ((Multiplicative.toAdd (f a) : ℤ) : ℚ) = C * (h * (g - h) : ℕ)) →
      ∃ m n : ℤ, m ≠ 0 ∧ f ^ m = d₁ ^ n) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ d ^ m = d₁ ^ n := by
  obtain ⟨-, -, C, hC, hval⟩ := hd
  obtain ⟨m, n, hm, hmn⟩ := hchar d C fun h c a _ hc ha => by
    rw [hval h (g - h) c a hc ha]
    push_cast
    rfl
  refine ⟨m, n, hm, ?_, hmn⟩
  rintro rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g by omega)
  obtain ⟨c, a, hc, ha⟩ := Surface.exists_isPositiveDehnTwist_of_type o hS
  have h1 : d a = 1 := eq_of_zpow_eq hm (by
    simpa using DFunLike.congr_fun hmn a)
  have h2 := hval 1 k c a hc ha
  rw [h1] at h2
  have : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp [hC, this] at h2

/-- **The core is invariant** under conjugation by the mapping class group. -/
theorem mem_conjInvariantHoms_of_isCassonCore (hg : 2 ≤ g) (hS : IsOfType S g 0 0)
    (hd : IsCassonCore o d) :
    d ∈ (separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ) := by
  have := hS.connectedSpace
  obtain ⟨-, -, d₁, hinv, -, -, hchar, -⟩ :=
    (Surface.morita_coreCassonInvariant_proved g hg).2 S o hS (Classical.arbitrary S)
  obtain ⟨m, n, hm, -, hmn⟩ := exists_zpow_eq_of_isCassonCore hg hS hd hchar
  intro φ a b hab
  refine eq_of_zpow_eq hm ?_
  rw [← MonoidHom.zpow_apply, ← MonoidHom.zpow_apply, hmn, MonoidHom.zpow_apply,
    MonoidHom.zpow_apply, hinv φ a b hab]

/-- **The core is a rational generator** of the invariant homomorphisms: every one has a non-zero
power that is a power of the core. -/
theorem exists_zpow_eq_zpow_of_isCassonCore (hg : 2 ≤ g) (hS : IsOfType S g 0 0)
    (hd : IsCassonCore o d) {f : separatingTwistSubgroup o →* Multiplicative ℤ}
    (hf : f ∈ (separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ)) :
    ∃ m n : ℤ, m ≠ 0 ∧ f ^ m = d ^ n := by
  have := hS.connectedSpace
  obtain ⟨-, -, d₁, -, hgen, -, hchar, -⟩ :=
    (Surface.morita_coreCassonInvariant_proved g hg).2 S o hS (Classical.arbitrary S)
  obtain ⟨m, n, hm, hn, hmn⟩ := exists_zpow_eq_of_isCassonCore hg hS hd hchar
  obtain ⟨m', n', hm', hmn'⟩ := hgen f hf
  refine ⟨m' * n, m * n', mul_ne_zero hm' hn, ?_⟩
  rw [zpow_mul, hmn', ← zpow_mul, mul_comm, zpow_mul, ← hmn, ← zpow_mul]

/-- **The core is not trivial on the third term of the Johnson filtration.** -/
theorem exists_ne_one_of_isCassonCore (hg : 2 ≤ g) (hS : IsOfType S g 0 0) (x₀ : S)
    (hd : IsCassonCore o d) :
    ∃ a : separatingTwistSubgroup o,
      (a : Surface.Mod o (∅ : Set S)) ∈ Surface.outerJohnsonFiltration o x₀ 3 ∧ d a ≠ 1 := by
  obtain ⟨-, -, d₁, -, -, -, hchar, -, ⟨a, ha, hne⟩, -⟩ :=
    (Surface.morita_coreCassonInvariant_proved g hg).2 S o hS x₀
  obtain ⟨m, n, -, hn, hmn⟩ := exists_zpow_eq_of_isCassonCore hg hS hd hchar
  refine ⟨a, ha, fun h => hne (eq_of_zpow_eq hn ?_)⟩
  rw [← MonoidHom.zpow_apply, ← hmn, MonoidHom.zpow_apply, h, one_zpow, one_zpow]

/-- **The core is trivial on the third term of the lower central series** of the Torelli group. -/
theorem eq_one_of_isCassonCore (hg : 2 ≤ g) (hS : IsOfType S g 0 0) (hd : IsCassonCore o d)
    {a : separatingTwistSubgroup o}
    (ha : (a : Surface.Mod o (∅ : Set S)) ∈ (Surface.torelliGroup o).lowerCentralSeries 2) :
    d a = 1 := by
  have := hS.connectedSpace
  obtain ⟨-, -, d₁, -, -, -, hchar, -, -, hvan, -⟩ :=
    (Surface.morita_coreCassonInvariant_proved g hg).2 S o hS (Classical.arbitrary S)
  obtain ⟨m, n, hm, -, hmn⟩ := exists_zpow_eq_of_isCassonCore hg hS hd hchar
  refine eq_of_zpow_eq hm ?_
  rw [← MonoidHom.zpow_apply, hmn, MonoidHom.zpow_apply, hvan a ha, one_zpow, one_zpow]

/-- **The cores are the invariant homomorphisms that are not trivial.** -/
theorem isCassonCore_iff (hg : 2 ≤ g) (hS : IsOfType S g 0 0) :
    IsCassonCore o d ↔
      d ∈ (separatingTwistSubgroup o).conjInvariantHoms (Multiplicative ℤ) ∧ d ≠ 1 := by
  have := hS.connectedSpace
  refine ⟨fun hd => ⟨mem_conjInvariantHoms_of_isCassonCore hg hS hd, ?_⟩, fun ⟨hd, hne⟩ => ?_⟩
  · rintro rfl
    obtain ⟨a, -, ha⟩ := exists_ne_one_of_isCassonCore hg hS (Classical.arbitrary S) hd
    exact ha rfl
  obtain ⟨-, -, d₁, -, hgen, ⟨C, hC, hval⟩, -⟩ :=
    (Surface.morita_coreCassonInvariant_proved g hg).2 S o hS (Classical.arbitrary S)
  obtain ⟨m, n, hm, hmn⟩ := hgen d hd
  have hn : n ≠ 0 := by
    rintro rfl
    refine hne (MonoidHom.ext fun a => eq_of_zpow_eq hm ?_)
    simpa using DFunLike.congr_fun hmn a
  refine ⟨g, hS, n * C / m, by positivity, fun h h' c a hc ha => ?_⟩
  obtain rfl := hc.add_eq hS
  have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun hmn a)
  rw [MonoidHom.zpow_apply, MonoidHom.zpow_apply, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul,
    hval h c a (by omega) (by simpa using hc) ha, Nat.add_sub_cancel_left] at h1
  have h2 := congrArg (Int.cast (R := ℚ)) h1
  push_cast at h2
  rw [div_mul_eq_mul_div, eq_div_iff (Int.cast_ne_zero.2 hm)]
  linear_combination h2

end FurtherTheorems.CassonCore
