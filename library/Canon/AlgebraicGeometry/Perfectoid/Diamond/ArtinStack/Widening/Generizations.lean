import Canon.AlgebraicGeometry.Perfectoid.Diamond.ArtinStack
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace Spa.GenerizationsWidening

/-- The discrete topology on `ℚ`, for the Huber pair `(ℚ, ℤ)` below.

See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
local instance (priority := high) ratDiscrete : TopologicalSpace ℚ := ⊥

/-- `ℚ` with `ratDiscrete` is discrete.

See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
local instance ratDiscrete_discrete : DiscreteTopology ℚ := ⟨rfl⟩

/-- The Huber pair `(ℚ, ℤ)`: `ℚ` discrete, `ℤ` the integral closure of `ℤ` in `ℚ`.

See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
def ratInt : HuberPair ℚ where
  isHuberRing := (HuberPair.ofDiscrete ℚ).isHuberRing
  plus := (integralClosure ℤ ℚ).toSubring
  isRingOfIntegralElements := ⟨isOpen_discrete _, inferInstance, fun _ _ U hU =>
    ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun v hv s _ => by
      rw [Set.mem_singleton_iff.1 hv, zero_mul]
      exact mem_of_mem_nhds hU⟩⟩

/-- The source's standing assumption fails: `(ℚ, ℤ)` is not an affinoid field, `ℤ` not being a
valuation subring of `ℚ` (neither `2/3` nor `3/2` lies in `ℤ`).
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
theorem not_isAffinoidField_ratInt : ¬ ratInt.IsAffinoidField := by
  rintro ⟨-, ⟨R, hR⟩, -⟩
  have hmem : ∀ x ∈ R, ∃ n : ℤ, (n : ℚ) = x := fun x hx => by
    have h : x ∈ (integralClosure ℤ ℚ).toSubring := by
      change x ∈ ratInt.plus
      rw [← hR]
      exact hx
    rw [Subalgebra.mem_toSubring, IsIntegrallyClosed.integralClosure_eq_bot (R := ℤ) (K := ℚ),
      Algebra.mem_bot] at h
    obtain ⟨n, rfl⟩ := h
    exact ⟨n, by simp⟩
  rcases R.mem_or_inv_mem (2 / 3) with h | h
  · obtain ⟨n, hn⟩ := hmem _ h
    have h1 : ((3 * n : ℤ) : ℚ) = 2 := by push_cast; rw [hn]; norm_num
    have h2 : 3 * n = 2 := by exact_mod_cast h1
    omega
  · obtain ⟨n, hn⟩ := hmem _ h
    have h1 : ((2 * n : ℤ) : ℚ) = 3 := by push_cast; rw [hn]; norm_num
    have h2 : 2 * n = 3 := by exact_mod_cast h1
    omega

/-- The trivial valuative relation on `ℚ`: `|x| ≤ |y|` iff `y = 0 → x = 0`.

See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
abbrev trivialRel : ValuativeRel ℚ where
  vle x y := y = 0 → x = 0
  vle_total x y := (em (x = 0)).imp (fun hx _ => hx) fun hx h => (hx h).elim
  vle_trans h₁ h₂ hz := h₁ (h₂ hz)
  vle_add h₁ h₂ hz := by rw [h₁ hz, h₂ hz, add_zero]
  mul_vle_mul_left h z hz := by
    rcases mul_eq_zero.1 hz with hy | hz'
    · rw [h hy, zero_mul]
    · rw [hz', mul_zero]
  vle_mul_cancel {x y z} h₀ h hy := by
    have hz : z ≠ 0 := fun hz => h₀ fun _ => hz
    exact (mul_eq_zero.1 (h (by rw [hy, zero_mul]))).resolve_right hz
  not_vle_one_zero h := one_ne_zero (h rfl)
  vle_mul_comm h := by rwa [mul_comm]

/-- The trivial point `η` of `Spa(ℚ, ℤ)`.

See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
def eta : Spa ratInt :=
  ⟨trivialRel, fun _ => isOpen_discrete _, fun _ _ h => (one_ne_zero h).elim⟩

/-- The `2`-adic point `s` of `Spa(ℚ, ℤ)`: `|x(s)| = |x|₂`.

See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
noncomputable def twoAdic : Spa ratInt :=
  ⟨ValuativeRel.ofValuation (Rat.padicValuation 2), fun _ => isOpen_discrete _, fun a ha => by
    change a ∈ (integralClosure ℤ ℚ).toSubring at ha
    rw [Subalgebra.mem_toSubring, IsIntegrallyClosed.integralClosure_eq_bot (R := ℤ) (K := ℚ),
      Algebra.mem_bot] at ha
    obtain ⟨n, rfl⟩ := ha
    change Rat.padicValuation 2 (algebraMap ℤ ℚ n) ≤ Rat.padicValuation 2 1
    rw [map_one, algebraMap_int_eq, eq_intCast, Rat.padicValuation_cast]
    exact Int.padicValuation_le_one 2 n⟩

/-- A point `t` of `Spa(ℚ, ℤ)` lying in every basic open `{|f| ≤ |g| ≠ 0}` that holds `s` is a
generization of `s`.

See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
theorem mem_generizations_of_forall {s t : Spa ratInt}
    (h : ∀ f g : ℚ, s.1.vle f g → ¬ s.1.vle g 0 → t.1.vle f g ∧ ¬ t.1.vle g 0) :
    t ∈ s.generizations := by
  refine specializes_iff_forall_open.2 fun U hU => ?_
  have hU' : TopologicalSpace.GenerateOpen (Set.range fun p : ℚ × ℚ =>
      {x : Spa ratInt | x.1.vle p.1 p.2 ∧ ¬ x.1.vle p.2 0}) U := hU
  clear hU
  induction hU' with
  | basic B hB =>
    obtain ⟨⟨f, g⟩, rfl⟩ := hB
    exact fun hs => h f g hs.1 hs.2
  | univ => exact fun _ => trivial
  | inter B C _ _ ihB ihC => exact fun hs => ⟨ihB hs.1, ihC hs.2⟩
  | sUnion S _ ih =>
    rintro ⟨B, hB, hsB⟩
    exact ⟨B, hB, ih B hB hsB⟩

/-- The declaration evaluated off the print: at the `2`-adic point `s` of `Spa(ℚ, ℤ)` (not an
affinoid field), `S_s` holds the trivial point `η`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
theorem eta_mem_generizations_twoAdic : eta ∈ twoAdic.generizations := by
  refine mem_generizations_of_forall fun f g _ hg0 => ?_
  have hg : g ≠ 0 := by
    rintro rfl
    exact hg0 (@ValuativeRel.vle_refl _ _ twoAdic.1 0)
  exact ⟨fun h => (hg h).elim, fun h => hg (h rfl)⟩

/-- The `2`-adic point `s` does not lie in `S_η`: `s ∉ S_η`.

See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
theorem twoAdic_not_mem_generizations_eta : twoAdic ∉ eta.generizations := by
  intro h
  have hB : IsOpen {x : Spa ratInt | x.1.vle 1 2 ∧ ¬ x.1.vle 2 0} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨((1 : ℚ), (2 : ℚ)), rfl⟩
  have hη : eta ∈ {x : Spa ratInt | x.1.vle 1 2 ∧ ¬ x.1.vle 2 0} :=
    ⟨fun h2 => absurd h2 two_ne_zero, fun h2 => two_ne_zero (h2 rfl)⟩
  have hs := (Specializes.mem_open h hB hη).1
  change Rat.padicValuation 2 1 ≤ Rat.padicValuation 2 2 at hs
  have h2 : Rat.padicValuation 2 2 = WithZero.exp (-1) := by
    simpa using Rat.padicValuation_self 2
  rw [map_one, h2, ← WithZero.exp_zero, WithZero.exp_le_exp] at hs
  omega

/-- The affinoid field `(ℚ, ℚ)`, `ℚ` discrete: the print's regime.

See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
def ratRat : HuberPair ℚ := HuberPair.ofDiscrete ℚ

/-- `(ℚ, ℚ)`, `ℚ` discrete, is an affinoid field (`ℚ` is a valuation subring of itself).

See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
theorem isAffinoidField_ratRat : ratRat.IsAffinoidField :=
  ⟨Or.inr inferInstance, ⟨⊤, rfl⟩, fun U hU =>
    ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun v hv s _ => by
      rw [Set.mem_singleton_iff.1 hv, zero_mul]
      exact mem_of_mem_nhds hU⟩⟩

/-- The trivial point of `Spa(ℚ, ℚ)`.

See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
def etaRat : Spa ratRat :=
  ⟨trivialRel, fun _ => isOpen_discrete _, fun _ _ h => (one_ne_zero h).elim⟩

/-- At `(ℚ, ℚ)`, `ℚ` discrete, an affinoid field by `isAffinoidField_ratRat`,
`S_η` is all of `Spa(ℚ, ℚ)`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
theorem generizations_etaRat : etaRat.generizations = Set.univ := by
  have heq : ∀ x : Spa ratRat, x = etaRat := fun x => by
    refine Subtype.ext <| ValuativeRel.ext <| funext fun a => funext fun b =>
      propext ⟨fun h hb => ?_, fun h => ?_⟩
    · subst hb
      by_contra ha
      have h' := x.1.mul_vle_mul_left h a⁻¹
      rw [mul_inv_cancel₀ ha, zero_mul] at h'
      exact x.1.not_vle_one_zero h'
    · by_cases hb : b = 0
      · rw [h hb, hb]; exact @ValuativeRel.vle_refl _ _ x.1 0
      · have h1 := x.1.mul_vle_mul_left (x.2.2 b⁻¹ trivial) b
        rw [inv_mul_cancel₀ hb, one_mul] at h1
        exact x.1.vle_trans (x.2.2 a trivial) h1
  exact Set.eq_univ_of_forall fun t => by rw [heq t]; exact specializes_rfl

/-- The widening witnessed: `(ℚ, ℤ)` is not an affinoid field, and at its `2`-adic point `s`
the set `S_s` is not `{s}`: it holds the trivial point `η ≠ s`, and `s ∉ S_η`.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 115, prose.
Catalogue: nt-def-generization-subspace-of-a-point-in-an-affinoid-huber-space. -/
theorem widening :
    ¬ ratInt.IsAffinoidField ∧ eta ∈ twoAdic.generizations ∧ eta ≠ twoAdic ∧
      twoAdic ∉ eta.generizations :=
  ⟨not_isAffinoidField_ratInt, eta_mem_generizations_twoAdic,
    fun h => twoAdic_not_mem_generizations_eta (by rw [← h]; exact specializes_rfl),
    twoAdic_not_mem_generizations_eta⟩

end Spa.GenerizationsWidening
