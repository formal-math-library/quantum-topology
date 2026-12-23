/-
Comparison of the values of Witt vectors at the untilts of nearby points.
-/
import Canon.Lemmas.ComplementaryLemmas.Untilt.LocalFamily
import Canon.Lemmas.ComplementaryLemmas.Untilt.WittMap
import Canon.Lemmas.ComplementaryLemmas.Untilt.WittQuotient

/-!
# Values of Witt vectors at nearby points

Let `κ x` be perfect valuation rings of characteristic `p`, one for each point `x` of a topological
space, with maps from a ring `B` as in `ComplementaryLemmas.Untilt.LocalFamily`, and let `T` be an element
of `B`. For Witt vectors `F` and `G` of the ring of local families we show that the set of the
points at which `G` is nonzero and at least as large as `F`, in the quotient of the Witt vectors of
`κ x` by `p - [T]`, is a neighbourhood of each of its points.

## Main results

* `ComplementaryLemmas.Untilt.eventually_vle`: the comparison at nearby points.
-/

open Topology Filter WittVector

namespace ComplementaryLemmas.Untilt

variable {p : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X] {κ : X → Type*}
  [∀ x, CommRing (κ x)] {B : Type*} [CommRing B] {e : ∀ x, B →+* κ x} {x₀ : X}
  [∀ x, IsDomain (κ x)] [∀ x, CharP (κ x) p]

/-- The value of a Witt vector of local families at a point. -/
noncomputable abbrev wittAt (x : X) : WittVector p (localFamilies p e x₀) →+* WittVector p (κ x) :=
  WittVector.map (familyAt p e x₀ x)

/-- The value of a Witt vector of local families at a point, by its zeroth coefficient. -/
theorem wittAt_eq (x : X) {F y : WittVector p (localFamilies p e x₀)}
    (hy : F = teichmuller p (F.coeff 0) + p * y) :
    wittAt x F = teichmuller p (familyAt p e x₀ x (F.coeff 0)) + p * wittAt x y := by
  conv_lhs => rw [hy]
  rw [map_add, map_mul, map_natCast, map_teichmuller]

variable [∀ x, PerfectRing (κ x) p] [∀ x, ValuationRing (κ x)]
  (he : ∀ a b : B, IsOpen {x | e x b ∣ e x a ∧ e x b ≠ 0}) {T : B}
  {F : WittVector p (localFamilies p e x₀)}
include he

/-- If the zeroth coefficient of `F` is larger than `T` at `x₀`, then near `x₀` the value of `F` is
that of the zeroth coefficient. -/
theorem eventually_of_not_dvd (h : ¬e x₀ T ∣ familyAt p e x₀ x₀ (F.coeff 0)) :
    ∀ᶠ x in 𝓝 x₀, ∃ u, IsUnit u ∧
      xi p (e x T) ∣ wittAt x F - teichmuller p (familyAt p e x₀ x (F.coeff 0)) * u := by
  obtain ⟨y, hy⟩ := exists_eq_teichmuller_add F
  have h0 : familyAt p e x₀ x₀ (F.coeff 0) ≠ 0 := fun h0 => h (h0 ▸ dvd_zero _)
  obtain ⟨d, hd⟩ := exists_mul_eq he (a := familyOf p e x₀ T)
    ((ValuationRing.dvd_total _ _).resolve_left h) h0
  have hdu : ¬IsUnit (familyAt p e x₀ x₀ d) := fun hu => h
    (hu.dvd_mul_right.1 (dvd_of_eq hd.self_of_nhds))
  have hg : IsUnit (familyAt p e x₀ x₀ (1 + d * y.coeff 0)) := by
    rw [map_add, map_one, map_mul]
    refine (IsLocalRing.isUnit_or_isUnit_of_add_one
      (b := -(familyAt p e x₀ x₀ d * familyAt p e x₀ x₀ (y.coeff 0))) (by ring)).resolve_right ?_
    rw [IsUnit.neg_iff]
    exact fun h => hdu (isUnit_of_mul_isUnit_left h)
  have hg' := IsLocalFamily.eventually_dvd he (localFamilies p e x₀).one_mem (1 + d * y.coeff 0).2
    hg.dvd hg.ne_zero
  filter_upwards [hd, hg'] with x hx hgx
  refine ⟨1 + teichmuller p (familyAt p e x₀ x d) * wittAt x y, isUnit_of_coeff_zero ?_,
    wittAt x y, ?_⟩
  · rw [← constantCoeff_apply, map_add, map_mul, map_one, constantCoeff_apply, constantCoeff_apply,
      teichmuller_coeff_zero, map_coeff]
    exact isUnit_of_dvd_one hgx.1
  · have e2 : teichmuller p (e x T) = teichmuller p (familyAt p e x₀ x (F.coeff 0)) *
        teichmuller p (familyAt p e x₀ x d) := by
      rw [← map_mul, ← hx]
      rfl
    rw [wittAt_eq x hy, xi, e2]
    ring

/-- If the zeroth coefficient of `F` is divisible by `T` at `x₀` and `T` is not zero there, then
near `x₀` the value of `F` is divisible by `p`. -/
theorem exists_eventually_of_dvd (h : e x₀ T ∣ familyAt p e x₀ x₀ (F.coeff 0)) (h0 : e x₀ T ≠ 0) :
    ∃ G : WittVector p (localFamilies p e x₀),
      ∀ᶠ x in 𝓝 x₀, xi p (e x T) ∣ wittAt x F - p * wittAt x G := by
  obtain ⟨y, hy⟩ := exists_eq_teichmuller_add F
  obtain ⟨d, hd⟩ := exists_mul_eq he (b := familyOf p e x₀ T) h h0
  refine ⟨teichmuller p d + y, hd.mono fun x hx => ⟨-teichmuller p (familyAt p e x₀ x d), ?_⟩⟩
  have e2 : teichmuller p (familyAt p e x₀ x (F.coeff 0)) = teichmuller p (e x T) *
      teichmuller p (familyAt p e x₀ x d) := by
    rw [← map_mul, hx]
    rfl
  rw [wittAt_eq x hy, e2, xi, map_add, map_teichmuller]
  ring

/-- Near a point at which `T` is not zero, the value of a Witt vector of local families is that of a
Teichmüller element, or the Witt vector is divisible by a given power of `p`. -/
theorem exists_eventually_or (h0 : e x₀ T ≠ 0) (F : WittVector p (localFamilies p e x₀)) (n : ℕ) :
    (∃ c : localFamilies p e x₀, ∀ᶠ x in 𝓝 x₀, ∃ u, IsUnit u ∧
        xi p (e x T) ∣ wittAt x F - teichmuller p (familyAt p e x₀ x c) * u) ∨
      ∃ G : WittVector p (localFamilies p e x₀),
        ∀ᶠ x in 𝓝 x₀, xi p (e x T) ∣ wittAt x F - p ^ n * wittAt x G := by
  induction n with
  | zero => exact .inr ⟨F, .of_forall fun x => ⟨0, by ring⟩⟩
  | succ n ih =>
    refine ih.elim .inl fun ⟨G, hG⟩ => ?_
    by_cases h : e x₀ T ∣ familyAt p e x₀ x₀ (G.coeff 0)
    · obtain ⟨H, hH⟩ := exists_eventually_of_dvd he h h0
      refine .inr ⟨H, ?_⟩
      filter_upwards [hG, hH] with x ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + p ^ n * b, by linear_combination ha + p ^ n * hb⟩
    · refine .inl ⟨familyOf p e x₀ (T ^ n) * G.coeff 0, ?_⟩
      filter_upwards [hG, eventually_of_not_dvd he h] with x ⟨a, ha⟩ ⟨u, hu, b, hb⟩
      obtain ⟨q, hq⟩ := xi_dvd_p_pow_sub (p := p) (e x T) n
      refine ⟨u, hu, a + p ^ n * b + q * teichmuller p (familyAt p e x₀ x (G.coeff 0)) * u, ?_⟩
      have e1 : familyAt p e x₀ x (familyOf p e x₀ (T ^ n)) = e x T ^ n := map_pow (e x) T n
      rw [map_mul, e1, map_mul]
      linear_combination ha + p ^ n * hb +
        teichmuller p (familyAt p e x₀ x (G.coeff 0)) * u * hq

/-- Near a point at which it is not zero, the value of a Witt vector of local families is that of a
Teichmüller element. -/
theorem exists_eventually_of_not_xi_dvd (hF : ¬xi p (e x₀ T) ∣ wittAt x₀ F) :
    ∃ c : localFamilies p e x₀, familyAt p e x₀ x₀ c ≠ 0 ∧ ∀ᶠ x in 𝓝 x₀, ∃ u, IsUnit u ∧
      xi p (e x T) ∣ wittAt x F - teichmuller p (familyAt p e x₀ x c) * u := by
  by_cases h0 : e x₀ T = 0
  · have hc : familyAt p e x₀ x₀ (F.coeff 0) ≠ 0 := fun hc => by
      rw [h0, xi, teichmuller_zero, sub_zero, p_dvd_iff, map_coeff] at hF
      exact hF hc
    exact ⟨F.coeff 0, hc, eventually_of_not_dvd he (by rwa [h0, zero_dvd_iff])⟩
  · obtain ⟨n, hn⟩ := not_forall.1 (mt (xi_dvd_of_forall h0) hF)
    refine (exists_eventually_or he h0 F n).elim (fun ⟨c, hc⟩ => ⟨c, fun h => hF ?_, hc⟩)
      fun ⟨G, hG⟩ => ?_
    · obtain ⟨u, -, hu⟩ := hc.self_of_nhds
      rwa [h, teichmuller_zero, zero_mul, sub_zero] at hu
    · obtain ⟨g, hg⟩ := hG.self_of_nhds
      exact absurd ⟨g, wittAt x₀ G, by linear_combination hg⟩ hn

variable (ht : ∀ x, ¬IsUnit (e x T)) (hsep : ∀ x c, (∀ n : ℕ, e x T ^ n ∣ c) → c = 0)
include ht hsep

/-- If the value of a Witt vector of local families at `x₀` is at most that of a nonzero Teichmüller
element, then this holds near `x₀`. -/
theorem eventually_exists_of_exists {g : localFamilies p e x₀} (hg : familyAt p e x₀ x₀ g ≠ 0)
    (h : ∃ a, xi p (e x₀ T) ∣ wittAt x₀ F - teichmuller p (familyAt p e x₀ x₀ g) * a) :
    ∀ᶠ x in 𝓝 x₀, ∃ a, xi p (e x T) ∣ wittAt x F - teichmuller p (familyAt p e x₀ x g) * a := by
  obtain ⟨a, ha⟩ := h
  by_cases h0 : e x₀ T = 0
  · obtain ⟨y, hy⟩ := exists_eq_teichmuller_add F
    have hgc : familyAt p e x₀ x₀ g ∣ familyAt p e x₀ x₀ (F.coeff 0) := by
      rw [h0, xi, teichmuller_zero, sub_zero, p_dvd_iff, ← constantCoeff_apply, map_sub, map_mul,
        constantCoeff_apply, constantCoeff_apply, teichmuller_coeff_zero, map_coeff,
        sub_eq_zero] at ha
      exact ⟨_, ha⟩
    have hgt : familyAt p e x₀ x₀ g ∣ familyAt p e x₀ x₀ (familyOf p e x₀ T) :=
      (dvd_zero _).trans (dvd_of_eq h0.symm)
    filter_upwards [IsLocalFamily.eventually_dvd he (F.coeff 0).2 g.2 hgc hg,
      IsLocalFamily.eventually_dvd he (familyOf p e x₀ T).2 g.2 hgt hg]
      with x ⟨⟨b, hb⟩, _⟩ ⟨⟨d, hd⟩, _⟩
    refine ⟨teichmuller p b + teichmuller p d * wittAt x y, wittAt x y, ?_⟩
    have e1 : familyAt p e x₀ x (F.coeff 0) = familyAt p e x₀ x g * b := hb
    have e2 : e x T = familyAt p e x₀ x g * d := hd
    rw [wittAt_eq x hy, e1, xi, e2, map_mul, map_mul]
    ring
  · have hn : ∃ n : ℕ, familyAt p e x₀ x₀ g ∣ e x₀ T ^ n := by
      by_contra! hn
      exact hg (hsep x₀ _ fun n => (ValuationRing.dvd_total _ _).resolve_left (hn n))
    obtain ⟨n, hn⟩ := hn
    rcases exists_eventually_or he h0 F n with ⟨c, hc⟩ | ⟨G, hG⟩
    · have hgc : familyAt p e x₀ x₀ g ∣ familyAt p e x₀ x₀ c := by
        obtain ⟨_, ⟨u, rfl⟩, b, hb⟩ := hc.self_of_nhds
        obtain ⟨q, hq⟩ := ha
        refine dvd_of_dvd_sub (ht x₀) (hsep x₀) (g := a * ↑u⁻¹) ⟨(q - b) * ↑u⁻¹, ?_⟩
        linear_combination (hq - hb) * ↑u⁻¹ -
          teichmuller p (familyAt p e x₀ x₀ c) * u.mul_inv
      filter_upwards [hc, IsLocalFamily.eventually_dvd he c.2 g.2 hgc hg]
        with x ⟨u, _, hu⟩ ⟨⟨b, hb⟩, _⟩
      have e1 : familyAt p e x₀ x c = familyAt p e x₀ x g * b := hb
      exact ⟨teichmuller p b * u, by rwa [e1, map_mul, mul_assoc] at hu⟩
    · have hgt : familyAt p e x₀ x₀ g ∣ familyAt p e x₀ x₀ (familyOf p e x₀ (T ^ n)) :=
        hn.trans (dvd_of_eq (map_pow (e x₀) T n).symm)
      filter_upwards [hG, IsLocalFamily.eventually_dvd he (familyOf p e x₀ (T ^ n)).2 g.2 hgt hg]
        with x ⟨b, hb⟩ ⟨⟨d, hd⟩, _⟩
      have e1 : e x T ^ n = familyAt p e x₀ x g * d := (map_pow (e x) T n).symm.trans hd
      obtain ⟨q, hq⟩ := xi_dvd_p_pow_sub (p := p) (e x T) n
      rw [e1, map_mul] at hq
      exact ⟨teichmuller p d * wittAt x G, b + q * wittAt x G, by
        linear_combination hb + wittAt x G * hq⟩

/-- The set of the points at which the value of a Witt vector of local families `G` is nonzero and
at least that of `F` is a neighbourhood of `x₀` if it contains `x₀`. -/
theorem eventually_vle {G : WittVector p (localFamilies p e x₀)}
    (h : (valuativeRel (ht x₀) (hsep x₀)).vle (wittAt x₀ F) (wittAt x₀ G))
    (h0 : ¬(valuativeRel (ht x₀) (hsep x₀)).vle (wittAt x₀ G) 0) :
    ∀ᶠ x in 𝓝 x₀, (valuativeRel (ht x) (hsep x)).vle (wittAt x F) (wittAt x G) ∧
      ¬(valuativeRel (ht x) (hsep x)).vle (wittAt x G) 0 := by
  obtain ⟨a, q, hq⟩ := h
  obtain ⟨g, hg, hG⟩ := exists_eventually_of_not_xi_dvd he (F := G) fun h =>
    h0 ⟨0, by rwa [mul_zero, sub_zero]⟩
  have hF : ∃ a, xi p (e x₀ T) ∣ wittAt x₀ F - teichmuller p (familyAt p e x₀ x₀ g) * a := by
    obtain ⟨u, -, b, hb⟩ := hG.self_of_nhds
    exact ⟨u * a, q + b * a, by linear_combination hq + a * hb⟩
  filter_upwards [hG, eventually_exists_of_exists he ht hsep hg hF,
    IsLocalFamily.eventually_dvd he g.2 g.2 dvd_rfl hg] with x ⟨_, ⟨u, rfl⟩, b, hb⟩ ⟨d, c, hc⟩ hgx
  refine ⟨⟨↑u⁻¹ * d, c - b * (↑u⁻¹ * d), ?_⟩, fun ⟨z, hz⟩ => hgx.2 ?_⟩
  · linear_combination hc - ↑u⁻¹ * d * hb - teichmuller p (familyAt p e x₀ x g) * d * u.mul_inv
  · rw [zero_mul, sub_zero] at hz
    refine eq_zero_of_xi_dvd (ht x) (hsep x) (u.isUnit.dvd_mul_right.1 ?_)
    have h1 := hz.sub (Dvd.intro b hb.symm)
    rwa [sub_sub_cancel] at h1

attribute [local instance] WittVector.algebraOfAlgebra

/-- For a ring homomorphism `R → B` and elements `F` and `G` of `W(R)`, the points at which `G` is
nonzero and at least as large as `F` form an open set. -/
theorem isOpen_setOf_vle (k₀ : Type) [Field k₀] {R : Type} [CommRing R] [Algebra k₀ R] (f : R →+* B)
    (F G : RamifiedWittVector p k₀ (WittVector p k₀) (p : WittVector p k₀) R) :
    IsOpen {x | (valuativeRel (ht x) (hsep x)).vle (wittMap k₀ ((e x).comp f) F)
        (wittMap k₀ ((e x).comp f) G) ∧
      ¬(valuativeRel (ht x) (hsep x)).vle (wittMap k₀ ((e x).comp f) G) 0} := by
  refine isOpen_iff_mem_nhds.2 fun x₀ hx₀ => ?_
  have key (x : X) (F) : wittAt x (wittMap k₀ ((familyOf p e x₀).comp f) F) =
      wittMap k₀ ((e x).comp f) F := map_wittMap k₀ _ _ F
  refine (eventually_vle he ht hsep (F := wittMap k₀ ((familyOf p e x₀).comp f) F)
    (G := wittMap k₀ ((familyOf p e x₀).comp f) G) ?_ ?_).mono fun x hx => ?_
  · rw [key, key]
    exact hx₀.1
  · rw [key]
    exact hx₀.2
  · rwa [key, key] at hx

end ComplementaryLemmas.Untilt
