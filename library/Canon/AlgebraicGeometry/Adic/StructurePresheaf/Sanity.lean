import Canon.AlgebraicGeometry.Adic.StructurePresheaf
import Canon.AlgebraicGeometry.Adic.PreAdicSpace
import Canon.AlgebraicGeometry.Adic.Spectrum
import Canon.Lemmas.AdicSpace.NormPoint
import Canon.Lemmas.AdicSpace.RationalInclusion
import Canon.Lemmas.HuberRing.RationalBasis
import Mathlib.Topology.Sheaves.PUnit
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.CompletePartialOrder

/-!
# Tests for the structure presheaf of an adic spectrum

* The rational localisations: universal property, Huber's basis of neighbourhoods of `0`, and the
  values `ℤ_p⟨p/p⟩ = ℚ_p`, `R⟨1/1⟩ = R`, `K⟨T/s⟩ = 0` for an empty rational subset.
* The presheaves: sections over the whole space and over a rational subset, restriction maps,
  closedness of `𝒪_X⁺` in `𝒪_X`, and the values `𝒪_X⁺(X) = R⁺`, `ℤ_p ⊊ ℚ_p`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Limits

universe u

namespace Spa

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-! ### Rational presentations -/

/-- The source's case: finitely many elements `f₁, …, fₙ` generating the unit ideal, and a
denominator `g`, make a presentation. -/
abbrev RationalPresentation.ofSpanEqTop (T : Finset A) (s : A)
    (h : Ideal.span (T : Set A) = ⊤) : RationalPresentation A :=
  ⟨T, s, by rw [h]; exact isOpen_univ⟩

/-- The presentation `({1}, 1)` of the whole space `X = U(1/1)`. -/
abbrev RationalPresentation.one (A : Type u) [CommRing A] [TopologicalSpace A] :
    RationalPresentation A :=
  .ofSpanEqTop {1} 1 (by rw [Finset.coe_singleton, Ideal.span_singleton_one])

/-- Gives the source's notion back: over a ring with a unit `ϖ` such that `ϖⁿ → 0` (a Tate
ring, such as an affinoid `k`-algebra), the finite set `T` of a rational presentation generates
the unit ideal, as the source asks: the ideal `TA` is open, hence contains some `ϖⁿ`, which is a
unit. So over such rings the presentations are those of `RationalPresentation.ofSpanEqTop`. -/
theorem RationalPresentation.span_eq_top (p : RationalPresentation A) (ϖ : Aˣ)
    (hϖ : Filter.Tendsto (fun n : ℕ => (ϖ : A) ^ n) Filter.atTop (nhds 0)) :
    Ideal.span (p.T : Set A) = ⊤ := by
  obtain ⟨n, hn⟩ :=
    (hϖ.eventually_mem
      (p.isOpen_span.mem_nhds (Ideal.zero_mem (Ideal.span (p.T : Set A))))).exists
  exact Ideal.eq_top_of_isUnit_mem _ hn (ϖ.isUnit.pow n)

/-- Wider than the source: over `ℤ` with its discrete topology, which has no topologically
nilpotent unit, `({2}, 1)` is a presentation although `2` does not generate the unit ideal. -/
theorem RationalPresentation.exists_span_ne_top_int :
    ∃ p : RationalPresentation ℤ, p.T = {2} ∧ Ideal.span (p.T : Set ℤ) ≠ ⊤ := by
  refine ⟨⟨{2}, 1, isOpen_discrete _⟩, rfl, ?_⟩
  rw [Finset.coe_singleton, Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
  decide

/-- Non-example: over `ℚ_p` no presentation has `T = ∅`, nor `T = {0}`: the ideal `TA = 0` is
not open. -/
theorem RationalPresentation.exists_ne_zero_mem_padic (p : ℕ) [Fact p.Prime]
    (q : RationalPresentation ℚ_[p]) : ∃ t ∈ q.T, t ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : Ideal.span (q.T : Set ℚ_[p]) = ⊥ := Ideal.span_eq_bot.2 fun t ht => h t ht
  have hopen := q.isOpen_span
  rw [h0] at hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 rfl
  obtain ⟨x, hx0, hxε⟩ := NormedField.exists_norm_lt ℚ_[p] hε
  exact (norm_pos_iff.1 hx0) (hball (by rwa [Metric.mem_ball, dist_zero_right]))

/-- The presentation `(T ∪ {s}, s)` of `U(T/s)`. -/
abbrev RationalPresentation.insertDenom [IsTopologicalRing A] [DecidableEq A]
    (p : RationalPresentation A) : RationalPresentation A :=
  ⟨insert p.s p.T, p.s,
    Submodule.isOpen_mono (Ideal.span_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
      p.isOpen_span⟩

/-- Adding the denominator to `T` changes nothing: `A((T ∪ {s})/s)` and `A(T/s)` carry the same
topology, since `s/s = 1` is power-bounded in every ring topology. -/
theorem RationalPresentation.topology_insertDenom [IsTopologicalRing A] [DecidableEq A]
    (p : RationalPresentation A) : p.insertDenom.topology = p.topology := by
  have h1 (τ : RingTopology (Localization.Away p.s)) :
      @IsPowerBounded _ _ τ.toTopologicalSpace (1 : Localization.Away p.s) :=
    fun U hU => ⟨U, hU, fun v hv _ ⟨n, hn⟩ => by rw [← hn]; simpa using hv⟩
  simp only [RationalPresentation.topology, Finset.mem_insert, forall_eq_or_imp,
    IsLocalization.mk'_self, h1, true_and]

/-! ### The rational localisation `A(T/s)` -/

/-- The fraction `t/s` in `A(T/s)`. -/
abbrev RationalPresentation.frac (p : RationalPresentation A) (t : A) : p.AwayRing :=
  IsLocalization.mk' (Localization.Away p.s) t ⟨p.s, Submonoid.mem_powers p.s⟩

/-- Value: the ring underlying `A(T/s)` is the localisation `A[1/s]` of `A` at `s`. -/
theorem RationalPresentation.isLocalization_awayRing (p : RationalPresentation A) :
    IsLocalization.Away p.s p.AwayRing :=
  inferInstanceAs (IsLocalization.Away p.s (Localization.Away p.s))

/-- Characterisation: the topology of `A(T/s)` has the three properties that define it. It is
nonarchimedean, it makes `A → A(T/s)` continuous, and it makes every `t/s`, `t ∈ T`,
power-bounded: the infimum of the family of ring topologies with these three properties is
itself a member of the family, so it is the finest one. -/
theorem RationalPresentation.topology_mem (p : RationalPresentation A) :
    NonarchimedeanRing p.AwayRing ∧ Continuous (algebraMap A p.AwayRing) ∧
      ∀ t ∈ p.T, IsPowerBounded (p.frac t) := by
  refine ⟨{ is_nonarchimedean := fun U hU => ?_ }, ?_, fun t ht =>
    RingTopology.isBounded_sInf fun _ hτ => hτ.2.2 t ht⟩
  · have hU' : U ∈ @nhds (Localization.Away p.s) p.topology.toTopologicalSpace 0 := hU
    obtain ⟨G, hG, hGU⟩ := RingTopology.exists_addSubgroup_subset_sInf (fun _ hτ => hτ.1) hU'
    exact ⟨⟨G, hG⟩, hGU⟩
  · have hle : RingTopology.coinduced (algebraMap A (Localization.Away p.s)) ≤ p.topology :=
      le_sInf fun τ hτ => sInf_le (continuous_iff_coinduced_le.1 hτ.2.1)
    exact continuous_le_rng hle (RingTopology.coinduced_continuous _)

/-- The universal property of `A(T/s)`. Let `B` be a nonarchimedean topological ring and
`ψ : A[1/s] → B` a ring homomorphism whose restriction to `A` is continuous and which sends
every fraction `t/s`, `t ∈ T`, to a power-bounded element. Then `ψ` is continuous on `A(T/s)`. -/
theorem RationalPresentation.continuous_of_isPowerBounded (p : RationalPresentation A)
    {B : Type*} [CommRing B] [TopologicalSpace B] [NonarchimedeanRing B]
    (ψ : p.AwayRing →+* B)
    (hψ : Continuous fun a : A => ψ (algebraMap A p.AwayRing a))
    (hT : ∀ t ∈ p.T, IsPowerBounded (ψ (p.frac t))) : Continuous ψ := by
  have hle : p.topology ≤ RingTopology.induced ψ :=
    sInf_le ⟨fun U hU => RingTopology.exists_addSubgroup_subset_induced ψ (fun W hW => by
        obtain ⟨V, hV⟩ := NonarchimedeanRing.is_nonarchimedean W hW
        exact ⟨V.toAddSubgroup, V.isOpen, hV⟩) hU,
      continuous_induced_rng.2 hψ, fun t ht => RingTopology.isPowerBounded_induced ψ (hT t ht)⟩
  exact continuous_le_dom hle (RingTopology.continuous_induced ψ)

/-- Link: the topology of `A(T/s)` is the topology `rationalLocalizationTopology` of
`Canon.AlgebraicGeometry.Adic.Spectrum`, and the completed ring `A⟨T/s⟩` with the map
`A → A⟨T/s⟩` is the ring `Spa.RationalCompletion` with the map `Spa.toRationalCompletion` of
`Canon.AlgebraicGeometry.Adic.PreAdicSpace`; these have the same definitions. -/
theorem RationalPresentation.eq_rationalCompletion (p : RationalPresentation A) :
    p.topology = rationalLocalizationTopology p.T p.s ∧
      p.CompletedRing = RationalCompletion p.T p.s ∧
        p.toCompletedRing = toRationalCompletion p.T p.s :=
  ⟨rfl, rfl, rfl⟩

/-- Value (the whole space): if `s` is a unit of a nonarchimedean ring `A`, with inverse `u`,
and every `t/s = t * u`, `t ∈ T`, is power-bounded in `A`, then `A(T/s)` is `A` as a topological
ring: the ring isomorphism `A → A[1/s]` is a homeomorphism. -/
theorem RationalPresentation.isHomeomorph_algebraMap_of_isUnit [NonarchimedeanRing A]
    (p : RationalPresentation A) {u : A} (hu : p.s * u = 1)
    (hT : ∀ t ∈ p.T, IsPowerBounded (t * u)) :
    IsHomeomorph (algebraMap A p.AwayRing) := by
  have h := Localization.Away.isHomeomorph_algebraMap_unitRingTopology
    (IsUnit.of_mul_eq_one _ hu)
  rw [← rationalLocalizationTopology_eq_unitRingTopology (fun W hW => by
    obtain ⟨V, hV⟩ := NonarchimedeanRing.is_nonarchimedean W hW
    exact ⟨V.toAddSubgroup, V.isOpen, hV⟩) p.T hu hT] at h
  exact h

/-- The presentation `({p}, p)` over `ℤ_p`: the ideal `pℤ_p` is open. Its rational subset
`{|p| ≤ |p| ≠ 0}` is the generic fibre of `Spa ℤ_p`, and `p` is not a unit of `ℤ_p`. -/
def padicPresentation (p : ℕ) [Fact p.Prime] : RationalPresentation ℤ_[p] where
  T := {(p : ℤ_[p])}
  s := p
  isOpen_span := by
    have h : (Ideal.span ((({(p : ℤ_[p])} : Finset ℤ_[p]) : Set ℤ_[p])) : Set ℤ_[p]) =
        Metric.ball 0 1 := by
      ext x
      simp [Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
    rw [h]
    exact Metric.isOpen_ball

/-- Value (a computed rational localisation): `ℤ_p(p/p) = ℚ_p`. The ring isomorphism
`ℤ_p[1/p] → ℚ_p` is a homeomorphism from the rational localisation to `ℚ_p` with its `p`-adic
topology; so the topology is neither discrete nor indiscrete. -/
theorem isHomeomorph_awayLift_padicPresentation (p : ℕ) [Fact p.Prime] :
    IsHomeomorph fun x : (padicPresentation p).AwayRing => PadicInt.awayLift p x := by
  have h := RingTopology.isHomeomorph_induced (PadicInt.awayLift p) (PadicInt.bijective_awayLift p)
  rw [← PadicInt.rationalLocalizationTopology_eq_induced_awayLift] at h
  exact h

/-- Non-example for discreteness: the topology of a rational localisation is the finest among
the nonarchimedean ring topologies with the two continuity conditions, which need not be
discrete: `ℤ_p(p/p)` is not discrete. -/
theorem not_discreteTopology_awayRing_padicPresentation (p : ℕ) [Fact p.Prime] :
    ¬ DiscreteTopology (padicPresentation p).AwayRing := by
  intro h
  have h0 : IsOpen ({0} : Set (padicPresentation p).AwayRing) := isOpen_discrete _
  have h1 := (isHomeomorph_awayLift_padicPresentation p).isOpenMap _ h0
  rw [Set.image_singleton] at h1
  exact not_isOpen_singleton _ h1

/-- Non-example for discreteness on the whole space: `ℤ_p(1/1)`, which is `ℤ_p` as a ring, is not
discrete, as the powers of `p` tend to `0` in it.  The discrete topology does not have the
properties of `topology_mem`: the map from `ℤ_p` to `ℤ_p` with it is not continuous. -/
theorem not_discreteTopology_awayRing_one_padic (p : ℕ) [Fact p.Prime] :
    ¬ DiscreteTopology (RationalPresentation.one ℤ_[p]).AwayRing := by
  intro h
  have hc := (RationalPresentation.one ℤ_[p]).topology_mem.2.1
  have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)
  obtain ⟨n, hn⟩ := (((hc.tendsto 0).comp h0).eventually
    ((isOpen_discrete {x | x = algebraMap ℤ_[p] _ 0}).mem_nhds rfl)).exists
  have : IsLocalization.Away (1 : ℤ_[p]) (RationalPresentation.one ℤ_[p]).AwayRing :=
    (RationalPresentation.one ℤ_[p]).isLocalization_awayRing
  exact pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    (IsLocalization.injective (RationalPresentation.one ℤ_[p]).AwayRing
      (powers_le_nonZeroDivisors_of_noZeroDivisors (one_ne_zero (α := ℤ_[p]))) hn)

/-! ### The completed ring `A⟨T/s⟩` -/

/-- The map `A → A⟨T/s⟩` is continuous. -/
theorem RationalPresentation.continuous_toCompletedRing (p : RationalPresentation A) :
    Continuous p.toCompletedRing :=
  (UniformSpace.Completion.continuous_coe p.AwayRing).comp p.topology_mem.2.1

/-- Characterisation: `A⟨T/s⟩` is a nonarchimedean ring; it is complete and Hausdorff by
construction. -/
theorem RationalPresentation.nonarchimedeanRing_completedRing (p : RationalPresentation A) :
    NonarchimedeanRing p.CompletedRing :=
  haveI := p.topology_mem.1
  inferInstance

/-- Uniqueness in the universal property: two continuous ring homomorphisms from `A⟨T/s⟩` to a
Hausdorff topological ring that agree on `A` are equal; they agree on `A[1/s]`, which is dense. -/
theorem RationalPresentation.completedRing_hom_ext (p : RationalPresentation A) {B : Type*}
    [CommRing B] [TopologicalSpace B] [T2Space B] (φ ψ : p.CompletedRing →+* B)
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : φ.comp p.toCompletedRing = ψ.comp p.toCompletedRing) : φ = ψ := by
  have := p.isLocalization_awayRing
  have hloc : φ.comp (UniformSpace.Completion.coeRingHom (α := p.AwayRing)) =
      ψ.comp (UniformSpace.Completion.coeRingHom (α := p.AwayRing)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers p.s)
    rw [RingHom.comp_assoc, RingHom.comp_assoc]
    exact h
  exact RingHom.ext (UniformSpace.Completion.ext' hφ hψ fun a => RingHom.congr_fun hloc a)

/-- The universal property of `A⟨T/s⟩` and of the map `A → A⟨T/s⟩`, among complete rings over
`A` in which `s` is invertible and the `t/s` are power-bounded. Let `B` be a complete Hausdorff
nonarchimedean ring and `f : A → B` a continuous ring homomorphism such that `f s` has an
inverse `u` and every `f t * u`, `t ∈ T`, is power-bounded. Then `f` factors through exactly
one continuous ring homomorphism `A⟨T/s⟩ → B`. -/
theorem RationalPresentation.existsUnique_lift (p : RationalPresentation A) {B : Type*}
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B]
    [T0Space B] (f : A →+* B) (hf : Continuous f) (u : B) (hu : f p.s * u = 1)
    (hb : ∀ t ∈ p.T, IsPowerBounded (f t * u)) :
    ∃! φ : p.CompletedRing →+* B, Continuous φ ∧ φ.comp p.toCompletedRing = f := by
  have hs : IsUnit (f p.s) := IsUnit.of_mul_eq_one u hu
  let g : p.AwayRing →+* B :=
    IsLocalization.Away.lift (S := Localization.Away p.s) p.s hs
  have hg : g.comp (algebraMap A p.AwayRing) = f :=
    IsLocalization.Away.lift_comp (S := Localization.Away p.s) p.s hs
  have hgt : ∀ t : A, g (p.frac t) = f t * u := by
    intro t
    change IsLocalization.lift _ (IsLocalization.mk' (Localization.Away p.s) t
      (⟨p.s, Submonoid.mem_powers p.s⟩ : Submonoid.powers p.s)) = f t * u
    rw [IsLocalization.lift_mk'_spec]
    change f t = f p.s * (f t * u)
    rw [mul_left_comm, hu, mul_one]
  have hgc : Continuous g := p.continuous_of_isPowerBounded g
    (by
      have h : (fun a : A => g (algebraMap A p.AwayRing a)) = f :=
        funext fun a => RingHom.congr_fun hg a
      rw [h]
      exact hf)
    (fun t ht => by rw [hgt]; exact hb t ht)
  refine ⟨UniformSpace.Completion.extensionHom g hgc,
    ⟨UniformSpace.Completion.continuous_extension, ?_⟩, fun φ hφ => ?_⟩
  · ext a
    change UniformSpace.Completion.extensionHom g hgc
      ((algebraMap A p.AwayRing a : p.AwayRing) : p.CompletedRing) = f a
    rw [UniformSpace.Completion.extensionHom_coe]
    exact RingHom.congr_fun hg a
  · refine p.completedRing_hom_ext _ _ hφ.1 UniformSpace.Completion.continuous_extension ?_
    rw [hφ.2]
    ext a
    change f a = UniformSpace.Completion.extensionHom g hgc
      ((algebraMap A p.AwayRing a : p.AwayRing) : p.CompletedRing)
    rw [UniformSpace.Completion.extensionHom_coe]
    exact (RingHom.congr_fun hg a).symm

/-- Independence of the presentation: if `s` is invertible in `A⟨T'/s'⟩` with the `t/s`,
`t ∈ T`, power-bounded there, and `s'` is invertible in `A⟨T/s⟩` with the `t'/s'`, `t' ∈ T'`,
power-bounded there, then `A⟨T/s⟩` and `A⟨T'/s'⟩` are isomorphic topological rings over `A`. -/
theorem RationalPresentation.exists_ringEquiv_completedRing (p q : RationalPresentation A)
    (u : q.CompletedRing) (hu : q.toCompletedRing p.s * u = 1)
    (hb : ∀ t ∈ p.T, IsPowerBounded (q.toCompletedRing t * u))
    (v : p.CompletedRing) (hv : p.toCompletedRing q.s * v = 1)
    (hc : ∀ t ∈ q.T, IsPowerBounded (p.toCompletedRing t * v)) :
    ∃ e : p.CompletedRing ≃+* q.CompletedRing, Continuous e ∧ Continuous e.symm ∧
      (e : p.CompletedRing →+* q.CompletedRing).comp p.toCompletedRing = q.toCompletedRing := by
  have := p.nonarchimedeanRing_completedRing
  have := q.nonarchimedeanRing_completedRing
  obtain ⟨φ, ⟨hφ, hφf⟩, -⟩ := p.existsUnique_lift q.toCompletedRing q.continuous_toCompletedRing
    u hu hb
  obtain ⟨ψ, ⟨hψ, hψf⟩, -⟩ := q.existsUnique_lift p.toCompletedRing p.continuous_toCompletedRing
    v hv hc
  have h₁ : φ.comp ψ = RingHom.id q.CompletedRing :=
    q.completedRing_hom_ext _ _ (hφ.comp hψ) continuous_id
      (by rw [RingHom.comp_assoc, hψf, hφf, RingHom.id_comp])
  have h₂ : ψ.comp φ = RingHom.id p.CompletedRing :=
    p.completedRing_hom_ext _ _ (hψ.comp hφ) continuous_id
      (by rw [RingHom.comp_assoc, hφf, hψf, RingHom.id_comp])
  exact ⟨RingEquiv.ofRingHom φ ψ h₁ h₂, hφ, hψ, hφf⟩

/-- Value (a computed completed ring): `ℤ_p⟨p/p⟩ = ℚ_p`, as topological rings, and the map
`ℤ_p → ℤ_p⟨p/p⟩` is the inclusion of `ℤ_p` in `ℚ_p`. -/
theorem exists_ringEquiv_completedRing_padicPresentation (p : ℕ) [Fact p.Prime] :
    ∃ e : (padicPresentation p).CompletedRing ≃+* ℚ_[p], Continuous e ∧ Continuous e.symm ∧
      ∀ a : ℤ_[p], e ((padicPresentation p).toCompletedRing a) = a := by
  obtain ⟨e, he, he', hcoe⟩ := UniformSpace.Completion.exists_ringEquiv_of_isHomeomorph
    (L := (padicPresentation p).AwayRing) (PadicInt.awayLift p)
    (isHomeomorph_awayLift_padicPresentation p)
  exact ⟨e, he, he', fun a => (hcoe _).trans (PadicInt.awayLift_algebraMap p a)⟩

/-- Value (the whole space, over a complete ring): for a complete Hausdorff nonarchimedean ring
`R`, the completed ring `R⟨1/1⟩` of the presentation `({1}, 1)` is `R` itself, as a topological
ring, and `R → R⟨1/1⟩` is the identity. -/
theorem RationalPresentation.exists_ringEquiv_completedRing_one (R : Type u) [CommRing R]
    [UniformSpace R] [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T0Space R] :
    ∃ e : (RationalPresentation.one R).CompletedRing ≃+* R, Continuous e ∧ Continuous e.symm ∧
      ∀ a : R, e ((RationalPresentation.one R).toCompletedRing a) = a := by
  have hone : IsPowerBounded (1 : R) := fun U hU =>
    ⟨U, hU, fun v hv _ ⟨n, hn⟩ => by rw [← hn]; simpa using hv⟩
  have hhom := (RationalPresentation.one R).isHomeomorph_algebraMap_of_isUnit (u := 1)
    (mul_one 1) (fun t ht => by rw [Finset.mem_singleton.1 ht, mul_one]; exact hone)
  let ψ : (RationalPresentation.one R).AwayRing ≃+* R :=
    (RingEquiv.ofBijective (algebraMap R (RationalPresentation.one R).AwayRing)
      hhom.bijective).symm
  have hψ : IsHomeomorph (ψ : (RationalPresentation.one R).AwayRing →+* R) := by
    have h := (hhom.homeomorph _).symm.isHomeomorph
    have he : ((hhom.homeomorph _).symm : (RationalPresentation.one R).AwayRing → R) =
        (ψ : (RationalPresentation.one R).AwayRing →+* R) := funext fun y =>
      hhom.bijective.1 (((hhom.homeomorph _).apply_symm_apply y).trans
        (ψ.symm_apply_apply y).symm)
    rwa [he] at h
  obtain ⟨e, he, he', hcoe⟩ := UniformSpace.Completion.exists_ringEquiv_of_isHomeomorph
    (ψ : (RationalPresentation.one R).AwayRing →+* R) hψ
  exact ⟨e, he, he', fun a => (hcoe _).trans (ψ.apply_symm_apply a)⟩

/-- Value (an empty rational subset): over a normed field `K`, if `s ≠ 0` and some `t ∈ T` has
`‖s‖ < ‖t‖`, no point satisfies `|t| ≤ |s| ≠ 0`; then `K(T/s)` is indiscrete, since `t/s`
cannot be power-bounded otherwise, and the completed ring `K⟨T/s⟩` is the zero ring. -/
theorem RationalPresentation.subsingleton_completedRing_of_norm_lt {K : Type u} [NormedField K]
    (p : RationalPresentation K) {t : K} (ht : t ∈ p.T) (hs : p.s ≠ 0) (hst : ‖p.s‖ < ‖t‖) :
    p.topology = ⊤ ∧ Subsingleton p.CompletedRing := by
  have ht0 : t ≠ 0 := fun h => by
    rw [h, norm_zero] at hst
    exact absurd hst (not_lt.2 (norm_nonneg p.s))
  have htop : p.topology = ⊤ := by
    refine rationalLocalizationTopology_eq_top_of_mul_eq_one p.T (mul_inv_cancel₀ hs) ht
      (y := p.s * t⁻¹) (by field_simp) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_)
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 ht0)]
    exact hst
  refine ⟨htop, ?_⟩
  have hcoe : ∀ a : p.AwayRing, (a : p.CompletedRing) = 0 := by
    have hC : IsClosed {a : p.AwayRing | (a : p.CompletedRing) = 0} :=
      isClosed_eq (UniformSpace.Completion.continuous_coe _) continuous_const
    have hO : @IsOpen (Localization.Away p.s) (⊤ : RingTopology _).toTopologicalSpace
        {a : p.AwayRing | (a : p.CompletedRing) = 0}ᶜ := htop ▸ hC.isOpen_compl
    rw [RingTopology.toTopologicalSpace_top, isOpen_top_iff] at hO
    rcases hO with h | h
    · exact fun a => Set.eq_univ_iff_forall.1 (Set.compl_empty_iff.1 h) a
    · exact absurd UniformSpace.Completion.coe_zero
        (Set.eq_empty_iff_forall_notMem.1 (Set.compl_univ_iff.1 h) 0)
  have hall : ∀ x : p.CompletedRing, x = 0 := fun x =>
    UniformSpace.Completion.induction_on x (isClosed_eq continuous_id continuous_const) hcoe
  exact ⟨fun x y => (hall x).trans (hall y).symm⟩

/-- Value (the empty rational subset): let `K` be a nonarchimedean field and `(T, s)` a
presentation with `U(T/s) = ∅` in `Spa(K, K⁺)`, that is, with `s = 0` or `‖s‖ < ‖t‖` for some
`t ∈ T`. Then the ring `K(T/s)` is indiscrete: its open subsets are the empty set and the whole
ring. -/
theorem RationalPresentation.isOpen_awayRing_iff_of_rationalOpen_eq_empty {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] (P : HuberPair K)
    (p : RationalPresentation K) (h : rationalOpen P p.T p.s = ∅) (U : Set p.AwayRing) :
    IsOpen U ↔ U = ∅ ∨ U = Set.univ := by
  by_cases hs : p.s = 0
  · have h0 : (0 : K) ∈ Submonoid.powers p.s := hs ▸ Submonoid.mem_powers p.s
    have : Subsingleton p.AwayRing :=
      IsLocalization.subsingleton (S := Localization.Away p.s) h0
    refine ⟨fun _ => ?_, ?_⟩
    · rcases U.eq_empty_or_nonempty with hU | ⟨y, hy⟩
      · exact Or.inl hU
      · exact Or.inr (Set.eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy)
    · rintro (rfl | rfl)
      · exact isOpen_empty
      · exact isOpen_univ
  · obtain ⟨t, ht, hst⟩ := ((rationalOpen_eq_empty_iff P p.T p.s).1 h).resolve_left hs
    have htop := (p.subsingleton_completedRing_of_norm_lt ht hs hst).1
    have hU (V : Set (Localization.Away p.s)) :
        @IsOpen _ p.topology.toTopologicalSpace V ↔ V = ∅ ∨ V = Set.univ := by
      rw [htop, RingTopology.toTopologicalSpace_top, isOpen_top_iff]
    exact hU U

/-- Value (the empty rational subset): for a nonarchimedean field `K` and a presentation
`(T, s)` with `U(T/s) = ∅` in `Spa(K, K⁺)`, the completed ring `K⟨T/s⟩` is the zero ring. -/
theorem RationalPresentation.subsingleton_completedRing_of_rationalOpen_eq_empty {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] (P : HuberPair K)
    (p : RationalPresentation K) (h : rationalOpen P p.T p.s = ∅) :
    Subsingleton p.CompletedRing := by
  by_cases hs : p.s = 0
  · have h0 : (0 : K) ∈ Submonoid.powers p.s := hs ▸ Submonoid.mem_powers p.s
    have : Subsingleton p.AwayRing :=
      IsLocalization.subsingleton (S := Localization.Away p.s) h0
    refine subsingleton_of_zero_eq_one ?_
    rw [← UniformSpace.Completion.coe_zero, ← UniformSpace.Completion.coe_one,
      Subsingleton.elim (0 : p.AwayRing) 1]
  · obtain ⟨t, ht, hst⟩ := ((rationalOpen_eq_empty_iff P p.T p.s).1 h).resolve_left hs
    exact (p.subsingleton_completedRing_of_norm_lt ht hs hst).2

/-- Value (the empty rational subset): for a nonarchimedean field `K` and a presentation
`(T, s)` with `U(T/s) = ∅` in `Spa(K, K⁺)`, the map `K → K⟨T/s⟩` is zero. -/
theorem RationalPresentation.toCompletedRing_eq_zero_of_rationalOpen_eq_empty {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] (P : HuberPair K)
    (p : RationalPresentation K) (h : rationalOpen P p.T p.s = ∅) (a : K) :
    p.toCompletedRing a = 0 :=
  (p.subsingleton_completedRing_of_rationalOpen_eq_empty P h).elim _ _

/-- Gives the source's notion back: Huber's description of `A(T/s)`, which is the source's
definition of the topology. For an open subring `A₀` of `A` with a finitely generated ideal of
definition `I`, the subgroups `Iⁿ · A₀[T/s]`, generated by the products of the image of `Iⁿ`
with the subring `A₀[T/s]` generated by the image of `A₀` and the `t/s`, `t ∈ T`, form a basis
of neighbourhoods of `0` in `A(T/s)`; in particular `A₀[T/s]` is open. When `I` is generated by
a topologically nilpotent unit `ϖ` these are the sets `a · R₀[f₁/g, …, fₙ/g]` with `a = ϖⁿ`.
The proof uses that the ideal `TA` is open. -/
theorem RationalPresentation.nhds_zero_hasBasis [IsTopologicalRing A]
    (p : RationalPresentation A) (A₀ : Subring A) (hA₀ : IsOpen (A₀ : Set A)) (I : Ideal A₀)
    (hI : I.FG) (hIa : IsAdic I) :
    (nhds (0 : p.AwayRing)).HasBasis (fun _ : ℕ => True) fun n =>
      (AddSubgroup.closure {z : p.AwayRing | ∃ i ∈ I ^ n, ∃ r ∈ Subring.closure
        (algebraMap A p.AwayRing '' (A₀ : Set A) ∪ p.frac '' (p.T : Set A)),
        z = algebraMap A p.AwayRing (i : A) * r} : Set p.AwayRing) :=
  rationalLocalizationTopology_hasBasis p.T p.s p.isOpen_span A₀ hA₀ I hI hIa

/-- Gives the source's notion back: in the situation of the previous test, the subring
`A₀[T/s]` of `A(T/s)`, generated by the image of the ring of definition `A₀` and the fractions
`t/s`, `t ∈ T`, is open and bounded, as a ring of definition is; it is the source's
`R₀[f₁/g, …, fₙ/g]`. -/
theorem RationalPresentation.isOpen_isBounded_closure [IsTopologicalRing A]
    (p : RationalPresentation A) (A₀ : Subring A) (hA₀ : IsOpen (A₀ : Set A)) (I : Ideal A₀)
    (hI : I.FG) (hIa : IsAdic I) :
    IsOpen (Subring.closure (algebraMap A p.AwayRing '' (A₀ : Set A) ∪
        p.frac '' (p.T : Set A)) : Set p.AwayRing) ∧
      TopologicalRing.IsBounded (Subring.closure (algebraMap A p.AwayRing '' (A₀ : Set A) ∪
        p.frac '' (p.T : Set A)) : Set p.AwayRing) := by
  have hb := p.nhds_zero_hasBasis A₀ hA₀ I hI hIa
  set R₀ : Subring p.AwayRing := Subring.closure
    (algebraMap A p.AwayRing '' (A₀ : Set A) ∪ p.frac '' (p.T : Set A)) with hR₀
  refine ⟨?_, fun U hU => ?_⟩
  · have h0 : (AddSubgroup.closure {z : p.AwayRing | ∃ i ∈ I ^ 0, ∃ r ∈ R₀,
        z = algebraMap A p.AwayRing (i : A) * r} : Set p.AwayRing) ⊆ R₀ := by
      have hle : AddSubgroup.closure {z : p.AwayRing | ∃ i ∈ I ^ 0, ∃ r ∈ R₀,
          z = algebraMap A p.AwayRing (i : A) * r} ≤ R₀.toAddSubgroup :=
        (AddSubgroup.closure_le _).2 fun z ⟨i, _, r, hr, hz⟩ => hz ▸
          R₀.mul_mem (Subring.subset_closure (Or.inl ⟨i, i.2, rfl⟩)) hr
      exact hle
    exact AddSubgroup.isOpen_of_mem_nhds R₀.toAddSubgroup
      (Filter.mem_of_superset (hb.mem_of_mem (i := 0) trivial) h0)
  · obtain ⟨n, -, hn⟩ := hb.mem_iff.1 hU
    refine ⟨_, hb.mem_of_mem (i := n) trivial, fun v hv s hs => hn ?_⟩
    refine AddSubgroup.closure_induction (p := fun v _ => v * s ∈ AddSubgroup.closure
      {z : p.AwayRing | ∃ i ∈ I ^ n, ∃ r ∈ R₀, z = algebraMap A p.AwayRing (i : A) * r})
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, hi, r, hr, rfl⟩
      exact AddSubgroup.subset_closure ⟨i, hi, r * s, R₀.mul_mem hr hs, mul_assoc _ _ _⟩
    · rw [zero_mul]
      exact AddSubgroup.zero_mem _
    · intro a b _ _ ha hb'
      rw [add_mul]
      exact AddSubgroup.add_mem _ ha hb'
    · intro a _ ha
      rw [neg_mul]
      exact AddSubgroup.neg_mem _ ha

/-- Gives the source's notion back: when `T` generates the unit ideal, as in the source, the
ring `A[1/s]` underlying `A(T/s)` is generated over `A` by the fractions `t/s`, `t ∈ T`; it is
the source's subring `R[f₁/g, …, fₙ/g]` of `R[g⁻¹]`. -/
theorem RationalPresentation.adjoin_frac_eq_top (p : RationalPresentation A)
    (h : Ideal.span (p.T : Set A) = ⊤) :
    Algebra.adjoin A (p.frac '' (p.T : Set A)) = ⊤ := by
  let L := Localization.Away p.s
  let φ : A →+* L := algebraMap A L
  let u : L := IsLocalization.mk' L (1 : A) ⟨p.s, Submonoid.mem_powers p.s⟩
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1
    ((Ideal.eq_top_iff_one _).1 h : (1 : A) ∈ Ideal.span (p.T : Set A))
  have hfr : ∀ t : A, IsLocalization.mk' L t (⟨p.s, Submonoid.mem_powers p.s⟩ :
      Submonoid.powers p.s) = φ t * u := fun t => IsLocalization.mk'_eq_mul_mk'_one t _
  have hus : u * φ p.s = 1 := by
    rw [mul_comm]
    have h3 := IsLocalization.mk'_spec' L (1 : A) ⟨p.s, Submonoid.mem_powers p.s⟩
    rw [map_one] at h3
    exact h3
  have hinv : (show p.AwayRing from u) ∈ Algebra.adjoin A (p.frac '' (p.T : Set A)) := by
    have h1 : u = ∑ t ∈ p.T, φ (c t) * IsLocalization.mk' L t (⟨p.s, Submonoid.mem_powers p.s⟩ :
        Submonoid.powers p.s) := by
      have h2 : ∑ t ∈ p.T, φ (c t) * IsLocalization.mk' L t (⟨p.s, Submonoid.mem_powers p.s⟩ :
          Submonoid.powers p.s) = φ (∑ t ∈ p.T, c t • t) * u := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hfr t, smul_eq_mul, map_mul, mul_assoc]
      rw [h2, hc, map_one, one_mul]
    rw [h1]
    exact Subalgebra.sum_mem _ fun t ht => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin ⟨t, ht, rfl⟩)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨⟨a, _, k, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers p.s)
    (show L from x)
  have hx : IsLocalization.mk' L a (⟨p.s ^ k, k, rfl⟩ : Submonoid.powers p.s) = φ a * u ^ k := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, map_pow, mul_assoc, ← mul_pow, hus, one_pow, mul_one]
  show (show p.AwayRing from IsLocalization.mk' L a
    (⟨p.s ^ k, k, rfl⟩ : Submonoid.powers p.s)) ∈ Algebra.adjoin A (p.frac '' (p.T : Set A))
  rw [hx]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ hinv k)

/-! ### Sections of the structure presheaf -/

/-- Characterisation: `𝒪_X(W)` is closed in the product of the `A⟨T/s⟩`. -/
theorem structureSections_isClosed (P : HuberPair A) (W : Set (Spa P)) :
    IsClosed (structureSections P W :
      Set (∀ p : {p : RationalPresentation A // rationalOpen P p.T p.s ⊆ W}, p.1.CompletedRing)) :=
  isClosed_of_closure_subset fun _ hf p q h φ hφ hc =>
    closure_minimal (s := (structureSections P W : Set _))
      (t := {g : ∀ p : {p : RationalPresentation A // rationalOpen P p.T p.s ⊆ W},
        p.1.CompletedRing | φ (g p) = g q})
      (fun _ hg => hg p q h φ hφ hc)
      (isClosed_eq (hφ.comp (continuous_apply p)) (continuous_apply q)) hf

/-- Characterisation: `𝒪_X(W)` is a complete topological ring. -/
theorem structureSections_completeSpace (P : HuberPair A) (W : Set (Spa P)) :
    CompleteSpace (structureSections P W) :=
  (structureSections_isClosed P W).completeSpace_coe

/-- The section of `𝒪_X` over `W` defined by an element `a` of `A`: its component at `(T, s)`
is the image of `a` in `A⟨T/s⟩`. -/
def structureSections.const (P : HuberPair A) (W : Set (Spa P)) : A →+* structureSections P W where
  toFun a := ⟨fun q => q.1.toCompletedRing a, fun _ _ _ _ _ hc => RingHom.congr_fun hc a⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

/-- Value of `𝒪_X` on a rational subset: let `(T₀, s₀)` be a presentation with `U(T₀/s₀) ⊆ W`
such that every presentation `(T, s)` with `U(T/s) ⊆ W` has `U(T/s) ⊆ U(T₀/s₀)` and receives a
continuous ring homomorphism `A⟨T₀/s₀⟩ → A⟨T/s⟩` over `A`. Then evaluation at `(T₀, s₀)` is a
bijection from `𝒪_X(W)` onto `A⟨T₀/s₀⟩`: the inverse limit is the value at the largest rational
subset. -/
theorem structureSections_bijective_of_forall_exists (P : HuberPair A) (W : Set (Spa P))
    (p₀ : RationalPresentation A) (h₀ : rationalOpen P p₀.T p₀.s ⊆ W)
    (h : ∀ q : RationalPresentation A, rationalOpen P q.T q.s ⊆ W →
      rationalOpen P q.T q.s ⊆ rationalOpen P p₀.T p₀.s ∧
        ∃ φ : p₀.CompletedRing →+* q.CompletedRing, Continuous φ ∧
          φ.comp p₀.toCompletedRing = q.toCompletedRing) :
    Function.Bijective fun f : structureSections P W => f.1 ⟨p₀, h₀⟩ := by
  choose hsub φ hφc hφ using h
  have key : ∀ (f : structureSections P W) q, f.1 q = φ q.1 q.2 (f.1 ⟨p₀, h₀⟩) := fun f q =>
    (f.2 ⟨p₀, h₀⟩ q (hsub q.1 q.2) (φ q.1 q.2) (hφc q.1 q.2) (hφ q.1 q.2)).symm
  refine ⟨fun f g hfg => Subtype.ext (funext fun q => ?_), fun x => ?_⟩
  · rw [key f q, key g q]
    exact congrArg (φ q.1 q.2) hfg
  · refine ⟨⟨fun q => φ q.1 q.2 x, ?_⟩, ?_⟩
    · intro p q _ ψ hψ hc
      have h1 := p₀.completedRing_hom_ext (ψ.comp (φ p.1 p.2)) (φ q.1 q.2)
        (hψ.comp (hφc p.1 p.2)) (hφc q.1 q.2)
        (by rw [RingHom.comp_assoc, hφ p.1 p.2, hc, hφ q.1 q.2])
      exact RingHom.congr_fun h1 x
    · have h1 := p₀.completedRing_hom_ext (φ p₀ h₀) (RingHom.id _) (hφc p₀ h₀)
        continuous_id (by rw [hφ p₀ h₀, RingHom.id_comp])
      exact RingHom.congr_fun h1 x

/-- Value (global sections): evaluation at the presentation `({1}, 1)` of the whole space is a
bijection from `𝒪_X(X)` onto `A⟨1/1⟩`. -/
theorem structureSections_univ_bijective (P : HuberPair A) :
    Function.Bijective fun f : structureSections P Set.univ =>
      f.1 ⟨RationalPresentation.one A, Set.subset_univ _⟩ := by
  refine structureSections_bijective_of_forall_exists P Set.univ (RationalPresentation.one A)
    (Set.subset_univ _) fun q _ => ⟨fun x _ => ⟨fun t ht => ?_, ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 ht]
    exact @ValuativeRel.vle_refl A _ x.1 1
  · exact @ValuativeRel.not_vle_one_zero A _ x.1
  · have := q.nonarchimedeanRing_completedRing
    obtain ⟨φ, hφ, -⟩ := (RationalPresentation.one A).existsUnique_lift q.toCompletedRing
      q.continuous_toCompletedRing 1 (by rw [map_one, mul_one]) (fun t ht => by
        rw [Finset.mem_singleton.1 ht, map_one, mul_one]
        exact fun U hU => ⟨U, hU, fun v hv _ ⟨n, hn⟩ => by rw [← hn]; simpa using hv⟩)
    exact ⟨φ, hφ⟩

/-- Value (global sections over a complete ring): for a complete Hausdorff nonarchimedean ring
`R` and `X = Spa(R, R⁺)`, the ring `𝒪_X(X)` is `R`: every global section is the section
defined by exactly one element of `R`. -/
theorem structureSections_const_univ_bijective (R : Type u) [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T0Space R]
    (P : HuberPair R) : Function.Bijective (structureSections.const P Set.univ) := by
  obtain ⟨e, -, -, he⟩ := RationalPresentation.exists_ringEquiv_completedRing_one R
  have h1 : Function.Bijective (RationalPresentation.one R).toCompletedRing := by
    have h2 : ((RationalPresentation.one R).toCompletedRing : R → _) = e.symm :=
      funext fun a => e.injective (by rw [he, e.apply_symm_apply])
    rw [h2]
    exact e.symm.bijective
  exact (Function.Bijective.of_comp_iff' (structureSections_univ_bijective P)
    (structureSections.const P Set.univ)).1 h1

/-- Characterisation: restriction forgets the presentations outside the smaller open, so the
section defined by an element of `A` restricts to the section defined by the same element. -/
theorem structureSections.restrict_const (P : HuberPair A) {W W' : Set (Spa P)} (h : W' ⊆ W)
    (a : A) : structureSections.restrict P h (structureSections.const P W a) =
      structureSections.const P W' a :=
  rfl

/-- Degenerate case: for the zero ring `A`, every `𝒪_X(W)` is the zero ring. -/
theorem structureSections_subsingleton [Subsingleton A] (P : HuberPair A) (W : Set (Spa P)) :
    Subsingleton (structureSections P W) := by
  have (p : RationalPresentation A) : Subsingleton p.CompletedRing :=
    subsingleton_of_zero_eq_one (by
      rw [← map_zero p.toCompletedRing, ← map_one p.toCompletedRing, Subsingleton.elim (0 : A) 1])
  exact ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩

/-- The closed point of `Spa(ℤ_p, A⁺)`: the valuation `a ↦ |a mod p|` that is trivial on the
residue field `𝔽_p`, for which `|a| ≤ |b|` means `p ∣ b → p ∣ a`. -/
def padicClosedPoint (p : ℕ) [Fact p.Prime] (P : HuberPair ℤ_[p]) : Spa P :=
  ⟨{ vle := fun a b => (p : ℤ_[p]) ∣ b → (p : ℤ_[p]) ∣ a
     vle_total := fun x y => by
       by_cases h : (p : ℤ_[p]) ∣ x
       · exact Or.inl fun _ => h
       · exact Or.inr fun h' => absurd h' h
     vle_trans := fun hxy hyz hz => hxy (hyz hz)
     vle_add := fun hx hy hz => dvd_add (hx hz) (hy hz)
     mul_vle_mul_left := fun h z hyz =>
       (PadicInt.prime_p.dvd_or_dvd hyz).elim (fun hy => Dvd.dvd.mul_right (h hy) z)
         fun hz => Dvd.dvd.mul_left hz _
     vle_mul_cancel := fun hz h hy =>
       (PadicInt.prime_p.dvd_or_dvd (h (Dvd.dvd.mul_right hy _))).resolve_right
         fun hz' => hz fun _ => hz'
     not_vle_one_zero := fun h => PadicInt.prime_p.not_dvd_one (h (dvd_zero _))
     vle_mul_comm := fun h => by rwa [mul_comm] },
    fun b => by
      by_cases hb : (p : ℤ_[p]) ∣ b
      · have h : {a : ℤ_[p] | ¬ ((p : ℤ_[p]) ∣ a → (p : ℤ_[p]) ∣ b)} = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun a ha => ha fun _ => hb
        exact h ▸ isOpen_empty
      · have h : {a : ℤ_[p] | ¬ ((p : ℤ_[p]) ∣ a → (p : ℤ_[p]) ∣ b)} = Metric.ball 0 1 := by
          ext a
          rw [Metric.mem_ball, dist_zero_right, PadicInt.norm_lt_one_iff_dvd]
          exact ⟨fun h => by_contra fun h' => h fun h'' => absurd h'' h', fun h h' => hb (h' h)⟩
        exact h ▸ Metric.isOpen_ball,
    fun a _ h => absurd h PadicInt.prime_p.not_dvd_one⟩

/-- Value of `𝒪_X` on a rational subset of `X = Spa(ℤ_p, A⁺)`: evaluation at the presentation
`({p}, p)` is a bijection from `𝒪_X(U(p/p))` onto `ℤ_p⟨p/p⟩ = ℚ_p`. Every presentation of a
rational subset of the generic fibre `U(p/p)` misses the closed point, so its denominator is
divisible by `p` and `p` is invertible in its completed ring. -/
theorem structureSections_padic_bijective (p : ℕ) [Fact p.Prime] (P : HuberPair ℤ_[p]) :
    Function.Bijective fun f : structureSections P (rationalOpen P {(p : ℤ_[p])} p) =>
      f.1 ⟨padicPresentation p, subset_rfl⟩ := by
  refine structureSections_bijective_of_forall_exists P _ (padicPresentation p) subset_rfl
    fun q hq => ⟨hq, ?_⟩
  have hdvd : (p : ℤ_[p]) ∣ q.s := by
    by_contra hs
    have hx : padicClosedPoint p P ∈ rationalOpen P q.T q.s :=
      ⟨fun t _ hs' => absurd hs' hs, fun h0 => hs (h0 (dvd_zero _))⟩
    exact (hq hx).2 fun _ => dvd_rfl
  obtain ⟨c, hc⟩ := hdvd
  have := q.nonarchimedeanRing_completedRing
  have hu : q.toCompletedRing (p : ℤ_[p]) * (q.toCompletedRing c *
      ((q.frac 1 : q.AwayRing) : q.CompletedRing)) = 1 := by
    rw [← mul_assoc, ← map_mul, ← hc]
    change ((algebraMap ℤ_[p] q.AwayRing q.s : q.AwayRing) : q.CompletedRing) *
      ((q.frac 1 : q.AwayRing) : q.CompletedRing) = 1
    rw [← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_one]
    congr 1
    have h3 := IsLocalization.mk'_spec' (Localization.Away q.s) (1 : ℤ_[p])
      ⟨q.s, Submonoid.mem_powers q.s⟩
    rw [map_one] at h3
    exact h3
  obtain ⟨φ, hφ, -⟩ := (padicPresentation p).existsUnique_lift q.toCompletedRing
    q.continuous_toCompletedRing _ hu (fun t ht => by
      rw [show t = (p : ℤ_[p]) from Finset.mem_singleton.1 ht, hu]
      exact fun U hU => ⟨U, hU, fun v hv _ ⟨n, hn⟩ => by rw [← hn]; simpa using hv⟩)
  exact ⟨φ, hφ⟩

/-- Value of the restriction maps: for `X = Spa(ℤ_p, A⁺)`, restriction from `𝒪_X(X) = ℤ_p` to
`𝒪_X(U(p/p)) = ℚ_p` is the inclusion of `ℤ_p` in `ℚ_p`; it is injective and not surjective. -/
theorem structureSections.restrict_padic (p : ℕ) [Fact p.Prime] (P : HuberPair ℤ_[p]) :
    Function.Injective (structureSections.restrict P
        (Set.subset_univ (rationalOpen P {(p : ℤ_[p])} p))) ∧
      ¬ Function.Surjective (structureSections.restrict P
        (Set.subset_univ (rationalOpen P {(p : ℤ_[p])} p))) := by
  have : NonarchimedeanRing ℤ_[p] :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  obtain ⟨e, -, -, he⟩ := exists_ringEquiv_completedRing_padicPresentation p
  have hconst := structureSections_const_univ_bijective ℤ_[p] P
  have hval : ∀ a : ℤ_[p], e ((structureSections.restrict P
      (Set.subset_univ (rationalOpen P {(p : ℤ_[p])} p))
      (structureSections.const P Set.univ a)).1 ⟨padicPresentation p, subset_rfl⟩) = a :=
    fun a => he a
  refine ⟨fun f g hfg => ?_, fun hsurj => ?_⟩
  · obtain ⟨a, rfl⟩ := hconst.2 f
    obtain ⟨b, rfl⟩ := hconst.2 g
    have h1 : ((a : ℤ_[p]) : ℚ_[p]) = b := by rw [← hval a, ← hval b, hfg]
    rw [Subtype.ext h1]
  · obtain ⟨g, hg⟩ := (structureSections_padic_bijective p P).2 (e.symm (p : ℚ_[p])⁻¹)
    obtain ⟨f, rfl⟩ := hsurj g
    obtain ⟨a, rfl⟩ := hconst.2 f
    have h1 : ((a : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p])⁻¹ := by
      rw [← hval a]
      exact (congrArg e hg).trans (e.apply_symm_apply _)
    have h2 : ‖((a : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one a
    rw [h1, norm_inv, Padic.norm_p] at h2
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [inv_inv] at h2
    exact absurd h2 (not_le.2 hp)

/-- Value (sections over the empty set): for a nonarchimedean field `K` and
`X = Spa(K, K⁺)`, the ring `𝒪_X(∅)` is the zero ring, as the sheaf condition for the empty
covering asks: every presentation `(T, s)` with `U(T/s) = ∅` has `K⟨T/s⟩ = 0`. -/
theorem structureSections_empty_subsingleton {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (P : HuberPair K) : Subsingleton (structureSections P ∅) :=
  ⟨fun _ _ => Subtype.ext (funext fun q =>
    (q.1.subsingleton_completedRing_of_rationalOpen_eq_empty P
      (Set.subset_empty_iff.1 q.2)).elim _ _)⟩

/-- Value of the restriction maps: for a nonarchimedean field `K` and `X = Spa(K, K⁺)`,
restriction from `𝒪_X(W)` to `𝒪_X(∅)` is zero. -/
theorem structureSections.restrict_empty {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (P : HuberPair K) (W : Set (Spa P)) (f : structureSections P W) :
    structureSections.restrict P (Set.empty_subset W) f = 0 :=
  (structureSections_empty_subsingleton P).elim _ _

/-- Characterisation: restriction is compatible with the transition maps of the inverse system.
If `U(T'/s') ⊆ W'` lies in `U(T/s) ⊆ W` and `φ : A⟨T/s⟩ → A⟨T'/s'⟩` is a continuous homomorphism
over `A`, the component at `(T', s')` of the restriction of `f` is `φ` of the component of `f` at
`(T, s)`, also when `U(T/s) ⊄ W'`. -/
theorem structureSections.restrict_apply_of_subset (P : HuberPair A) {W W' : Set (Spa P)}
    (h : W' ⊆ W) (f : structureSections P W)
    (p : {p : RationalPresentation A // rationalOpen P p.T p.s ⊆ W})
    (q : {q : RationalPresentation A // rationalOpen P q.T q.s ⊆ W'})
    (hqp : rationalOpen P q.1.T q.1.s ⊆ rationalOpen P p.1.T p.1.s)
    (φ : p.1.CompletedRing →+* q.1.CompletedRing) (hφ : Continuous φ)
    (hc : φ.comp p.1.toCompletedRing = q.1.toCompletedRing) :
    (structureSections.restrict P h f).1 q = φ (f.1 p) :=
  (f.2 p ⟨q.1, q.2.trans h⟩ hqp φ hφ hc).symm

/-- Characterisation: restriction is continuous, for the topologies of the inverse limits. -/
theorem structureSections.continuous_restrict (P : HuberPair A) {W W' : Set (Spa P)}
    (h : W' ⊆ W) : Continuous (structureSections.restrict P h) :=
  continuous_induced_rng.2 (continuous_pi fun q => by
    have hq := (continuous_apply (⟨q.1, q.2.trans h⟩ :
      {q : RationalPresentation A // rationalOpen P q.T q.s ⊆ W})).comp
        (continuous_subtype_val (p := (· ∈ structureSections P W)))
    exact hq)

/-- Characterisation: restriction out of a rational subset is the universal map. If `(T₀, s₀)` is
a largest presentation inside `W`, as in `structureSections_bijective_of_forall_exists`, then
restriction is the only continuous ring homomorphism `𝒪_X(W) → 𝒪_X(W')` that sends the section
of each `a ∈ A` to the section of `a`. -/
theorem structureSections.eq_restrict_of_forall_exists (P : HuberPair A) {W W' : Set (Spa P)}
    (h : W' ⊆ W) (p₀ : RationalPresentation A) (h₀ : rationalOpen P p₀.T p₀.s ⊆ W)
    (hp₀ : ∀ q : RationalPresentation A, rationalOpen P q.T q.s ⊆ W →
      rationalOpen P q.T q.s ⊆ rationalOpen P p₀.T p₀.s ∧
        ∃ φ : p₀.CompletedRing →+* q.CompletedRing, Continuous φ ∧
          φ.comp p₀.toCompletedRing = q.toCompletedRing)
    (ψ : structureSections P W →+* structureSections P W') (hψ : Continuous ψ)
    (hψc : ∀ a, ψ (structureSections.const P W a) = structureSections.const P W' a) :
    ψ = structureSections.restrict P h := by
  let ev : structureSections P W →+* p₀.CompletedRing :=
    { toFun := fun f => f.1 ⟨p₀, h₀⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hbij : Function.Bijective ev :=
    structureSections_bijective_of_forall_exists P W p₀ h₀ hp₀
  choose hsub φ hφc hφ using hp₀
  let e : structureSections P W ≃+* p₀.CompletedRing := RingEquiv.ofBijective ev hbij
  have key : ∀ x r, (e.symm x).1 r = φ r.1 r.2 x := fun x r => by
    conv_rhs => rw [← e.apply_symm_apply x]
    exact ((e.symm x).2 ⟨p₀, h₀⟩ r (hsub r.1 r.2) _ (hφc r.1 r.2) (hφ r.1 r.2)).symm
  have he : Continuous e.symm :=
    continuous_induced_rng.2 (continuous_pi fun r =>
      ((hφc r.1 r.2).congr fun x => (key x r).symm :))
  have hconst : ∀ a, e.symm (p₀.toCompletedRing a) = structureSections.const P W a := fun a =>
    e.symm_apply_apply (structureSections.const P W a)
  refine RingHom.ext fun f => Subtype.ext (funext fun q => ?_)
  let χ : p₀.CompletedRing →+* q.1.CompletedRing :=
    { toFun := fun x => (ψ (e.symm x)).1 q
      map_one' := by rw [map_one, map_one]; rfl
      map_mul' := fun x y => by rw [map_mul, map_mul]; rfl
      map_zero' := by rw [map_zero, map_zero]; rfl
      map_add' := fun x y => by rw [map_add, map_add]; rfl }
  have hχ : χ = φ q.1 (q.2.trans h) :=
    p₀.completedRing_hom_ext χ _
      ((continuous_apply q).comp (continuous_subtype_val.comp (hψ.comp he)))
      (hφc _ _) (RingHom.ext fun a => by
        rw [hφ]
        change (ψ (e.symm (p₀.toCompletedRing a))).1 q = _
        rw [hconst, hψc]
        rfl)
  rw [structureSections.restrict_apply_of_subset P h f ⟨p₀, h₀⟩ q (hsub _ (q.2.trans h)) _
    (hφc _ (q.2.trans h)) (hφ _ (q.2.trans h)), ← hχ]
  change (ψ f).1 q = (ψ (e.symm (e f))).1 q
  rw [e.symm_apply_apply]

/-! ### Rational subsets -/

/-- The restriction maps of the source exist: if `U(T'/s') ⊆ U(T/s)` in `Spa(A, A⁺)`, there is
exactly one continuous ring homomorphism `A⟨T/s⟩ → A⟨T'/s'⟩` over `A`. So the compatibility in
`structureSections` is that of the inverse system of the rings `A⟨T/s⟩`. -/
theorem RationalPresentation.existsUnique_hom_of_rationalOpen_subset (P : HuberPair A)
    {p q : RationalPresentation A} (h : rationalOpen P q.T q.s ⊆ rationalOpen P p.T p.s) :
    ∃! φ : p.CompletedRing →+* q.CompletedRing,
      Continuous φ ∧ φ.comp p.toCompletedRing = q.toCompletedRing := by
  have := q.nonarchimedeanRing_completedRing
  obtain ⟨u, hu, hb⟩ := exists_mul_eq_one_of_rationalOpen_subset P q.isOpen_span h
  exact p.existsUnique_lift q.toCompletedRing q.continuous_toCompletedRing u hu hb

/-- Independence of the presentation: `A⟨T/s⟩` depends on the set `U(T/s)` alone, as a topological
ring over `A`. -/
theorem RationalPresentation.exists_ringEquiv_of_rationalOpen_eq (P : HuberPair A)
    {p q : RationalPresentation A} (h : rationalOpen P p.T p.s = rationalOpen P q.T q.s) :
    ∃ e : p.CompletedRing ≃+* q.CompletedRing, Continuous e ∧ Continuous e.symm ∧
      (e : p.CompletedRing →+* q.CompletedRing).comp p.toCompletedRing = q.toCompletedRing := by
  obtain ⟨u, hu, hb⟩ := exists_mul_eq_one_of_rationalOpen_subset P q.isOpen_span h.ge
  obtain ⟨v, hv, hc⟩ := exists_mul_eq_one_of_rationalOpen_subset P p.isOpen_span h.le
  exact p.exists_ringEquiv_completedRing q u hu hb v hv hc

/-- Value of `𝒪_X` on every rational subset: evaluation at `(T, s)` is an isomorphism from
`𝒪_X(U(T/s))` onto the topological ring `A⟨T/s⟩`. -/
theorem structureSections_rationalOpen (P : HuberPair A) (p : RationalPresentation A) :
    ∃ e : structureSections P (rationalOpen P p.T p.s) ≃+* p.CompletedRing,
      Continuous e ∧ Continuous e.symm ∧ ∀ f, e f = f.1 ⟨p, subset_rfl⟩ := by
  have hφ : ∀ q : RationalPresentation A, rationalOpen P q.T q.s ⊆ rationalOpen P p.T p.s →
      ∃ φ : p.CompletedRing →+* q.CompletedRing, Continuous φ ∧
        φ.comp p.toCompletedRing = q.toCompletedRing := fun q hq =>
    (RationalPresentation.existsUnique_hom_of_rationalOpen_subset P hq).exists
  let ev : structureSections P (rationalOpen P p.T p.s) →+* p.CompletedRing :=
    { toFun := fun f => f.1 ⟨p, subset_rfl⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let e := RingEquiv.ofBijective ev
    (structureSections_bijective_of_forall_exists P _ p subset_rfl fun q hq => ⟨hq, hφ q hq⟩)
  refine ⟨e, (continuous_apply _).comp continuous_subtype_val,
    continuous_induced_rng.2 (continuous_pi fun q => ?_), fun _ => rfl⟩
  obtain ⟨φ, hφc, hφ⟩ := hφ q.1 q.2
  refine hφc.congr fun x => ?_
  conv_lhs => rw [← e.apply_symm_apply x]
  exact (e.symm x).2 ⟨p, subset_rfl⟩ q q.2 φ hφc hφ

/-- Characterisation: restriction from a rational subset `U(T/s)` to a smaller set `W'` is the only
continuous ring homomorphism `𝒪_X(U(T/s)) → 𝒪_X(W')` that sends the section of each `a ∈ A` to
the section of `a`. -/
theorem structureSections.eq_restrict_of_rationalOpen (P : HuberPair A)
    (p : RationalPresentation A) {W' : Set (Spa P)} (h : W' ⊆ rationalOpen P p.T p.s)
    (ψ : structureSections P (rationalOpen P p.T p.s) →+* structureSections P W')
    (hψ : Continuous ψ) (hψc : ∀ a, ψ (structureSections.const P _ a) =
      structureSections.const P W' a) :
    ψ = structureSections.restrict P h :=
  structureSections.eq_restrict_of_forall_exists P h p subset_rfl (fun _ hq => ⟨hq,
    (RationalPresentation.existsUnique_hom_of_rationalOpen_subset P hq).exists⟩) ψ hψ hψc

/-! ### The presheaves `𝒪_X` and `𝒪_X⁺` -/

/-- Characterisation: the restriction maps of the presheaf `𝒪_X` forget presentations: the
component at `(T, s)` of the restriction of a section to a smaller open is its component at
`(T, s)`. -/
theorem structurePresheaf_map_apply (P : HuberPair A) {W W' : Opens (Spa P)} (i : W' ⟶ W)
    (f : structureSections P W)
    (q : {q : RationalPresentation A // rationalOpen P q.T q.s ⊆ W'}) :
    (((structurePresheaf P).map i.op).1 f).1 q = f.1 ⟨q.1, q.2.trans i.le⟩ :=
  rfl

/-- Value (global sections, as a topological ring): for a complete Hausdorff nonarchimedean ring
`R` and `X = Spa(R, R⁺)`, the topological ring `𝒪_X(X)` is `R`. Sending `a` to the global
section with components the images of `a` is a ring isomorphism and a homeomorphism from `R`
onto the global sections of the structure presheaf. -/
theorem structurePresheaf_obj_top (R : Type u) [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T0Space R]
    (P : HuberPair R) :
    ∃ e : R ≃+* (structurePresheaf P).obj (op ⊤), Continuous e ∧ Continuous e.symm ∧
      ∀ (a : R) (q : {q : RationalPresentation R // rationalOpen P q.T q.s ⊆ Set.univ}),
        (e a).1 q = q.1.toCompletedRing a := by
  obtain ⟨e₁, he₁, -, he⟩ := RationalPresentation.exists_ringEquiv_completedRing_one R
  let e : R ≃+* structureSections P Set.univ :=
    RingEquiv.ofBijective (structureSections.const P Set.univ)
      (structureSections_const_univ_bijective R P)
  have hsymm : ∀ f : structureSections P Set.univ,
      e.symm f = e₁ (f.1 ⟨RationalPresentation.one R, Set.subset_univ _⟩) := fun f => by
    obtain ⟨a, rfl⟩ := e.surjective f
    rw [e.symm_apply_apply]
    exact (he a).symm
  refine ⟨e, continuous_induced_rng.2 (continuous_pi fun q => q.1.continuous_toCompletedRing),
    ?_, fun _ _ => rfl⟩
  have h : (e.symm : structureSections P Set.univ → R) = fun f =>
      e₁ (f.1 ⟨RationalPresentation.one R, Set.subset_univ _⟩) := funext hsymm
  change Continuous (e.symm : structureSections P Set.univ → R)
  rw [h]
  exact he₁.comp ((continuous_apply _).comp continuous_subtype_val)

/-- Characterisation: `A⁺` and the `t/s`, `t ∈ T`, land in `A⟨T/s⟩⁺`. -/
theorem RationalPresentation.mem_plusSubring (P : HuberPair A) (p : RationalPresentation A) :
    (∀ a ∈ P.plus, p.toCompletedRing a ∈ p.plusSubring P) ∧
      ∀ t ∈ p.T, UniformSpace.Completion.coeRingHom (α := p.AwayRing) (p.frac t) ∈
        p.plusSubring P := by
  have key (y : p.AwayRing) (hy : y ∈ p.plusAdjoin P) :
      UniformSpace.Completion.coeRingHom y ∈ p.plusSubring P :=
    Subring.le_topologicalClosure _
      ⟨y, (integralClosure (p.plusAdjoin P) p.AwayRing).algebraMap_mem ⟨y, hy⟩, rfl⟩
  exact ⟨fun a ha => key _ (Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)),
    fun t ht => key _ (Subring.subset_closure (Or.inr ⟨t, ht, rfl⟩))⟩

/-- Characterisation: `𝒪_X⁺(W)` is closed in `𝒪_X(W)`. -/
theorem structurePlusSections_isClosed (P : HuberPair A) (W : Set (Spa P)) :
    IsClosed (structurePlusSections P W : Set (structureSections P W)) := by
  have h : (structurePlusSections P W : Set (structureSections P W)) =
      ⋂ p, (fun f : structureSections P W => f.1 p) ⁻¹' (p.1.plusSubring P : Set _) := by
    ext f
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rfl
  rw [h]
  exact isClosed_iInter fun p => (Subring.isClosed_topologicalClosure _).preimage
    ((continuous_apply p).comp continuous_subtype_val)

/-- Characterisation: the map `𝒪_X⁺(W) → 𝒪_X(W)` is injective, and a section of `𝒪_X` over `W`
comes from `𝒪_X⁺(W)` exactly when each of its components `f_{(T,s)}` lies in `A⟨T/s⟩⁺`; so the
section defined by an element of `A⁺` is a section of `𝒪_X⁺`. -/
theorem structurePlusPresheaf.ι_app (P : HuberPair A) (W : Opens (Spa P)) :
    Function.Injective ((structurePlusPresheaf.ι P).app (op W)).1 ∧
      (∀ f : structureSections P W,
        f ∈ Set.range ((structurePlusPresheaf.ι P).app (op W)).1 ↔
          ∀ q, f.1 q ∈ q.1.plusSubring P) ∧
        ∀ a ∈ P.plus,
          structureSections.const P W a ∈ Set.range ((structurePlusPresheaf.ι P).app (op W)).1 :=
  ⟨Subtype.val_injective, fun f => ⟨fun ⟨g, hg⟩ q => hg ▸ g.2 q, fun h => ⟨⟨f, h⟩, rfl⟩⟩,
    fun a ha => ⟨⟨structureSections.const P W a, fun q => (q.1.mem_plusSubring P).1 a ha⟩, rfl⟩⟩

/-- Characterisation: `A⟨T/s⟩⁺` is the smallest candidate. A continuous ring homomorphism
`φ : A⟨T/s⟩ → B` sends it into every closed, integrally closed subring `B⁺` of `B` that contains
the images of `A⁺` and of the `t/s`, `t ∈ T`. -/
theorem RationalPresentation.apply_mem_of_mem_plusSubring (P : HuberPair A)
    (p : RationalPresentation A) {B : Type*} [CommRing B] [TopologicalSpace B]
    (φ : p.CompletedRing →+* B) (hφ : Continuous φ) (B₀ : Subring B) (hB₀ : IsClosed (B₀ : Set B))
    (hint : IsIntegrallyClosedIn B₀ B) (hA : ∀ a ∈ P.plus, φ (p.toCompletedRing a) ∈ B₀)
    (hT : ∀ t ∈ p.T, φ (UniformSpace.Completion.coeRingHom (α := p.AwayRing) (p.frac t)) ∈ B₀) :
    ∀ z ∈ p.plusSubring P, φ z ∈ B₀ := by
  let ψ : p.AwayRing →+* B := φ.comp UniformSpace.Completion.coeRingHom
  have hadj : p.plusAdjoin P ≤ B₀.comap ψ := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hA a ha
    · exact hT t ht
  have hle : (integralClosure (p.plusAdjoin P) p.AwayRing).toSubring.map
      UniformSpace.Completion.coeRingHom ≤ B₀.comap φ := by
    rintro _ ⟨y, hy, rfl⟩
    let g : p.plusAdjoin P →+* B₀ :=
      (ψ.comp (p.plusAdjoin P).subtype).codRestrict B₀ fun x => hadj x.2
    have hy' : IsIntegral B₀ (ψ y) :=
      IsIntegral.map_of_comp_eq g ψ (RingHom.ext fun _ => rfl) hy
    obtain ⟨b, hb⟩ := hint.isIntegral_iff.1 hy'
    change φ (UniformSpace.Completion.coeRingHom y) ∈ B₀
    rw [show φ (UniformSpace.Completion.coeRingHom y) = b from hb.symm]
    exact b.2
  exact fun z hz => Subring.topologicalClosure_minimal _ hle (hB₀.preimage hφ) hz

/-- Value of `A⟨T/s⟩⁺`: when `A⁺ = A` and `T` generates the unit ideal, `A⟨T/s⟩⁺` is all of
`A⟨T/s⟩`, and not only the image of `A(T/s)` in it. -/
theorem RationalPresentation.plusSubring_eq_top (P : HuberPair A) (p : RationalPresentation A)
    (hP : P.plus = ⊤) (h : Ideal.span (p.T : Set A) = ⊤) : p.plusSubring P = ⊤ := by
  have hadj : p.plusAdjoin P = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hy : y ∈ Algebra.adjoin A (p.frac '' (p.T : Set A)) := by
      rw [p.adjoin_frac_eq_top h]
      exact Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun z _ => z ∈ p.plusAdjoin P)
      (fun z hz => Subring.subset_closure (Or.inr hz))
      (fun a => Subring.subset_closure (Or.inl ⟨a, by rw [hP]; exact Subring.mem_top a, rfl⟩))
      (fun _ _ _ _ ha hb => Subring.add_mem _ ha hb)
      (fun _ _ _ _ ha hb => Subring.mul_mem _ ha hb) hy
  refine eq_top_iff.2 fun z _ => ?_
  refine closure_mono ?_ (UniformSpace.Completion.denseRange_coe (α := p.AwayRing) z)
  rintro _ ⟨y, rfl⟩
  exact ⟨y, (integralClosure (p.plusAdjoin P) p.AwayRing).algebraMap_mem
    ⟨y, hadj ▸ Subring.mem_top y⟩, rfl⟩

/-- Value (global sections of `𝒪_X⁺`): for a complete Hausdorff nonarchimedean ring `R` and
`X = Spa(R, R⁺)`, the subring `𝒪_X⁺(X)` of `𝒪_X(X) = R` is `R⁺`. -/
theorem structurePlusPresheaf.range_ι_app_top (R : Type u) [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T0Space R]
    (P : HuberPair R) (a : R) :
    structureSections.const P ↑(⊤ : Opens (Spa P)) a ∈
        Set.range ((structurePlusPresheaf.ι P).app (op ⊤)).1 ↔ a ∈ P.plus := by
  refine ⟨fun h => ?_, fun h => (structurePlusPresheaf.ι_app P ⊤).2.2 a h⟩
  obtain ⟨e, he, -, hea⟩ := RationalPresentation.exists_ringEquiv_completedRing_one R
  have hmem := ((structurePlusPresheaf.ι_app P ⊤).2.1 _).1 h
    ⟨RationalPresentation.one R, Set.subset_univ _⟩
  rw [← hea a]
  refine (RationalPresentation.one R).apply_mem_of_mem_plusSubring P e.toRingHom he P.plus
    (P.plus.toAddSubgroup.isClosed_of_isOpen P.isRingOfIntegralElements.1)
    P.isRingOfIntegralElements.2.1 (fun b hb => (hea b).symm ▸ hb) (fun t ht => ?_) _ hmem
  rw [Finset.mem_singleton.1 ht]
  have h1 : UniformSpace.Completion.coeRingHom (α := (RationalPresentation.one R).AwayRing)
      ((RationalPresentation.one R).frac 1) = 1 := by
    rw [show (RationalPresentation.one R).frac 1 = (1 : (RationalPresentation.one R).AwayRing)
      from IsLocalization.mk'_self (Localization.Away (RationalPresentation.one R).s) _, map_one]
  rw [h1, map_one]
  exact P.plus.one_mem

/-- Value (`𝒪_X⁺` is a proper subring): on `X = Spa(ℚ_p, ℤ_p)` the global sections of `𝒪_X⁺`
are the closed unit ball `ℤ_p` of `𝒪_X(X) = ℚ_p`: open, bounded, integrally closed and not
everything. -/
theorem structurePlusPresheaf.range_ι_app_top_padic (p : ℕ) [Fact p.Prime] :
    (∀ a : ℚ_[p], structureSections.const (NonarchimedeanField.huberPair ℚ_[p])
        ↑(⊤ : Opens (Spa (NonarchimedeanField.huberPair ℚ_[p]))) a ∈
          Set.range ((structurePlusPresheaf.ι _).app (op ⊤)).1 ↔ ‖a‖ ≤ 1) ∧
      ¬ Function.Surjective
        ((structurePlusPresheaf.ι (NonarchimedeanField.huberPair ℚ_[p])).app (op ⊤)).1 := by
  have : NonarchimedeanRing ℚ_[p] :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  have h (a : ℚ_[p]) :=
    structurePlusPresheaf.range_ι_app_top ℚ_[p] (NonarchimedeanField.huberPair ℚ_[p]) a
  refine ⟨h, fun hsurj => ?_⟩
  have h1 : ‖(p : ℚ_[p])⁻¹‖ ≤ 1 :=
    (h _).1 (hsurj (structureSections.const _ _ (p : ℚ_[p])⁻¹))
  rw [norm_inv, Padic.norm_p, inv_inv] at h1
  exact absurd h1 (not_le.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- The generic fibre `U(p/p)` of `Spa(ℤ_p, A⁺)` is open. -/
theorem isOpen_rationalOpen_padic (p : ℕ) [Fact p.Prime] (P : HuberPair ℤ_[p]) :
    IsOpen (rationalOpen P {(p : ℤ_[p])} p) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨((p : ℤ_[p]), (p : ℤ_[p])), by
    ext x
    exact ⟨fun h => ⟨fun t ht => Finset.mem_singleton.1 ht ▸ h.1, h.2⟩,
      fun h => ⟨h.1 _ (Finset.mem_singleton_self _), h.2⟩⟩⟩

/-- Value (`𝒪_X⁺` on a proper rational subset): on `X = Spa(ℤ_p, A⁺)` the map
`𝒪_X⁺(U(p/p)) → 𝒪_X(U(p/p)) = ℚ_p` is not surjective: it lands in the closed unit ball, so
`p⁻¹` is a section of `𝒪_X` that is no section of `𝒪_X⁺`. -/
theorem structurePlusPresheaf.ι_app_padic_not_surjective (p : ℕ) [Fact p.Prime]
    (P : HuberPair ℤ_[p]) :
    ¬ Function.Surjective
      ((structurePlusPresheaf.ι P).app (op ⟨_, isOpen_rationalOpen_padic p P⟩)).1 := by
  intro hsurj
  let W : Opens (Spa P) := ⟨_, isOpen_rationalOpen_padic p P⟩
  let q : {q : RationalPresentation ℤ_[p] // rationalOpen P q.T q.s ⊆ W} :=
    ⟨padicPresentation p, subset_rfl⟩
  obtain ⟨e, he, -, hea⟩ := exists_ringEquiv_completedRing_padicPresentation p
  obtain ⟨f, hf⟩ := (structureSections_padic_bijective p P).2 (e.symm (p : ℚ_[p])⁻¹)
  have hmem : f.1 q ∈ (padicPresentation p).plusSubring P :=
    ((structurePlusPresheaf.ι_app P W).2.1 f).1 (hsurj f) q
  have hclosed : IsClosed (NonarchimedeanField.unitBall ℚ_[p] : Set ℚ_[p]) :=
    (NonarchimedeanField.unitBall ℚ_[p]).toAddSubgroup.isClosed_of_isOpen
      NonarchimedeanField.isOpen_unitBall
  have h1 : e.toRingHom (UniformSpace.Completion.coeRingHom (α := (padicPresentation p).AwayRing)
      ((padicPresentation p).frac (p : ℤ_[p]))) = 1 := by
    have h0 : (padicPresentation p).frac (p : ℤ_[p]) = (1 : (padicPresentation p).AwayRing) :=
      IsLocalization.mk'_self (Localization.Away (padicPresentation p).s)
        (Submonoid.mem_powers (padicPresentation p).s)
    rw [h0, map_one, map_one]
  have h2 : e.toRingHom (f.1 q) ∈ NonarchimedeanField.unitBall ℚ_[p] :=
    (padicPresentation p).apply_mem_of_mem_plusSubring P e.toRingHom he
      (NonarchimedeanField.unitBall ℚ_[p]) hclosed
      NonarchimedeanField.isIntegrallyClosedIn_unitBall
      (fun a _ => by
        rw [NonarchimedeanField.mem_unitBall_iff]
        exact le_of_eq_of_le (congrArg norm (hea a)) (PadicInt.norm_le_one a))
      (fun t ht => by
        obtain rfl : t = (p : ℤ_[p]) := Finset.mem_singleton.1 ht
        rw [h1]
        exact Subring.one_mem _) _ hmem
  have h3 : e.toRingHom (f.1 q) = (p : ℚ_[p])⁻¹ :=
    (congrArg e hf).trans (e.apply_symm_apply _)
  rw [h3, NonarchimedeanField.mem_unitBall_iff, norm_inv, Padic.norm_p, inv_inv] at h2
  exact absurd h2 (not_le.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- Value (`𝒪_X` is not constant): the sections over the empty set of `Spa(ℚ_p, ℤ_p)` are the
zero ring although the global sections are `ℚ_p`; the limit only runs over the rational subsets
inside the open set. -/
theorem structurePresheaf_bot_ne_top_padic (p : ℕ) [Fact p.Prime] :
    Subsingleton ((structurePresheaf (NonarchimedeanField.huberPair ℚ_[p])).obj (op ⊥)) ∧
      Nontrivial ((structurePresheaf (NonarchimedeanField.huberPair ℚ_[p])).obj (op ⊤)) := by
  have : NonarchimedeanRing ℚ_[p] :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  obtain ⟨e, -, -, -⟩ :=
    structurePresheaf_obj_top ℚ_[p] (NonarchimedeanField.huberPair ℚ_[p])
  exact ⟨structureSections_empty_subsingleton _, e.injective.nontrivial⟩

/-- Value (the empty open subset): for a nonarchimedean field `K` and `X = Spa(K, K⁺)`, the
presheaf `𝒪_X` takes the zero ring as its value on the empty open subset. -/
theorem structurePresheaf_obj_bot_subsingleton {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (P : HuberPair K) :
    Subsingleton ((structurePresheaf P).obj (op ⊥)) :=
  structureSections_empty_subsingleton P

/-- Value (the empty open subset): for a nonarchimedean field `K` and `X = Spa(K, K⁺)`, the
map `𝒪_X⁺(∅) → 𝒪_X(∅)` is zero. -/
theorem structurePlusPresheaf.ι_app_bot {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (P : HuberPair K) (f : (structurePlusPresheaf P).obj (op ⊥)) :
    ((structurePlusPresheaf.ι P).app (op ⊥)).1 f = 0 :=
  (structureSections_empty_subsingleton P).elim _ _

end Spa

end
