import Canon.Export.Invariant.AMUProperty
import Canon.Lemmas.QuantumRep.BoundaryTwist
import Canon.Lemmas.QuantumRep.Homomorphism
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the AMU property

* The trivial class and every class of finite order lack the property.
* The property passes to the inverse.
* On a surface without marked points it follows from infinite order at colourings of the boundary
  circles alone, the form of the conjecture.
* Conversely, on a surface without marked points a class with the property has infinite order
  at colourings of the boundary circles at all large levels.
* A class with the property has infinite order at some level of each theory.
* The Dehn twist of the annulus, and the spin of the annulus with marked points on its middle
  circle, are classes of infinite order that lack the property.
* The property passes to powers with exponent different from zero, and on a surface without
  marked points it is one of conjugacy classes, up to such powers.
* It depends on no choice: it speaks of every automorphism of the operator space that moves the
  classes of framed links as the diffeomorphisms of the class do.
-/

noncomputable section

namespace Export.AMUPropertyTest

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- Primitive roots of unity of every positive order are units of the complex numbers. -/
theorem exists_primitive (n : ℕ) (hn : n ≠ 0) : ∃ A : ℂˣ, IsPrimitiveRoot A n :=
  ⟨_, (Complex.isPrimitiveRoot_exp n hn).isUnit_unit hn⟩

/-- A class with the property has infinite order at some colouring of every large enough level,
so there is a level and a root at which it does. -/
theorem amu_exists_level {φ : Surface.Mod o P} (hφ : SatisfiesAMU o P φ) :
    (∃ (r : ℕ) (A : ℂˣ), IsPrimitiveRoot A (4 * r) ∧
        HasInfiniteOrderImage o P φ A (QuantumRep.colours r)) ∧
      ∃ (r : ℕ) (A : ℂˣ), Odd r ∧ IsPrimitiveRoot A (2 * r) ∧
        HasInfiniteOrderImage o P φ A (QuantumRep.evenColours r) := by
  obtain ⟨⟨r₁, h₁⟩, ⟨r₂, h₂⟩⟩ := hφ
  obtain ⟨A, hA⟩ := exists_primitive (4 * (r₁ + 1)) (by omega)
  obtain ⟨B, hB⟩ := exists_primitive (2 * (2 * r₂ + 1)) (by omega)
  exact ⟨⟨_, A, hA, h₁ _ (by omega) A hA⟩,
    _, B, odd_two_mul_add_one r₂, hB, h₂ _ (by omega) (odd_two_mul_add_one r₂) B hB⟩

/-- A class that preserves the colours is sent to an element of finite order when it has finite
order. -/
theorem rep_isOfFinOrder {φ : Surface.Mod o P} (hφ : IsOfFinOrder φ) (A : ℂˣ)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    (h : QuantumRep.PreservesColours d φ) : IsOfFinOrder (QuantumRep.rep o P A c d φ h) := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.1 hφ
  have hone : QuantumRep.PreservesColours d (1 : Surface.Mod o P) :=
    (mul_inv_cancel φ) ▸ h.mul h.inv
  have key : ∀ k : ℕ, ∃ hk : QuantumRep.PreservesColours d (φ ^ k),
      QuantumRep.rep o P A c d (φ ^ k) hk = QuantumRep.rep o P A c d φ h ^ k := by
    intro k
    induction k with
    | zero =>
      exact ⟨(pow_zero φ).symm ▸ hone, (QuantumRep.rep_congr (pow_zero φ) _ hone).trans
        ((QuantumRep.rep_one hone).trans (pow_zero _).symm)⟩
    | succ k ih =>
      obtain ⟨hk, e⟩ := ih
      exact ⟨(pow_succ φ k).symm ▸ hk.mul h, (QuantumRep.rep_congr (pow_succ φ k) _
        (hk.mul h)).trans ((QuantumRep.rep_mul hk h).trans (by rw [e, pow_succ]))⟩
  obtain ⟨hk, e⟩ := key n
  exact isOfFinOrder_iff_pow_eq_one.2
    ⟨n, hn, e.symm.trans ((QuantumRep.rep_congr he hk hone).trans (QuantumRep.rep_one hone))⟩

/-- A class of finite order lacks the property. -/
theorem not_amu_of_isOfFinOrder {φ : Surface.Mod o P} (hφ : IsOfFinOrder φ) :
    ¬ SatisfiesAMU o P φ := fun ha => by
  obtain ⟨⟨r, A, -, c, d, h, -, -, hinf⟩, -⟩ := amu_exists_level ha
  exact hinf (rep_isOfFinOrder hφ A c d h)

/-- The trivial class lacks the property. -/
theorem not_amu_one : ¬ SatisfiesAMU o P 1 :=
  not_amu_of_isOfFinOrder IsOfFinOrder.one

/-- The property passes to the inverse. -/
theorem amu_inv {φ : Surface.Mod o P} (hφ : SatisfiesAMU o P φ) : SatisfiesAMU o P φ⁻¹ := by
  have key : ∀ A Q, HasInfiniteOrderImage o P φ A Q → HasInfiniteOrderImage o P φ⁻¹ A Q := by
    rintro A Q ⟨c, d, h, hc, hd, hinf⟩
    have h' : QuantumRep.PreservesColours d φ := h
    refine ⟨c, d, h'.inv, hc, hd, fun hf => hinf ?_⟩
    rw [QuantumRep.rep_inv h'] at hf
    exact isOfFinOrder_inv_iff.1 hf
  obtain ⟨⟨r₁, h₁⟩, r₂, h₂⟩ := hφ
  exact ⟨⟨r₁, fun r hr A hA => key _ _ (h₁ r hr A hA)⟩,
    r₂, fun r hr ho A hA => key _ _ (h₂ r hr ho A hA)⟩

/-- **Infinite order is a matter of the links alone.**  The image of `φ` at the colours `c`, `d`
may be read on any linear automorphism that moves the classes of framed links as the
representatives of `φ` do. -/
theorem hasInfiniteOrderImage_iff {φ : Surface.Mod o P} {A : ℂˣ} {Q : Finset ℕ} :
    HasInfiniteOrderImage o P φ A Q ↔
      ∃ (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ),
        (∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
          ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) ∧ (∀ b, c b ∈ Q) ∧ (∀ p ∈ P, d p ∈ Q) ∧
        ∀ T : QuantumRep.OperatorSpace o P A c d ≃ₗ[ℂ] QuantumRep.OperatorSpace o P A c d,
          (∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
            ∀ L L', QuantumRep.shadow L' = Prod.map (f : S ≃ₜ S) id '' QuantumRep.shadow L →
              T (QuantumRep.OperatorSpace.mk o P A c d L) =
                QuantumRep.OperatorSpace.mk o P A c d L') →
          ¬ IsOfFinOrder T := by
  constructor
  · rintro ⟨c, d, h, hc, hd, hi⟩
    exact ⟨c, d, h, hc, hd, fun T hT => QuantumRep.rep_eq_of_isInducedBy h hT ▸ hi⟩
  · rintro ⟨c, d, h, hc, hd, hi⟩
    exact ⟨c, d, h, hc, hd, hi _ (QuantumRep.rep_isInducedBy h)⟩

/-- The image of a power is the power of the image. -/
theorem rep_pow {φ : Surface.Mod o P} {A : ℂˣ} {c : ConnectedComponents (I.boundary S) → ℕ}
    {d : S → ℕ} (h : QuantumRep.PreservesColours d φ) (n : ℕ) :
    QuantumRep.rep o P A c d (φ ^ n) (h.pow n) = QuantumRep.rep o P A c d φ h ^ n :=
  QuantumRep.rep_eq_of_isInducedBy (h.pow n) ((QuantumRep.rep_isInducedBy h).pow h.one n)

/-- The property passes to every power with an exponent different from zero. -/
theorem amu_pow {φ : Surface.Mod o P} (hφ : SatisfiesAMU o P φ) {n : ℕ} (hn : n ≠ 0) :
    SatisfiesAMU o P (φ ^ n) := by
  have key : ∀ A Q, HasInfiniteOrderImage o P φ A Q → HasInfiniteOrderImage o P (φ ^ n) A Q := by
    rintro A Q ⟨c, d, h, hc, hd, hinf⟩
    have h' : QuantumRep.PreservesColours d φ := h
    refine ⟨c, d, h'.pow n, hc, hd, fun hf => hinf ?_⟩
    rw [rep_pow h'] at hf
    exact hf.of_pow hn
  obtain ⟨⟨r₁, h₁⟩, r₂, h₂⟩ := hφ
  exact ⟨⟨r₁, fun r hr A hA => key _ _ (h₁ r hr A hA)⟩,
    r₂, fun r hr ho A hA => key _ _ (h₂ r hr ho A hA)⟩

/-- Without marked points, infinite order at colourings of the boundary circles gives the
property. -/
theorem amu_of_boundary_colourings {φ : Surface.Mod o (∅ : Set S)}
    (h₁ : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∃ c : ConnectedComponents (I.boundary S) → ℕ, (∀ b, c b ∈ QuantumRep.colours r) ∧
        ¬ IsOfFinOrder (QuantumRep.rep o ∅ A c 0 φ))
    (h₂ : ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      ∃ c : ConnectedComponents (I.boundary S) → ℕ, (∀ b, c b ∈ QuantumRep.evenColours r) ∧
        ¬ IsOfFinOrder (QuantumRep.rep o ∅ A c 0 φ)) : SatisfiesAMU o ∅ φ := by
  obtain ⟨r₁, h₁⟩ := h₁
  obtain ⟨r₂, h₂⟩ := h₂
  refine ⟨⟨r₁, fun r hr A hA => ?_⟩, r₂, fun r hr ho A hA => ?_⟩
  · obtain ⟨c, hc, hi⟩ := h₁ r hr A hA
    exact ⟨c, 0, fun _ _ _ hp => hp.elim, hc, fun _ hp => hp.elim, hi⟩
  · obtain ⟨c, hc, hi⟩ := h₂ r hr ho A hA
    exact ⟨c, 0, fun _ _ _ hp => hp.elim, hc, fun _ hp => hp.elim, hi⟩

/-- Conjugation by a linear equivalence keeps finiteness of the order. -/
theorem isOfFinOrder_conj {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) {T : M ≃ₗ[R] M} (hT : IsOfFinOrder T) :
    IsOfFinOrder ((e.symm.trans T).trans e) :=
  MonoidHom.isOfFinOrder
    ({ toFun := fun T => (e.symm.trans T).trans e
       map_one' := LinearEquiv.ext fun x => e.apply_symm_apply x
       map_mul' := fun T U => LinearEquiv.ext fun x =>
        congrArg e (congrArg T (e.symm_apply_apply _).symm) } : (M ≃ₗ[R] M) →* (N ≃ₗ[R] N)) hT

/-- Without marked points the colours of the points do not affect finiteness of the order. -/
theorem rep_isOfFinOrder_zero {φ : Surface.Mod o (∅ : Set S)} {A : ℂˣ}
    {c : ConnectedComponents (I.boundary S) → ℕ} {d : S → ℕ}
    (h : QuantumRep.PreservesColours d φ)
    (hf : IsOfFinOrder (QuantumRep.rep o ∅ A c 0 φ)) :
    IsOfFinOrder (QuantumRep.rep o ∅ A c d φ h) := by
  have hr : QuantumRep.relations
        (Skein.thickenedOrientation (o.restrictOpens (QuantumRep.punctured (∅ : Set S)))) A c 0 =
      QuantumRep.relations (Skein.thickenedOrientation
        (o.restrictOpens (QuantumRep.punctured (∅ : Set S)))) A c d := by
    have hm : ∀ d' : S → ℕ, QuantumRep.markedPointRelators
        (Skein.thickenedOrientation (o.restrictOpens (QuantumRep.punctured (∅ : Set S)))) A d' =
          ∅ := fun d' => Set.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨L, L', e, he, -⟩ := hx
      exact he
    simp only [QuantumRep.relations, hm]
  obtain ⟨e, he⟩ :
      ∃ e : QuantumRep.OperatorSpace o ∅ A c 0 ≃ₗ[ℂ] QuantumRep.OperatorSpace o ∅ A c d,
        ∀ L, e (QuantumRep.OperatorSpace.mk o ∅ A c 0 L) =
          QuantumRep.OperatorSpace.mk o ∅ A c d L :=
    ⟨Submodule.quotEquivOfEq _ _ hr, fun L => Submodule.quotEquivOfEq_mk _ _ hr _⟩
  have h₀ : QuantumRep.PreservesColours (0 : S → ℕ) φ := fun _ _ _ _ => rfl
  have hT : QuantumRep.rep o ∅ A c d φ h =
      (e.symm.trans (QuantumRep.rep o ∅ A c 0 φ h₀)).trans e := by
    refine QuantumRep.rep_eq_of_isInducedBy h fun g hg L L' hL => ?_
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← he L, LinearEquiv.symm_apply_apply,
      QuantumRep.rep_mk_of_shadow h₀ g hg hL, he L']
  rw [hT]
  exact isOfFinOrder_conj e hf

/-- Without marked points, a class with the property has infinite order at colourings of the
boundary circles at all large levels of both theories. -/
theorem boundary_colourings_of_amu {φ : Surface.Mod o (∅ : Set S)} (hφ : SatisfiesAMU o ∅ φ) :
    (∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∃ c : ConnectedComponents (I.boundary S) → ℕ, (∀ b, c b ∈ QuantumRep.colours r) ∧
        ¬ IsOfFinOrder (QuantumRep.rep o ∅ A c 0 φ)) ∧
    ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      ∃ c : ConnectedComponents (I.boundary S) → ℕ, (∀ b, c b ∈ QuantumRep.evenColours r) ∧
        ¬ IsOfFinOrder (QuantumRep.rep o ∅ A c 0 φ) := by
  obtain ⟨⟨r₁, h₁⟩, r₂, h₂⟩ := hφ
  refine ⟨⟨r₁, fun r hr A hA => ?_⟩, r₂, fun r hr ho A hA => ?_⟩
  · obtain ⟨c, d, h, hc, -, hi⟩ := h₁ r hr A hA
    exact ⟨c, hc, fun hf => hi (rep_isOfFinOrder_zero h hf)⟩
  · obtain ⟨c, d, h, hc, -, hi⟩ := h₂ r hr ho A hA
    exact ⟨c, hc, fun hf => hi (rep_isOfFinOrder_zero h hf)⟩

/-- Without marked points the property is one of conjugacy classes, up to powers: a class has it
exactly when a conjugate of one of its powers with an exponent different from zero does. -/
theorem amu_conj_pow_iff {φ ψ : Surface.Mod o (∅ : Set S)} {n : ℕ} (hn : n ≠ 0) :
    SatisfiesAMU o ∅ (ψ * φ ^ n * ψ⁻¹) ↔ SatisfiesAMU o ∅ φ := by
  have hp : ∀ (d : S → ℕ) (χ : Surface.Mod o (∅ : Set S)), QuantumRep.PreservesColours d χ :=
    QuantumRep.preservesColours_empty
  have key : ∀ A Q, HasInfiniteOrderImage o ∅ (ψ * φ ^ n * ψ⁻¹) A Q ↔
      HasInfiniteOrderImage o ∅ φ A Q := by
    intro A Q
    have h : ∀ (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ),
        IsOfFinOrder (QuantumRep.rep o ∅ A c d (ψ * φ ^ n * ψ⁻¹) (hp d _)) ↔
          IsOfFinOrder (QuantumRep.rep o ∅ A c d φ (hp d φ)) := fun c d => by
      rw [← QuantumRep.repHom_apply (hp d), ← QuantumRep.repHom_apply (hp d), map_mul, map_mul,
        map_inv, map_pow]
      have hc := isConj_iff.2 ⟨QuantumRep.repHom o ∅ A c d (hp d) ψ,
        (rfl : _ = QuantumRep.repHom o ∅ A c d (hp d) ψ * QuantumRep.repHom o ∅ A c d (hp d) φ ^ n *
          (QuantumRep.repHom o ∅ A c d (hp d) ψ)⁻¹)⟩
      exact ⟨fun hf => (hc.symm.isOfFinOrder hf).of_pow hn, fun hf => hc.isOfFinOrder hf.pow⟩
    exact ⟨fun ⟨c, d, _, hc, hd, hi⟩ => ⟨c, d, hp d φ, hc, hd, fun hf => hi ((h c d).2 hf)⟩,
      fun ⟨c, d, _, hc, hd, hi⟩ => ⟨c, d, hp d _, hc, hd, fun hf => hi ((h c d).1 hf)⟩⟩
  simp only [SatisfiesAMU, key]

section Annulus

open Set

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))

/-- **The Dehn twist of the annulus** has infinite order as a mapping class, yet it lacks the
property: at every level and all colours its image is the identity. -/
theorem not_amu_twist :
    ¬ IsOfFinOrder (QuotientGroup.mk ⟨Surface.AnnulusTwist.twist 1,
        Surface.AnnulusTwist.twist_one_mem_diffeoGroup o⟩ : Surface.Mod o ∅) ∧
      ¬ SatisfiesAMU o ∅ (QuotientGroup.mk ⟨Surface.AnnulusTwist.twist 1,
        Surface.AnnulusTwist.twist_one_mem_diffeoGroup o⟩) := by
  refine ⟨Surface.AnnulusTwist.not_isOfFinOrder_mk_twist o, fun ha => ?_⟩
  obtain ⟨⟨r, A, -, c, d, h, -, -, hinf⟩, -⟩ := amu_exists_level ha
  refine hinf (isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, (pow_one _).trans ?_⟩)
  exact (QuantumRep.rep_isInducedBy h).eq_one_of_smoothIsotopicThrough_inf
    (QuantumRep.preservesColours_empty d 1) _ rfl
    (Surface.AnnulusTwist.smoothIsotopicThrough_twist o 1)

/-- **A spin that permutes marked points.**  On the annulus with `n ≥ 1` marked points on the middle
circle the spin by one `n`-th of a turn has infinite order as a mapping class, yet it lacks the
property: the `n`-th power of each of its images is the identity. -/
theorem not_amu_spin {n : ℕ} (hn : n ≠ 0) :
    ¬ IsOfFinOrder (QuotientGroup.mk ⟨Surface.AnnulusSpin.spin (1 / n),
        Surface.AnnulusSpin.spin_one_div_mem_diffeoGroup o hn⟩ :
          Surface.Mod o (Surface.AnnulusSpin.marked n)) ∧
      ¬ SatisfiesAMU o (Surface.AnnulusSpin.marked n)
        (QuotientGroup.mk ⟨Surface.AnnulusSpin.spin (1 / n),
          Surface.AnnulusSpin.spin_one_div_mem_diffeoGroup o hn⟩) := by
  refine ⟨Surface.AnnulusSpin.not_isOfFinOrder_mk_spin o hn, fun ha => ?_⟩
  obtain ⟨⟨r, A, -, c, d, h, -, -, hinf⟩, -⟩ := amu_exists_level ha
  exact hinf (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn,
    (QuantumRep.rep_isInducedBy h).pow_eq_one_of_spin_one_div o hn _ rfl rfl⟩)

end Annulus

end Export.AMUPropertyTest

end
