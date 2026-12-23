import Canon.Braid.BandOrder
import Canon.Braid.BandSuperSummit
import Canon.Lemmas.Braid.BandInfSup
import Canon.Lemmas.Braid.BandSummit
import Canon.Lemmas.Braid.DualGarsideValues
import Canon.Lemmas.Garside.Cycling
import Canon.Lemmas.Garside.SummitRepresentative

/-!
# Tests for the super summit set of a braid

The infimum and the supremum that the definition uses are those of Birman, Ko and Lee: the
greatest `u` and the least `v` with `δ ^ u ≤ X ≤ δ ^ v` for their order with factors on both
sides. An element of the super summit set is a conjugate whose infimum is the maximum and
whose supremum is the minimum over the conjugacy class. On at least two strands the set is
nonempty and finite; it depends only on the conjugacy class, two braids are conjugate exactly
when their sets are equal, and the sets of braids that are not conjugate are disjoint. It is
carried to itself by conjugation by `δ` and by inversion of the braid. Values: the set of a
power of `δ`, of an Artin generator (all band generators, six of them on four strands), of a
canonical factor, of `σ 0 * σ 1` on three strands, which does not belong to its own set, and
two disjoint sets on four strands.
-/

namespace Braid.BandSuperSummitSanity

open Garside Garside.Summit Braid.BraidGroup Braid.DualThree

variable {n : ℕ}

/-! ### The definition read back -/

/-- The set is the super summit set of the general theory of `Canon.Garside.Basic`, taken for
the band generators and the element `δ`. -/
theorem superSummitSet_eq_garside (W : BraidGroup n) :
    BraidGroup.superSummitSet W = superSummitSet (bandGenerators n) (dualGarside n) W :=
  rfl

/-- The infimum used by the definition is the greatest `u` with `δ ^ u ≤ X` in the order of
Birman, Ko and Lee: the greatest `u` such that `X = P₁ * δ ^ u * P₂` for products `P₁`, `P₂`
of band generators. -/
theorem isGreatest_inf (hn : 2 ≤ n) (X : BraidGroup n) :
    IsGreatest {u : ℤ | ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n,
      X = P₁ * dualGarside n ^ u * P₂} (inf (bandGenerators n) (dualGarside n) X) :=
  dual_isGreatest_inf_two_sided hn X

/-- The supremum used by the definition is the least `v` with `X ≤ δ ^ v` in the order of
Birman, Ko and Lee: the least `v` such that `δ ^ v = P₁ * X * P₂` for products `P₁`, `P₂` of
band generators. -/
theorem isLeast_sup (hn : 2 ≤ n) (X : BraidGroup n) :
    IsLeast {v : ℤ | ∃ P₁ ∈ bandSubmonoid n, ∃ P₂ ∈ bandSubmonoid n,
      dualGarside n ^ v = P₁ * X * P₂} (sup (bandGenerators n) (dualGarside n) X) :=
  dual_isLeast_sup_two_sided hn X

/-- A braid lies in the super summit set of `W` exactly when it is a conjugate of `W`, its
infimum is the maximum `m` of the infima of the conjugates of `W`, and its supremum is the
minimum `M` of their suprema. -/
theorem mem_superSummitSet_iff (W X : BraidGroup n) :
    X ∈ BraidGroup.superSummitSet W ↔ IsConj W X ∧
      IsGreatest (inf (bandGenerators n) (dualGarside n) '' {Y | IsConj W Y})
        (inf (bandGenerators n) (dualGarside n) X) ∧
      IsLeast (sup (bandGenerators n) (dualGarside n) '' {Y | IsConj W Y})
        (sup (bandGenerators n) (dualGarside n) X) := by
  constructor
  · rintro ⟨hc, hi, hs⟩
    refine ⟨hc, ⟨⟨X, hc, rfl⟩, ?_⟩, ⟨⟨X, hc, rfl⟩, ?_⟩⟩
    · rintro _ ⟨Y, hY, rfl⟩
      exact hi Y hY
    · rintro _ ⟨Y, hY, rfl⟩
      exact hs Y hY
  · rintro ⟨hc, hi, hs⟩
    exact ⟨hc, fun Y hY => hi.2 ⟨Y, hY, rfl⟩, fun Y hY => hs.2 ⟨Y, hY, rfl⟩⟩

/-- The super summit set in terms of the infimum and the supremum of `Canon.Braid.BandOrder`,
which are taken for the order of Birman, Ko and Lee with factors on both sides. -/
theorem mem_superSummitSet_iff_garsideInf (W X : BraidGroup n) :
    X ∈ BraidGroup.superSummitSet W ↔ IsConj W X ∧
      (∀ Y, IsConj W Y → Submonoid.garsideInf Y ≤ Submonoid.garsideInf X) ∧
      ∀ Y, IsConj W Y → Submonoid.garsideSup X ≤ Submonoid.garsideSup Y := by
  have hi : ∀ Y : BraidGroup n,
      Submonoid.garsideInf Y = inf (bandGenerators n) (dualGarside n) Y := sSup_two_sided_eq_inf
  have hs : ∀ Y : BraidGroup n,
      Submonoid.garsideSup Y = sup (bandGenerators n) (dualGarside n) Y := sInf_two_sided_eq_sup
  simp only [hi, hs]
  exact Iff.rfl

/-- The elements of one super summit set have the same infimum and the same supremum. -/
theorem inf_eq_of_mem {W X X' : BraidGroup n} (hX : X ∈ BraidGroup.superSummitSet W)
    (hX' : X' ∈ BraidGroup.superSummitSet W) :
    inf (bandGenerators n) (dualGarside n) X = inf (bandGenerators n) (dualGarside n) X' ∧
      sup (bandGenerators n) (dualGarside n) X = sup (bandGenerators n) (dualGarside n) X' :=
  ⟨Hyp.inf_eq_of_mem_superSummitSet hX hX', Hyp.sup_eq_of_mem_superSummitSet hX hX'⟩

/-! ### Nonempty, finite, and an invariant of the conjugacy class -/

/-- On at least two strands the super summit set of every braid is nonempty: the maximal
infimum and the minimal supremum are attained by one and the same conjugate. -/
theorem superSummitSet_nonempty (hn : 2 ≤ n) (W : BraidGroup n) :
    (BraidGroup.superSummitSet W).Nonempty :=
  (dualSummitHyp n hn).superSummitSet_nonempty W

/-- On at least two strands the super summit set of every braid is finite. -/
theorem superSummitSet_finite (hn : 2 ≤ n) (W : BraidGroup n) :
    (BraidGroup.superSummitSet W).Finite :=
  (dualSummitHyp n hn).superSummitSet_finite W

/-- On at most one strand the braid group is trivial and the super summit set is `{1}`. -/
theorem superSummitSet_of_le_one (hn : n ≤ 1) (W : BraidGroup n) :
    BraidGroup.superSummitSet W = {1} := by
  have := subsingleton_of_le_one hn
  ext X
  simp only [Set.mem_singleton_iff, Subsingleton.elim X 1, iff_true]
  exact ⟨by rw [Subsingleton.elim W 1], fun Y _ => by rw [Subsingleton.elim Y 1],
    fun Y _ => by rw [Subsingleton.elim Y 1]⟩

/-- Every element of the super summit set of `W` is a conjugate of `W`. -/
theorem isConj_of_mem {W X : BraidGroup n} (hX : X ∈ BraidGroup.superSummitSet W) :
    IsConj W X :=
  hX.1

/-- Conjugate braids have the same super summit set. -/
theorem superSummitSet_eq_of_isConj {W W' : BraidGroup n} (h : IsConj W W') :
    BraidGroup.superSummitSet W' = BraidGroup.superSummitSet W :=
  Garside.superSummitSet_eq_of_isConj _ _ h

/-- On at least two strands two braids are conjugate exactly when their super summit sets are
equal: the set is a complete invariant of the conjugacy class. -/
theorem isConj_iff_superSummitSet_eq (hn : 2 ≤ n) (W W' : BraidGroup n) :
    IsConj W W' ↔ BraidGroup.superSummitSet W = BraidGroup.superSummitSet W' := by
  refine ⟨fun h => (superSummitSet_eq_of_isConj h).symm, fun h => ?_⟩
  obtain ⟨X, hX⟩ := superSummitSet_nonempty hn W
  have hX' : X ∈ BraidGroup.superSummitSet W' := h ▸ hX
  exact hX.1.trans hX'.1.symm

/-- The super summit sets of two braids that are not conjugate are disjoint. -/
theorem disjoint_of_not_isConj {W W' : BraidGroup n} (h : ¬IsConj W W') :
    Disjoint (BraidGroup.superSummitSet W) (BraidGroup.superSummitSet W') := by
  rw [Set.disjoint_left]
  intro X hX hX'
  exact h (hX.1.trans hX'.1.symm)

/-- Conjugation by `δ` carries the super summit set of a braid to itself. -/
theorem dualGarside_conj_mem (hn : 2 ≤ n) {W X : BraidGroup n}
    (hX : X ∈ BraidGroup.superSummitSet W) :
    dualGarside n * X * (dualGarside n)⁻¹ ∈ BraidGroup.superSummitSet W := by
  have h := dualSummitHyp n hn
  have hi := h.inf_conj_zpow X 1
  have hs := h.sup_conj_zpow X 1
  rw [zpow_one] at hi hs
  have hc := Hyp.conj_mem_superSummitSet hX (dualGarside n)⁻¹ (by simpa using hi)
    (by simpa using hs)
  rw [inv_inv] at hc
  exact hc

/-- A braid lies in the super summit set of `W` exactly when its inverse lies in the super
summit set of the inverse of `W`. -/
theorem inv_mem_superSummitSet_iff (hn : 2 ≤ n) (W X : BraidGroup n) :
    X⁻¹ ∈ BraidGroup.superSummitSet W⁻¹ ↔ X ∈ BraidGroup.superSummitSet W :=
  (dualSummitHyp n hn).inv_mem_superSummitSet_iff W X

/-! ### Values -/

/-- The super summit set of a power of `δ` is that power alone. -/
theorem superSummitSet_dualGarside_zpow (hn : 2 ≤ n) (k : ℤ) :
    BraidGroup.superSummitSet (dualGarside n ^ k) = {dualGarside n ^ k} :=
  dual_superSummitSet_dualGarside_zpow hn k

/-- On at least three strands the super summit set of an Artin generator is the set of all
band generators. -/
theorem superSummitSet_σ (hn : 3 ≤ n) (i : Fin (n - 1)) :
    BraidGroup.superSummitSet (σ i : BraidGroup n) = bandGenerators n :=
  dual_superSummitSet_σ hn i

/-- On three strands the super summit set of `σ 0` consists of the three band generators. -/
theorem superSummitSet_σ_zero_three :
    BraidGroup.superSummitSet (σ 0 : BraidGroup 3) = {σ 0, σ 1, band (2 : Fin 3) 0} := by
  rw [superSummitSet_σ le_rfl, bandGenerators_three_eq]

/-- On four strands the super summit set of an Artin generator has six elements. -/
theorem ncard_superSummitSet_σ_four (i : Fin (4 - 1)) :
    (BraidGroup.superSummitSet (σ i : BraidGroup 4)).ncard = 6 := by
  rw [superSummitSet_σ (by norm_num), ncard_bandGenerators]
  rfl

/-- The super summit set of a canonical factor other than `1` and `δ` consists of the canonical
factors that are conjugate to it. -/
theorem superSummitSet_of_mem_simples (hn : 2 ≤ n) {A : BraidGroup n}
    (hA : A ∈ simples (bandGenerators n) (dualGarside n)) (h1 : A ≠ 1)
    (hδ : A ≠ dualGarside n) :
    BraidGroup.superSummitSet A =
      {V | V ∈ simples (bandGenerators n) (dualGarside n) ∧ IsConj A V} :=
  dual_superSummitSet_simple hn hA h1 hδ

/-- On three strands the super summit set of `σ 0 * σ 1` is `{δ}`: this braid has infimum `0`
and supremum `2`, and its conjugate `δ = σ 1 * σ 0` has infimum and supremum `1`. -/
theorem superSummitSet_σ_zero_mul_σ_one :
    BraidGroup.superSummitSet ((σ 0 : BraidGroup 3) * σ 1) = {dualGarside 3} :=
  dual_superSummitSet_σ_zero_mul_σ_one

/-- A braid need not belong to its own super summit set: on three strands `σ 0 * σ 1` does
not. -/
theorem notMem_superSummitSet_self :
    (σ 0 : BraidGroup 3) * σ 1 ∉ BraidGroup.superSummitSet ((σ 0 : BraidGroup 3) * σ 1) := by
  rw [superSummitSet_σ_zero_mul_σ_one, Set.mem_singleton_iff, dualGarside_three]
  exact σ_zero_mul_σ_one_ne

/-- On four strands `σ 0 * σ 2` belongs to its own super summit set, and so does its image
under conjugation by `δ`. -/
theorem mem_superSummitSet_σ_zero_mul_σ_two :
    (σ 0 : BraidGroup 4) * σ 2 ∈ BraidGroup.superSummitSet ((σ 0 : BraidGroup 4) * σ 2) ∧
      dualGarside 4 * ((σ 0 : BraidGroup 4) * σ 2) * (dualGarside 4)⁻¹ ∈
        BraidGroup.superSummitSet ((σ 0 : BraidGroup 4) * σ 2) := by
  have h : (σ 0 : BraidGroup 4) * σ 2 ∈ BraidGroup.superSummitSet ((σ 0 : BraidGroup 4) * σ 2) := by
    rw [superSummitSet_of_mem_simples (by norm_num) σ_zero_mul_σ_two_mem_simples
      σ_zero_mul_σ_two_ne.1 σ_zero_mul_σ_two_ne.2]
    exact ⟨σ_zero_mul_σ_two_mem_simples, IsConj.refl _⟩
  exact ⟨h, dualGarside_conj_mem (by norm_num) h⟩

/-- On four strands the super summit sets of `σ 0 * σ 1` and `σ 0 * σ 2` are disjoint: the two
braids are not conjugate. -/
theorem disjoint_superSummitSet_four :
    Disjoint (BraidGroup.superSummitSet ((σ 0 : BraidGroup 4) * σ 1))
      (BraidGroup.superSummitSet ((σ 0 : BraidGroup 4) * σ 2)) :=
  disjoint_of_not_isConj not_isConj_σ_zero_mul_σ_one_σ_zero_mul_σ_two

end Braid.BandSuperSummitSanity
