/-
Equivalences up to a multiplicity that pass relative degrees.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.Flavours.Transpose

/-!
# Equivalences up to a multiplicity that pass degrees

The generators of two complexes carry relations of relative degree, which need not be functions:
generators of different `Spin^c` structures have no degree, and a degree can be periodic.
Coefficients `f x y n`, which carry `[x, i]` to `[y, i - n]`, pass the degrees when for any two
non-zero ones the degree between the targets is that between the sources, shifted by twice the
difference of the multiplicities.  Composites, transposes and bijections that keep the degrees
pass them, so equivalences up to a multiplicity that pass degrees form an equivalence relation.
The comparison maps of Floer theory are of this kind, which gives the grading in the invariance
theorem of Ozsváth and Szabó.

## Main definitions

* `FloerAnalysis.FlavourLevels.setDegree D S`: the relative degree between generators in `S`.
* `FloerAnalysis.FlavourLevels.PassesDegrees P P' f`: the coefficients pass degrees.
* `FloerAnalysis.FlavourLevels.AreDegreeEquivalentUpTo N P P' c c'`: equivalences up to `N` that
  pass degrees, in both directions.

## Main results

* `FloerAnalysis.FlavourLevels.AreDegreeEquivalentUpTo.trans`: transitivity.
* `FloerAnalysis.FlavourLevels.AreDegreeEquivalentUpTo.swap`: transposes.
-/

open Set

noncomputable section

namespace FloerAnalysis.FlavourLevels

/-- The relative degree between two generators in a set. -/
abbrev setDegree (D : PointedDiagram) (S : Set D.Generator) (x y : S) (d : ℤ) : Prop :=
  D.HasDegreeDifference x.1 y.1 d

variable {G G' G'' : Type*} {R : Type*} [CommRing R] {P : G → G → ℤ → Prop}
  {P' : G' → G' → ℤ → Prop} {P'' : G'' → G'' → ℤ → Prop}

/-- Any two non-zero coefficients, of multiplicities `n` and `n'`, shift the degree between their
ends by `2 (n - n')`. -/
def PassesDegrees (P : G → G → ℤ → Prop) (P' : G' → G' → ℤ → Prop) (f : G → G' → ℤ → R) : Prop :=
  ∀ x y n x' y' n', f x y n ≠ 0 → f x' y' n' ≠ 0 →
    ∀ d, P' y y' (d + 2 * (n - n')) ↔ P x x' d

/-- Composites pass degrees. -/
theorem PassesDegrees.convolve {f : G → G' → ℤ → R} {g : G' → G'' → ℤ → R}
    (hf : PassesDegrees P P' f) (hg : PassesDegrees P' P'' g) :
    PassesDegrees P P'' (FlavourLevels.convolve f g) := by
  intro x z n x' z' n' h h' d
  have hex : ∀ {a b k}, FlavourLevels.convolve f g a b k ≠ 0 →
      ∃ y j, f a y j ≠ 0 ∧ g y b (k - j) ≠ 0 := by
    intro a b k hne
    rw [FlavourLevels.convolve] at hne
    obtain ⟨y, hy⟩ : ∃ y, ∑ j ∈ Finset.Icc 0 k, f a y j * g y b (k - j) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (finsum_eq_zero_of_forall_eq_zero hall)
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact ⟨y, j, left_ne_zero_of_mul hj, right_ne_zero_of_mul hj⟩
  obtain ⟨y, j, hfy, hgy⟩ := hex h
  obtain ⟨y', j', hfy', hgy'⟩ := hex h'
  rw [← hf x y j x' y' j' hfy hfy' d,
    ← hg y z (n - j) y' z' (n' - j') hgy hgy' (d + 2 * (j - j')),
    show d + 2 * (j - j') + 2 * (n - j - (n' - j')) = d + 2 * (n - n') by ring]

/-- A map of generators that keeps the degrees passes them. -/
theorem passesDegrees_mapCoeff {e : G → G'} (h : ∀ x y d, P' (e x) (e y) d ↔ P x y d) :
    PassesDegrees P P' (mapCoeff R e) := by
  intro x y n x' y' n' hne hne' d
  rw [mapCoeff] at hne hne'
  split_ifs at hne with hx
  · split_ifs at hne' with hx'
    · obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨rfl, rfl⟩ := hx'
      rw [sub_self, mul_zero, add_zero]
      exact h x x' d
    · exact absurd rfl hne'
  · exact absurd rfl hne

/-- Coefficients that come from relations of degree `-2 n` between their ends pass the degrees,
the degrees being antisymmetric and additive. -/
theorem passesDegrees_of_degree (hsymm : ∀ x y d, P x y d → P y x (-d))
    (htrans : ∀ x y z d d', P x y d → P y z d' → P x z (d + d')) {f : G → G → ℤ → R}
    (hf : ∀ x y n, f x y n ≠ 0 → P x y (-(2 * n))) : PassesDegrees P P f := by
  intro x y n x' y' n' h h' d
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · have := htrans _ _ _ _ _ (htrans _ _ _ _ _ (hf x y n h) hd) (hsymm _ _ _ (hf x' y' n' h'))
    rwa [show -(2 * n) + (d + 2 * (n - n')) + -(-(2 * n')) = d by ring] at this
  · have := htrans _ _ _ _ _ (htrans _ _ _ _ _ (hsymm _ _ _ (hf x y n h)) hd) (hf x' y' n' h')
    rwa [show -(-(2 * n)) + d + -(2 * n') = d + 2 * (n - n') by ring] at this

/-- Transposed coefficients pass the reversed degrees backwards. -/
theorem PassesDegrees.swap {f : G → G' → ℤ → R} (hf : PassesDegrees P P' f) :
    PassesDegrees (fun y y' => P' y' y) (fun x x' => P x' x) fun y x => f x y := by
  intro y x n y' x' n' h h' d
  have := hf x' y' n' x y n h' h (d + 2 * (n - n'))
  rwa [show d + 2 * (n - n') + 2 * (n' - n) = d by ring, iff_comm] at this

/-- Equivalences up to `N` that pass degrees, in both directions. -/
def AreDegreeEquivalentUpTo (N : ℕ) (P : G → G → ℤ → Prop) (P' : G' → G' → ℤ → Prop)
    (c : G → G → ℤ → R) (c' : G' → G' → ℤ → R) : Prop :=
  (∃ f, IsEquivUpTo N c c' f ∧ PassesDegrees P P' f) ∧
    ∃ g, IsEquivUpTo N c' c g ∧ PassesDegrees P' P g

variable {N : ℕ} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {c'' : G'' → G'' → ℤ → R}

/-- The relation is symmetric. -/
theorem AreDegreeEquivalentUpTo.symm (h : AreDegreeEquivalentUpTo N P P' c c') :
    AreDegreeEquivalentUpTo N P' P c' c :=
  And.symm h

/-- The relation is transitive. -/
theorem AreDegreeEquivalentUpTo.trans [Finite G] [Finite G'] [Finite G'']
    (h : AreDegreeEquivalentUpTo N P P' c c') (h' : AreDegreeEquivalentUpTo N P' P'' c' c'')
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hc'' : ∀ x y n, n < 0 → c'' x y n = 0) : AreDegreeEquivalentUpTo N P P'' c c'' := by
  obtain ⟨⟨f, hf, hfd⟩, g, hg, hgd⟩ := h
  obtain ⟨⟨f', hf', hfd'⟩, g', hg', hgd'⟩ := h'
  exact ⟨⟨_, hf.comp hf' hc hc' hc'', hfd.convolve hfd'⟩,
    _, hg'.comp hg hc'' hc' hc, hgd'.convolve hgd⟩

/-- **Counts that agree up to `N`** under a bijection of generators that keeps the degrees. -/
theorem AreDegreeEquivalentUpTo.of_eq [Finite G] [Finite G'] (e : G ≃ G')
    (hd : ∀ x y d, P' (e x) (e y) d ↔ P x y d)
    (h : ∀ x y (n : ℤ), 0 ≤ n → n ≤ N → c' (e x) (e y) n = c x y n) :
    AreDegreeEquivalentUpTo N P P' c c' :=
  ⟨⟨_, isEquivUpTo_mapCoeff e h, passesDegrees_mapCoeff hd⟩,
    _, isEquivUpTo_mapCoeff e.symm fun x y n h0 hn => by
      rw [← h (e.symm x) (e.symm y) n h0 hn, e.apply_symm_apply, e.apply_symm_apply],
    passesDegrees_mapCoeff fun x y d => by
      rw [← hd, e.apply_symm_apply, e.apply_symm_apply]⟩

/-- Forgetting the degrees. -/
theorem AreDegreeEquivalentUpTo.areEquivalentUpTo (h : AreDegreeEquivalentUpTo N P P' c c') :
    AreEquivalentUpTo N c c' :=
  ⟨h.1.imp fun _ => And.left, h.2.imp fun _ => And.left⟩

/-- **Transposed differentials** are equivalent for the reversed degrees. -/
theorem AreDegreeEquivalentUpTo.swap {k : Type*} [Field k] [Finite G] [Finite G']
    {c : G → G → ℤ → k} {c' : G' → G' → ℤ → k} (h : AreDegreeEquivalentUpTo N P P' c c') :
    AreDegreeEquivalentUpTo N (fun x y => P y x) (fun x y => P' y x) (fun x y => c y x)
      fun x y => c' y x := by
  obtain ⟨⟨f, hf, hfd⟩, g, hg, hgd⟩ := h
  exact ⟨⟨_, hg.swap, hgd.swap⟩, _, hf.swap, hfd.swap⟩

end FloerAnalysis.FlavourLevels
