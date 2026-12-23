/-
The standard frame of the torus without `n` open discs.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Curves
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Paths

/-!
# The standard frame of the torus without discs

On the torus without `n` open discs the upright annulus `δ` around the circle of first coordinate
`0` and the level annulus `β` around the circle of height `0` cross once.  The upright annuli `γ j`
run between the discs `j - 1` and `j`.  Each of them crosses `β` once, and its core is the upright
line of real part `j + 1/2` in the hole chart.  The cores of `δ` and `γ j` separate the discs
`0, …, j - 1` from the others.

## Main definitions

* `ComplementaryLemmas.TorusFrame.delta`, `ComplementaryLemmas.TorusFrame.beta`, `ComplementaryLemmas.TorusFrame.gamma`

## Main results

* `ComplementaryLemmas.TorusFrame.cross_delta_beta`, `ComplementaryLemmas.TorusFrame.cross_gamma_beta`
* `ComplementaryLemmas.TorusFrame.holeChart_mem_core_gamma_iff`: the core of `γ j` in the hole chart.
* `ComplementaryLemmas.TorusFrame.joinedIn_rings`, `ComplementaryLemmas.TorusFrame.joinedIn_right`,
  `ComplementaryLemmas.TorusFrame.joinedIn_left`: the two sides of `δ` and `γ j`.
-/

open Set Topology TorusWinding unitInterval
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.TorusFrame

universe v

variable {n : ℕ} {C : Type v} (label : Fin n → C)

/-- An increasing map of the line onto `(-1/8, 1/8)` that vanishes at `1/2`. -/
def narrow (r : ℝ) : ℝ := (squeeze (r - 1 / 2) - 1 / 2) / 2

/-- The values of `narrow` lie in `(-1/8, 1/8)`. -/
theorem abs_narrow_lt (r : ℝ) : |narrow r| < 1 / 8 := by
  have h := squeeze_mem (r - 1 / 2)
  rw [abs_lt, narrow]
  constructor <;> linarith [h.1, h.2]

/-- The map `narrow` vanishes at `1/2`. -/
theorem narrow_half : narrow (1 / 2) = 0 := by
  rw [narrow, sub_self, squeeze_zero, sub_self, zero_div]

/-- The map `narrow` is increasing. -/
theorem strictMono_narrow : StrictMono narrow := fun r s h => by
  have := strictMono_squeeze (sub_lt_sub_right h (1 / 2))
  unfold narrow
  linarith

/-- The map `narrow` is an open embedding. -/
theorem isOpenEmbedding_narrow : IsOpenEmbedding narrow := by
  have h := (affineHomeomorph (1 / 2 : ℝ) (-(1 / 4)) (by norm_num)).isOpenEmbedding.comp
    (isOpenEmbedding_squeeze.comp (Homeomorph.subRight (1 / 2 : ℝ)).isOpenEmbedding)
  convert h using 1
  funext r
  simp [narrow]
  ring

/-- The first coordinates of the annulus between the discs `j - 1` and `j`. -/
def gap (j : ℕ) (r : ℝ) : ℝ := squeeze (j + squeeze (r - 1 / 2))

/-- The first coordinates of the annulus between the discs `j - 1` and `j` increase. -/
theorem strictMono_gap (j : ℕ) : StrictMono (gap j) := fun _ _ h =>
  strictMono_squeeze (add_lt_add_right (strictMono_squeeze (sub_lt_sub_right h _)) _)

/-- The first coordinates of the annulus between the discs `j - 1` and `j` form an open interval. -/
theorem isOpenEmbedding_gap (j : ℕ) : IsOpenEmbedding (gap j) :=
  isOpenEmbedding_squeeze.comp ((Homeomorph.addLeft (j : ℝ)).isOpenEmbedding.comp
    (isOpenEmbedding_squeeze.comp (Homeomorph.subRight (1 / 2 : ℝ)).isOpenEmbedding))

/-- The annulus between the discs `j - 1` and `j` meets no disc. -/
theorem gap_mem (j : ℕ) (r : ℝ) (y : UnitAddCircle) :
    ((gap j r : UnitAddCircle), y) ∈ (holes n)ᶜ := by
  rintro ⟨z, ⟨k, hk⟩, hz⟩
  have h1 : z.re = j + squeeze (r - 1 / 2) :=
    isOpenEmbedding_coe_squeeze.injective (congrArg Prod.fst hz)
  have h2 := squeeze_mem (r - 1 / 2)
  have h3 : |z.re - (k + 1)| < 1 / 4 := by
    refine lt_of_le_of_lt ?_ hk
    have := Complex.abs_re_le_norm (z - ((k : ℕ) + 1 : ℂ))
    simpa using this
  rw [h1, abs_lt] at h3
  have h4 : (j : ℝ) < k + 1 := by linarith [h2.1]
  have h5 : (k : ℝ) < j := by linarith [h2.2]
  have h6 : j < (k : ℕ) + 1 := by exact_mod_cast h4
  have h7 : (k : ℕ) < j := by exact_mod_cast h5
  omega

/-- The curve `δ`: the upright annulus around the circle of first coordinate `0`. -/
def delta : UnitAddCircle × ℝ → surface label :=
  upright label narrow fun r y => left_mem ((abs_narrow_lt r).le.trans (by norm_num)) y

/-- A level annulus around the circle of height `0` misses the discs. -/
theorem narrow_mem (r : ℝ) (x : UnitAddCircle) : (x, (narrow r : UnitAddCircle)) ∈ (holes n)ᶜ :=
  low_mem ((abs_narrow_lt r).le.trans (by norm_num)) x

/-- The curve `β`: the level annulus around the circle of height `0`. -/
def beta : UnitAddCircle × ℝ → surface label := level label 0 narrow narrow_mem

/-- The curve `γ j`: the upright annulus between the discs `j - 1` and `j`. -/
def gamma (j : Fin n) : UnitAddCircle × ℝ → surface label := upright label (gap j) (gap_mem j)

/-- The values of `narrow` differ by less than one. -/
theorem narrow_sub_lt (x y : ℝ) : narrow x - narrow y < 1 := by
  linarith [(abs_lt.1 (abs_narrow_lt x)).2, (abs_lt.1 (abs_narrow_lt y)).1]

/-- The curves `δ` and `β` cross once. -/
theorem cross_delta_beta : ∃ φ ∈ (surface label).orientation.discs,
    (∀ p : I × I, (p.1 : ℝ) = 1 / 2 → φ p ∈ delta label '' univ ×ˢ {1 / 2}) ∧
    (∀ p : I × I, (p.2 : ℝ) = 1 / 2 → φ p ∈ beta label '' univ ×ˢ {1 / 2}) ∧
    delta label '' univ ×ˢ {1 / 2} ∩ beta label '' univ ×ˢ {1 / 2} ⊆
      φ '' {p | (p.1 : ℝ) = 1 / 2 ∧ (p.2 : ℝ) = 1 / 2} :=
  cross_upright_level label _ _ 0 narrow_half

/-- The curves `γ j` and `β` cross once. -/
theorem cross_gamma_beta (j : Fin n) : ∃ φ ∈ (surface label).orientation.discs,
    (∀ p : I × I, (p.1 : ℝ) = 1 / 2 → φ p ∈ gamma label j '' univ ×ˢ {1 / 2}) ∧
    (∀ p : I × I, (p.2 : ℝ) = 1 / 2 → φ p ∈ beta label '' univ ×ˢ {1 / 2}) ∧
    gamma label j '' univ ×ˢ {1 / 2} ∩ beta label '' univ ×ˢ {1 / 2} ⊆
      φ '' {p | (p.1 : ℝ) = 1 / 2 ∧ (p.2 : ℝ) = 1 / 2} :=
  cross_upright_level label _ _ 0 narrow_half

/-- The curve `δ` is a positive annulus. -/
theorem positive_delta :
    ∃ h : IsOpenEmbedding fun z : (univ : Set (UnitAddCircle × ℝ)) => delta label z,
      ∀ φ : C(I × I, (univ : Set (UnitAddCircle × ℝ))),
        (∀ p, (φ p : UnitAddCircle × ℝ) = modelSquare p) →
          (⟨_, h.continuous⟩ : C((univ : Set (UnitAddCircle × ℝ)), surface label)).comp φ ∈
            (surface label).orientation.discs :=
  positive_upright label _ isOpenEmbedding_narrow strictMono_narrow narrow_sub_lt

/-- The curve `β` is a positive annulus. -/
theorem positive_beta :
    ∃ h : IsOpenEmbedding fun z : (univ : Set (UnitAddCircle × ℝ)) => beta label z,
      ∀ φ : C(I × I, (univ : Set (UnitAddCircle × ℝ))),
        (∀ p, (φ p : UnitAddCircle × ℝ) = modelSquare p) →
          (⟨_, h.continuous⟩ : C((univ : Set (UnitAddCircle × ℝ)), surface label)).comp φ ∈
            (surface label).orientation.discs :=
  positive_level label _ 0 isOpenEmbedding_narrow strictMono_narrow narrow_sub_lt

/-- The curves `γ j` are positive annuli. -/
theorem positive_gamma (j : Fin n) :
    ∃ h : IsOpenEmbedding fun z : (univ : Set (UnitAddCircle × ℝ)) => gamma label j z,
      ∀ φ : C(I × I, (univ : Set (UnitAddCircle × ℝ))),
        (∀ p, (φ p : UnitAddCircle × ℝ) = modelSquare p) →
          (⟨_, h.continuous⟩ : C((univ : Set (UnitAddCircle × ℝ)), surface label)).comp φ ∈
            (surface label).orientation.discs :=
  positive_upright label _ (isOpenEmbedding_gap j) (strictMono_gap j) fun x y => by
    unfold gap
    linarith [(squeeze_mem (j + squeeze (x - 1 / 2))).2, (squeeze_mem (j + squeeze (y - 1 / 2))).1]

/-- The curve `δ` does not meet the curves `γ j`. -/
theorem disjoint_delta_gamma (j : Fin n) :
    Disjoint (range (delta label)) (range (gamma label j)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨s, r⟩, rfl⟩ ⟨⟨s', r'⟩, h⟩
  have h1 := abs_lt.1 (abs_narrow_lt r)
  have h2 := squeeze_mem (j + squeeze (r' - 1 / 2))
  have h3 : gap j r' = narrow r := eq_of_coe_eq (congrArg (fun q : Holed n => q.1.1) h)
    (by unfold gap; linarith [h1.1, h2.2]) (by unfold gap; linarith [h1.2, h2.1])
  unfold gap at h3
  linarith [h1.2, h2.1]

/-- The curves `γ j` do not meet each other. -/
theorem disjoint_gamma {j l : Fin n} (h : j ≠ l) :
    Disjoint (range (gamma label j)) (range (gamma label l)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨s, r⟩, rfl⟩ ⟨⟨s', r'⟩, h'⟩
  have h1 : (l : ℝ) + squeeze (r' - 1 / 2) = j + squeeze (r - 1 / 2) :=
    isOpenEmbedding_coe_squeeze.injective (congrArg (fun q : Holed n => q.1.1) h')
  have h2 := squeeze_mem (r - 1 / 2)
  have h3 := squeeze_mem (r' - 1 / 2)
  have h4 : (l : ℝ) < j + 1 := by linarith [h2.2, h3.1]
  have h5 : (j : ℝ) < l + 1 := by linarith [h3.2, h2.1]
  have h6 : (l : ℕ) < j + 1 := by exact_mod_cast h4
  have h7 : (j : ℕ) < l + 1 := by exact_mod_cast h5
  exact h (Fin.ext (by omega))

/-- Points with a coordinate in `(-1/8, 1/8)` keep away from the hole chart. -/
theorem notMem_closure_holeChart {q : Holed n} {r : ℝ}
    (h : q.1.1 = (narrow r : ℝ) ∨ q.1.2 = (narrow r : ℝ)) :
    q ∉ closure (range (holeChart label)) := by
  let K : Set UnitAddCircle := (fun r : ℝ => (r : UnitAddCircle)) '' Icc (1 / 4) (3 / 4)
  have hK : IsClosed K := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  have hsub : closure (range (holeChart label)) ⊆ {q : Holed n | q.1.1 ∈ K ∧ q.1.2 ∈ K} := by
    refine closure_minimal ?_ ((hK.preimage (by fun_prop)).inter (hK.preimage (by fun_prop)))
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨_, Ioo_subset_Icc_self (squeeze_mem _), rfl⟩,
      ⟨_, Ioo_subset_Icc_self (squeeze_mem _), rfl⟩⟩
  have hne : ((narrow r : ℝ) : UnitAddCircle) ∉ K := by
    rintro ⟨a, ha, h⟩
    have h1 := abs_lt.1 (abs_narrow_lt r)
    have := eq_of_coe_eq h (by linarith [ha.2, h1.1]) (by linarith [ha.1, h1.2])
    linarith [ha.1, h1.2]
  intro hq
  rcases h with h | h
  · exact hne (h ▸ (hsub hq).1)
  · exact hne (h ▸ (hsub hq).2)

/-- The annuli `δ` and `β` keep away from the hole chart. -/
theorem disjoint_closure_holeChart :
    Disjoint (range (delta label) ∪ range (beta label)) (closure (range (holeChart label))) := by
  refine disjoint_left.2 ?_
  rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
  · exact notMem_closure_holeChart label (.inl rfl)
  · exact notMem_closure_holeChart label (.inr rfl)

/-- The core of `δ` is the upright circle of first coordinate `0`. -/
theorem mem_core_delta_iff {q : Holed n} :
    q ∈ delta label '' univ ×ˢ {1 / 2} ↔ q.1.1 = 0 := by
  constructor
  · rintro ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
    have hr' : r = 1 / 2 := hr
    subst hr'
    show ((narrow (1 / 2) : ℝ) : UnitAddCircle) = 0
    rw [narrow_half]
    exact AddCircle.coe_zero 1
  · intro h
    refine ⟨(q.1.2, 1 / 2), ⟨mem_univ _, rfl⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
    show ((narrow (1 / 2) : ℝ) : UnitAddCircle) = q.1.1
    rw [narrow_half, h]
    exact AddCircle.coe_zero 1

/-- The first coordinate of the core of `γ j`. -/
theorem gap_half (j : ℕ) : gap j (1 / 2) = squeeze (j + 1 / 2) := by
  rw [gap, sub_self, squeeze_zero]

/-- The core of `γ j` is an upright circle. -/
theorem mem_core_gamma_iff {j : Fin n} {q : Holed n} :
    q ∈ gamma label j '' univ ×ˢ {1 / 2} ↔ q.1.1 = (squeeze ((j : ℕ) + 1 / 2) : ℝ) := by
  constructor
  · rintro ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
    have hr' : r = 1 / 2 := hr
    subst hr'
    show ((gap j (1 / 2) : ℝ) : UnitAddCircle) = _
    rw [gap_half]
  · intro h
    refine ⟨(q.1.2, 1 / 2), ⟨mem_univ _, rfl⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
    show ((gap j (1 / 2) : ℝ) : UnitAddCircle) = q.1.1
    rw [gap_half, h]

/-- In the hole chart the core of `γ j` is the upright line of real part `j + 1/2`. -/
theorem holeChart_mem_core_gamma_iff {j : Fin n}
    (z : {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖}) :
    holeChart label z ∈ gamma label j '' univ ×ˢ {1 / 2} ↔ (z : ℂ).re = (j : ℕ) + 1 / 2 :=
  (mem_core_gamma_iff label).trans isOpenEmbedding_coe_squeeze.injective.eq_iff

/-- Off the core of `δ` and an upright circle, two points are joined exactly when their first
coordinates lie on the same side of the circle. -/
theorem joinedIn_core_iff {A : Set (Holed n)} {c a b : ℝ}
    (hA : ∀ q : Holed n, q ∈ A ↔ q.1.1 = (squeeze c : ℝ)) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) (hac : a ≠ squeeze c) (hbc : b ≠ squeeze c) {p q : Holed n}
    (hp : (a : UnitAddCircle) = p.1.1) (hq : (b : UnitAddCircle) = q.1.1) :
    JoinedIn (delta label '' univ ×ˢ {1 / 2} ∪ A)ᶜ p q ↔ (a < squeeze c ↔ b < squeeze c) := by
  have hc := squeeze_mem c
  refine joinedIn_iff ha hb ⟨by linarith [hc.1], by linarith [hc.2]⟩ hac hbc hp hq fun r => ?_
  exact not_or.trans (and_congr (not_congr (mem_core_delta_iff label)) (not_congr (hA r)))

/-- A point of the ring around the disc `k` lies to the left of an upright line between the rings
around the discs `j - 1` and `j` exactly when `k < j`. -/
theorem exists_coe_eq_of_mem_ring {j k : Fin n} {c : ℝ} (hc : |c - ((j : ℕ) + 1 / 2)| < 1 / 8)
    {x : surface label}
    (hx : x ∈ holeChart label '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    ∃ a ∈ Ioo (0 : ℝ) 1, a ≠ squeeze c ∧ (a : UnitAddCircle) = (show Holed n from x).1.1 ∧
      (a < squeeze c ↔ k < j) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hz' : |(z : ℂ).re - (k + 1)| ≤ 3 / 8 := by
    have := (Complex.abs_re_le_norm ((z : ℂ) - ((k : ℕ) + 1 : ℂ))).trans hz
    simpa using this
  have hs := squeeze_mem (z : ℂ).re
  rw [abs_le] at hz'
  rw [abs_lt] at hc
  refine ⟨squeeze (z : ℂ).re, ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun h => ?_, rfl, ?_⟩
  · have h1 := strictMono_squeeze.injective h
    rcases lt_or_ge k j with h2 | h2
    · have h3 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h2
      linarith [hz'.2, hc.1]
    · have h3 : (j : ℝ) ≤ k := by exact_mod_cast h2
      linarith [hz'.1, hc.2]
  · rw [strictMono_squeeze.lt_iff_lt]
    constructor
    · intro h1
      have h2 : (k : ℝ) < j := by linarith [hz'.1, hc.2]
      exact_mod_cast h2
    · intro h1
      have h3 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h1
      linarith [hz'.2, hc.1]

section Sides

variable {A : Set (Holed n)} {j k : Fin n} {c : ℝ}
  (hA : ∀ q : Holed n, q ∈ A ↔ q.1.1 = (squeeze c : ℝ)) (hc : |c - ((j : ℕ) + 1 / 2)| < 1 / 8)
include hA hc

/-- The core of `δ` and an upright line between the rings around the discs `j - 1` and `j` separate
the rings around the discs `k < j` from the others. -/
theorem joinedIn_core_rings {l : Fin n} {x y : surface label}
    (hx : x ∈ holeChart label '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8})
    (hy : y ∈ holeChart label '' {z | ‖(z : ℂ) - ((l : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    JoinedIn (delta label '' univ ×ˢ {1 / 2} ∪ A)ᶜ x y ↔ (k < j ↔ l < j) := by
  obtain ⟨a, ha, hac, hax, hak⟩ := exists_coe_eq_of_mem_ring label hc hx
  obtain ⟨b, hb, hbc, hby, hbl⟩ := exists_coe_eq_of_mem_ring label hc hy
  rw [← hak, ← hbl]
  exact joinedIn_core_iff label hA ha hb hac hbc hax hby

/-- Off the core of `δ` and an upright line between the rings around the discs `j - 1` and `j`, the
right side of `δ` is joined to the discs `k < j`. -/
theorem joinedIn_core_right {x : surface label}
    (hx : x ∈ holeChart label '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    JoinedIn (delta label '' univ ×ˢ {1 / 2} ∪ A)ᶜ (delta label (0, 1)) x ↔ k < j := by
  obtain ⟨a, ha, hac, hax, hak⟩ := exists_coe_eq_of_mem_ring label hc hx
  have h0 : 0 < narrow 1 := by
    have := strictMono_narrow (show (1 / 2 : ℝ) < 1 by norm_num)
    rwa [narrow_half] at this
  have h1 := (abs_lt.1 (abs_narrow_lt 1)).2
  have h2 := squeeze_mem c
  have h3 : narrow 1 < squeeze c := by linarith [h2.1]
  rw [← hak, ← true_iff (a < _), ← eq_true h3]
  exact joinedIn_core_iff label hA ⟨h0, by linarith⟩ ha h3.ne hac rfl hax

/-- Off the core of `δ` and an upright line between the rings around the discs `j - 1` and `j`, the
left side of `δ` is joined to the discs `k ≥ j`. -/
theorem joinedIn_core_left {x : surface label}
    (hx : x ∈ holeChart label '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    JoinedIn (delta label '' univ ×ˢ {1 / 2} ∪ A)ᶜ (delta label (0, 0)) x ↔ j ≤ k := by
  obtain ⟨a, ha, hac, hax, hak⟩ := exists_coe_eq_of_mem_ring label hc hx
  have h0 : narrow 0 < 0 := by
    have := strictMono_narrow (show (0 : ℝ) < 1 / 2 by norm_num)
    rwa [narrow_half] at this
  have h1 := (abs_lt.1 (abs_narrow_lt 0)).1
  have h2 := squeeze_mem c
  have h3 : ¬ narrow 0 + 1 < squeeze c := by linarith [h2.2]
  rw [← not_lt, ← hak, ← false_iff (a < _), ← eq_false h3]
  refine joinedIn_core_iff label hA ⟨by linarith, by linarith⟩ ha (by linarith [h2.2]) hac ?_ hax
  show ((narrow 0 + 1 : ℝ) : UnitAddCircle) = ((narrow 0 : ℝ) : UnitAddCircle)
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

end Sides

/-- The line of real part `j + 1/2` runs between the rings around the discs `j - 1` and `j`. -/
theorem abs_sub_self_lt (j : Fin n) : |((j : ℕ) + 1 / 2 : ℝ) - ((j : ℕ) + 1 / 2)| < 1 / 8 := by
  rw [sub_self, abs_zero]
  norm_num

/-- The cores of `δ` and `γ j` separate the rings around the discs `k < j` from the others. -/
theorem joinedIn_rings {j k l : Fin n} {x y : surface label}
    (hx : x ∈ holeChart label '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8})
    (hy : y ∈ holeChart label '' {z | ‖(z : ℂ) - ((l : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    JoinedIn (delta label '' univ ×ˢ {1 / 2} ∪ gamma label j '' univ ×ˢ {1 / 2})ᶜ x y ↔
      (k < j ↔ l < j) :=
  joinedIn_core_rings label (fun _ => mem_core_gamma_iff label) (abs_sub_self_lt j) hx hy

/-- Off the cores of `δ` and `γ j`, the right side of `δ` is joined to the discs `k < j`. -/
theorem joinedIn_right {j k : Fin n} {x : surface label}
    (hx : x ∈ holeChart label '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    JoinedIn (delta label '' univ ×ˢ {1 / 2} ∪ gamma label j '' univ ×ˢ {1 / 2})ᶜ
      (delta label (0, 1)) x ↔ k < j :=
  joinedIn_core_right label (fun _ => mem_core_gamma_iff label) (abs_sub_self_lt j) hx

/-- Off the cores of `δ` and `γ j`, the left side of `δ` is joined to the discs `k ≥ j`. -/
theorem joinedIn_left {j k : Fin n} {x : surface label}
    (hx : x ∈ holeChart label '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8}) :
    JoinedIn (delta label '' univ ×ˢ {1 / 2} ∪ gamma label j '' univ ×ˢ {1 / 2})ᶜ
      (delta label (0, 0)) x ↔ j ≤ k :=
  joinedIn_core_left label (fun _ => mem_core_gamma_iff label) (abs_sub_self_lt j) hx

end ComplementaryLemmas.TorusFrame
