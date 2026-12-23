/-
Bands of a closed non-orientable surface with its vertex removed.
-/
import Canon.Lemmas.Surface.ClosedTypes.FoldedSphere
import Canon.Lemmas.Surface.CrosscapPolygon
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Bands on a sphere with crosscaps

Let `f` be the quotient map of the disc onto the sphere with `g` crosscaps, and `v` the image of
the vertices of the polygon.  Away from `v` every letter of the word is an open side, closed in
the complement of `v`, and the two open sectors of the disc over the two copies of the side make
a band around it.  The cores leave the open disc, so the surface without `v` has bands
whose cores leave one plane.

## Main results

* `HomologyTheories.exists_bands_compl_vertex`
-/

open Set Metric Topology Real

noncomputable section

namespace HomologyTheories

namespace CrosscapSide

open Surface Surface.CrosscapPolygon

/-- The point over the side `k` of the `2 g`-gon at logarithmic depth `p.2`, in proportion
`sigmoid p.1` along the side. -/
def sector (g k : ℕ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp ⟨-p.2, π / g * (k + Real.sigmoid p.1)⟩

/-- The norm of a point over a side is given by its depth. -/
theorem norm_sector (g k : ℕ) (p : ℝ × ℝ) : ‖sector g k p‖ = Real.exp (-p.2) := by
  rw [sector, Complex.norm_exp]

/-- The sector over a side as a map of the plane to the disc, folded along the side. -/
def halfBand (g k : ℕ) (p : ℝ × ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨sector g k (p.1, |p.2|), mem_closedBall_zero_iff.2 (by rw [norm_sector]; simp)⟩

/-- The depth vanishes exactly on the boundary circle. -/
theorem norm_halfBand_lt_one {g k : ℕ} {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    ‖(halfBand g k p : ℂ)‖ < 1 := by
  change ‖sector g k (p.1, |p.2|)‖ < 1
  rw [norm_sector]
  simpa using hp

/-- At depth zero the sector is the open side. -/
theorem halfBand_eq_edgePoint (g k : ℕ) {p : ℝ × ℝ} (hp : p.2 = 0) :
    halfBand g k p = edgePoint g (k + Real.sigmoid p.1) := by
  refine Subtype.ext ?_
  change Complex.exp _ = (Circle.exp _ : ℂ)
  rw [Circle.coe_exp]
  congr 1
  apply Complex.ext <;> simp [hp]
  ring

/-- The sector over a side is an open embedding of the plane into the complex line. -/
theorem isOpenEmbedding_sector {g k : ℕ} (hk : k < 2 * g) : IsOpenEmbedding (sector g k) := by
  have hg : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  let a : ℝ ≃ₜ ℝ := (Homeomorph.addLeft (k : ℝ)).trans
    (Homeomorph.mulLeft₀ (π / g) (by positivity))
  have hσ : IsOpenEmbedding Real.sigmoid :=
    ⟨Real.sigmoid_strictMono.isEmbedding_of_ordConnected
      (by rw [Real.range_sigmoid]; exact ordConnected_Ioo),
      by rw [Real.range_sigmoid]; exact isOpen_Ioo⟩
  have hw : IsOpenEmbedding fun p : ℝ × ℝ =>
      Complex.equivRealProdCLM.symm (-p.2, a (Real.sigmoid p.1)) :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp
      (((Homeomorph.neg ℝ).isOpenEmbedding.prodMap (a.isOpenEmbedding.comp hσ)).comp
        (Homeomorph.prodComm ℝ ℝ).isOpenEmbedding)
  have he : sector g k = Complex.exp ∘ fun p : ℝ × ℝ =>
      Complex.equivRealProdCLM.symm (-p.2, a (Real.sigmoid p.1)) := by
    funext p
    exact congrArg Complex.exp (Complex.ext (by simp) (by simp [a]))
  rw [he]
  refine .of_continuous_injective_isOpenMap (Complex.continuous_exp.comp hw.continuous) ?_
    (Complex.isOpenMap_exp.comp hw.isOpenMap)
  intro p q hpq
  apply hw.injective
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hpq
  have him : π / g * (k + Real.sigmoid p.1) = π / g * (k + Real.sigmoid q.1) + n * (2 * π) := by
    simpa [a] using congrArg Complex.im hn
  have hs : Real.sigmoid p.1 - Real.sigmoid q.1 = 2 * g * n := by field_simp at him; linarith
  have hp0 := Real.sigmoid_pos p.1
  have hp1 := Real.sigmoid_lt_one p.1
  have hq0 := Real.sigmoid_pos q.1
  have hq1 := Real.sigmoid_lt_one q.1
  have h1 : (1 : ℝ) ≤ 2 * g := by exact_mod_cast (show 1 ≤ 2 * g by omega)
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith
    · exact h
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  simpa [hn0] using hn

/-- Two parameters of the polygon give one point only at its two ends. -/
theorem eq_of_edgePoint_eq {g : ℕ} {t t' : ℝ} (ht : t ∈ Icc 0 (2 * (g : ℝ)))
    (ht' : t' ∈ Ioo 0 (2 * (g : ℝ))) (h : edgePoint g t = edgePoint g t') : t = t' := by
  have hg : (0 : ℝ) < g := by linarith [ht'.1, ht'.2]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.ext
    (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h) :
    Circle.exp (π * t / g) = Circle.exp (π * t' / g))
  field_simp at hn
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith [ht.1, ht'.2]
    · exact h
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith [ht.2, ht'.1]
  simpa [hn0] using hn

/-- A natural number plus a proper fraction determines both. -/
theorem natCast_add_inj {a b : ℕ} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : (a : ℝ) + s = b + t) : a = b ∧ s = t := by
  obtain rfl : a = b := le_antisymm
    (Nat.lt_succ_iff.1 (by exact_mod_cast (by linarith [hs.1, ht.2] : (a : ℝ) < b + 1)))
    (Nat.lt_succ_iff.1 (by exact_mod_cast (by linarith [hs.2, ht.1] : (b : ℝ) < a + 1)))
  exact ⟨rfl, add_left_cancel h⟩

/-- Sectors over different sides are disjoint, and each is met once at each depth. -/
theorem halfBand_inj {g k l : ℕ} (hk : k < 2 * g) (hl : l < 2 * g) {p q : ℝ × ℝ}
    (h : halfBand g k p = halfBand g l q) : k = l ∧ p.1 = q.1 ∧ |p.2| = |q.2| := by
  have hv : sector g k (p.1, |p.2|) = sector g l (q.1, |q.2|) := congrArg Subtype.val h
  have habs : |p.2| = |q.2| := by simpa [norm_sector] using congrArg norm hv
  have hk' : (k : ℝ) + 1 ≤ 2 * g := by exact_mod_cast hk
  have hl' : (l : ℝ) + 1 ≤ 2 * g := by exact_mod_cast hl
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hp0 := Real.sigmoid_pos p.1
  have hp1 := Real.sigmoid_lt_one p.1
  have hq0 := Real.sigmoid_pos q.1
  have hq1 := Real.sigmoid_lt_one q.1
  have he : edgePoint g (k + Real.sigmoid p.1) = edgePoint g (l + Real.sigmoid q.1) := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hv
    have him : π / g * (k + Real.sigmoid p.1) = π / g * (l + Real.sigmoid q.1) + n * (2 * π) := by
      simpa using congrArg Complex.im hn
    have hc : Circle.exp (π * (k + Real.sigmoid p.1) / g) =
        Circle.exp (π * (l + Real.sigmoid q.1) / g) := Circle.exp_eq_exp.2 ⟨n, ?_⟩
    · exact Subtype.ext (congrArg (fun c : Circle => (c : ℂ)) hc)
    linarith [show π * (k + Real.sigmoid p.1) / g = π / g * (k + Real.sigmoid p.1) by ring,
      show π * (l + Real.sigmoid q.1) / g = π / g * (l + Real.sigmoid q.1) by ring]
  obtain ⟨rfl, h1⟩ := natCast_add_inj ⟨hp0.le, hp1.le⟩ ⟨hq0, hq1⟩
    (eq_of_edgePoint_eq ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ he)
  exact ⟨rfl, Real.sigmoid_injective h1, habs⟩

variable {X : Type*} {g : ℕ} {f : closedBall (0 : ℂ) 1 → X}
  (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (CrosscapRel g) z w)

/-- The band of the letter `j`: below the core the sector over the first copy of the side, above
it the sector over the second copy. -/
def band (g : ℕ) (f : closedBall (0 : ℂ) 1 → X) (j : ℕ) (p : ℝ × ℝ) : X :=
  if p.2 ≤ 0 then f (halfBand g (2 * j) p) else f (halfBand g (2 * j + 1) p)

include hfib

/-- A property shared by glued boundary points is constant on the fibres of the quotient map. -/
theorem iff_of_map_eq {A : closedBall (0 : ℂ) 1 → Prop}
    (hA : ∀ a b, CrosscapRel g a b → (A a ↔ A b)) {z w : closedBall (0 : ℂ) 1}
    (h : f z = f w) : A z ↔ A w := by
  induction (hfib z w).1 h with
  | rel a b hab => exact hA a b hab
  | refl a => rfl
  | symm a b h' ih => exact (ih ((hfib a b).2 h')).symm
  | trans a b c h1 h2 ih1 ih2 => exact (ih1 ((hfib a b).2 h1)).trans (ih2 ((hfib b c).2 h2))

/-- An interior point of the disc is glued to no other point. -/
theorem eq_of_map_eq_interior {z w : closedBall (0 : ℂ) 1} (hw : ‖(w : ℂ)‖ < 1)
    (h : f z = f w) : z = w := by
  refine (iff_of_map_eq hfib (A := fun a => a = w) ?_ h).2 rfl
  rintro a b ⟨j, s, -, ha, hb⟩
  exact iff_of_false (fun e => by rw [← e, ha, Circle.norm_coe] at hw; exact lt_irrefl _ hw)
    (fun e => by rw [← e, hb, Circle.norm_coe] at hw; exact lt_irrefl _ hw)

/-- An interior point of a side is glued only to the corresponding point of the other side. -/
theorem eq_or_eq_of_map_eq_edge (j : Fin g) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {z : closedBall (0 : ℂ) 1} (h : f z = f (edgePoint g (2 * (j : ℕ) + s))) :
    z = edgePoint g (2 * (j : ℕ) + s) ∨ z = edgePoint g (2 * (j : ℕ) + 1 + s) := by
  refine (iff_of_map_eq hfib (A := fun a => a = edgePoint g (2 * (j : ℕ) + s) ∨
    a = edgePoint g (2 * (j : ℕ) + 1 + s)) ?_ h).2 (.inl rfl)
  rintro a b ⟨i, t, ht, ha, hb⟩
  obtain rfl : a = edgePoint g (2 * (i : ℕ) + t) := Subtype.ext ha
  obtain rfl : b = edgePoint g (2 * (i : ℕ) + 1 + t) := Subtype.ext hb
  have hi : 2 * ((i : ℕ) : ℝ) + 2 ≤ 2 * g := by exact_mod_cast (show 2 * i.1 + 2 ≤ 2 * g by omega)
  have hj : 2 * ((j : ℕ) : ℝ) + 2 ≤ 2 * g := by exact_mod_cast (show 2 * j.1 + 2 ≤ 2 * g by omega)
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have key : ∀ c d : ℕ, c < 2 → d < 2 →
      edgePoint g (2 * (i : ℕ) + c + t) = edgePoint g (2 * (j : ℕ) + d + s) →
      c = d ∧ (i : ℕ) = j ∧ t = s := by
    intro c d hc hd he
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast (show c ≤ 1 by omega)
    have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    obtain ⟨h1, h2⟩ := natCast_add_inj (a := 2 * i + c) (b := 2 * j + d) ht hs (by
      push_cast
      exact eq_of_edgePoint_eq ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ he)
    exact ⟨by omega, by omega, h2⟩
  constructor
  · rintro (he | he)
    · obtain ⟨-, h1, rfl⟩ := key 0 0 two_pos two_pos (by simpa using he)
      exact .inr (by rw [h1])
    · exact absurd (key 0 1 two_pos one_lt_two (by simpa using he)).1 zero_ne_one
  · rintro (he | he)
    · exact absurd (key 1 0 one_lt_two two_pos (by simpa using he)).1 one_ne_zero
    · obtain ⟨-, h1, rfl⟩ := key 1 1 one_lt_two one_lt_two (by simpa using he)
      exact .inl (by rw [h1])

/-- At depth zero the two sectors of a letter have the same image. -/
theorem map_halfBand_eq (j : Fin g) {p : ℝ × ℝ} (hp : p.2 = 0) :
    f (halfBand g (2 * j) p) = f (halfBand g (2 * j + 1) p) := by
  rw [halfBand_eq_edgePoint g _ hp, halfBand_eq_edgePoint g _ hp]
  push_cast
  exact rim_side hfib j ⟨(Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩

/-- Above the core a band is the sector over the second copy of its side. -/
theorem band_of_nonneg (j : Fin g) {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    band g f j p = f (halfBand g (2 * j + 1) p) := by
  rcases hp.eq_or_lt with h | h
  · rw [band, if_pos h.ge, map_halfBand_eq hfib j h.symm]
  · rw [band, if_neg h.not_ge]

/-- The points glued to a part of a band are the two matching parts of sectors. -/
theorem preimage_band_image (j : Fin g) (U : Set (ℝ × ℝ)) :
    f ⁻¹' (band g f j '' U) = halfBand g (2 * j) '' (U ∩ {p | p.2 ≤ 0}) ∪
      halfBand g (2 * j + 1) '' (U ∩ {p | 0 ≤ p.2}) := by
  ext z
  constructor
  · rintro ⟨p, hp, he⟩
    rcases lt_trichotomy p.2 0 with h | h | h
    · rw [band, if_pos h.le] at he
      exact .inl ⟨p, ⟨hp, h.le⟩,
        (eq_of_map_eq_interior hfib (norm_halfBand_lt_one h.ne) he.symm).symm⟩
    · rw [band, if_pos h.le, halfBand_eq_edgePoint g _ h] at he
      push_cast at he
      obtain hz | hz :=
        eq_or_eq_of_map_eq_edge hfib j ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩ he.symm
      · exact .inl ⟨p, ⟨hp, h.le⟩, by rw [halfBand_eq_edgePoint g _ h, hz]; push_cast; rfl⟩
      · exact .inr ⟨p, ⟨hp, h.ge⟩, by rw [halfBand_eq_edgePoint g _ h, hz]; push_cast; rfl⟩
    · rw [band, if_neg h.not_ge] at he
      exact .inr ⟨p, ⟨hp, h.le⟩,
        (eq_of_map_eq_interior hfib (norm_halfBand_lt_one h.ne') he.symm).symm⟩
  · rintro (⟨p, ⟨hp, h⟩, rfl⟩ | ⟨p, ⟨hp, h⟩, rfl⟩)
    · exact ⟨p, hp, if_pos h⟩
    · exact ⟨p, hp, band_of_nonneg hfib j h⟩

/-- The bands of different letters are disjoint and each is met once. -/
theorem band_inj {i j : Fin g} {p q : ℝ × ℝ} (h : band g f i p = band g f j q) :
    i = j ∧ p = q := by
  have hi := i.isLt
  have hj := j.isLt
  have key : ∀ z, f z = band g f j q → z ∈ halfBand g (2 * j) '' ({q} ∩ {p | p.2 ≤ 0}) ∪
      halfBand g (2 * j + 1) '' ({q} ∩ {p | 0 ≤ p.2}) := fun z hz => by
    rw [← preimage_band_image hfib]
    exact ⟨q, rfl, hz.symm⟩
  rw [band] at h
  split_ifs at h with hp <;> rcases key _ h with ⟨r, ⟨rfl, hr⟩, he⟩ | ⟨r, ⟨rfl, hr⟩, he⟩ <;>
    obtain ⟨hk, h1, h2⟩ := halfBand_inj (by omega) (by omega) he
  · exact ⟨Fin.ext (by omega), Prod.ext h1.symm
      (by rw [abs_of_nonpos hr, abs_of_nonpos hp] at h2; linarith)⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), Prod.ext h1.symm
      (by rw [abs_of_nonneg hr, abs_of_pos (not_le.1 hp)] at h2; exact h2.symm)⟩

variable [TopologicalSpace X]

/-- The band of a letter is an open embedding. -/
theorem isOpenEmbedding_band (hq : IsQuotientMap f) (j : Fin g) :
    IsOpenEmbedding (band g f j) := by
  have hj := j.isLt
  have hc : ∀ k, k < 2 * g → Continuous (halfBand g k) := fun k hk =>
    ((isOpenEmbedding_sector hk).continuous.comp
      (continuous_fst.prodMk continuous_snd.abs)).subtype_mk _
  refine .of_continuous_injective_isOpenMap ?_ (fun p q h => (band_inj hfib h).2) fun U hU => ?_
  · exact Continuous.if_le (hq.continuous.comp (hc _ (by omega)))
      (hq.continuous.comp (hc _ (by omega))) continuous_snd continuous_const
      fun p hp => map_halfBand_eq hfib j hp
  have hup : halfBand g (2 * j + 1) '' (U ∩ {p | 0 ≤ p.2}) =
      Subtype.val ⁻¹' (sector g (2 * j + 1) '' U) := by
    ext z
    constructor
    · rintro ⟨p, ⟨hp, h⟩, rfl⟩
      exact ⟨p, hp, by change _ = sector g _ (p.1, |p.2|); rw [abs_of_nonneg h]⟩
    · rintro ⟨p, hp, he⟩
      have h : 0 ≤ p.2 := by
        have hz := mem_closedBall_zero_iff.1 z.2
        rw [← he, norm_sector, Real.exp_le_one_iff] at hz
        linarith
      exact ⟨p, ⟨hp, h⟩, Subtype.ext (by
        change sector g _ (p.1, |p.2|) = _; rw [abs_of_nonneg h, he])⟩
  have hdown : halfBand g (2 * j) '' (U ∩ {p | p.2 ≤ 0}) =
      Subtype.val ⁻¹' (sector g (2 * j) '' ((fun p : ℝ × ℝ => (p.1, -p.2)) ⁻¹' U)) := by
    ext z
    constructor
    · rintro ⟨p, ⟨hp, h⟩, rfl⟩
      exact ⟨(p.1, -p.2), by simpa using hp,
        by change _ = sector g _ (p.1, |p.2|); rw [abs_of_nonpos h]⟩
    · rintro ⟨p, hp, he⟩
      have h : 0 ≤ p.2 := by
        have hz := mem_closedBall_zero_iff.1 z.2
        rw [← he, norm_sector, Real.exp_le_one_iff] at hz
        linarith
      exact ⟨(p.1, -p.2), ⟨hp, neg_nonpos.2 h⟩, Subtype.ext (by
        change sector g _ (p.1, |-p.2|) = _; rw [abs_neg, abs_of_nonneg h, he])⟩
  rw [← hq.isOpen_preimage, preimage_band_image hfib, hup, hdown]
  exact (((isOpenEmbedding_sector (by omega)).isOpenMap _
      (hU.preimage (by fun_prop))).preimage continuous_subtype_val).union
    (((isOpenEmbedding_sector (by omega)).isOpenMap _ hU).preimage continuous_subtype_val)

omit [TopologicalSpace X] in
/-- No point of an open side, and no interior point, is glued to a vertex. -/
theorem band_ne_vertex (j : Fin g) (p : ℝ × ℝ) : band g f j p ≠ f (edgePoint g 0) := by
  intro he
  have h0 : edgePoint g 0 ∈ f ⁻¹' (band g f j '' univ) := ⟨p, trivial, he⟩
  rw [preimage_band_image hfib] at h0
  obtain ⟨r, -, hr⟩ | ⟨r, -, hr⟩ := h0 <;>
  · rcases eq_or_ne r.2 0 with h | h
    · rw [halfBand_eq_edgePoint g _ h] at hr
      push_cast at hr
      have hj : 2 * ((j : ℕ) : ℝ) + 2 ≤ 2 * g := by
        exact_mod_cast (show 2 * j.1 + 2 ≤ 2 * g by omega)
      have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      have h0 := Real.sigmoid_pos r.1
      have h1 := Real.sigmoid_lt_one r.1
      linarith [eq_of_edgePoint_eq ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ hr.symm]
    · have h1 := congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) hr
      exact (norm_halfBand_lt_one h).ne (h1.trans (Circle.norm_coe _))

omit [TopologicalSpace X] in
/-- A boundary point of the disc goes to the vertex or to a core. -/
theorem map_eq_vertex_or_band (hg : 0 < g) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    f z = f (edgePoint g 0) ∨ ∃ (j : Fin g) (x : ℝ), f z = band g f j (x, 0) := by
  obtain ⟨k, hk2, t, ht, rfl⟩ := Surface.FoldedSphere.exists_edgePoint_eq hg hz
  rcases ht.1.eq_or_lt with rfl | h
  · exact .inl (by rw [add_zero, rim_natCast hfib hk2.le])
  obtain ⟨x, rfl⟩ : t ∈ range Real.sigmoid := by
    rw [Real.range_sigmoid]
    exact ⟨h, ht.2⟩
  have hzk : edgePoint g (k + Real.sigmoid x) = halfBand g k (x, 0) :=
    (halfBand_eq_edgePoint g k (p := (x, 0)) rfl).symm
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact .inr ⟨⟨m, by omega⟩, x, by rw [hzk]; exact (if_pos le_rfl).symm⟩
  · exact .inr ⟨⟨m, by omega⟩, x, by
      rw [hzk]; exact (band_of_nonneg hfib ⟨m, by omega⟩ (p := (x, 0)) le_rfl).symm⟩

end CrosscapSide

open Surface Surface.CrosscapPolygon CrosscapSide

/-- A sphere with crosscaps, with the vertex of its polygon removed, has at least one band: the
open sides are the cores of the bands, and what they leave is the open polygon, one plane. -/
theorem exists_bands_compl_vertex {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℕ}
    (hX : IsNonorientableOfGenus X g) :
    ∃ (v : X) (k : ℕ) (β : Fin (k + 1) → ℝ × ℝ → ↥({v}ᶜ : Set X)),
      (∀ i, IsOpenEmbedding (β i)) ∧
      Pairwise (fun i j => Disjoint (range (β i)) (range (β j))) ∧
      (∀ i, IsClosed (β i '' (univ ×ˢ {0}))) ∧
      ∃ m, Nonempty (↥(⋃ i, β i '' (univ ×ˢ {0}))ᶜ ≃ₜ Fin m × EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨hg, f, hq, hfib⟩ := hX
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hg
  set v := f (edgePoint (k + 1) 0) with hv
  let β : Fin (k + 1) → ℝ × ℝ → ↥({v}ᶜ : Set X) := fun j p =>
    ⟨band (k + 1) f j p, band_ne_vertex hfib j p⟩
  have hopen : IsOpen ({v}ᶜ : Set X) := isOpen_compl_singleton
  refine ⟨v, k, β, fun j => .of_comp _ hopen.isOpenEmbedding_subtypeVal
    (isOpenEmbedding_band hfib hq j), fun i j hij => ?_, fun j => ?_, 1, ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hpq⟩
    exact hij (band_inj hfib (congrArg Subtype.val hpq)).1.symm
  · have hC : IsClosed (f '' (edgePoint (k + 1) '' Icc (2 * (j : ℕ) : ℝ) (2 * (j : ℕ) + 1))) :=
      ((isCompact_Icc.image (continuous_edgePoint (k + 1))).image hq.continuous).isClosed
    convert hC.preimage continuous_subtype_val using 1
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨⟨x, a⟩, ⟨-, rfl⟩, he⟩
      refine ⟨_, ⟨_, ⟨le_add_of_nonneg_right (Real.sigmoid_pos x).le,
        add_le_add le_rfl (Real.sigmoid_lt_one x).le⟩, rfl⟩, ?_⟩
      refine Eq.trans ?_ (show band (k + 1) f j (x, 0) = y from congrArg Subtype.val he)
      rw [band, if_pos le_rfl, halfBand_eq_edgePoint (k + 1) _ rfl]
      push_cast
      rfl
    · rintro ⟨_, ⟨t, ⟨ht0, ht1⟩, rfl⟩, rfl⟩
      have hj := j.isLt
      obtain ⟨x, hx⟩ : t - 2 * (j : ℕ) ∈ range Real.sigmoid := by
        rw [Real.range_sigmoid]
        refine ⟨sub_pos.2 (ht0.lt_of_ne fun h => hy ?_), sub_lt_iff_lt_add'.2
          (ht1.lt_of_ne fun h => hy ?_)⟩
        · have h2 := rim_natCast hfib (m := 2 * (j : ℕ)) (by omega)
          push_cast at h2
          rw [← h, h2]
          rfl
        · have h2 := rim_natCast hfib (m := 2 * (j : ℕ) + 1) (by omega)
          push_cast at h2
          rw [h, h2]
          rfl
      refine ⟨(x, 0), ⟨trivial, rfl⟩, Subtype.ext ?_⟩
      change band (k + 1) f j (x, 0) = f (edgePoint (k + 1) t)
      rw [band, if_pos le_rfl, halfBand_eq_edgePoint (k + 1) _ rfl]
      push_cast
      rw [hx, add_sub_cancel]
  · let ι : ball (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := Set.inclusion ball_subset_closedBall
    have hι : IsOpenEmbedding ι := ⟨.inclusion ball_subset_closedBall, by
      rw [Set.range_inclusion]
      exact isOpen_ball.preimage continuous_subtype_val⟩
    have hin : ∀ (w : ball (0 : ℂ) 1) z, f z = f (ι w) → z = ι w := fun w _ =>
      eq_of_map_eq_interior hfib (mem_ball_zero_iff.1 w.2)
    have hne : ∀ w, f (ι w) ≠ v := fun w hw => by
      have := mem_ball_zero_iff.1 w.2
      rw [show (w : ℂ) = edgePoint (k + 1) 0 from
        congrArg Subtype.val (hin w _ hw.symm).symm] at this
      exact this.ne (Circle.norm_coe _)
    have he : IsOpenEmbedding fun w => f (ι w) :=
      .of_continuous_injective_isOpenMap (hq.continuous.comp hι.continuous)
        (fun a b h => hι.injective (hin b _ h)) fun U hU => by
          rw [← hq.isOpen_preimage]
          convert hι.isOpenMap U hU using 1
          ext z
          exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, (hin w z h.symm).symm⟩,
            fun ⟨w, hw, h⟩ => ⟨w, hw, congrArg f h⟩⟩
    let e : ball (0 : ℂ) 1 → ↥({v}ᶜ : Set X) := fun w => ⟨f (ι w), hne w⟩
    have he' : IsOpenEmbedding e := .of_comp _ hopen.isOpenEmbedding_subtypeVal he
    have hrange : range e = (⋃ j, β j '' (univ ×ˢ {0}))ᶜ := by
      ext ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hq.surjective y
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · rintro ⟨w, hw⟩ j ⟨⟨x, a⟩, ⟨-, rfl⟩, hx⟩
        have h1 : band (k + 1) f j (x, 0) = f (ι w) := congrArg Subtype.val (hx.trans hw.symm)
        rw [band, if_pos le_rfl] at h1
        have h2 := congrArg (fun q : closedBall (0 : ℂ) 1 => ‖(q : ℂ)‖) (hin w _ h1)
        rw [halfBand_eq_edgePoint (k + 1) _ rfl] at h2
        exact (mem_ball_zero_iff.1 w.2).ne (h2.symm.trans (Circle.norm_coe _))
      · intro hz
        rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
        · exact ⟨⟨z, mem_ball_zero_iff.2 h⟩, Subtype.ext rfl⟩
        · rcases map_eq_vertex_or_band hfib hg h with h' | ⟨j, x, h'⟩
          · exact absurd h' hy
          · exact absurd ⟨(x, 0), ⟨trivial, rfl⟩, Subtype.ext h'.symm⟩ (hz j)
    exact ⟨(Homeomorph.setCongr hrange.symm).trans <| he'.isEmbedding.toHomeomorph.symm.trans <|
      Homeomorph.unitBall.symm.trans <|
      Complex.orthonormalBasisOneI.repr.toHomeomorph.trans (Homeomorph.uniqueProd (Fin 1) _).symm⟩

end HomologyTheories

end
