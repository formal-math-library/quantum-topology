/-
The product of the quadrilateral orbifold with an interval.
-/
import Canon.Lemmas.ComplementaryLemmas.Orbifold.Fold
import Canon.Lemmas.ComplementaryLemmas.Orbifold.Product
import Canon.Lemmas.ComplementaryLemmas.Pinching.Square
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Perfect

/-!
# The quadrilateral orbifold times an interval

The product of the square without its corners with the interval `[-1, 1]` is a three-dimensional
orbifold with boundary. The four sides times the interval are mirrors, and the boundary consists of
the top and the bottom.

## Main definitions and results

* `Pinching.Slab`, `Pinching.Slab.orbifold`.
* `Pinching.Slab.card_isotropyGroup`.
* `Pinching.Slab.annulusChart`: the segment that joins two opposite sides, times the interval, is
  the quotient of an annulus by a reflection.
* `Pinching.Slab.false_of_disc`: a quotient of a disc does not meet two opposite mirrors.
-/

open Set Topology TopologicalSpace ComplementaryLemmas.FreeChart ComplementaryLemmas.OrbifoldProduct

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The square without its corners, times an interval. -/
abbrev Slab : Type := Square × Icc (-1 : ℝ) 1

namespace Slab

/-- The heights of the charts of the interval. -/
def heights : Opens Ray where
  carrier := {h | (h : ℝ) < 2}
  is_open' := isOpen_lt continuous_subtype_val continuous_const

/-- The charts of the interval at its two ends. -/
def level (s : Bool) (h : heights) : Icc (-1 : ℝ) 1 :=
  ⟨Square.sign s * (1 - h.1.1), by
    have h1 : h.1.1 < 2 := h.2
    have h2 := h.1.2
    refine abs_le.1 ?_
    rw [abs_mul, Square.abs_sign, one_mul, abs_le]
    exact ⟨by linarith, by linarith⟩⟩

/-- The charts of the interval are open embeddings. -/
theorem isOpenEmbedding_level (s : Bool) : IsOpenEmbedding (level s) := by
  have hc : Continuous (level s) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.mul (continuous_const.sub
      (continuous_subtype_val.comp continuous_subtype_val))
  refine ⟨.of_comp hc continuous_subtype_val ?_, ?_⟩
  · have hs : Square.sign s ≠ 0 := fun h => by
      have := Square.abs_sign s
      rw [h, abs_zero] at this
      exact zero_ne_one this
    exact ((Homeomorph.subLeft (1 : ℝ)).trans (Homeomorph.mulLeft₀ _ hs)).isEmbedding.comp
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  · have h : range (level s) = {t : Icc (-1 : ℝ) 1 | -1 < Square.sign s * (t : ℝ)} := by
      ext t
      constructor
      · rintro ⟨h, rfl⟩
        have h1 : h.1.1 < 2 := h.2
        show -1 < Square.sign s * (Square.sign s * (1 - h.1.1))
        rw [← mul_assoc, Square.sign_mul_sign]
        linarith
      · intro ht
        have h1 : |Square.sign s * (t : ℝ)| ≤ 1 := by
          rw [abs_mul, Square.abs_sign, one_mul]
          exact abs_le.2 t.2
        refine ⟨⟨⟨1 - Square.sign s * t, by linarith [(abs_le.1 h1).2]⟩, ?_⟩, Subtype.ext ?_⟩
        · show 1 - Square.sign s * (t : ℝ) < 2
          linarith [show -1 < Square.sign s * (t : ℝ) from ht]
        · show Square.sign s * (1 - (1 - Square.sign s * (t : ℝ))) = t
          rw [sub_sub_cancel, ← mul_assoc, Square.sign_mul_sign, one_mul]
    rw [h]
    exact isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val)

/-- The ends of the interval. -/
def ends : Set (Icc (-1 : ℝ) 1) := {t | |(t : ℝ)| = 1}

/-- The charts map the height zero, and no other, to an end. -/
theorem level_mem_ends (s : Bool) (h : heights) : level s h ∈ ends ↔ h.1.1 = 0 := by
  have h1 : h.1.1 < 2 := h.2
  have h2 := h.1.2
  show |Square.sign s * (1 - h.1.1)| = 1 ↔ _
  rw [abs_mul, Square.abs_sign, one_mul, abs_eq zero_le_one]
  constructor
  · rintro (h3 | h3) <;> linarith
  · intro h3
    rw [h3, sub_zero]
    exact Or.inl rfl

/-- The charts cover the interval. -/
theorem exists_level (t : Icc (-1 : ℝ) 1) : ∃ (J : Opens Ray)
    (f : J → Icc (-1 : ℝ) 1), IsOpenEmbedding f ∧
      (∀ j, f j ∈ ends ↔ ((j : Ray) : ℝ) = 0) ∧ t ∈ range f := by
  obtain ⟨t, h1, h2⟩ := t
  rcases le_total 0 t with h | h
  · exact ⟨heights, level true, isOpenEmbedding_level _, level_mem_ends _,
      ⟨⟨1 - t, by linarith⟩, show 1 - t < 2 by linarith⟩,
      Subtype.ext (by simp [level, Square.sign])⟩
  · exact ⟨heights, level false, isOpenEmbedding_level _, level_mem_ends _,
      ⟨⟨1 + t, by linarith⟩, show 1 + t < 2 by linarith⟩,
      Subtype.ext (by simp [level, Square.sign])⟩

/-- **The quadrilateral orbifold times an interval.** -/
def orbifold : OrbifoldWithBoundary 3 Slab := prod Square.orbifold ends exists_level

/-- The isotropy groups of the charts of the square have at most two elements. -/
theorem card_isotropy_le {d : OrbifoldChart (continuousGroupoid Plane) Square}
    (hd : d ∈ Square.orbifold.atlas) (y : d.source) :
    Nat.card (d.isotropy y) = 1 ∨ Nat.card (d.isotropy y) = 2 := by
  have h1 : Nat.card (d.isotropy y) ≤ 2 ∧ Finite (d.isotropy y) := by
    rcases hd with ⟨U, hU, rfl⟩ | ⟨i, rfl⟩
    · have h : (Square.interiorChart U hU).isotropy y = ⊥ := eq_bot_iff.2 fun g hg => hg.1
      rw [h]
      exact ⟨by simp, inferInstance⟩
    · have h : (Square.sideChart i).isotropy y ≤ (Square.sideChart i).group := fun g hg => hg.1
      have hm : Nat.card (Square.sideChart i).group ≤ 2 :=
        (Nat.card_coe_set_eq ({1, Square.mirror} : Set (Square.collar ≃ₜ Square.collar))).trans_le
          ((ncard_insert_le _ _).trans (by rw [ncard_singleton]))
      have := (Square.sideChart i).finite_group
      exact ⟨(Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)).trans hm,
        Finite.of_injective _ (Subgroup.inclusion_injective h)⟩
  have := h1.2
  have h2 : 0 < Nat.card (d.isotropy y) := Nat.card_pos
  omega

/-- The order of the isotropy group of a point of the square does not depend on the chart. -/
theorem card_isotropy {d : OrbifoldChart (continuousGroupoid Plane) Square}
    (hd : d ∈ Square.orbifold.atlas) (y : d.source) :
    Nat.card (d.isotropy y) = Nat.card (Square.orbifold.isotropyGroup (d.proj y)) := by
  have h1 := (Square.orbifold.covers (d.proj y)).choose_spec
  have h2 := h1.2.choose_spec
  have h3 : d.isotropy y = ⊥ ↔ Square.orbifold.isotropyGroup (d.proj y) = ⊥ :=
    ⟨isotropy_eq_bot_of_compatible (Square.orbifold.compatible _ hd _ h1.1) h2.symm,
      isotropy_eq_bot_of_compatible (Square.orbifold.compatible _ h1.1 _ hd) h2⟩
  rw [← Subgroup.card_eq_one, ← Subgroup.card_eq_one] at h3
  have h4 : Nat.card (Square.orbifold.isotropyGroup (d.proj y)) = 1 ∨
      Nat.card (Square.orbifold.isotropyGroup (d.proj y)) = 2 := card_isotropy_le h1.1 _
  rcases card_isotropy_le hd y with h5 | h5 <;> rcases h4 with h6 | h6
  · rw [h5, h6]
  · exact absurd (h3.1 h5) (by rw [h6]; decide)
  · exact absurd (h3.2 h6) (by rw [h5]; decide)
  · rw [h5, h6]

/-- **The isotropy groups** have order two on the mirrors, and are trivial elsewhere. -/
theorem card_isotropyGroup (x : Slab) [hx : Decidable (x.1.1 ∈ Square.openSquare)] :
    Nat.card (orbifold.isotropyGroup x) = if x.1.1 ∈ Square.openSquare then 1 else 2 := by
  have key : ∀ c ∈ orbifold.atlas, ∀ y : c.source, c.proj y = x →
      Nat.card (c.isotropy y) = if x.1.1 ∈ Square.openSquare then 1 else 2 := by
    rintro _ ⟨d, hd, J, f, hf, -, -, rfl⟩ y rfl
    exact (card_isotropy_prodChart d hf y).trans ((card_isotropy hd _).trans
      (@Square.card_isotropyGroup _ hx))
  exact key _ (orbifold.covers x).choose_spec.1 _ (orbifold.covers x).choose_spec.2.choose_spec

/-- The segment that joins two opposite sides, times the interval. -/
def strip : Set Slab := {x | x.1.1 1 = 0}

/-- The strip has no interior. -/
theorem interior_strip : interior strip = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hx1 : x.1.1 1 = 0 := interior_subset (s := strip) hx
  let f : unitInterval → Slab := fun u => (⟨!₂[x.1.1 0, (u : ℝ) / 2], x.1.2.1, by
    show |(u : ℝ) / 2| ≤ 1
    rw [abs_of_nonneg (by linarith [u.2.1])]
    linarith [u.2.2], Or.inr (by
    show |(u : ℝ) / 2| < 1
    rw [abs_of_nonneg (by linarith [u.2.1])]
    linarith [u.2.2])⟩, x.2)
  have hf : Continuous f := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_const
    fun_prop
  have h0 : f 0 = x := Prod.ext (Subtype.ext (Square.ext_plane rfl (by
    show ((0 : unitInterval) : ℝ) / 2 = x.1.1 1
    rw [hx1]
    simp))) rfl
  have h1 : f ⁻¹' interior strip = {0} := by
    ext u
    refine ⟨fun h => ?_, ?_⟩
    · have h2 : (u : ℝ) / 2 = 0 := interior_subset (s := strip) h
      exact Subtype.ext (by simpa using h2)
    · rintro rfl
      rw [mem_preimage, h0]
      exact hx
  have h2 : IsClopen ({0} : Set unitInterval) :=
    ⟨isClosed_singleton, h1 ▸ isOpen_interior.preimage hf⟩
  have h3 : (1 : unitInterval) ∈ ({0} : Set unitInterval) := by
    rw [h2.eq_univ (singleton_nonempty 0)]
    trivial
  exact one_ne_zero (α := unitInterval) h3

/-- **The strip is a two-dimensional suborbifold.** -/
theorem exists_isChart_strip {x : Slab} (hx : x ∈ strip) : ∃ d, orbifold.IsChart d ∧
    x ∈ range d.proj ∧ d.proj ⁻¹' strip = {y : d.source | (y : EuclideanHalfSpace 3).1 2 = 0} := by
  obtain ⟨c, hc, ⟨z, hz⟩, hc'⟩ := Square.isSuborbifold_segment.2 x.1 hx
  obtain ⟨J, f, hf, -, j, hj⟩ := exists_level x.2
  refine ⟨_, isChart_prodChart _ _ _ hc hf, ⟨(prodHomeo c.source J).symm (z, j), ?_⟩, ?_⟩
  · exact (congrArg (Prod.map c.proj f) ((prodHomeo c.source J).apply_symm_apply _)).trans
      (Prod.ext hz hj)
  · ext y
    have h1 : (prodHomeo c.source J y).1 ∈ c.proj ⁻¹' Square.segment ↔
        ∀ i : Fin 2, 1 ≤ i.val → ((prodHomeo c.source J y).1 : Plane) i = 0 := by
      rw [hc']
      rfl
    refine h1.trans ⟨fun h => h 1 le_rfl, fun h i hi => ?_⟩
    obtain rfl : i = 1 := Fin.ext (by omega)
    exact h

/-- The annulus covers the strip. -/
def annulusMap (p : unitInterval × Circle) : strip :=
  ⟨(⟨!₂[(p.2 : ℂ).re, 0], by
    have h := Complex.abs_re_le_norm p.2
    rw [Circle.norm_coe] at h
    exact ⟨h, by simp, Or.inr (by simp)⟩⟩,
    ⟨2 * p.1 - 1, by linarith [p.1.2.1], by linarith [p.1.2.2]⟩), rfl⟩

/-- The reflection of the annulus. -/
def annulusFlip : unitInterval × Circle ≃ₜ unitInterval × Circle :=
  (Homeomorph.refl unitInterval).prodCongr (Homeomorph.inv Circle)

/-- The annulus is folded along two segments. -/
theorem annulusMap_eq_iff (x y : unitInterval × Circle) :
    annulusMap x = annulusMap y ↔ x = y ∨ annulusFlip x = y := by
  obtain ⟨p, z⟩ := x
  obtain ⟨q, w⟩ := y
  constructor
  · intro h
    have h1 : (z : ℂ).re = (w : ℂ).re := congrArg (fun a : strip => a.1.1.1 0) h
    have h2 : 2 * (p : ℝ) - 1 = 2 * q - 1 := congrArg (fun a : strip => a.1.2.1) h
    have h3 : p = q := Subtype.ext (by linarith)
    have h4 := Circle.normSq_coe z
    have h5 := Circle.normSq_coe w
    rw [Complex.normSq_apply] at h4 h5
    have h6 : (z : ℂ).im ^ 2 = (w : ℂ).im ^ 2 := by
      rw [h1] at h4
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h6 with h7 | h7
    · exact Or.inl (Prod.ext h3 (Circle.ext (Complex.ext h1 h7)))
    · refine Or.inr (Prod.ext h3 (Circle.ext ?_))
      show ((z⁻¹ : Circle) : ℂ) = w
      rw [Circle.coe_inv_eq_conj]
      exact Complex.ext h1 (by rw [Complex.conj_im, h7, neg_neg])
  · rintro (h | h)
    · rw [h]
    · rw [← h]
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
      show !₂[(z : ℂ).re, 0] = !₂[((z⁻¹ : Circle) : ℂ).re, 0]
      rw [Circle.coe_inv_eq_conj, Complex.conj_re]

/-- The points of the annulus that are fixed by the reflection. -/
theorem annulusFlip_eq_iff {x : unitInterval × Circle} :
    annulusFlip x = x ↔ (x.2 : ℂ).im = 0 := by
  have h : annulusFlip x = x ↔ x.2⁻¹ = x.2 :=
    ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
  rw [h, ← Circle.coe_inj, Circle.coe_inv_eq_conj, Complex.conj_eq_iff_im]

/-- The points that are fixed by the reflection have no interior. -/
theorem interior_annulusFlip : interior {x | annulusFlip x = x} = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hU : IsOpen (Prod.snd '' interior {x | annulusFlip x = x}) := isOpenMap_snd _ isOpen_interior
  have hfin : ({1, -1} : Set Circle).Finite := (finite_singleton _).insert _
  have : Nontrivial Circle := ⟨1, -1, fun h => by
    have h1 : (1 : ℝ) = -1 := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at h1⟩
  obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := (dense_univ.sdiff_finite hfin).inter_open_nonempty _ hU
    ⟨_, x, hx, rfl⟩
  have hw' : w ∈ {x | annulusFlip x = x} := interior_subset hw
  have h1 := annulusFlip_eq_iff.1 hw'
  have h2 := Circle.normSq_coe w.2
  rw [Complex.normSq_apply, h1, mul_zero, add_zero, ← sq] at h2
  refine hz.2 ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h2.trans (one_pow 2).symm) with h2 | h2
  · exact Or.inl (Circle.ext (Complex.ext h2 h1))
  · exact Or.inr (Circle.ext (Complex.ext (by simpa using h2) (by simpa using h1)))

/-- The annulus covers the whole strip. -/
theorem surjective_annulusMap : Function.Surjective annulusMap := by
  rintro ⟨⟨⟨x, h0, h1, h2⟩, t⟩, hx⟩
  have hx' : x 1 = 0 := hx
  have h3 : x 0 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 h0
  have hz : Complex.normSq ⟨x 0, √(1 - x 0 ^ 2)⟩ = 1 := by
    rw [Complex.normSq_mk, Real.mul_self_sqrt (by linarith)]
    ring
  refine ⟨(⟨(t + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩,
    ⟨⟨x 0, √(1 - x 0 ^ 2)⟩, mem_sphere_zero_iff_norm.2 (by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, hz, one_pow])⟩), ?_⟩
  refine Subtype.ext (Prod.ext (Subtype.ext (Square.ext_plane rfl hx'.symm)) (Subtype.ext ?_))
  show 2 * (((t : ℝ) + 1) / 2) - 1 = t
  ring

/-- The map of the annulus onto the strip is continuous. -/
theorem continuous_annulusMap : Continuous annulusMap := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
    (Continuous.subtype_mk ?_ _)) _
  · have h : Continuous fun p : unitInterval × Circle => (p.2 : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
    fun_prop
  · exact (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const

/-- **The strip is the quotient of an annulus** by a reflection. -/
def annulusChart : OrbifoldChart (continuousGroupoid (unitInterval × Circle)) strip :=
  foldChart annulusFlip (fun x => Prod.ext rfl (inv_inv x.2)) interior_annulusFlip annulusMap
    continuous_annulusMap surjective_annulusMap annulusMap_eq_iff

/-- A point of the strip lies on a mirror if and only if it is covered by a fixed point. -/
theorem annulusMap_mem_openSquare (x : unitInterval × Circle) :
    (annulusMap x : Slab).1.1 ∈ Square.openSquare ↔ (x.2 : ℂ).im ≠ 0 := by
  have h := Circle.normSq_coe x.2
  rw [Complex.normSq_apply] at h
  have h1 : (annulusMap x : Slab).1.1 ∈ Square.openSquare ↔ |(x.2 : ℂ).re| < 1 :=
    ⟨fun h => h.1, fun h => ⟨h, show |(0 : ℝ)| < 1 by simp⟩⟩
  rw [h1, ← sq_lt_one_iff_abs_lt_one, ← sq_pos_iff]
  constructor <;> intro h2 <;> nlinarith

/-- **The isotropy groups** of the strip are those of the orbifold. -/
theorem nonempty_isotropy_annulusChart (y : annulusChart.source) :
    Nonempty (annulusChart.isotropy y ≃* orbifold.isotropyGroup (annulusChart.proj y : strip)) := by
  classical
  have h1 := card_isotropy_foldChart annulusFlip (fun x => Prod.ext rfl (inv_inv x.2))
    interior_annulusFlip annulusMap continuous_annulusMap surjective_annulusMap annulusMap_eq_iff y
  have h2 := card_isotropyGroup (annulusMap y : Slab)
  have h3 := annulusMap_mem_openSquare y.1
  have h4 := annulusFlip_eq_iff (x := y.1)
  refine nonempty_mulEquiv_of_card ((h1.trans ?_).trans h2.symm) ?_
  · by_cases h : (y.1.2 : ℂ).im = 0
    · rw [if_pos (h4.2 h), if_neg (h3.not.2 (not_not.2 h))]
    · rw [if_neg (h4.not.2 h), if_pos (h3.2 h)]
  · rw [show Nat.card (annulusChart.isotropy y) = _ from h1]
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]

/-- The ends of the annulus lie on the boundary. -/
theorem annulusMap_mem_ends (x : unitInterval × Circle) :
    (annulusMap x : Slab).2 ∈ ends ↔ x.1 = 0 ∨ x.1 = 1 := by
  show |2 * (x.1 : ℝ) - 1| = 1 ↔ _
  rw [abs_eq zero_le_one, Subtype.ext_iff, Subtype.ext_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr (show (x.1 : ℝ) = 1 by linarith)
    · exact Or.inl (show (x.1 : ℝ) = 0 by linarith)
  · rintro (h | h)
    · exact Or.inr (by rw [h]; norm_num)
    · exact Or.inl (by rw [h]; norm_num)

/-- The first coordinate of a point on a mirror is one, or minus one, or the second one is. -/
theorem eq_or_of_notMem {x : Square} (hx : x.1 ∉ Square.openSquare) {t : ℝ} (ht : |t| = 1) :
    x.1 0 = t ↔ ¬ (x.1 0 = -t ∨ |x.1 1| = 1) := by
  obtain ⟨x, h0, h1, h2⟩ := x
  have h3 : |x 0| = 1 ∨ |x 1| = 1 := by
    by_contra! h
    exact hx ⟨h0.lt_of_ne h.1, h1.lt_of_ne h.2⟩
  have ht0 : t ≠ 0 := fun h => by
    rw [h, abs_zero] at ht
    exact zero_ne_one ht
  constructor
  · rintro h (h4 | h4)
    · have h5 : x 0 = t := h
      exact ht0 (by linarith [show x 0 = -t from h4])
    · have h5 : |x 0| = 1 := (congrArg abs h).trans ht
      exact h2.elim (fun h => h.ne h5) fun h => h.ne h4
  · intro h
    push Not at h
    rcases h3 with h3 | h3
    · exact (abs_eq_abs.1 (h3.trans ht.symm)).resolve_right h.1
    · exact absurd h3 h.2

/-- **A quotient of a disc by linear isometries** does not meet two opposite mirrors. -/
theorem false_of_disc {D : Set Slab}
    (c : OrbifoldChart (continuousGroupoid (Metric.closedBall (0 : ℂ) 1)) D) (hc : c.source = ⊤)
    (hsurj : Function.Surjective c.proj)
    (hiso : ∀ y, Nonempty (c.isotropy y ≃* orbifold.isotropyGroup (c.proj y)))
    (hlin : ∀ g ∈ c.group, ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z,
      ((g z : Metric.closedBall (0 : ℂ) 1) : ℂ) = L ((z : Metric.closedBall (0 : ℂ) 1) : ℂ))
    {x x' : Slab} (hx : x ∈ D) (hx' : x' ∈ D) (h : x.1.1 0 = 1) (h' : x'.1.1 0 = -1) : False := by
  classical
  have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, z ∈ c.source := fun z => hc ▸ trivial
  let o : c.source := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, hmem _⟩
  have hcard : ∀ y : c.source, Nat.card (c.isotropy y) =
      if (c.proj y : Slab).1.1 ∈ Square.openSquare then 1 else 2 := fun y =>
    (Nat.card_congr (hiso y).some.toEquiv).trans (card_isotropyGroup _)
  have key : ∀ t : ℝ, |t| = 1 → ∀ y ∈ D, (y : Slab).1.1 0 = t →
      ((c.proj o : D) : Slab).1.1 0 = t := by
    intro t ht y hy hyt
    obtain ⟨z, hz⟩ := hsurj ⟨y, hy⟩
    have hz2 : Nat.card (c.isotropy z) = 2 := by
      rw [hcard, if_neg]
      rw [hz]
      exact fun h1 => h1.1.ne (hyt ▸ ht)
    obtain ⟨g, hg, hne⟩ : ∃ g ∈ c.isotropy z, g ≠ 1 := by
      by_contra! h1
      rw [(Subgroup.eq_bot_iff_forall _).2 h1, Subgroup.card_bot] at hz2
      norm_num at hz2
    obtain ⟨L, hL⟩ := hlin g hg.1
    let w : unitInterval → c.source := fun s => ⟨⟨(s : ℝ) • (z : Metric.closedBall (0 : ℂ) 1).1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
      exact mul_le_one₀ s.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 z.1.2)⟩, hmem _⟩
    have hw : Continuous w :=
      (((continuous_subtype_val (p := (· ∈ unitInterval))).smul continuous_const).subtype_mk
        _).subtype_mk _
    have hwo : ∀ s, (c.proj (w s) : Slab).1.1 ∉ Square.openSquare := fun s h1 => by
      have h2 := hcard (w s)
      rw [if_pos h1, Subgroup.card_eq_one] at h2
      refine hne ((Subgroup.eq_bot_iff_forall _).1 h2 g ⟨hg.1, Subtype.ext (Subtype.ext ?_)⟩)
      rw [hL]
      refine (L.map_smul (s : ℝ) _).trans (congrArg ((s : ℝ) • ·) ((hL z).symm.trans ?_))
      rw [hg.2]
    have hf : Continuous fun s => (c.proj (w s) : Slab).1.1 := continuous_subtype_val.comp
      (continuous_fst.comp (continuous_subtype_val.comp (c.continuous_proj.comp hw)))
    have hf0 : Continuous fun s => (c.proj (w s) : Slab).1.1 0 := by fun_prop
    have hf1 : Continuous fun s => (c.proj (w s) : Slab).1.1 1 := by fun_prop
    have hclopen : IsClopen {s | (c.proj (w s) : Slab).1.1 0 = t} := by
      refine ⟨isClosed_eq hf0 continuous_const, isClosed_compl_iff.1 ?_⟩
      have h1 : {s | (c.proj (w s) : Slab).1.1 0 = t}ᶜ =
          {s | (c.proj (w s) : Slab).1.1 0 = -t} ∪ {s | |(c.proj (w s) : Slab).1.1 1| = 1} := by
        ext s
        exact (eq_or_of_notMem (hwo s) ht).not.trans not_not
      rw [h1]
      exact (isClosed_eq hf0 continuous_const).union (isClosed_eq hf1.abs continuous_const)
    have h1 : w 1 = z := Subtype.ext (Subtype.ext (one_smul ℝ _))
    have h0 : w 0 = o := Subtype.ext (Subtype.ext (zero_smul ℝ _))
    have h2 := hclopen.eq_univ ⟨1, by
      show (c.proj (w 1) : Slab).1.1 0 = t
      rw [h1, hz, hyt]⟩
    rw [← h0]
    exact eq_univ_iff_forall.1 h2 0
  have h1 := key 1 (by simp) x hx h
  have h2 := key (-1) (by simp) x' hx' h'
  rw [h1] at h2
  norm_num at h2

end Slab

end ComplementaryLemmas.Pinching
