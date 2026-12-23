import Canon.AlgebraicTopology.Spectrum.MappingCone
import Canon.AlgebraicTopology.Spectrum.Symmetric.CofiberSequence
import Canon.Lemmas.FoundationalLemmas.MappingCone.Inclusion
import Canon.Lemmas.FoundationalLemmas.MappingCone.UniversalProperty
import Canon.Models.SymmetricSphereFree

/-!
# Tests for the mapping cone of a morphism of spectra
-/

namespace MatrixGroupSpectrum.MappingConeSanity

open CategoryTheory OnePoint
open scoped unitInterval

universe u

section CircleParam

/-! ### The map `t : [0, 1] → S¹` -/

theorem pos_of_ne_zero {t : unitInterval} (h0 : t ≠ 0) : (0 : ℝ) < t :=
  lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm)

theorem lt_one_of_ne_one {t : unitInterval} (h1 : t ≠ 1) : (t : ℝ) < 1 :=
  lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)

theorem circleParam_of_interior {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    circleParam t = (((2 * t - 1) / (t * (1 - t)) : ℝ) : OnePoint ℝ) :=
  if_neg (mul_pos (pos_of_ne_zero h0) (sub_pos.2 (lt_one_of_ne_one h1))).ne'

theorem circleParam_ne_infty {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) : circleParam t ≠ ∞ := by
  rw [circleParam_of_interior h0 h1]
  exact coe_ne_infty _

theorem ratio_lt {t s : unitInterval} (h0 : t ≠ 0) (hts : t < s) (h1 : s ≠ 1) :
    ((2 * t - 1) / (t * (1 - t)) : ℝ) < (2 * s - 1) / (s * (1 - s)) := by
  have ht0 := pos_of_ne_zero h0
  have hs1 := lt_one_of_ne_one h1
  have hts' : (t : ℝ) < s := hts
  have ht1 : (0 : ℝ) < 1 - t := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have hs1' : (0 : ℝ) < 1 - s := by linarith
  rw [div_lt_div_iff₀ (mul_pos ht0 ht1) (mul_pos hs0 hs1')]
  have key : 0 < ((s : ℝ) - t) * ((1 - t) * (1 - s) + s * t) :=
    mul_pos (by linarith) (add_pos (mul_pos ht1 hs1') (mul_pos hs0 ht0))
  nlinarith [key]

/-- The map `t` is injective on the open interval, and its values there are real numbers. -/
theorem circleParam_inj {t s : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (h : circleParam t = circleParam s) : t = s := by
  have hs0 : s ≠ 0 := fun e => circleParam_ne_infty h0 h1 (by rw [h, e, circleParam_zero])
  have hs1 : s ≠ 1 := fun e => circleParam_ne_infty h0 h1 (by rw [h, e, circleParam_one])
  rw [circleParam_of_interior h0 h1, circleParam_of_interior hs0 hs1] at h
  have h' := coe_injective h
  rcases lt_trichotomy t s with hlt | heq | hgt
  · exact absurd h' (ratio_lt h0 hlt hs1).ne
  · exact heq
  · exact absurd h' (ratio_lt hs0 hgt h1).ne'

/-- Every real number is a value of `t` on the open interval. -/
theorem exists_circleParam_eq (r : ℝ) :
    ∃ t : unitInterval, t ≠ 0 ∧ t ≠ 1 ∧ circleParam t = (r : OnePoint ℝ) := by
  have hs : Real.sqrt (r ^ 2 + 4) ^ 2 = r ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt (r ^ 2 + 4) := Real.sqrt_nonneg _
  set s := Real.sqrt (r ^ 2 + 4)
  have hr : |r| < s := abs_lt_of_sq_lt_sq (by rw [hs]; linarith) hs0
  obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
  have hd : (0 : ℝ) < 2 * (s + 2) := by linarith
  have ht0 : (0 : ℝ) < (s + r + 2) / (2 * (s + 2)) := div_pos (by linarith) hd
  have ht1 : (s + r + 2) / (2 * (s + 2)) < 1 := by
    rw [div_lt_one hd]
    linarith
  refine ⟨⟨(s + r + 2) / (2 * (s + 2)), ht0.le, ht1.le⟩, fun e => ht0.ne' (congrArg Subtype.val e),
    fun e => ht1.ne (congrArg Subtype.val e), ?_⟩
  rw [circleParam, if_neg (mul_pos ht0 (sub_pos.2 ht1)).ne']
  refine congrArg _ ?_
  change (2 * ((s + r + 2) / (2 * (s + 2))) - 1) /
    ((s + r + 2) / (2 * (s + 2)) * (1 - (s + r + 2) / (2 * (s + 2)))) = r
  rw [div_eq_iff (mul_pos ht0 (sub_pos.2 ht1)).ne']
  field_simp
  nlinarith [hs]

end CircleParam

section Code

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}
  {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) (n : ℕ)

/-! ### The level `C(f)ₙ` as a set: `Yₙ` and the open cone on `Xₙ` without its base point -/

open Classical in
/-- The representative in normal form of a point of `[0, 1] × Xₙ ⊔ Yₙ`: a point of `Yₙ`, or a
point `(t, x)` with `0 < t < 1` and `x` not the base point. -/
noncomputable def code : unitInterval × X.X n ⊕ Y.X n → unitInterval × X.X n ⊕ Y.X n :=
  Sum.elim (fun q => if q.1 = 1 then Sum.inr (f.f n q.2) else
    if q.1 = 0 ∨ q.2 = X.base n then Sum.inr (Y.base n) else Sum.inl q) Sum.inr

open Classical in
theorem code_eq_of_coneRel {a b : unitInterval × X.X n ⊕ Y.X n} (h : coneRel f n a b) :
    code f n a = code f n b := by
  obtain ⟨t, x, rfl, ⟨rfl, rfl⟩ | ⟨h0, rfl⟩⟩ := h
  · exact if_pos rfl
  · change (if t = 1 then Sum.inr (f.f n x) else
      if t = 0 ∨ x = X.base n then Sum.inr (Y.base n) else Sum.inl (t, x)) = Sum.inr (Y.base n)
    by_cases ht : t = 1
    · rw [if_pos ht]
      rcases h0 with rfl | rfl
      · exact absurd ht zero_ne_one
      · rw [f.f_base]
    · rw [if_neg ht, if_pos h0]

open Classical in
theorem mk_code (a : unitInterval × X.X n ⊕ Y.X n) :
    Quot.mk (coneRel f n) (code f n a) = Quot.mk (coneRel f n) a := by
  rcases a with ⟨t, x⟩ | y
  · change Quot.mk (coneRel f n) (if t = 1 then Sum.inr (f.f n x) else
      if t = 0 ∨ x = X.base n then Sum.inr (Y.base n) else Sum.inl (t, x)) = _
    by_cases ht : t = 1
    · rw [if_pos ht]
      exact (Quot.sound ⟨t, x, rfl, Or.inl ⟨ht, rfl⟩⟩).symm
    · rw [if_neg ht]
      by_cases h0 : t = 0 ∨ x = X.base n
      · rw [if_pos h0]
        exact (Quot.sound ⟨t, x, rfl, Or.inr ⟨h0, rfl⟩⟩).symm
      · rw [if_neg h0]
  · rfl

open Classical in
theorem code_inl_of_interior {t : unitInterval} {x : X.X n} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (hx : x ≠ X.base n) : code f n (Sum.inl (t, x)) = Sum.inl (t, x) := by
  change (if t = 1 then Sum.inr (f.f n x) else
    if t = 0 ∨ x = X.base n then Sum.inr (Y.base n) else Sum.inl (t, x)) = _
  rw [if_neg h1, if_neg (not_or.2 ⟨h0, hx⟩)]

/-- Two points of `[0, 1] × Xₙ ⊔ Yₙ` have the same class in `C(f)ₙ` exactly when their normal
forms agree. -/
theorem mk_eq_mk_iff_code (a b : unitInterval × X.X n ⊕ Y.X n) :
    Quot.mk (coneRel f n) a = Quot.mk (coneRel f n) b ↔ code f n a = code f n b :=
  ⟨fun h => congrArg (Quot.lift (code f n) fun _ _ => code_eq_of_coneRel f n) h,
    fun h => (mk_code f n a).symm.trans ((congrArg (Quot.mk _) h).trans (mk_code f n b))⟩

open Classical in
/-- The classes `t ∧ x` with `0 < t < 1` and `x` not the base point are pairwise distinct. -/
theorem mk_eq_mk_iff {t t' : unitInterval} {x x' : X.X n} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (hx : x ≠ X.base n) :
    Quot.mk (coneRel f n) (Sum.inl (t, x)) = Quot.mk (coneRel f n) (Sum.inl (t', x')) ↔
      t = t' ∧ x = x' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h' := (mk_eq_mk_iff_code f n _ _).1 h
  rw [code_inl_of_interior f n h0 h1 hx] at h'
  by_cases ht : t' ≠ 0 ∧ t' ≠ 1 ∧ x' ≠ X.base n
  · rw [code_inl_of_interior f n ht.1 ht.2.1 ht.2.2] at h'
    exact Prod.ext_iff.1 (Sum.inl_injective h')
  · exfalso
    change Sum.inl (t, x) = (if t' = 1 then Sum.inr (f.f n x') else
      if t' = 0 ∨ x' = X.base n then Sum.inr (Y.base n) else Sum.inl (t', x')) at h'
    by_cases h1' : t' = 1
    · rw [if_pos h1'] at h'
      exact Sum.inl_ne_inr h'
    · rw [if_neg h1'] at h'
      by_cases h0' : t' = 0 ∨ x' = X.base n
      · rw [if_pos h0'] at h'
        exact Sum.inl_ne_inr h'
      · exact ht ⟨fun e => h0' (Or.inl e), h1', fun e => h0' (Or.inr e)⟩

end Code

section General

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)} [∀ n, LocallyCompactSpace (G n)]
  {X Y : MatrixGroupSpectrum.{u} ℝ G} (f : X ⟶ Y) (n : ℕ)

/-- The end `1 ∧ x` of the cone on `Xₙ` is glued to `fₙ x`. -/
theorem mk_one (x : X.X n) :
    (Quot.mk _ (Sum.inl (1, x)) : (mappingCone f).1.X n) = (mappingCone f).2.1.f n (f.f n x) :=
  Quot.sound ⟨1, x, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- The end `0 ∧ x` of the cone on `Xₙ` is the base point: the interval is based at `0`. -/
theorem mk_zero (x : X.X n) :
    (Quot.mk _ (Sum.inl (0, x)) : (mappingCone f).1.X n) = (mappingCone f).1.base n :=
  Quot.sound ⟨0, x, rfl, Or.inr ⟨Or.inl rfl, rfl⟩⟩

/-- The cone is reduced: `t ∧ x₀` is the base point for every `t`. -/
theorem mk_base (t : unitInterval) :
    (Quot.mk _ (Sum.inl (t, X.base n)) : (mappingCone f).1.X n) = (mappingCone f).1.base n :=
  Quot.sound ⟨t, X.base n, rfl, Or.inr ⟨Or.inr rfl, rfl⟩⟩

/-- The inclusion `iₙ : Yₙ → C(f)ₙ` is injective: nothing of `Yₙ` is collapsed. -/
theorem incl_injective : Function.Injective ((mappingCone f).2.1.f n) := fun y y' h =>
  Sum.inr_injective ((mk_eq_mk_iff_code f n (Sum.inr y) (Sum.inr y')).1 h)

omit [∀ n : ℕ, LocallyCompactSpace ↥(G n)] in
/-- In `C(f)ₙ` a class `t ∧ x` with `0 < t < 1` and `x` not the base point has no other
representative in the cone: nothing of the open cone on `Xₙ` is collapsed or folded. -/
theorem mk_interior_eq_iff {t t' : unitInterval} {x x' : X.X n} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (hx : x ≠ X.base n) :
    (Quot.mk _ (Sum.inl (t, x)) : (mappingCone f).1.X n) = Quot.mk _ (Sum.inl (t', x')) ↔
      t = t' ∧ x = x' :=
  mk_eq_mk_iff f n h0 h1 hx

/-- The classes `t ∧ x` with `0 < t < 1` and `x` not the base point do not lie in `Yₙ`. -/
theorem mk_ne_incl {t : unitInterval} {x : X.X n} (h0 : t ≠ 0) (h1 : t ≠ 1)
    (hx : x ≠ X.base n) (y : Y.X n) :
    (Quot.mk _ (Sum.inl (t, x)) : (mappingCone f).1.X n) ≠ (mappingCone f).2.1.f n y := fun h => by
  have h' := (mk_eq_mk_iff_code f n _ (Sum.inr y)).1 h
  rw [code_inl_of_interior f n h0 h1 hx] at h'
  exact Sum.inl_ne_inr h'

/-- Every point of `C(f)ₙ` is a point of `Yₙ` or a class `t ∧ x` with `0 < t < 1` and `x` not
the base point: as a set, `C(f)ₙ` is `Yₙ` together with the open cone on `Xₙ` less `x₀`. -/
theorem exists_rep (c : (mappingCone f).1.X n) :
    (∃ y, c = (mappingCone f).2.1.f n y) ∨
      ∃ t x, t ≠ 0 ∧ t ≠ 1 ∧ x ≠ X.base n ∧ c = Quot.mk _ (Sum.inl (t, x)) := by
  induction c using Quot.ind with
  | _ a =>
    rcases a with ⟨t, x⟩ | y
    · by_cases h1 : t = 1
      · exact Or.inl ⟨f.f n x, Quot.sound ⟨t, x, rfl, Or.inl ⟨h1, rfl⟩⟩⟩
      · by_cases h0 : t = 0 ∨ x = X.base n
        · exact Or.inl ⟨Y.base n, Quot.sound ⟨t, x, rfl, Or.inr ⟨h0, rfl⟩⟩⟩
        · exact Or.inr ⟨t, x, fun e => h0 (Or.inl e), h1, fun e => h0 (Or.inr e), rfl⟩
    · exact Or.inl ⟨y, rfl⟩

/-! ### The two ends of the sequence `Y → C(f) → S¹ ∧ X` -/

/-- The projection `pₙ` sends `Yₙ` to the base point: `p ∘ i` is trivial. -/
theorem proj_incl (y : Y.X n) :
    (mappingCone f).2.2.f n ((mappingCone f).2.1.f n y) = (suspension X).base n :=
  rfl

/-- At the middle of the interval, `pₙ (1/2 ∧ x) = 0 ∧ x`. -/
theorem proj_mk_half (x : X.X n) :
    (mappingCone f).2.2.f n (Quot.mk _ (Sum.inl (⟨1 / 2, by norm_num, by norm_num⟩, x))) =
      SmashProduct.mk ∞ (X.base n) ((0 : ℝ) : OnePoint ℝ) x := by
  refine congrArg (fun s => SmashProduct.mk ∞ (X.base n) s x) ?_
  rw [circleParam, if_neg (by norm_num)]
  exact congrArg _ (by norm_num)

/-- The source's value `t(3/4) = 8/3`: `pₙ (3/4 ∧ x) = 8/3 ∧ x`. -/
theorem proj_mk_three_quarters (x : X.X n) :
    (mappingCone f).2.2.f n (Quot.mk _ (Sum.inl (⟨3 / 4, by norm_num, by norm_num⟩, x))) =
      SmashProduct.mk ∞ (X.base n) ((8 / 3 : ℝ) : OnePoint ℝ) x := by
  refine congrArg (fun s => SmashProduct.mk ∞ (X.base n) s x) ?_
  rw [circleParam, if_neg (by norm_num)]
  exact congrArg _ (by norm_num)

/-- The source's value `t(1/4) = -8/3`: `pₙ (1/4 ∧ x) = -8/3 ∧ x`. -/
theorem proj_mk_quarter (x : X.X n) :
    (mappingCone f).2.2.f n (Quot.mk _ (Sum.inl (⟨1 / 4, by norm_num, by norm_num⟩, x))) =
      SmashProduct.mk ∞ (X.base n) ((-8 / 3 : ℝ) : OnePoint ℝ) x := by
  refine congrArg (fun s => SmashProduct.mk ∞ (X.base n) s x) ?_
  rw [circleParam, if_neg (by norm_num)]
  exact congrArg _ (by norm_num)

/-- The circle coordinate of `pₙ` increases along the interval: for `0 < t < t' < 1` the classes
`t ∧ x` and `t' ∧ x` go to `r ∧ x` and `r' ∧ x` with real numbers `r < r'`. -/
theorem proj_mk_lt {t t' : unitInterval} (h0 : t ≠ 0) (htt' : t < t') (h1 : t' ≠ 1) (x : X.X n) :
    ∃ r r' : ℝ, r < r' ∧
      (mappingCone f).2.2.f n (Quot.mk _ (Sum.inl (t, x))) =
        SmashProduct.mk ∞ (X.base n) (r : OnePoint ℝ) x ∧
      (mappingCone f).2.2.f n (Quot.mk _ (Sum.inl (t', x))) =
        SmashProduct.mk ∞ (X.base n) (r' : OnePoint ℝ) x :=
  ⟨_, _, ratio_lt h0 htt' h1,
    congrArg (fun s => SmashProduct.mk ∞ (X.base n) s x)
      (circleParam_of_interior h0 fun e => h1 (le_antisymm t'.2.2 (e ▸ htt'.le))),
    congrArg (fun s => SmashProduct.mk ∞ (X.base n) s x)
      (circleParam_of_interior (fun e => h0 (le_antisymm (e ▸ htt'.le) t.2.1)) h1)⟩

/-- The source's symmetry `t(1 - x) = -t(x)`: the classes `t ∧ x` and `(1 - t) ∧ x` go to
`r ∧ x` and `-r ∧ x`. -/
theorem proj_mk_symm {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) (x : X.X n) :
    ∃ r : ℝ,
      (mappingCone f).2.2.f n (Quot.mk _ (Sum.inl (t, x))) =
        SmashProduct.mk ∞ (X.base n) (r : OnePoint ℝ) x ∧
      (mappingCone f).2.2.f n (Quot.mk _ (Sum.inl (unitInterval.symm t, x))) =
        SmashProduct.mk ∞ (X.base n) ((-r : ℝ) : OnePoint ℝ) x := by
  have hs0 : unitInterval.symm t ≠ 0 := fun e => h1 (unitInterval.symm_eq_zero.1 e)
  have hs1 : unitInterval.symm t ≠ 1 := fun e => h0 (unitInterval.symm_eq_one.1 e)
  refine ⟨_, congrArg (fun s => SmashProduct.mk ∞ (X.base n) s x) (circleParam_of_interior h0 h1),
    congrArg (fun s => SmashProduct.mk ∞ (X.base n) s x)
      ((circleParam_of_interior hs0 hs1).trans (congrArg _ ?_))⟩
  rw [unitInterval.coe_symm_eq, ← neg_div]
  congr 1 <;> ring

/-- The projection `pₙ : C(f)ₙ → S¹ ∧ Xₙ` is onto. -/
theorem proj_surjective : Function.Surjective ((mappingCone f).2.2.f n) := by
  intro z
  induction z using Quot.ind with
  | _ q =>
    obtain ⟨s, x⟩ := q
    by_cases hx : x = X.base n
    · exact ⟨(mappingCone f).1.base n, (SmashProduct.mk_eq_base_iff.2 (Or.inr hx)).symm⟩
    · induction s using OnePoint.rec with
      | infty => exact ⟨(mappingCone f).1.base n, (SmashProduct.mk_eq_base_iff.2 (Or.inl rfl)).symm⟩
      | coe r =>
        obtain ⟨t, -, -, ht⟩ := exists_circleParam_eq r
        exact ⟨Quot.mk _ (Sum.inl (t, x)),
          congrArg (fun s => SmashProduct.mk ∞ (X.base n) s x) ht⟩

/-- The projection `pₙ` collapses `Yₙ` and nothing else: two points of `C(f)ₙ` have the same
image exactly when they are equal or both lie in `Yₙ`. With `proj_surjective`, `S¹ ∧ Xₙ` is the
quotient of `C(f)ₙ` by `Yₙ`, as a set. -/
theorem proj_eq_iff (c c' : (mappingCone f).1.X n) :
    (mappingCone f).2.2.f n c = (mappingCone f).2.2.f n c' ↔
      c = c' ∨ (c ∈ Set.range ((mappingCone f).2.1.f n) ∧
        c' ∈ Set.range ((mappingCone f).2.1.f n)) := by
  rcases exists_rep f n c with ⟨y, rfl⟩ | ⟨t, x, h0, h1, hx, rfl⟩ <;>
    rcases exists_rep f n c' with ⟨y', rfl⟩ | ⟨t', x', h0', h1', hx', rfl⟩
  · exact ⟨fun _ => Or.inr ⟨⟨y, rfl⟩, ⟨y', rfl⟩⟩, fun _ => rfl⟩
  · constructor
    · intro h
      exact absurd (SmashProduct.mk_eq_base_iff.1 h.symm)
        (not_or.2 ⟨circleParam_ne_infty h0' h1', hx'⟩)
    · rintro (h | ⟨-, ⟨y'', h⟩⟩)
      · exact absurd h.symm (mk_ne_incl f n h0' h1' hx' y)
      · exact absurd h.symm (mk_ne_incl f n h0' h1' hx' y'')
  · constructor
    · intro h
      exact absurd (SmashProduct.mk_eq_base_iff.1 h) (not_or.2 ⟨circleParam_ne_infty h0 h1, hx⟩)
    · rintro (h | ⟨⟨y'', h⟩, -⟩)
      · exact absurd h (mk_ne_incl f n h0 h1 hx y')
      · exact absurd h.symm (mk_ne_incl f n h0 h1 hx y'')
  · constructor
    · intro h
      have h' := (SmashProduct.mk_eq_mk_iff (circleParam_ne_infty h0 h1) hx).1 h
      exact Or.inl ((mk_eq_mk_iff f n h0 h1 hx).2 ⟨circleParam_inj h0 h1 h'.1, h'.2⟩)
    · rintro (h | ⟨⟨y, h⟩, -⟩)
      · exact congrArg _ h
      · exact absurd h.symm (mk_ne_incl f n h0 h1 hx y)

/-- The cone of a map to a point is the suspension: if `Yₙ` is a point, then
`pₙ : C(f)ₙ → S¹ ∧ Xₙ` is a bijection. -/
theorem proj_bijective_of_subsingleton [Subsingleton (Y.X n)] :
    Function.Bijective ((mappingCone f).2.2.f n) := by
  refine ⟨fun c c' h => ?_, proj_surjective f n⟩
  rcases (proj_eq_iff f n c c').1 h with h | ⟨⟨y, rfl⟩, ⟨y', rfl⟩⟩
  · exact h
  · rw [Subsingleton.elim y y']

/-- The cone of a map from a point is the target: if `Xₙ` is a point, then `iₙ : Yₙ → C(f)ₙ` is
a bijection. -/
theorem incl_bijective_of_subsingleton [Subsingleton (X.X n)] :
    Function.Bijective ((mappingCone f).2.1.f n) := by
  refine ⟨incl_injective f n, fun c => ?_⟩
  rcases exists_rep f n c with ⟨y, rfl⟩ | ⟨t, x, -, -, hx, -⟩
  · exact ⟨y, rfl⟩
  · exact absurd (Subsingleton.elim x (X.base n)) hx

/-- If `fₙ` is onto, then `C(f)ₙ` is a quotient of the cone on `Xₙ` alone: every point is a
class `t ∧ x`. -/
theorem exists_mk_of_surjective (hf : Function.Surjective (f.f n)) (c : (mappingCone f).1.X n) :
    ∃ t x, c = Quot.mk _ (Sum.inl (t, x)) := by
  rcases exists_rep f n c with ⟨y, rfl⟩ | ⟨t, x, -, -, -, rfl⟩
  · obtain ⟨x, rfl⟩ := hf y
    exact ⟨1, x, (mk_one f n x).symm⟩
  · exact ⟨t, x, rfl⟩

/-! ### The symmetries and the structure maps -/

/-- The symmetries act on the cone through `Xₙ`, and trivially on the interval. -/
theorem act_mk (A : G n) (t : unitInterval) (x : X.X n) :
    (mappingCone f).1.act n A (Quot.mk _ (Sum.inl (t, x))) =
      Quot.mk _ (Sum.inl (t, X.act n A x)) :=
  rfl

/-- The symmetries act on the part `Yₙ` of `C(f)ₙ` as they act on `Yₙ`. -/
theorem act_incl (A : G n) (y : Y.X n) :
    (mappingCone f).1.act n A ((mappingCone f).2.1.f n y) =
      (mappingCone f).2.1.f n (Y.act n A y) :=
  rfl

/-- The structure maps of `C(f)` are those of `X` on the cone, at a fixed cone coordinate. -/
theorem σ_mk {m k : ℕ} (h : n + m = k) (t : unitInterval) (x : X.X n)
    (v : OnePoint (Fin m → ℝ)) :
    (mappingCone f).1.σ n m k h (Quot.mk _ (Sum.inl (t, x))) v =
      Quot.mk _ (Sum.inl (t, X.σ n m k h x v)) :=
  rfl

/-- The structure maps of the suspension `S¹ ∧ X` are those of `X`, at a fixed circle
coordinate, so that `p` is a morphism of spectra. -/
theorem proj_σ_mk {m k : ℕ} (h : n + m = k) (t : unitInterval) (x : X.X n)
    (v : OnePoint (Fin m → ℝ)) :
    (mappingCone f).2.2.f k ((mappingCone f).1.σ n m k h (Quot.mk _ (Sum.inl (t, x))) v) =
      SmashProduct.mk ∞ (X.base k) (circleParam t) (X.σ n m k h x v) :=
  rfl

/-! ### The topology and the universal property -/

/-- The suspension `S¹ ∧ Xₙ` has the quotient topology of the cone: `pₙ` is a quotient map, so
with `proj_eq_iff` it identifies `S¹ ∧ Xₙ` with `C(f)ₙ / Yₙ` as spaces. -/
theorem proj_isQuotientMap : Topology.IsQuotientMap ((mappingCone f).2.2.f n) :=
  FoundationalLemmas.MappingCone.isQuotientMap_proj f n

/-- The part `Yₙ` of `C(f)ₙ` keeps its topology: `iₙ` is an embedding. -/
theorem incl_isEmbedding : Topology.IsEmbedding ((mappingCone f).2.1.f n) :=
  FoundationalLemmas.MappingCone.isEmbedding_incl f n

/-- What a mapping cone is for: a morphism `g : Y ⟶ Z` extends along `i` to the cone exactly when
`f ≫ g` is null-homotopic through morphisms of spectra. -/
theorem incl_extends_iff {Z : MatrixGroupSpectrum.{u} ℝ G} (g : Y ⟶ Z) :
    (∃ φ : (mappingCone f).1 ⟶ Z, (mappingCone f).2.1 ≫ φ = g) ↔
      ∃ h : I → (X ⟶ Z), (∀ m, Continuous fun q : I × X.X m => (h q.1).f m q.2) ∧
        (∀ m x, (h 0).f m x = Z.base m) ∧ h 1 = f ≫ g :=
  FoundationalLemmas.MappingCone.exists_incl_comp_eq_iff f g

/-- The cone of an identity is contractible through morphisms of spectra. -/
theorem cone_id_contractible (X : MatrixGroupSpectrum.{u} ℝ G) :
    ∃ H : I → ((mappingCone (𝟙 X)).1 ⟶ (mappingCone (𝟙 X)).1),
      (∀ m, Continuous fun q : I × (mappingCone (𝟙 X)).1.X m => (H q.1).f m q.2) ∧
        (∀ m c, (H 0).f m c = (mappingCone (𝟙 X)).1.base m) ∧ H 1 = 𝟙 _ :=
  FoundationalLemmas.MappingCone.exists_contraction_id X

/-! ### The reduced mapping cone of based spaces -/

/-- The level `C(f)ₙ` is the reduced mapping cone `ContinuousMap.ReducedCone` of the based map
`fₙ`, by a homeomorphism that keeps the classes of the points of `Yₙ` and of `[0, 1] × Xₙ`. -/
theorem exists_homeomorph_mappingCone :
    ∃ e : (mappingCone f).1.X n ≃ₜ
        ContinuousMap.ReducedCone (⟨f.f n, f.continuous_f n⟩ : C(X.X n, Y.X n)) (X.base n),
      (∀ y, e ((mappingCone f).2.1.f n y) = ContinuousMap.mappingConeIncl _ _ y) ∧
        ∀ t x, e (Quot.mk _ (Sum.inl (t, x))) = Quot.mk _ (Sum.inl (t, x)) := by
  refine ⟨⟨⟨Quot.map id ?_, Quot.map id ?_, fun c => ?_, fun c => ?_⟩, ?_, ?_⟩,
    fun _ => rfl, fun _ _ => rfl⟩
  · rintro _ b ⟨t, x, rfl, ⟨ht, rfl⟩ | ⟨h0, rfl⟩⟩
    · exact Or.inr (Or.inr ⟨ht, rfl⟩)
    · rcases h0 with h0 | h0
      · exact Or.inl ⟨h0, (f.f_base n).symm⟩
      · exact Or.inr (Or.inl ⟨h0, (f.f_base n).symm⟩)
  · rintro (⟨t, x⟩ | y) (⟨t', x'⟩ | y') h
    · exact h.elim
    · rcases h with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h1, h⟩
      · exact ⟨t, x, rfl, Or.inr ⟨Or.inl h0, congrArg Sum.inr (h.trans (f.f_base n))⟩⟩
      · exact ⟨t, x, rfl, Or.inr ⟨Or.inr h0, congrArg Sum.inr (h.trans (f.f_base n))⟩⟩
      · exact ⟨t, x, rfl, Or.inl ⟨h1, congrArg Sum.inr h⟩⟩
    · exact h.elim
    · exact h.elim
  · induction c using Quot.ind with
    | _ a => rfl
  · induction c using Quot.ind with
    | _ a => rfl
  · exact continuous_quot_lift _ continuous_quot_mk
  · exact continuous_quot_lift _ continuous_quot_mk

end General

section Examples

open SymmetricSphereFree

/-! ### Symmetric spectra: the cone of a morphism from the sphere spectrum -/

/-- The monoid `Σₙ` of permutation matrices is finite, hence locally compact. -/
theorem locallyCompactSpace_permGroup (n : ℕ) : LocallyCompactSpace (permGroup n) :=
  haveI : Finite (permGroup n) :=
    Finite.of_surjective (fun x : Equiv.Perm (Fin n) => (⟨_, ⟨x, rfl⟩⟩ : permGroup n))
      fun A => by obtain ⟨x, hx⟩ := A.2; exact ⟨x, Subtype.ext hx⟩
  inferInstance

attribute [local instance] locallyCompactSpace_permGroup

/-- The transposition of `Σ₂`, as a permutation matrix. -/
def swapMatrix : permGroup 2 :=
  ⟨(Equiv.swap (0 : Fin 2) 1).permMatrix ℝ, LoopModels.permMatrix_mem_permGroup 2 _⟩

/-- A symmetric example: for a morphism `f` from the symmetric sphere spectrum to a symmetric
spectrum, the transposition of `Σ₂` acts on `C(f)₂` by exchanging the two coordinates of a point
of `S² = (ℝ²)⁺`, at a fixed cone coordinate. -/
theorem symSphere_act_swap {Y : MatrixGroupSpectrum.{0} ℝ permGroup} (f : symSphere ⟶ Y)
    (t : unitInterval) (a b : ℝ) :
    (mappingCone f).1.act 2 swapMatrix
        (Quot.mk _ (Sum.inl (t, ((![a, b] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ))))) =
      Quot.mk _ (Sum.inl (t, ((![b, a] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)))) := by
  refine congrArg (fun x => Quot.mk _ (Sum.inl (t, x))) (congrArg OnePoint.some ?_)
  change Matrix.mulVec ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) ![a, b] = ![b, a]
  rw [Matrix.permMatrix_mulVec]
  funext i
  fin_cases i <;> rfl

/-- This action of `Σ₂` on `C(f)₂` is not trivial: for `a ≠ b` and `0 < t < 1` the transposition
moves the class `t ∧ (a, b)`. -/
theorem symSphere_act_swap_ne {Y : MatrixGroupSpectrum.{0} ℝ permGroup} (f : symSphere ⟶ Y)
    {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) {a b : ℝ} (hab : a ≠ b) :
    (mappingCone f).1.act 2 swapMatrix
        (Quot.mk _ (Sum.inl (t, ((![a, b] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ))))) ≠
      Quot.mk _ (Sum.inl (t, ((![a, b] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)))) := by
  rw [symSphere_act_swap]
  intro h
  have h' := ((mk_eq_mk_iff f 2 h0 h1 (coe_ne_infty _)).1 h).2
  exact hab (congrFun (coe_injective h') 1)

/-! ### Sequential spectra: the cone of the identity of the sphere spectrum -/

/-- The sequential sphere spectrum: the symmetric sphere spectrum without its symmetries. -/
def seqSphere : MatrixGroupSpectrum.{0} ℝ natGroup :=
  (MatrixGroupSpectrum.restrict fun _ => bot_le).obj symSphere

/-- A sequential example: every point of the cone of the identity of the sphere spectrum is a
class `t ∧ x`, so that `C(id)ₙ` is the cone on `Sⁿ`. -/
theorem seqSphere_exists_mk (n : ℕ) (c : (mappingCone (𝟙 seqSphere)).1.X n) :
    ∃ (t : unitInterval) (x : OnePoint (Fin n → ℝ)), c = Quot.mk _ (Sum.inl (t, x)) :=
  exists_mk_of_surjective (𝟙 seqSphere) n Function.surjective_id c

/-- The inclusion `i₁ : S¹ → C(id)₁` is not onto: the class `1/2 ∧ 0` is not in its image. -/
theorem seqSphere_incl_not_surjective :
    ¬ Function.Surjective ((mappingCone (𝟙 seqSphere)).2.1.f 1) := fun h => by
  obtain ⟨y, hy⟩ := h (Quot.mk _ (Sum.inl (⟨1 / 2, by norm_num, by norm_num⟩,
    ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))))
  refine mk_ne_incl (𝟙 seqSphere) 1 (fun e => ?_) (fun e => ?_) (coe_ne_infty _) y hy.symm
  · have := congrArg Subtype.val e
    norm_num at this
  · have := congrArg Subtype.val e
    norm_num at this

/-- The projection `p₁ : C(id)₁ → S¹ ∧ S¹` is not injective: it collapses the image of `S¹`. -/
theorem seqSphere_proj_not_injective :
    ¬ Function.Injective ((mappingCone (𝟙 seqSphere)).2.2.f 1) := fun h => by
  have h' := incl_injective (𝟙 seqSphere) 1
    (h (show (mappingCone (𝟙 seqSphere)).2.2.f 1 ((mappingCone (𝟙 seqSphere)).2.1.f 1
        (((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))) =
      (mappingCone (𝟙 seqSphere)).2.2.f 1 ((mappingCone (𝟙 seqSphere)).2.1.f 1
        (((1 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))) from rfl))
  have := congrFun (coe_injective h') 0
  norm_num at this

/-- The cone of the underlying sequential spectra is the underlying sequential spectrum of the
cone: forgetting the symmetries commutes with the mapping cone. -/
theorem restrict_mappingCone {X Y : MatrixGroupSpectrum.{0} ℝ permGroup} (f : X ⟶ Y) :
    (mappingCone ((MatrixGroupSpectrum.restrict (H := natGroup) fun _ => bot_le).map f)).1 =
      (MatrixGroupSpectrum.restrict (H := natGroup) fun _ => bot_le).obj (mappingCone f).1 :=
  rfl

end Examples

end MatrixGroupSpectrum.MappingConeSanity
