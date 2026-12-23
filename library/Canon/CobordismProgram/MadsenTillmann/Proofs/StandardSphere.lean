import Canon.CobordismProgram.MadsenTillmann.Proofs.Parts

/-!
# The part over a point with the standard plane is the sphere spectrum

Over a point whose plane is `ℝ^d` the part of the shifted Madsen–Tillmann spectrum is at the
level `k` the unit disc of the last `k` coordinates modulo its sphere.  So it has two points at
the level zero, and every point off the base point at a level `k + 1` is the suspension of exactly
one point at an inner time.

## Main results

* `CobordismProgram.MadsenTillmann.t2Space_standardPart`
* `CobordismProgram.MadsenTillmann.eq_centre_or_eq_base`
* `CobordismProgram.MadsenTillmann.exists_structMap_eq`, `eq_of_structMap_eq`
-/

open CategoryTheory Set SequentialSpectrum Topology
open scoped unitInterval

noncomputable section

namespace CobordismProgram.MadsenTillmann

open StableGluing

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (x₀ : X)

/-- The plane of the point is `ℝ^d`. -/
abbrev IsStandardAt : Prop := (θ x₀).1 = LinearMap.range (TopCat.finiteCoordinates d)

/-- The part over the point, shifted by `d`. -/
abbrev standardPart : SequentialSpectrum.{0} := partSpectrum θ d ({x₀} : Set X)

variable {θ x₀}

/-- A vector orthogonal to `ℝ^d` has its first `d` coordinates zero. -/
theorem apply_eq_zero_of_standard (hx : IsStandardAt θ x₀) {n : ℕ} (p : Disc θ n)
    (hp : p.1.1 = x₀) (i : Fin n) (hi : (i : ℕ) < d) : p.1.2 i = 0 := by
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single ⟨i, hi⟩ 1)
  have hw : TopCat.finiteCoordinates d w ∈ (θ p.1.1).1 := by
    rw [hp, hx]
    exact ⟨w, rfl⟩
  have h := p.2.2.1 _ hw
  rw [Finset.sum_eq_single i] at h
  · simpa [TopCat.finiteCoordinates_apply, hi, w] using h
  · intro j _ hj
    rw [TopCat.finiteCoordinates_apply]
    split_ifs with hjd
    · have : (⟨(j : ℕ), hjd⟩ : Fin d) ≠ ⟨i, hi⟩ := fun e => hj (Fin.ext (Fin.mk.inj_iff.1 e))
      simp [w, this]
    · simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A vector with first `d` coordinates zero, as a point of the disc bundle over the point. -/
def standardDisc (hx : IsStandardAt θ x₀) {n : ℕ} (hn : d ≤ n) (v : EuclideanSpace ℝ (Fin n))
    (hv : ∀ i : Fin n, (i : ℕ) < d → v i = 0) (hv' : ‖v‖ ≤ 1) : Disc θ n :=
  ⟨(x₀, v), stage_mono θ hn (show x₀ ∈ stage θ d from hx.le), fun w hw => by
    rw [hx] at hw
    obtain ⟨u, rfl⟩ := hw
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [TopCat.finiteCoordinates_apply]
    split_ifs with hi
    · rw [hv i hi, zero_mul]
    · rw [mul_zero], hv'⟩

/-- The vector and its distance to the sphere, scaled to vanish on the sphere. -/
def sphereCoord (n : ℕ) : C(ThomSpace θ n, EuclideanSpace ℝ (Fin n) × ℝ) :=
  ⟨Quot.lift (Sum.elim (fun p => ((1 - ‖p.1.2‖) • p.1.2, 1 - ‖p.1.2‖)) fun _ => 0)
    (by rintro _ _ ⟨p, rfl, rfl, hp⟩; simp [hp]),
    continuous_quot_lift _ (continuous_sum_dom.2 ⟨by
      have hv : Continuous fun p : Disc θ n => p.1.2 :=
        continuous_snd.comp continuous_subtype_val
      exact ((continuous_const.sub hv.norm).smul hv).prodMk (continuous_const.sub hv.norm),
      continuous_const⟩)⟩

/-- A point of the part over the point is the base point or a short vector over the point. -/
theorem eq_base_or_exists {n : ℕ} {z : ThomSpace θ n} (hz : z ∈ part θ {x₀} n) :
    z = ThomSpace.base θ n ∨
      ∃ p : Disc θ n, z = ThomSpace.mk θ p ∧ p.1.1 = x₀ ∧ ‖p.1.2‖ < 1 := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · by_cases h : ‖p.1.2‖ = 1
    · exact Or.inl (ThomSpace.mk_eq_base θ h)
    · exact Or.inr ⟨p, rfl, (hz : p.1.1 ∈ ({x₀} : Set X) ∨ _).resolve_right h,
        lt_of_le_of_ne p.2.2.2 h⟩
  · exact Or.inl rfl

/-- A short vector is off the base point. -/
theorem mk_ne_base {n : ℕ} {p : Disc θ n} (hp : ‖p.1.2‖ < 1) :
    ThomSpace.mk θ p ≠ ThomSpace.base θ n := fun e => by
  have h : 1 - ‖p.1.2‖ = 0 := congrArg Prod.snd (congrArg (sphereCoord (θ := θ) n) e)
  linarith

/-- The coordinates separate the points over the point. -/
theorem injOn_sphereCoord (n : ℕ) : InjOn (sphereCoord (θ := θ) n) (part θ {x₀} n) := by
  intro z hz z' hz' e
  rcases eq_base_or_exists hz with rfl | ⟨p, rfl, hp, hn⟩ <;>
    rcases eq_base_or_exists hz' with rfl | ⟨p', rfl, hp', hn'⟩
  · rfl
  · exact absurd (congrArg Prod.snd e).symm (sub_ne_zero.2 hn'.ne')
  · exact absurd (congrArg Prod.snd e) (sub_ne_zero.2 hn.ne')
  · have hs : 1 - ‖p.1.2‖ = 1 - ‖p'.1.2‖ := congrArg Prod.snd e
    have hv : (1 - ‖p.1.2‖) • p.1.2 = (1 - ‖p.1.2‖) • p'.1.2 := by
      conv_rhs => rw [hs]
      exact congrArg Prod.fst e
    exact congrArg (ThomSpace.mk θ) (Subtype.ext (Prod.ext (hp.trans hp'.symm)
      (smul_right_injective _ (sub_ne_zero.2 hn.ne') hv)))

/-- The spaces of the part over the point are Hausdorff. -/
theorem t2Space_standardPart (k : ℕ) : T2Space ((standardPart θ x₀).space k) :=
  T2Space.of_injective_continuous
    (f := fun z : part θ {x₀} (d + k) => sphereCoord (d + k) z.1)
    (fun z z' e => Subtype.ext (injOn_sphereCoord _ z.2 z'.2 e))
    ((sphereCoord _).continuous.comp continuous_subtype_val)

variable (hx : IsStandardAt θ x₀)

/-- The point with the zero vector at the level zero. -/
def centre : (standardPart θ x₀).space 0 :=
  ⟨ThomSpace.mk θ (standardDisc hx (n := d + 0) le_rfl 0 (fun _ _ => rfl) (by simp)), Or.inl rfl⟩

/-- The centre is not the base point. -/
theorem centre_ne_base : centre hx ≠ (standardPart θ x₀).base 0 := fun e =>
  mk_ne_base (p := standardDisc hx (n := d + 0) le_rfl 0 (fun _ _ => rfl) (by simp))
    (by simp [standardDisc]) (congrArg Subtype.val e)

/-- At the level zero there are only the base point and the centre. -/
theorem eq_centre_or_eq_base (z : (standardPart θ x₀).space 0) :
    z = centre hx ∨ z = (standardPart θ x₀).base 0 := by
  rcases eq_base_or_exists z.2 with h | ⟨p, h, hp, -⟩
  · exact Or.inr (Subtype.ext h)
  · refine Or.inl (Subtype.ext (h.trans (congrArg (ThomSpace.mk θ) (Subtype.ext (Prod.ext hp ?_)))))
    exact PiLp.ext fun i => apply_eq_zero_of_standard hx p hp i i.2

include hx in
/-- Every point of a higher level is a suspension. -/
theorem exists_structMap_eq (k : ℕ) (z : (standardPart θ x₀).space (k + 1)) :
    ∃ (t : I) (y : (standardPart θ x₀).space k), (standardPart θ x₀).structMap k (t, y) = z := by
  rcases eq_base_or_exists z.2 with h | ⟨p, h, hp, hn⟩
  · exact ⟨0, (standardPart θ x₀).base k,
      ((standardPart θ x₀).structMap_base k 0).trans (Subtype.ext h.symm)⟩
  let s : ℝ := p.1.2 (Fin.last (d + k))
  let u : EuclideanSpace ℝ (Fin (d + k)) := WithLp.toLp 2 fun i => p.1.2 i.castSucc
  have hsum : ‖u‖ ^ 2 + s ^ 2 = ‖p.1.2‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, u, s]
    exact (Fin.sum_univ_castSucc fun i : Fin (d + k + 1) => p.1.2 i ^ 2).symm
  have hlt : ‖p.1.2‖ ^ 2 < 1 := by nlinarith [norm_nonneg p.1.2]
  have hs : 0 < 1 - s ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  have hr : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 hs
  let v : EuclideanSpace ℝ (Fin (d + k)) := (√(1 - s ^ 2))⁻¹ • u
  have hv : ∀ i : Fin (d + k), (i : ℕ) < d → v i = 0 := fun i hi => by
    simp [v, u, apply_eq_zero_of_standard hx p hp i.castSucc hi]
  have hv' : ‖v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_one₀ hr,
      Real.le_sqrt (norm_nonneg _) hs.le]
    linarith
  have hs1 : -1 ≤ s ∧ s ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  let t : I := ⟨(1 + s) / 2, by constructor <;> linarith [hs1.1, hs1.2]⟩
  refine ⟨t, ⟨ThomSpace.mk θ (standardDisc hx (Nat.le_add_right d k) v hv hv'), Or.inl rfl⟩,
    Subtype.ext ?_⟩
  rw [h]
  show ThomSpace.mk θ (raise θ t _) = _
  refine congrArg (ThomSpace.mk θ) (Subtype.ext (Prod.ext hp.symm (PiLp.ext fun i => ?_)))
  have ht : 2 * (t : ℝ) - 1 = s := by simp only [t]; ring
  show raiseVector t v i = p.1.2 i
  simp only [raiseVector, ht]
  induction i using Fin.lastCases with
  | last => simp [s]
  | cast i => simp [v, u, ← mul_assoc, mul_inv_cancel₀ hr.ne']

/-- A suspension is the base point only at an end or of the base point. -/
theorem eq_base_of_structMap_eq_base (k : ℕ) {t : I} {y : (standardPart θ x₀).space k}
    (e : (standardPart θ x₀).structMap k (t, y) = (standardPart θ x₀).base (k + 1)) :
    t = 0 ∨ t = 1 ∨ y = (standardPart θ x₀).base k := by
  rcases eq_base_or_exists y.2 with h | ⟨p, h, -, hn⟩
  · exact Or.inr (Or.inr (Subtype.ext h))
  by_contra hne
  simp only [not_or] at hne
  have ht₀ : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => hne.1 (Subtype.ext h.symm)
  have ht₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => hne.2.1 (Subtype.ext h)
  have hs : 0 < 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith
  have e₀ : structFun θ (t, y.1) = ThomSpace.base θ _ := congrArg Subtype.val e
  rw [h] at e₀
  refine mk_ne_base (p := raise θ t p) ?_ e₀
  have hp2 : ‖p.1.2‖ ^ 2 < 1 := by nlinarith [norm_nonneg p.1.2]
  have h1 : ‖(raise θ t p).1.2‖ ^ 2 < 1 := by
    show ‖raiseVector t p.1.2‖ ^ 2 < 1
    rw [norm_raiseVector_sq]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using h1)

/-- A point off the base point is the suspension of one point at one time. -/
theorem eq_of_structMap_eq (k : ℕ) {t t' : I} {y y' : (standardPart θ x₀).space k}
    (e : (standardPart θ x₀).structMap k (t, y) = (standardPart θ x₀).structMap k (t', y'))
    (hne : (standardPart θ x₀).structMap k (t, y) ≠ (standardPart θ x₀).base (k + 1)) :
    t = t' ∧ y = y' := by
  have key : ∀ {t : I} {y : (standardPart θ x₀).space k},
      (standardPart θ x₀).structMap k (t, y) ≠ (standardPart θ x₀).base (k + 1) →
      ∃ p : Disc θ (d + k), y.1 = ThomSpace.mk θ p ∧ p.1.1 = x₀ ∧ ‖p.1.2‖ < 1 ∧
        0 < 1 - (2 * (t : ℝ) - 1) ^ 2 ∧ ‖(raise θ t p).1.2‖ < 1 := by
    intro t y hne
    have hnb : y ≠ (standardPart θ x₀).base k := fun h =>
      hne (h ▸ (standardPart θ x₀).structMap_base k t)
    obtain ⟨p, h, hp, hn⟩ := (eq_base_or_exists y.2).resolve_left fun h => hnb (Subtype.ext h)
    have hr : ‖(raise θ t p).1.2‖ ≠ 1 := fun h1 => hne (Subtype.ext (by
      show structFun θ (t, y.1) = ThomSpace.base θ _
      rw [h]
      exact ThomSpace.mk_eq_base θ h1))
    refine ⟨p, h, hp, hn, lt_of_le_of_ne (by nlinarith [t.2.1, t.2.2]) fun h0 => hr ?_,
      lt_of_le_of_ne (raise θ t p).2.2.2 hr⟩
    have h1 : ‖raiseVector t p.1.2‖ ^ 2 = 1 := by
      rw [norm_raiseVector_sq, ← h0]
      linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  obtain ⟨p, h, hp, -, hs, hn⟩ := key hne
  obtain ⟨p', h', hp', -, -, hn'⟩ := key (e ▸ hne)
  have e' : ThomSpace.mk θ (raise θ t p) = ThomSpace.mk θ (raise θ t' p') := by
    have e₀ : structFun θ (t, y.1) = structFun θ (t', y'.1) := congrArg Subtype.val e
    rwa [h, h'] at e₀
  have he := congrArg (sphereCoord (θ := θ) (d + k + 1)) e'
  have hl : 1 - ‖(raise θ t p).1.2‖ = 1 - ‖(raise θ t' p').1.2‖ := congrArg Prod.snd he
  have hv : raiseVector t p.1.2 = raiseVector t' p'.1.2 := by
    have h₁ : (1 - ‖(raise θ t p).1.2‖) • (raise θ t p).1.2 =
        (1 - ‖(raise θ t p).1.2‖) • (raise θ t' p').1.2 := by
      conv_rhs => rw [hl]
      exact congrArg Prod.fst he
    exact smul_right_injective _ (sub_ne_zero.2 hn.ne') h₁
  have ht : (t : ℝ) = t' := by
    have := congrArg (fun v => v (Fin.last (d + k))) hv
    simp [raiseVector] at this
    linarith
  obtain rfl : t = t' := Subtype.ext ht
  refine ⟨rfl, Subtype.ext (h.trans (Eq.trans ?_ h'.symm))⟩
  refine congrArg (ThomSpace.mk θ) (Subtype.ext (Prod.ext (hp.trans hp'.symm)
    (PiLp.ext fun i => ?_)))
  have := congrArg (fun v => v i.castSucc) hv
  simp only [raiseVector, Fin.snoc_castSucc] at this
  exact mul_left_cancel₀ (Real.sqrt_pos.2 hs).ne' this

end CobordismProgram.MadsenTillmann
