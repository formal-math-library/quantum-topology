import Canon.CobordismGeneral.Generation.Proofs.Models.Framing

/-!
# Members given by a function on a plane of times

Framings with two vectors more than `c` give linear rows, the last two of them the times of the two
directions before the last one.  A function `q` on the plane of these two times, moving with a
parameter, gives a model: the last time is `q` of the two times, less the squares of the values of
the first `c` vectors, plus the square of the part orthogonal to all.  The model is placed when
conditions on `q` and the intervals hold, and its critical points are those of `q`.

These are the members of dimension `j + 3` which compare handles of one index in two placements:
cancelling pairs, their mirror images and the members of the exchange.

## Main definitions

* `CobordismGeneral.Generation.plane`, `planeProfile`: the plane of times and the profile.
* `CobordismGeneral.Generation.IsPlanarModel`: the conditions.

## Main results

* `CobordismGeneral.Generation.IsPlanarModel.isProfileModel`: the members are placed models.
* `CobordismGeneral.Generation.isProfileModel_planeProfile`: models planar where there is a colour.
* `CobordismGeneral.Generation.profileDeriv_planeProfile_eq_zero_iff`: their critical points.
-/

open Set Matrix Canon Canon.Bordism CobordismLow
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ} {P : Type} [TopologicalSpace P]

/-- The two directions before the last of `j + 3`. -/
def planeDir (j : ℕ) (s : Fin 2) : Fin (j + 2) := ⟨j + s, by omega⟩

/-- Their numbers. -/
@[simp]
theorem val_planeDir (j : ℕ) (s : Fin 2) : (planeDir j s : ℕ) = j + s := rfl

/-- The times of the two directions before the last. -/
def plane (j : ℕ) : Coord (j + 2) →L[ℝ] Coord 2 :=
  ContinuousLinearMap.pi fun s ↦ ContinuousLinearMap.proj (planeDir j s)

/-- The value of the plane of times. -/
@[simp]
theorem plane_apply (t : Coord (j + 2)) (s : Fin 2) : plane j t s = t (planeDir j s) :=
  rfl

/-- A function on the plane of times as a profile. -/
def planeProfile (q : Coord 2 × P → ℝ) (z : Coord (j + 2) × P) : ℝ :=
  q (plane j z.1, z.2)

variable {q : Coord 2 × P → ℝ}

/-- A profile from the plane is smooth along fibres with the function. -/
theorem isSmoothAlongFibres_planeProfile (hq : IsSmoothAlongFibres q univ) :
    IsSmoothAlongFibres (planeProfile (j := j) q) univ :=
  hq.comp (IsSmoothAlongFibres.of_contDiff (plane j).contDiff) isOpen_univ isOpen_univ
    (mapsTo_univ _ _)

/-- The derivative of a profile from the plane. -/
theorem fibreDeriv_planeProfile (hq : IsSmoothAlongFibres q univ) (z : Coord (j + 2) × P) :
    fibreDeriv (planeProfile q) z = (fibreDeriv q (plane j z.1, z.2)).comp (plane j) :=
  (HasFDerivAt.comp (g := fun t ↦ q (t, z.2)) z.1 (hq.hasFDerivAt (mem_univ (plane j z.1, z.2)))
    (plane j).hasFDerivAt).fderiv

/-- The plane of times of the rows: the values of the last two vectors. -/
theorem plane_timedRow (B : Fin (c + 2) → Coord (j + 3)) (u : Coord (j + 3)) (s : Fin 2) :
    plane j (timedRow (d := j + 2) B u) s = B (Fin.natAdd c s) ⬝ᵥ u :=
  timedRow_apply_row (d := j + 2) B u (by simp; omega)

variable {B : C(P, FramingSpace (c + 2) (j + 3))}

/-- The derivative of the last time of a planar model. -/
theorem profileDeriv_planeProfile_last (hq : IsSmoothAlongFibres q univ)
    (x : Coord (j + 3) × P) (v : Coord (j + 3)) :
    profileDeriv (timedRows B) (planeProfile q) (modelForm B c) x v (Fin.last (j + 2)) =
      fibreDeriv q (plane j (timedRows B x.2 x.1), x.2) (plane j (timedRows B x.2 v)) +
        2 * modelBilin c (B x.2).1 x.1 v := by
  simp only [profileDeriv_last, fibreDeriv_planeProfile hq, ContinuousLinearMap.comp_apply,
    modelForm_apply, modelBilin_comm c _ v x.1]
  ring

/-- Orthogonally to the vectors the form is the product with the orthogonal part. -/
theorem modelBilin_of_rows {k n : ℕ} (B : Fin k → Coord n) {v : Coord n}
    (hv : framingRows B v = 0) (u : Coord n) :
    modelBilin c B u v = (u - frameProjection B u) ⬝ᵥ v := by
  rw [modelBilin_apply, sub_eq_self]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [show B i ⬝ᵥ v = 0 from congrFun hv i]

/-- Along a dual vector of the span the form reads the value of the vector. -/
theorem modelBilin_of_single {k n : ℕ} (B : Fin k → Coord n) {v : Coord n} {l : Fin k}
    (hv : frameProjection B v = v) (hl : framingRows B v = Pi.single l 1) (u : Coord n) :
    modelBilin c B u v = -(if (l : ℕ) < c then B l ⬝ᵥ u else 0) := by
  rw [modelBilin_apply, sub_dotProduct, dotProduct_frameProjection, hv, sub_self, zero_sub]
  congr 1
  rw [Finset.sum_eq_single l (fun i _ hi ↦ ?_) (by simp)]
  · simp [show B l ⬝ᵥ v = 1 by simpa [framingRows_apply] using congrFun hl l]
  · simp [show B i ⬝ᵥ v = 0 by simpa [framingRows_apply, hi] using congrFun hl i]

/-- **The critical points of a planar model.** -/
theorem profileDeriv_planeProfile_eq_zero_iff (hq : IsSmoothAlongFibres q univ)
    (x : Coord (j + 3) × P) :
    (∀ v, profileDeriv (timedRows B) (planeProfile q) (modelForm B c) x v
        (Fin.last (j + 2)) = 0) ↔
      frameProjection (B x.2).1 x.1 = x.1 ∧
        (∀ l : Fin (c + 2), (l : ℕ) < c → (B x.2).1 l ⬝ᵥ x.1 = 0) ∧
          fibreDeriv q (plane j (timedRows B x.2 x.1), x.2) = 0 := by
  constructor
  · intro h
    simp only [profileDeriv_planeProfile_last hq] at h
    have hproj : frameProjection (B x.2).1 x.1 = x.1 := by
      have hrows : framingRows (B x.2).1 (x.1 - frameProjection (B x.2).1 x.1) = 0 := by
        rw [framingRows, mulVec_sub]
        exact sub_eq_zero.2 (framingRows_frameProjection (B x.2).2 x.1).symm
      have hpl : plane j (timedRows B x.2 (x.1 - frameProjection (B x.2).1 x.1)) = 0 :=
        funext fun s ↦ (plane_timedRow _ _ s).trans (congrFun hrows _)
      have h' := h (x.1 - frameProjection (B x.2).1 x.1)
      rw [hpl, map_zero, zero_add, modelBilin_of_rows _ hrows, mul_eq_zero] at h'
      exact (sub_eq_zero.1 (dotProduct_self_eq_zero.1 (h'.resolve_left two_ne_zero))).symm
    have hdual : ∀ l : Fin (c + 2), ∃ v, frameProjection (B x.2).1 v = v ∧
        framingRows (B x.2).1 v = Pi.single l 1 := fun l ↦ exists_framingRows_eq (B x.2).2 _
    have hlow : ∀ l : Fin (c + 2), (l : ℕ) < c → (B x.2).1 l ⬝ᵥ x.1 = 0 := fun l hl ↦ by
      obtain ⟨v, hv, hv'⟩ := hdual l
      have hpl : plane j (timedRows B x.2 v) = 0 := funext fun s ↦ by
        rw [timedRows_apply, plane_timedRow, ← framingRows_apply, hv']
        simp [Fin.ext_iff, show c + (s : ℕ) ≠ l by omega]
      have h' := h v
      rw [hpl, map_zero, zero_add, modelBilin_of_single _ hv hv', if_pos hl] at h'
      simpa using h'
    refine ⟨hproj, hlow, ContinuousLinearMap.coe_injective
      (LinearMap.pi_ext' fun s ↦ LinearMap.ext_ring ?_)⟩
    obtain ⟨v, hv, hv'⟩ := hdual (Fin.natAdd c s)
    have hpl : plane j (timedRows B x.2 v) = Pi.single s 1 := funext fun t ↦ by
      rw [timedRows_apply, plane_timedRow, ← framingRows_apply, hv']
      simp [Pi.single_apply, Fin.ext_iff]
    have h' := h v
    rw [hpl, modelBilin_of_single _ hv hv', if_neg (by simp)] at h'
    simpa using h'
  · rintro ⟨hproj, hlow, hd⟩ v
    rw [profileDeriv_planeProfile_last hq, hd, modelBilin_apply, hproj, sub_self]
    rw [Finset.sum_eq_zero fun i _ ↦ ?_]
    · simp
    split_ifs with hi
    · rw [hlow i hi, zero_mul]
    · rfl

section Stationary

variable {u : Coord (j + 3)} {p : P} {r : Fin (j + 3)}
  (hne : ∀ v, (∀ i : Fin (j + 2), r ≤ i.castSucc → timedRows B p v i = 0) →
    fibreDeriv q (plane j (timedRows B p u), p) (plane j (timedRows B p v)) +
      2 * modelBilin c (B p).1 u v = 0)
include hne

/-- Where the last time is stationary along the vectors without times from a direction on, the
point lies in the span of the vectors. -/
theorem frameProjection_eq_of_stationary : frameProjection (B p).1 u = u := by
  have hrows : framingRows (B p).1 (u - frameProjection (B p).1 u) = 0 := by
    rw [framingRows, mulVec_sub]
    exact sub_eq_zero.2 (framingRows_frameProjection (B p).2 u).symm
  have hall : ∀ i : Fin (j + 2), timedRows B p (u - frameProjection (B p).1 u) i = 0 := by
    intro i
    rw [timedRows_apply, timedRow_apply]
    split_ifs
    exacts [congrFun hrows _, rfl]
  have hd := hne _ fun i _ ↦ hall i
  rw [show timedRows B p (u - frameProjection (B p).1 u) = 0 from funext hall, map_zero,
    map_zero, zero_add, modelBilin_of_rows _ hrows, mul_eq_zero] at hd
  exact (sub_eq_zero.1 (dotProduct_self_eq_zero.1 (hd.resolve_left two_ne_zero))).symm

/-- There the differential of the function along the dual of a vector with no such time reads the
value of the vector. -/
theorem fibreDeriv_eq_of_stationary (l : Fin (c + 2))
    (hl : ∀ i : Fin (j + 2), r ≤ i.castSucc → (i : ℕ) + c ≠ j + l) :
    fibreDeriv q (plane j (timedRows B p u), p)
        (fun s : Fin 2 ↦ if c + (s : ℕ) = l then (1 : ℝ) else 0) =
      2 * if (l : ℕ) < c then (B p).1 l ⬝ᵥ u else 0 := by
  obtain ⟨v, hv, hv'⟩ := exists_framingRows_eq (B p).2 (Pi.single l 1)
  have hd := hne v fun i hi ↦ by
    rw [timedRows_apply, timedRow_apply]
    split_ifs with hi'
    · rw [← framingRows_apply, hv', Pi.single_eq_of_ne]
      have := hl i hi
      simp [Fin.ext_iff]
      omega
    · rfl
  rw [show plane j (timedRows B p v) =
      fun s : Fin 2 ↦ if c + (s : ℕ) = l then (1 : ℝ) else 0 from
    funext fun s ↦ by
      rw [timedRows_apply, plane_timedRow, ← framingRows_apply, hv']
      simp [Pi.single_apply, Fin.ext_iff],
    modelBilin_of_single _ hv hv', mul_neg, ← sub_eq_add_neg, sub_eq_zero] at hd
  exact hd

end Stationary

variable {k : Fin (j + 3) → ℕ}

/-- The span of the intervals of the plane. -/
def planeSpan (D : MovingGrid P k) (p : P) : Set (Coord 2) :=
  {z | ∀ s, z s ∈ Ioo (D.lo (planeDir j s).castSucc 0 p)
    (D.hi (planeDir j s).castSucc (Fin.last _) p)}

/-- The span of the intervals of the last time. -/
abbrev lastSpan (D : MovingGrid P k) (p : P) : Set ℝ :=
  Ioo (D.lo (Fin.last (j + 2)) 0 p) (D.hi (Fin.last (j + 2)) (Fin.last _) p)

/-- The conditions under which a function on the plane of times gives a placed model. -/
structure IsPlanarModel (D : MovingGrid P k) (q : Coord 2 × P → ℝ)
    (B : C(P, FramingSpace (c + 2) (j + 3))) : Prop where
  /-- The function is smooth along fibres. -/
  smooth : IsSmoothAlongFibres q univ
  /-- The vectors fit into the coordinates. -/
  le : c ≤ j + 1
  /-- The intervals of untimed directions avoid zero. -/
  untimed : ∀ i : Fin (j + 2), (i : ℕ) + c < j → ∀ y p,
    (0 : ℝ) ∉ Icc (D.lo i.castSucc y p) (D.hi i.castSucc y p)
  /-- Those of timed lower directions lie far out. -/
  timed : ∀ i : Fin (j + 2), (i : ℕ) < j → j ≤ (i : ℕ) + c → ∀ y p, ∀ z ∈ planeSpan D p,
    ∀ x ∈ Icc (D.lo i.castSucc y p) (D.hi i.castSucc y p),
      q (z, p) - x ^ 2 ≤ D.lo (Fin.last (j + 2)) 0 p
  /-- Over those of the first direction of the plane the values are outside the span. -/
  first_plane : ∀ y p, ∀ z ∈ planeSpan D p,
    z 0 ∈ Icc (D.lo (planeDir j 0).castSucc y p) (D.hi (planeDir j 0).castSucc y p) →
      q (z, p) ∉ lastSpan D p
  /-- Over those of the second one the values critical along the first are outside the span. -/
  second_plane : ∀ y p, ∀ z ∈ planeSpan D p,
    z 1 ∈ Icc (D.lo (planeDir j 1).castSucc y p) (D.hi (planeDir j 1).castSucc y p) →
      fibreDeriv q (z, p) (Pi.single 0 1) = 0 → q (z, p) ∉ lastSpan D p
  /-- Critical values avoid the intervals of the last time. -/
  critical : ∀ y p, ∀ z ∈ planeSpan D p, fibreDeriv q (z, p) = 0 →
    q (z, p) ∉ Icc (D.lo (Fin.last (j + 2)) y p) (D.hi (Fin.last (j + 2)) y p)

namespace IsPlanarModel

variable {D : MovingGrid P k}

/-- From a direction whose interval contains its time on, the lower directions are timed. -/
theorem le_add_of_le_castSucc (h : IsPlanarModel D q B) {u : Coord (j + 3)} {p : P} {r y}
    (hy : profileTimes (timedRows B) (planeProfile q) (modelForm B c) (u, p) r ∈
      Icc (D.lo r y p) (D.hi r y p))
    {i : Fin (j + 2)} (hi : r ≤ i.castSucc) : j ≤ (i : ℕ) + c := by
  cases r using Fin.lastCases with
  | last => exact absurd hi (Fin.castSucc_lt_last i).not_ge
  | cast r =>
    refine le_trans ?_ (Nat.add_le_add_right (Fin.castSucc_le_castSucc_iff.1 hi) c)
    refine not_lt.1 fun hr ↦ h.untimed r hr y p ?_
    simpa [timedRow_apply_untimed (d := j + 2) (B p).1 u (j := r) (by omega)] using hy

/-- Over an interval, the last time of a planar model moves along the kernel of the later ones. -/
theorem exists_profileDeriv_last_ne_zero (h : IsPlanarModel D q B) {u : Coord (j + 3)} {p : P}
    {r y} (hx : profileTimes (timedRows B) (planeProfile q) (modelForm B c) (u, p) ∈ D.span p)
    (hy : profileTimes (timedRows B) (planeProfile q) (modelForm B c) (u, p) r ∈
      Icc (D.lo r y p) (D.hi r y p)) :
    ∃ v, (∀ i : Fin (j + 2), r ≤ i.castSucc → timedRows B p v i = 0) ∧
      profileDeriv (timedRows B) (planeProfile q) (modelForm B c) (u, p) v
        (Fin.last (j + 2)) ≠ 0 := by
  have hz : plane j (timedRows B p u) ∈ planeSpan D p := fun s ↦ by
    have := hx (planeDir j s).castSucc
    rwa [profileTimes_castSucc] at this
  have hlast : q (plane j (timedRows B p u), p) + modelBilin c (B p).1 u u ∈ lastSpan D p := by
    simpa [planeProfile] using hx (Fin.last (j + 2))
  have htimed : ∀ i : Fin (j + 2), r ≤ i.castSucc → j ≤ (i : ℕ) + c :=
    fun i ↦ h.le_add_of_le_castSucc hy
  by_contra hne
  push Not at hne
  simp only [profileDeriv_planeProfile_last h.smooth] at hne
  have hproj := frameProjection_eq_of_stationary hne
  have hkill := fibreDeriv_eq_of_stationary hne
  have hform : modelBilin c (B p).1 u u =
      -∑ l : Fin (c + 2), if (l : ℕ) < c then ((B p).1 l ⬝ᵥ u) * ((B p).1 l ⬝ᵥ u) else 0 := by
    rw [modelBilin_apply, hproj, sub_self, zero_dotProduct, zero_sub]
  -- with no vector's value the last time is that of the function
  have hzero : (∀ i : Fin (j + 2), r ≤ i.castSucc → j ≤ (i : ℕ)) →
      q (plane j (timedRows B p u), p) ∈ lastSpan D p ∧
        modelBilin c (B p).1 u u = 0 := by
    intro hr
    have hf : modelBilin c (B p).1 u u = 0 := by
      rw [hform, neg_eq_zero]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with hl
      · have hk := hkill l fun i hi ↦ by have := hr i hi; omega
        rw [if_pos hl, show (fun s : Fin 2 ↦ if c + (s : ℕ) = l then (1 : ℝ) else 0) = 0 from
          funext fun s ↦ if_neg (by omega), map_zero] at hk
        simpa using (mul_eq_zero.1 hk.symm).resolve_left two_ne_zero
      · rfl
    exact ⟨by simpa [hf] using hlast, hf⟩
  have hplane : ∀ s : Fin 2, (∀ i : Fin (j + 2), r ≤ i.castSucc → j + s < (i : ℕ)) →
      fibreDeriv q (plane j (timedRows B p u), p) (Pi.single s 1) = 0 := by
    intro s hs
    have hk := hkill (Fin.natAdd c s) fun i hi ↦ by
      have := hs i hi
      simp only [Fin.val_natAdd]
      omega
    rw [if_neg (by simp), mul_zero] at hk
    rw [← hk]
    congr 1
    funext t
    simp [Pi.single_apply, Fin.ext_iff]
  cases r using Fin.lastCases with
  | last =>
    obtain ⟨-, hf⟩ := hzero fun i hi ↦ absurd hi (Fin.castSucc_lt_last i).not_ge
    refine h.critical y p _ hz (ContinuousLinearMap.coe_injective
      (LinearMap.pi_ext' fun s ↦ LinearMap.ext_ring ?_)) (by simpa [planeProfile, hf] using hy)
    simpa using hplane s fun i hi ↦ absurd hi (Fin.castSucc_lt_last i).not_ge
  | cast r =>
    rcases lt_trichotomy (r : ℕ) j with hr | hr | hr
    · have hrc := htimed r le_rfl
      let l : Fin (c + 2) := ⟨r + c - j, by omega⟩
      have hl : timedRows B p u r = (B p).1 l ⬝ᵥ u :=
        timedRow_apply_row (d := j + 2) (B p).1 u (by simp [l]; omega)
      have hle := h.timed r hr hrc y p _ hz (timedRows B p u r) (by simpa using hy)
      refine absurd hlast fun hI ↦ hI.1.not_ge (le_trans ?_ hle)
      rw [hform, sub_eq_add_neg, add_le_add_iff_left, neg_le_neg_iff, hl, sq]
      have h' := Finset.single_le_sum (f := fun i : Fin (c + 2) ↦
        if (i : ℕ) < c then ((B p).1 i ⬝ᵥ u) * ((B p).1 i ⬝ᵥ u) else 0)
        (fun i _ ↦ ?_) (Finset.mem_univ l)
      · simpa [if_pos (show (l : ℕ) < c by simp [l]; omega)] using h'
      split_ifs
      exacts [mul_self_nonneg _, le_rfl]
    · obtain rfl : r = planeDir j 0 := Fin.ext (by simpa using hr)
      refine h.first_plane y p _ hz (by simpa using hy) (hzero fun i hi ↦ ?_).1
      simpa [Fin.le_def] using hi
    · obtain rfl : r = planeDir j 1 := Fin.ext (by simp; omega)
      have hi' : ∀ i : Fin (j + 2), (planeDir j 1).castSucc ≤ i.castSucc → j + 1 ≤ (i : ℕ) :=
        fun i hi ↦ Fin.castSucc_le_castSucc_iff.1 hi
      refine h.second_plane y p _ hz (by simpa using hy) (hplane 0 fun i hi ↦ ?_)
        (hzero fun i hi ↦ ?_).1
      · simpa using hi' i hi
      · have := hi' i hi; omega

/-- **A planar model is a placed model of profile and form.** -/
theorem isProfileModel (h : IsPlanarModel D q B) {m : ℕ} {o : Option (Fin m)}
    {F : Coord (j + 3) × P → Fin (j + 3) → Coord (j + 3)} (hF : Continuous F)
    (hFi : ∀ x, LinearIndependent ℝ (F x)) :
    IsProfileModel D (timedRows B) (planeProfile q) (modelForm B c) F o where
  smooth := isSmoothAlongFibres_planeProfile h.smooth
  nondeg := modelForm_nondeg B (by have := h.le; omega) fun hc ↦ by omega
  continuousOn_frame := hF.continuousOn
  frame_indep x _ := hFi x
  regular := by
    intro _ x hx r y hy
    obtain ⟨u, p⟩ := x
    obtain ⟨v, hv, hv'⟩ := h.exists_profileDeriv_last_ne_zero hx hy
    refine exists_profileDeriv_eq (fun w ↦ ?_) hv hv'
    obtain ⟨a, -, ha⟩ := exists_framingRows_eq (B p).2
      fun l ↦ if hl : c ≤ j + l then w ⟨j + l - c, by omega⟩ else 0
    refine ⟨a, fun i hi ↦ ?_⟩
    have hic := h.le_add_of_le_castSucc hy hi
    rw [timedRows_apply, timedRow_apply_row (d := j + 2) (B p).1 a
      (i := ⟨i + c - j, by omega⟩) (by simp; omega), ← framingRows_apply, ha]
    simp only [show c ≤ j + ((i : ℕ) + c - j) by omega, dite_true]
    congr 1
    exact Fin.ext (show j + ((i : ℕ) + c - j) - c = i by omega)

end IsPlanarModel

/-- Planar models where there is a colour are profile models with the standard frame. -/
theorem isProfileModel_planeProfile {k : Fin (j + 3) → ℕ} {E : MovingGrid P k}
    {q : Coord 2 × P → ℝ} {B : C(P, FramingSpace (c + 2) (j + 3))}
    (hq : IsSmoothAlongFibres q univ) (hc : c ≤ j + 1) {m : ℕ} {o : Option (Fin m)}
    (h : o.isSome → IsPlanarModel E q B) :
    IsProfileModel E (timedRows B) (planeProfile q) (modelForm B c) (standardFrame (j + 2) P)
      o where
  smooth := isSmoothAlongFibres_planeProfile hq
  nondeg := modelForm_nondeg B (by omega) fun h ↦ by omega
  continuousOn_frame := (standardFrame (j + 2) P).continuous.continuousOn
  frame_indep x _ := linearIndependent_standardFrame x
  regular ho := ((h ho).isProfileModel (standardFrame (j + 2) P).continuous
    linearIndependent_standardFrame).regular ho

end CobordismGeneral.Generation
