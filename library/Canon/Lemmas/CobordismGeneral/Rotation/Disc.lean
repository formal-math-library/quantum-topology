import Canon.Bordism.Higher.FramedPoint
import Canon.CobordismGeneral.Rotation
import Canon.Lemmas.Bordism.Higher.Bend
import Canon.Lemmas.CobordismGeneral.Rotation.LevelFamily

/-!
# The disc framed by the plane and the circle which bounds it

In `ℝ × ℝ^(n+2)`, with a position `c` in front of the box coordinates and `x` for the first of
these, the surface `c^2 + x^2 = φ (y)` of a profile `φ` of the second one is framed by the
coordinates `(4 x, -4 c)` of the plane, corrected by the position times the differential of `y`,
and by the other coordinates.  The disc is such a surface; it is a 2-morphism from the empty
manifold to the circle of radius `1/4`.  At the point
`(-cos a, sin a) / 4` of this circle the frame is that of the velocity and of `y` turned by the
angle `-a` in the plane of the first two coordinates.

## Main definitions

* `CobordismGeneral.Rotation.IsTurnProfile φ`, `IsTurnSurface φ I`: the conditions on a profile.
* `CobordismGeneral.Rotation.turnObject`: the framed surface as a vertex of a level at `⟨1⟩`.
* `CobordismGeneral.Rotation.planeDisc n`, `planeCircle n`, `cutCircle n`: the disc, the circle
  and the circle cut once more through its middle.

## Main results

* `CobordismGeneral.Rotation.planeDisc_reindex`: the last face of the disc is the circle.
* `CobordismGeneral.Rotation.planeDisc_secondEnd_zero`, `planeDisc_firstEnd`: the other ends of
  the disc are empty.
* `CobordismGeneral.Rotation.cutCircle_reindex`: without its middle cut the circle is the circle.
-/

open CategoryTheory Bundle Module
open HigherBord

open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Rotation

/-! ### The intervals -/

/-- The index `(1, 1, 0, …, 0)` of the disc. -/
def discLevel (n : ℕ) : Fin (n + 2) → ℕ := Fin.cons 1 (Fin.cons 1 0)

/-- The index `(1, 0, …, 0)` of the circle. -/
def circleLevel (n : ℕ) : Fin (n + 2) → ℕ := Fin.cons 1 0

/-- The index `(2, 0, …, 0)` of the circle cut once more. -/
def cutLevel (n : ℕ) : Fin (n + 2) → ℕ := Fin.cons 2 0

/-- The intervals `[-1, -1/2] ≤ [1/2, 1]` on both sides of the circle. -/
def sideIntervals : IntSimplex 1 0 :=
  IntSimplex.constPair 0 (-1) (-1 / 2) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The intervals `[-1, -1/2] ≤ [-1/16, 1/16] ≤ [1/2, 1]`, constant in the parameter. -/
def middleIntervals (l : ℕ) : IntSimplex 2 l where
  a j _ := ![-1, -1 / 16, 1 / 2] j
  b j _ := ![-1 / 2, 1 / 16, 1] j
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by fin_cases j <;> simp <;> norm_num
  a_mono i j h _ := by fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num
  b_mono i j h _ := by fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num

/-- The intervals of the disc. -/
def discIntervals (n : ℕ) : ∀ i : Fin (n + 2), IntSimplex (discLevel n i) 0 :=
  Fin.cons sideIntervals (Fin.cons bendIntervals fun _ => IntSimplex.unitFamily 0 0)

/-- The intervals of the circle. -/
def circleIntervals (n : ℕ) : ∀ i : Fin (n + 2), IntSimplex (circleLevel n i) 0 :=
  Fin.cons sideIntervals fun _ => IntSimplex.unitFamily 0 0

/-- The intervals of the circle cut once more. -/
def cutIntervals (n l : ℕ) : ∀ i : Fin (n + 2), IntSimplex (cutLevel n i) l :=
  Fin.cons (middleIntervals l) fun _ => IntSimplex.unitFamily 0 l

variable {n : ℕ} {φ : ℝ → ℝ} {k : Fin (n + 2) → ℕ} {I : ∀ i : Fin (n + 2), IntSimplex (k i) 0}

/-! ### The surfaces -/

/-- The equation `c^2 + x^2 - φ (y)` of the surface of a profile. -/
def turnFunction (φ : ℝ → ℝ) (e : Ambient 1 (n + 2) 0) : ℝ :=
  e.1 0 ^ 2 + e.2.1 0 ^ 2 - φ (e.2.1 1)

/-- A profile: smooth, at most `1/16`, increasing at its zeros and otherwise never decreasing
faster than twice itself where it is not negative. -/
structure IsTurnProfile (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  le : ∀ y, φ y ≤ 1 / 16
  slope : ∀ y, 0 ≤ φ y → 0 < 2 * φ y + deriv φ y

/-- The surface of a profile is cut transversally by the intervals: over those of the first
direction its position does not vanish and over those of the second neither does its profile. -/
structure IsTurnSurface (φ : ℝ → ℝ) (I : ∀ i : Fin (n + 2), IntSimplex (k i) 0) : Prop where
  profile : IsTurnProfile φ
  cut_zero : ∀ j, ∀ q ∈ boxFamily I, (I 0).a j q.2 ≤ q.1 0 → q.1 0 ≤ (I 0).b j q.2 →
    q.1 0 ^ 2 ≠ φ (q.1 1)
  cut_one : ∀ j, ∀ q ∈ boxFamily I, (I 1).a j q.2 ≤ q.1 1 → q.1 1 ≤ (I 1).b j q.2 →
    φ (q.1 1) ≠ 0

/-- The derivative of the equation along the fibre. -/
theorem fibreForm_turnFunction (hφ : ContDiff ℝ ∞ φ) (x : Total 1 (n + 2) 0)
    (u : (Fin 1 → ℝ) × (Fin (n + 2) → ℝ)) :
    fibreForm (turnFunction φ) x u = 2 * x.1 0 * u.1 0 + 2 * x.2.1 0 * u.2 0 -
      deriv φ (x.2.1 1) * u.2 1 := by
  rw [fibreForm_apply]
  refine fderiv_apply_eq_of_hasDerivAt_line ?_ ?_
  · exact ((ContDiff.sub (f := fun e : Ambient 1 (n + 2) 0 => e.1 0 ^ 2 + e.2.1 0 ^ 2)
      (by fun_prop) (hφ.comp (g := φ) (by fun_prop))).differentiable (by simp)) _
  · have hline : ∀ c v : ℝ, HasDerivAt (fun s : ℝ => c + s * v) v 0 := fun c v => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add c
    have hg : HasDerivAt φ (deriv φ (x.2.1 1)) (x.2.1 1 + 0 * u.2 1) := by
      rw [zero_mul, add_zero]
      exact (hφ.differentiable (by simp) _).hasDerivAt
    have h := ((((hline (x.1 0) (u.1 0)).pow 2).add ((hline (x.2.1 0) (u.2 0)).pow 2)).sub
      (hg.comp (h₂ := φ) (0 : ℝ) (hline (x.2.1 1) (u.2 1)))).congr_deriv
        (show _ = 2 * x.1 0 * u.1 0 + 2 * x.2.1 0 * u.2 0 - deriv φ (x.2.1 1) * u.2 1 by
          norm_num)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp [turnFunction, Total.toAmbient])

/-- On the surface the squares of the position and of `x` add up to the profile. -/
theorem eq_of_mem_levelSet {x : Total 1 (n + 2) 0} (hx : x ∈ levelSet I (turnFunction φ)) :
    x.1 0 ^ 2 + x.2.1 0 ^ 2 = φ (x.2.1 1) := by
  have h : x.1 0 ^ 2 + x.2.1 0 ^ 2 - φ (x.2.1 1) = 0 := hx.1
  linarith

/-- On the surface the gradient does not vanish. -/
theorem turn_regular (hφ : IsTurnProfile φ) {x : Total 1 (n + 2) 0}
    (hx : x ∈ levelSet I (turnFunction φ)) :
    0 < 4 * (x.1 0 ^ 2 + x.2.1 0 ^ 2) + deriv φ (x.2.1 1) ^ 2 := by
  have he := eq_of_mem_levelSet hx
  rcases lt_or_eq_of_le (add_nonneg (sq_nonneg (x.1 0)) (sq_nonneg (x.2.1 0))) with h' | h'
  · positivity
  · have := hφ.slope (x.2.1 1) (by linarith)
    nlinarith

/-- The surface of a profile is a family of hypersurfaces. -/
theorem IsTurnSurface.isLevelFamily (h : IsTurnSurface φ I) :
    IsLevelFamily I (turnFunction φ) := by
  have hφ := h.profile.contDiff
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
  have grad : ∀ x ∈ levelSet I (turnFunction φ), fibreForm (turnFunction φ) x
      (fun _ => 2 * x.1 0,
        Function.update (Function.update (0 : Fin (n + 2) → ℝ) 0 (2 * x.2.1 0)) 1
          (-deriv φ (x.2.1 1))) ≠ 0 := fun x hx => by
    rw [fibreForm_turnFunction hφ]
    simp only [Function.update_self, Function.update_of_ne h01]
    nlinarith [turn_regular h.profile hx]
  refine ⟨ContDiff.sub (f := fun e : Ambient 1 (n + 2) 0 => e.1 0 ^ 2 + e.2.1 0 ^ 2)
    (by fun_prop) (hφ.comp (g := φ) (by fun_prop)),
    ⟨1, fun x hx => ?_⟩, fun x hx => ⟨_, grad x hx⟩, fun i j x hx h1 h2 => ?_⟩
  · have := eq_of_mem_levelSet hx
    have := h.profile.le (x.2.1 1)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x.2.1 0)]
  · have he := eq_of_mem_levelSet hx
    by_cases hi : i = 0
    · subst hi
      refine ⟨(fun _ => 2 * x.1 0, 0), ?_, fun m _ => rfl⟩
      rw [fibreForm_turnFunction hφ]
      intro h0
      have hz : x.1 0 = 0 := by simpa using h0
      exact h.cut_zero j x.2 hx.2 h1 h2 (by rw [hz] at he; linarith)
    · by_cases hi1 : i = 1
      · subst hi1
        have hne := h.cut_one j x.2 hx.2 h1 h2
        refine ⟨(fun _ => 2 * x.1 0, Function.update 0 0 (2 * x.2.1 0)), ?_,
          fun m hm => Function.update_of_ne (fun h0 => by subst h0; simp at hm) _ _⟩
        rw [fibreForm_turnFunction hφ]
        simp only [Function.update_self, Function.update_of_ne h01.symm, Pi.zero_apply]
        intro h0
        exact hne (by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.2.1 0)])
      · refine ⟨_, grad x hx, fun m hm => ?_⟩
        have hm' := Fin.le_def.1 hm
        have hi0 : (i : ℕ) ≠ 0 := fun h' => hi (Fin.ext (by simp [h']))
        have hi1' : (i : ℕ) ≠ 1 := fun h' => hi1 (Fin.ext (by simp [h']))
        have hm1 : m ≠ 1 := fun h0 => by subst h0; simp only [Fin.val_one] at hm'; omega
        have hm0 : m ≠ 0 := fun h0 => by subst h0; simp only [Fin.val_zero] at hm'; omega
        show Function.update (Function.update (0 : Fin (n + 2) → ℝ) 0 (2 * x.2.1 0)) 1
          (-deriv φ (x.2.1 1)) m = 0
        rw [Function.update_of_ne hm1, Function.update_of_ne hm0]
        rfl

/-- The frame at a point: the coordinates `(4 x, -4 c)` of the plane corrected by the position
times the differential of `y`, then the other coordinates. -/
def planeFrame (p : (Fin 1 → ℝ) × (Fin (n + 2) → ℝ)) :
    ((Fin 1 → ℝ) × (Fin (n + 2) → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (n + 2) → ℝ)).symm.toLinearMap ∘ₗ
    { toFun := fun v i => if i = 0 then 4 * (v.2 0 + p.2 0 * v.2 1)
        else if i = 1 then -(4 * (v.1 0 + p.1 0 * v.2 1)) else v.2 i
      map_add' := fun v w => by
        funext i
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c v => by
        funext i
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring }

/-- The frame depends continuously on the point and the vector. -/
theorem continuous_planeFrame :
    Continuous fun q : ((Fin 1 → ℝ) × (Fin (n + 2) → ℝ)) × ((Fin 1 → ℝ) × (Fin (n + 2) → ℝ)) =>
      planeFrame q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> fun_prop

/-- The frame is injective on the tangent spaces of a surface. -/
theorem planeFrame_injective (hφ : IsTurnProfile φ) (x : levelSet I (turnFunction φ))
    (u : (Fin 1 → ℝ) × (Fin (n + 2) → ℝ)) (hu : fibreForm (turnFunction φ) x.1 u = 0)
    (h0 : planeFrame (x.1.1, x.1.2.1) u = 0) : u = 0 := by
  have hc : ∀ i, (if i = 0 then 4 * (u.2 0 + x.1.2.1 0 * u.2 1)
      else if i = 1 then -(4 * (u.1 0 + x.1.1 0 * u.2 1)) else u.2 i) = 0 := fun i =>
    congrFun (congrArg (WithLp.linearEquiv 2 ℝ (Fin (n + 2) → ℝ)) h0) i
  have e0 : u.2 0 = -(x.1.2.1 0 * u.2 1) := by
    have := hc 0
    simp at this
    linarith
  have e1 : u.1 0 = -(x.1.1 0 * u.2 1) := by
    have := hc 1
    simp at this
    linarith
  have he := eq_of_mem_levelSet x.2
  have hpos := hφ.slope (x.1.2.1 1) (by nlinarith [sq_nonneg (x.1.1 0), sq_nonneg (x.1.2.1 0)])
  rw [fibreForm_turnFunction hφ.contDiff, e0, e1] at hu
  have hmul : u.2 1 * (2 * φ (x.1.2.1 1) + deriv φ (x.1.2.1 1)) = 0 := by
    linear_combination (-1 : ℝ) * hu - 2 * u.2 1 * he
  have hd : u.2 1 = 0 := (mul_eq_zero.1 hmul).resolve_right hpos.ne'
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [Fin.fin_one_eq_zero i, e1, hd]
    simp
  · by_cases hi : i = 0
    · subst hi
      rw [e0, hd]
      simp
    · by_cases hi1 : i = 1
      · subst hi1
        exact hd
      · simpa [hi, hi1] using hc i

/-- The frame of a surface is continuous on it. -/
theorem continuous_planeFrame_levelSet :
    Continuous fun p : levelSet I (turnFunction φ) × ((Fin 1 → ℝ) × (Fin (n + 2) → ℝ)) =>
      planeFrame (p.1.1.1, p.1.1.2.1) p.2 :=
  continuous_planeFrame.comp
    (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst)))).prodMk continuous_snd)

/-- The surface of a profile as a vertex of a level at `⟨1⟩`, framed by the plane. -/
def turnObject (h : IsTurnSurface φ I) :
    StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) 1 k 0 :=
  ⟨(I, fun _ => (h.isLevelFamily.framed (fun x => planeFrame (x.1.1, x.1.2.1))
      (planeFrame_injective h.profile) continuous_planeFrame_levelSet).graphInf),
    ⟨1, fun _ => ⟨_, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The triples of the graph of a surface. -/
theorem mem_turnObject (h : IsTurnSurface φ I)
    (z : GraphInf (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) 0) :
    z ∈ (turnObject h).1.2 0 ↔
      ∃ (x : Total 1 (n + 2) 0) (u : (Fin 1 → ℝ) × (Fin (n + 2) → ℝ)),
        (x.1 0 ^ 2 + x.2.1 0 ^ 2 = φ (x.2.1 1) ∧ x.2 ∈ boxFamily I) ∧
        2 * x.1 0 * u.1 0 + 2 * x.2.1 0 * u.2 0 - deriv φ (x.2.1 1) * u.2 1 = 0 ∧
          z = ((x.toInf, (extendZero 1 u.1, u.2)),
            ⟨PUnit.unit, planeFrame (x.1, x.2.1) u⟩) := by
  refine (h.isLevelFamily.mem_graphInf_framed _ _ _ z).trans ⟨?_, ?_⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨x, u, ⟨eq_of_mem_levelSet hx, hx.2⟩,
      (fibreForm_turnFunction h.profile.contDiff x u) ▸ hu, rfl⟩
  · rintro ⟨x, u, ⟨hx, hbox⟩, hu, rfl⟩
    refine ⟨x, u, ⟨?_, hbox⟩, (fibreForm_turnFunction h.profile.contDiff x u).trans hu, rfl⟩
    show x.1 0 ^ 2 + x.2.1 0 ^ 2 - φ (x.2.1 1) = 0
    linarith

/-! ### The disc and the circle -/

/-- The profile of the disc. -/
def discProfile (y : ℝ) : ℝ := bendProfile y / 16

/-- The profile of the disc is one of a disc. -/
theorem isTurnProfile_discProfile : IsTurnProfile discProfile where
  contDiff := contDiff_bendProfile.div_const 16
  le y := by
    have := bendProfile_le_one y
    simp only [discProfile]
    linarith
  slope y hy := by
    have hd : deriv discProfile y = bendSlope y / 16 := by
      unfold discProfile bendSlope
      exact deriv_div_const _
    rw [hd]
    simp only [discProfile] at hy ⊢
    rcases lt_or_ge y 0 with h | h
    · have := bendSlope_pos h
      linarith
    · have h1 := bendProfile_of_nonneg h
      have h2 : IsLocalMax bendProfile y :=
        Filter.Eventually.of_forall fun v => (bendProfile_le_one v).trans h1.ge
      rw [bendSlope, h2.deriv_eq_zero, h1]
      norm_num

/-- The constant profile of the circle. -/
theorem isTurnProfile_const : IsTurnProfile fun _ => (1 / 16 : ℝ) where
  contDiff := contDiff_const
  le _ := le_rfl
  slope y _ := by simp

/-- The disc is cut transversally. -/
theorem isTurnSurface_disc (n : ℕ) : IsTurnSurface discProfile (discIntervals n) where
  profile := isTurnProfile_discProfile
  cut_zero j q _ h1 h2 := by
    change sideIntervals.a j q.2 ≤ q.1 0 at h1
    change q.1 0 ≤ sideIntervals.b j q.2 at h2
    have := isTurnProfile_discProfile.le (q.1 1)
    change Fin 2 at j
    revert h1 h2
    revert j
    simp only [Fin.forall_fin_two]
    simp [sideIntervals, IntSimplex.constPair]
    constructor <;> intro h1 h2 he <;> nlinarith
  cut_one j q _ h1 h2 := by
    change bendIntervals.a j q.2 ≤ q.1 1 at h1
    change q.1 1 ≤ bendIntervals.b j q.2 at h2
    simp only [discProfile]
    fin_cases j <;> simp [bendIntervals, IntSimplex.constPair] at h1 h2
    · exact (div_neg_of_neg_of_pos (bendProfile_neg h2) (by norm_num)).ne
    · rw [bendProfile_of_nonneg h1]
      norm_num

/-- The circle is cut transversally. -/
theorem isTurnSurface_circle (n : ℕ) :
    IsTurnSurface (fun _ => (1 / 16 : ℝ)) (circleIntervals n) where
  profile := isTurnProfile_const
  cut_zero j q _ h1 h2 := by
    change sideIntervals.a j q.2 ≤ q.1 0 at h1
    change q.1 0 ≤ sideIntervals.b j q.2 at h2
    change Fin 2 at j
    revert h1 h2
    revert j
    simp only [Fin.forall_fin_two]
    simp [sideIntervals, IntSimplex.constPair]
    constructor <;> intro h1 h2 he <;> nlinarith
  cut_one _ _ _ _ _ := by norm_num

/-- The circle cut once more is cut transversally. -/
theorem isTurnSurface_cutCircle (n : ℕ) :
    IsTurnSurface (fun _ => (1 / 16 : ℝ)) (cutIntervals n 0) where
  profile := isTurnProfile_const
  cut_zero j q _ h1 h2 := by
    change (middleIntervals 0).a j q.2 ≤ q.1 0 at h1
    change q.1 0 ≤ (middleIntervals 0).b j q.2 at h2
    change Fin 3 at j
    revert h1 h2
    revert j
    simp only [Fin.forall_fin_succ]
    simp [middleIntervals]
    refine ⟨?_, ?_, ?_⟩ <;> intro h1 h2 he <;> nlinarith
  cut_one _ _ _ _ _ := by norm_num

/-- **The disc framed by the plane**, from the empty manifold to the circle. -/
def planeDisc (n : ℕ) := turnObject (isTurnSurface_disc n)

/-- **The circle framed by the plane.** -/
def planeCircle (n : ℕ) := turnObject (isTurnSurface_circle n)

/-- **The circle framed by the plane, cut once more** through its middle. -/
def cutCircle (n : ℕ) := turnObject (isTurnSurface_cutCircle n)

/-! ### The faces -/

/-- The index `(1, 0, …, 0)` as a face of `(1, 1, 0, …, 0)`: the chosen interval of the second
direction. -/
def secondEnd (n : ℕ) (e : Fin 2) :
    ∀ i : Fin (n + 2), Fin (circleLevel n i + 1) →o Fin (discLevel n i + 1) :=
  Fin.cons OrderHom.id (Fin.cons (OrderHom.const _ e) fun _ => OrderHom.id)

/-- The index `(1, 0, …, 0)` as the face of `(2, 0, …, 0)` that leaves out the middle interval. -/
def outerFace (n : ℕ) :
    ∀ i : Fin (n + 2), Fin (circleLevel n i + 1) →o Fin (cutLevel n i + 1) :=
  Fin.cons (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom fun _ => OrderHom.id

/-- The index `(0, 1, 0, …, 0)`. -/
def sideLevel (n : ℕ) : Fin (n + 2) → ℕ := Fin.cons 0 (Fin.cons 1 0)

/-- The index `(0, 1, 0, …, 0)` as a face of `(1, 1, 0, …, 0)`: the chosen interval of the first
direction. -/
def firstEnd (n : ℕ) (e : Fin 2) :
    ∀ i : Fin (n + 2), Fin (sideLevel n i + 1) →o Fin (discLevel n i + 1) :=
  Fin.cons (OrderHom.const _ e) fun _ => OrderHom.id

/-- The intervals of the last face of the disc are those of the circle. -/
theorem discIntervals_secondEnd (n : ℕ) :
    (fun i => (discIntervals n i).reindex (secondEnd n 1 i)) = circleIntervals n := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i
  · rfl
  · change bendIntervals.reindex (OrderHom.const _ (1 : Fin 2)) =
      (IntSimplex.unitFamily 0 0 : IntSimplex 0 0)
    refine IntSimplex.ext ?_ ?_ <;> funext j s <;>
      simp [bendIntervals, IntSimplex.constPair, IntSimplex.unitFamily, IntSimplex.reindex]
  · rfl

/-- Without the middle interval the intervals of the cut circle are those of the circle. -/
theorem cutIntervals_outerFace (n : ℕ) :
    (fun i => (cutIntervals n 0 i).reindex (outerFace n i)) = circleIntervals n := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (middleIntervals 0).reindex (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom =
      sideIntervals
    refine IntSimplex.ext ?_ ?_ <;> funext j s <;> fin_cases j <;>
      simp [sideIntervals, middleIntervals, IntSimplex.constPair, IntSimplex.reindex,
        Fin.succAbove]
  · rfl

/-- **The last face of the disc is the circle.** -/
theorem planeDisc_reindex (n : ℕ) : (planeDisc n).reindex (secondEnd n 1) = planeCircle n := by
  refine Subtype.ext (Prod.ext (discIntervals_secondEnd n) (funext fun β => ?_))
  obtain rfl := Fin.fin_one_eq_zero β
  change (turnObject (isTurnSurface_disc n)).1.2 0 ∩
      {z | z.1.1.2 ∈ boxFamily fun i => (discIntervals n i).reindex (secondEnd n 1 i)} =
    (turnObject (isTurnSurface_circle n)).1.2 0
  ext z
  rw [Set.mem_inter_iff, mem_turnObject, mem_turnObject]
  have hd : ∀ q : (Fin (n + 2) → ℝ) × ExtSimplex 0,
      q ∈ boxFamily (fun i => (discIntervals n i).reindex (secondEnd n 1 i)) →
        discProfile (q.1 1) = 1 / 16 ∧ deriv discProfile (q.1 1) = 0 := fun q hq => by
    have hpos : 0 < q.1 1 := by
      have h := (hq 1).1
      change bendIntervals.a 1 q.2 < q.1 1 at h
      simpa [bendIntervals, IntSimplex.constPair] using h
    have he : discProfile =ᶠ[𝓝 (q.1 1)] fun _ => (1 / 16 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun v hv => by
        simp only [discProfile, bendProfile_of_nonneg (le_of_lt hv)]
    exact ⟨he.eq_of_nhds, by rw [he.deriv_eq]; simp⟩
  constructor
  · rintro ⟨⟨x, u, ⟨hx, -⟩, hu, rfl⟩, hz⟩
    obtain ⟨h1, h2⟩ := hd x.2 hz
    refine ⟨x, u, ⟨by rw [hx, h1], (discIntervals_secondEnd n) ▸ hz⟩, ?_, rfl⟩
    simpa [h2] using hu
  · rintro ⟨x, u, ⟨hx, hbox⟩, hu, rfl⟩
    have hz : x.2 ∈ boxFamily fun i => (discIntervals n i).reindex (secondEnd n 1 i) :=
      (discIntervals_secondEnd n).symm ▸ hbox
    obtain ⟨h1, h2⟩ := hd x.2 hz
    refine ⟨⟨x, u, ⟨by rw [hx, h1],
      boxFamily_reindex_subset (discIntervals n) (secondEnd n 1) hz⟩, ?_, rfl⟩, hz⟩
    simpa [h2] using hu

/-- **Without its middle interval the cut circle is the circle.** -/
theorem cutCircle_reindex (n : ℕ) : (cutCircle n).reindex (outerFace n) = planeCircle n := by
  refine Subtype.ext (Prod.ext (cutIntervals_outerFace n) (funext fun β => ?_))
  obtain rfl := Fin.fin_one_eq_zero β
  change (turnObject (isTurnSurface_cutCircle n)).1.2 0 ∩
      {z | z.1.1.2 ∈ boxFamily fun i => (cutIntervals n 0 i).reindex (outerFace n i)} =
    (turnObject (isTurnSurface_circle n)).1.2 0
  ext z
  rw [Set.mem_inter_iff, mem_turnObject, mem_turnObject]
  constructor
  · rintro ⟨⟨x, u, ⟨hx, -⟩, hu, rfl⟩, hz⟩
    exact ⟨x, u, ⟨hx, (cutIntervals_outerFace n) ▸ hz⟩, hu, rfl⟩
  · rintro ⟨x, u, ⟨hx, hbox⟩, hu, rfl⟩
    have hz : x.2 ∈ boxFamily fun i => (cutIntervals n 0 i).reindex (outerFace n i) :=
      (cutIntervals_outerFace n).symm ▸ hbox
    exact ⟨⟨x, u, ⟨hx, boxFamily_reindex_subset _ (outerFace n) hz⟩, hu, rfl⟩, hz⟩

/-- Over the first interval of the second direction the disc is empty. -/
theorem planeDisc_secondEnd_zero (n : ℕ) :
    ((planeDisc n).reindex (secondEnd n 0)).1.2 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro z ⟨hz, hbox⟩
  obtain ⟨x, u, ⟨hx, -⟩, -, rfl⟩ := (mem_turnObject (isTurnSurface_disc n) z).1 hz
  have h := (hbox 1).2
  change x.2.1 1 < bendIntervals.b 0 x.2.2 at h
  simp [bendIntervals, IntSimplex.constPair] at h
  simp only [discProfile] at hx
  nlinarith [bendProfile_neg h.le, sq_nonneg (x.1 0), sq_nonneg (x.2.1 0)]

/-- Over both intervals of the first direction the disc is empty. -/
theorem planeDisc_firstEnd (n : ℕ) (e : Fin 2) :
    ((planeDisc n).reindex (firstEnd n e)).1.2 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro z ⟨hz, hbox⟩
  obtain ⟨x, u, ⟨hx, -⟩, -, rfl⟩ := (mem_turnObject (isTurnSurface_disc n) z).1 hz
  have h : sideIntervals.a e x.2.2 < x.2.1 0 ∧ x.2.1 0 < sideIntervals.b e x.2.2 := hbox 0
  have := isTurnProfile_discProfile.le (x.2.1 1)
  fin_cases e <;> simp [sideIntervals, IntSimplex.constPair] at h <;> nlinarith

end CobordismGeneral.Rotation

end
