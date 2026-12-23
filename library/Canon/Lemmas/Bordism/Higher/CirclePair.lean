import Canon.Lemmas.Bordism.Higher.CircleFraming
import Canon.Lemmas.Bordism.Higher.MovingCircle
import Canon.Lemmas.Manifold.FramingSum
import Canon.Lemmas.Manifold.TangentFramingContinuous
import Canon.Manifold.FramedMappingClassGroup

/-!
# Circles in the plane and their framed diffeomorphisms

The circle of radius `1/8` about a point of the line at height `1/2` in `ℝ² × ℝ` is an embedded
copy of the unit circle, whose framing by the rotation velocity, rescaled, is that of a moving
circle.  Two copies of the unit circle have the framed diffeomorphism that swaps them, which is
not isotopic to the identity; two small circles whose centres turn by a half turn about each
other are exchanged.  The unit circle has the half rotation, with a homotopy of rescaled
framings.

## Main definitions

* `HigherBord.circleAt a b`: the embedding of the unit circle about `(a, b)`.
* `HigherBord.circleWeightFraming w`: the rescaled framing of the unit circle.
* `HigherBord.CirclePair`, `HigherBord.circlePairSwap`: two circles and their exchange.
* `HigherBord.circlePairMap g h t`: two circles about opposite points moving with time.
* `HigherBord.circleRot t`: the rotation of the unit circle by `π t`.
-/

open scoped ContDiff Manifold Simplicial
open CategoryTheory Opposite Bundle

noncomputable section

namespace HigherBord

/-- The unit circle charted over the half-line. -/
abbrev UnitCircle : Type := Manifold.OverHalfSpace 1 Circle

/-- Two copies of the unit circle. -/
abbrev CirclePair : Type := UnitCircle ⊕ UnitCircle

/-- The inclusion of `ℝ × ℝ` into `ℝ² × ℝ` with second coordinate zero. -/
def planeIncl : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
  ((ContinuousLinearMap.pi fun i : Fin 2 =>
      Fin.cases (motive := fun _ => (Fin 1 → ℝ) →L[ℝ] ℝ) (ContinuousLinearMap.proj 0)
        (fun _ => 0) i).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).prod
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))

/-- The inclusion of the plane in coordinates. -/
theorem planeIncl_apply (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : planeIncl u = (![u.1 0, 0], u.2) := by
  refine Prod.ext (funext fun i => ?_) rfl
  match i with
  | 0 => rfl
  | 1 => rfl

/-- The inclusion of the plane is injective. -/
theorem injective_planeIncl : Function.Injective planeIncl := fun u v h => by
  rw [planeIncl_apply, planeIncl_apply] at h
  refine Prod.ext (funext fun i => ?_) (congrArg Prod.snd h :)
  rw [Fin.fin_one_eq_zero i]
  exact congrFun (congrArg Prod.fst h) 0

/-- The embedding of the unit circle as the circle of radius `1/8` about `(a, b)`. -/
def circleAt (a b : ℝ) (y : UnitCircle) : (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
  (![a, b], 0) + planeIncl (circleEmbedding y)

/-- The point of a unit circle, relative to the centre, in the circle of radius `1/8`. -/
def circleRel (y : UnitCircle) : ℝ × ℝ :=
  ((circleEmbedding y).1 0, (circleEmbedding y).2 0 - 1 / 2)

/-- The coordinates of the embedded circle. -/
theorem circleAt_apply (a b : ℝ) (y : UnitCircle) :
    circleAt a b y = (![a + (circleEmbedding y).1 0, b], (circleEmbedding y).2) := by
  rw [circleAt, planeIncl_apply]
  refine Prod.ext (funext fun i => ?_) (zero_add _)
  match i with
  | 0 => rfl
  | 1 => exact add_zero b

/-- The position relative to the centre has length `1/8`. -/
theorem circleRel_sq (y : UnitCircle) :
    (circleRel y).1 ^ 2 + (circleRel y).2 ^ 2 = 1 / 64 :=
  circleEmbedding_mem y

/-- The first coordinate relative to the centre is at most `1/8` in absolute value. -/
theorem abs_circleRel_fst_le (y : UnitCircle) : |(circleRel y).1| ≤ 1 / 8 := by
  have h := circleRel_sq y
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (circleRel y).2]

/-- The embedded circle is injective. -/
theorem injective_circleAt (a b : ℝ) : Function.Injective (circleAt a b) := fun _ _ h =>
  injective_circleEmbedding (injective_planeIncl (add_left_cancel h))

/-- The embedded circle is smooth. -/
theorem contMDiff_circleAt (a b : ℝ) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) ∞ (circleAt a b) :=
  (contDiff_const.add planeIncl.contDiff).contMDiff.comp contMDiff_circleEmbedding

/-- The differential of the embedded circle is that of the circle of radius `1/8`, in the
plane. -/
theorem mfderiv_circleAt (a b : ℝ) (y : UnitCircle) (v : TangentSpace (𝓡∂ 1) y) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circleAt a b) y v =
      planeIncl (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y v) := by
  let T : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ) × (Fin 1 → ℝ) := fun w =>
    (![a, b], 0) + planeIncl w
  have hT : HasFDerivAt T planeIncl (circleEmbedding y) := planeIncl.hasFDerivAt.const_add _
  have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (T ∘ circleEmbedding) y =
      (mfderiv 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) T
        (circleEmbedding y)).comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y) :=
    mfderiv_comp y hT.differentiableAt.mdifferentiableAt
      (contMDiff_circleEmbedding.mdifferentiableAt (by simp))
  change mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (T ∘ circleEmbedding) y v = _
  rw [h1, mfderiv_eq_fderiv, hT.fderiv]
  rfl

/-- The differential of the embedded circle is injective. -/
theorem injective_mfderiv_circleAt (a b : ℝ) (y : UnitCircle) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circleAt a b) y) :=
  fun v v' h => by
    rw [mfderiv_circleAt, mfderiv_circleAt] at h
    exact injective_mfderiv_circleEmbedding y (injective_planeIncl h)

variable (w : CircleWeight)

/-- The framing of the unit circle by the rotation velocity divided by the weight at the
point. -/
def circleWeightFraming (y : UnitCircle) :
    EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) y :=
  (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (w.toFun (circleRel y))⁻¹
    (inv_ne_zero (w.ne_zero _))).trans (circleTangentFraming y)

/-- With the weight one the framing is by the rotation velocity. -/
theorem circleWeightFraming_one (y : UnitCircle) :
    circleWeightFraming CircleWeight.one y = circleTangentFraming y := by
  ext v
  simp [circleWeightFraming, CircleWeight.one]

/-- The rescaled framing of the unit circle is a framing. -/
theorem isTangentFraming_circleWeightFraming :
    Manifold.IsTangentFraming (circleWeightFraming w) := by
  refine Manifold.IsTangentFraming.of_continuous ?_
  have hc : Continuous fun y : UnitCircle => (w.toFun (circleRel y))⁻¹ := by
    refine (w.continuous.comp ?_).inv₀ fun _ => w.ne_zero _
    have := contMDiff_circleEmbedding.continuous
    exact ((continuous_apply 0).comp (continuous_fst.comp this)).prodMk
      (((continuous_apply 0).comp (continuous_snd.comp this)).sub continuous_const)
  exact continuous_circleTangentFraming.comp
    (continuous_fst.prodMk ((hc.comp continuous_fst).smul continuous_snd))

/-- The embedded circle and the rescaled framing give triples of the circle about the same
centre: at any time, with the tangent vector that the framing makes of `v`, and `v`. -/
theorem circleTriple_circleAt (a b : ℝ) (y : UnitCircle) (v : EuclideanSpace ℝ (Fin 1))
    {l : ℕ} (s : ExtSimplex l) :
    CircleTriple w a b
      (((Total.toInf ((circleAt a b y).1, (circleAt a b y).2, s),
        (extendZero 2 (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circleAt a b) y
            (circleWeightFraming w y v)).1,
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circleAt a b) y
            (circleWeightFraming w y v)).2)),
        (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))))) := by
  rw [mfderiv_circleAt]
  have hw := w.ne_zero (circleRel y)
  have hd : mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y
      (circleWeightFraming w y v) =
      (fun _ => -((w.toFun (circleRel y))⁻¹ * v 0 * (circleRel y).2),
        fun _ => (w.toFun (circleRel y))⁻¹ * v 0 * (circleRel y).1) := by
    have h := mfderiv_circleEmbedding_circleTangentFraming y
      ((w.toFun (circleRel y))⁻¹ • v)
    refine h.trans (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_))
    · simp [circleRel, circleEmbedding, circleScale]
      ring
    · simp [circleRel, circleEmbedding, circleScale]
      ring
  rw [hd, planeIncl_apply, circleAt_apply]
  have hr := circleRel_sq y
  refine ⟨?_, ?_, fun i hi => dif_neg (by omega), ?_, fun i hi => ?_, ?_⟩
  · simpa [Total.toInf, extendZero, circleRel] using hr
  · simp [Total.toInf, extendZero]
  · simp [Total.toInf, extendZero, circleRel]
    ring
  · show extendZero 2 _ i = 0
    unfold extendZero
    split
    · next hi' =>
      obtain rfl : i = 1 := by omega
      rfl
    · rfl
  · simp [Total.toInf, extendZero]
    have hw' : w.toFun ((circleEmbedding y).1 0, (circleEmbedding y).2 0 - 2⁻¹) ≠ 0 := w.ne_zero _
    have hr' : (circleEmbedding y).1 0 ^ 2 + ((circleEmbedding y).2 0 - 2⁻¹) ^ 2 = 1 / 64 := by
      simpa [circleRel] using hr
    simp only [circleRel, one_div]
    generalize (circleEmbedding y).1 0 = p at hw' hr' ⊢
    generalize (circleEmbedding y).2 0 - 2⁻¹ = q at hw' hr' ⊢
    linear_combination (-64 * (p ^ 2 + q ^ 2) * v 0) * mul_inv_cancel₀ hw' - 64 * v 0 * hr'

/-- The points of a circle about `(a, b)` are the points of the embedded unit circle. -/
theorem exists_circleAt_eq {a b : ℝ} {p : ℕ → ℝ} {t : ℝ}
    (h : (p 0 - a) ^ 2 + (t - 1 / 2) ^ 2 = 1 / 64) (hb : p 1 = b) (hp : ∀ i, 2 ≤ i → p i = 0) :
    ∃ y : UnitCircle, extendZero 2 (circleAt a b y).1 = p ∧ (circleAt a b y).2 0 = t := by
  have hx : (((fun _ => p 0 - a), (fun _ => t), ExtSimplex.vertex 0) : Total 1 1 0) ∈ circleSet := h
  rw [← range_circleEmbedding] at hx
  obtain ⟨y, hy⟩ := hx
  have h1 : (circleEmbedding y).1 0 = p 0 - a := congrFun (congrArg Prod.fst hy) 0
  have h2 : (circleEmbedding y).2 0 = t := congrFun (congrArg (fun z => z.2.1) hy) 0
  refine ⟨y, funext fun i => ?_, ?_⟩
  · rw [circleAt_apply]
    match i with
    | 0 => simp [extendZero, h1]
    | 1 => simp [extendZero, hb]
    | i + 2 => exact (dif_neg (by omega)).trans (hp (i + 2) (by omega)).symm
  · rw [circleAt_apply]
    exact h2

/-! ### Pairs of circles -/

/-- The sign of a component: `1` on the first circle, `-1` on the second. -/
def circlePairSign : CirclePair → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- The point of the unit circle under a point of either component. -/
def circlePairPoint : CirclePair → UnitCircle := Sum.elim id id

/-- The framing of two circles by the rescaled rotation velocities. -/
def circlePairFraming : (x : CirclePair) → EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] TangentSpace (𝓡∂ 1) x
  | .inl y => circleWeightFraming w y
  | .inr y => circleWeightFraming w y

/-- The framing of two circles is a framing. -/
theorem isTangentFraming_circlePairFraming :
    Manifold.IsTangentFraming (circlePairFraming w) := by
  have h : circlePairFraming w =
      Manifold.sumFraming (circleWeightFraming w) (circleWeightFraming w) := by
    funext x
    cases x <;> rfl
  rw [h]
  exact Manifold.isTangentFraming_sumFraming (isTangentFraming_circleWeightFraming w)
    (isTangentFraming_circleWeightFraming w)

/-- Two circles about the opposite points `(g t, h t)` and `(-g t, -h t)`. -/
def circlePairMap (g h : ℝ → ℝ) (t : ℝ) (x : CirclePair) : (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
  circleAt (circlePairSign x * g t) (circlePairSign x * h t) (circlePairPoint x)

/-- Two moving circles depend smoothly on time and point together. -/
theorem contMDiff_circlePairMap {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) ∞
      (fun q : ℝ × CirclePair => circlePairMap g h q.1 q.2) := by
  have hs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ circlePairSign :=
    contMDiff_const.sumElim contMDiff_const
  have hp : ContMDiff (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞
      (circleEmbedding ∘ circlePairPoint) :=
    contMDiff_circleEmbedding.comp (contMDiff_id.sumElim contMDiff_id)
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) =>
      ((![q.2.1 * g q.1, q.2.1 * h q.1], 0) + planeIncl q.2.2 :
        (Fin 2 → ℝ) × (Fin 1 → ℝ)) := by
    refine (ContDiff.prodMk ?_ contDiff_const).add
      (planeIncl.contDiff.comp (contDiff_snd.comp contDiff_snd))
    rw [contDiff_pi]
    intro i
    match i with
    | 0 => exact (contDiff_fst.comp contDiff_snd).mul (hg.comp contDiff_fst)
    | 1 => exact (contDiff_fst.comp contDiff_snd).mul (hh.comp contDiff_fst)
  exact hF.contMDiff.comp (contMDiff_fst.prodMk_space
    ((hs.comp contMDiff_snd).prodMk_space (hp.comp contMDiff_snd)))

/-- The differential of two moving circles at a point of the first. -/
theorem mfderiv_circlePairMap_inl (g h : ℝ → ℝ) (t : ℝ) (y : UnitCircle)
    (hd : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circlePairMap g h t)
      (Sum.inl y)) (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circlePairMap g h t) (Sum.inl y) v =
      mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circleAt (1 * g t) (1 * h t)) y v := by
  have h1 := mfderiv_comp y hd
    (ContMDiff.inl.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)
  rw [mfderiv_sumInl (p := (Sum.inl y : CirclePair))] at h1
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin 2 → ℝ) × (Fin 1 → ℝ) => L v)
    h1).symm

/-- The differential of two moving circles at a point of the second. -/
theorem mfderiv_circlePairMap_inr (g h : ℝ → ℝ) (t : ℝ) (y : UnitCircle)
    (hd : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circlePairMap g h t)
      (Sum.inr y)) (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circlePairMap g h t) (Sum.inr y) v =
      mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circleAt (-1 * g t) (-1 * h t)) y v := by
  have h1 := mfderiv_comp y hd
    (ContMDiff.inr.mdifferentiableAt (n := (1 : ℕ∞ω)) one_ne_zero)
  rw [mfderiv_sumInr] at h1
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin 2 → ℝ) × (Fin 1 → ℝ) => L v)
    h1).symm

/-- The differential of two moving circles at any point, in terms of one circle. -/
theorem mfderiv_circlePairMap {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (t : ℝ)
    (x : CirclePair) (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circlePairMap g h t) x v =
      mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ))
        (circleAt (circlePairSign x * g t) (circlePairSign x * h t)) (circlePairPoint x) v := by
  have hd : ∀ x, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ))
      (circlePairMap g h t) x :=
    fun x => (((contMDiff_circlePairMap hg hh).comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp) :)
  match x with
  | .inl y => exact mfderiv_circlePairMap_inl g h t y (hd _) v
  | .inr y => exact mfderiv_circlePairMap_inr g h t y (hd _) v

/-- The differentials of two moving circles are injective. -/
theorem injective_mfderiv_circlePairMap {g h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) (x : CirclePair) :
    Function.Injective
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 1 → ℝ)) (circlePairMap g h t) x) :=
  fun v v' e => injective_mfderiv_circleAt _ _ _ (((mfderiv_circlePairMap hg hh t x v).symm.trans
    e).trans (mfderiv_circlePairMap hg hh t x v'))

/-- The exchange of the two circles, with the constant homotopy of framings. -/
def circlePairSwap : Manifold.FramedDiffeo (isTangentFraming_circlePairFraming w) where
  toHomeomorph := Homeomorph.sumComm UnitCircle UnitCircle
  homotopy := ContinuousMap.const _ 1
  smooth := ContMDiff.swap
  smooth_symm := ContMDiff.swap
  homotopy_zero x v := by
    change mfderiv (𝓡∂ 1) (𝓡∂ 1) (@Sum.swap UnitCircle UnitCircle) x
      (circlePairFraming w x v) = circlePairFraming w x.swap v
    rw [mfderiv_sumSwap]
    cases x <;> rfl
  homotopy_one _ := rfl

/-- A framed diffeomorphism of two circles sends two points of one component into one
component. -/
theorem circlePairSign_apply_eq_of_eq (φ : Manifold.FramedDiffeo
    (isTangentFraming_circlePairFraming w))
    {x y : CirclePair} (h : circlePairSign x = circlePairSign y) :
    circlePairSign (φ.toHomeomorph x) = circlePairSign (φ.toHomeomorph y) := by
  have hconn : PreconnectedSpace UnitCircle :=
    ⟨((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.surjective.range_eq ▸
      isPreconnected_range (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).continuous)⟩
  have hc : Continuous fun z => Sum.elim (fun _ => true) (fun _ => false) (φ.toHomeomorph z) :=
    (Continuous.sumElim continuous_const continuous_const).comp φ.toHomeomorph.continuous
  have key : ∀ a b : CirclePair, Sum.elim (fun _ => true) (fun _ => false) a =
      Sum.elim (fun _ => true) (fun _ => false) b → circlePairSign a = circlePairSign b := by
    intro a b
    cases a <;> cases b <;> simp [circlePairSign]
  refine key _ _ ?_
  match x, y, h with
  | .inl p, .inl q, _ => exact hconn.constant (hc.comp continuous_inl) (x := p) (y := q)
  | .inr p, .inr q, _ => exact hconn.constant (hc.comp continuous_inr) (x := p) (y := q)
  | .inl _, .inr _, h => norm_num [circlePairSign] at h
  | .inr _, .inl _, h => norm_num [circlePairSign] at h

/-- Isotopic framed diffeomorphisms of two circles send a point into the same component. -/
theorem circlePairSign_eq_of_mk_eq {φ ψ : Manifold.FramedDiffeo
    (isTangentFraming_circlePairFraming w)}
    (h : (QuotientGroup.mk φ : Manifold.FramedMCG (isTangentFraming_circlePairFraming w)) =
        QuotientGroup.mk ψ)
    (x : CirclePair) :
    circlePairSign (φ.toHomeomorph x) = circlePairSign (ψ.toHomeomorph x) := by
  obtain ⟨Φ, hs, -, h0, h1⟩ := QuotientGroup.eq.1 h
  let s : ℝ → Bool := fun t =>
    Sum.elim (fun _ => true) (fun _ => false) ((Φ t).toHomeomorph x)
  have hcont : Continuous s :=
    (Continuous.sumElim continuous_const continuous_const).comp
      (hs.continuous.comp (continuous_id.prodMk continuous_const))
  have hc : s 0 = s 1 := PreconnectedSpace.constant inferInstance hcont
  simp only [s, h0, h1] at hc
  have key : ∀ z : CirclePair, circlePairSign z = circlePairSign x ↔
      Sum.elim (fun _ => true) (fun _ => false) z =
        Sum.elim (fun _ => true) (fun _ => false) x := by
    intro z
    cases z <;> cases x <;> norm_num [circlePairSign]
  have hone : (1 : Manifold.FramedDiffeo (isTangentFraming_circlePairFraming w)).toHomeomorph x =
      x := rfl
  rw [hone] at hc
  have h2 : circlePairSign ((φ⁻¹ * ψ).toHomeomorph x) = circlePairSign x := (key _).2 hc
  revert h2
  generalize hy : (φ⁻¹ * ψ).toHomeomorph x = y
  intro h2
  have hψ : φ.toHomeomorph y = ψ.toHomeomorph x := by
    rw [← hy]
    exact φ.toHomeomorph.apply_symm_apply _
  rw [← hψ]
  exact circlePairSign_apply_eq_of_eq w φ h2.symm

/-! ### Rotations -/

/-- The rotation of the unit circle by the angle `π t`. -/
def circleRot (t : ℝ) (y : UnitCircle) : UnitCircle :=
  Manifold.OverHalfSpace.diffeomorph 1 Circle ∞
    (Circle.exp (Real.pi * t) * (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y)

/-- Rotations depend smoothly on angle and point together. -/
theorem contMDiff_circleRot :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓡∂ 1) ∞ (fun q : ℝ × UnitCircle => circleRot q.1 q.2) :=
  (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).contMDiff.comp
    ((contMDiff_circleExp.comp
      ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst)).mul
      ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.contMDiff.comp contMDiff_snd))

/-- The rotation by the angle zero is the identity. -/
theorem circleRot_zero (y : UnitCircle) : circleRot 0 y = y := by
  rw [circleRot, mul_zero, Circle.exp_zero, one_mul]
  exact (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).apply_symm_apply y

/-- Rotations compose by adding angles. -/
theorem circleRot_circleRot (s t : ℝ) (y : UnitCircle) :
    circleRot s (circleRot t y) = circleRot (s + t) y := by
  rw [circleRot, circleRot, circleRot, Diffeomorph.symm_apply_apply, ← mul_assoc,
    ← Circle.exp_add, ← mul_add]

/-- A rotation keeps the framing by the rotation velocity. -/
theorem mfderiv_circleRot_circleTangentFraming (t : ℝ) (y : UnitCircle)
    (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (circleRot t) y (circleTangentFraming y v) =
      circleTangentFraming (circleRot t y) v := by
  refine injective_mfderiv_circleEmbedding (circleRot t y) ?_
  have hr : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (circleRot t) y :=
    ((contMDiff_circleRot.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp) :)
  let e : ℂ := (Circle.exp (Real.pi * t) : ℂ)
  let m : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ e
  let c : UnitCircle → ℂ := fun z =>
    (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm z : Circle) : ℂ)
  have hc : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℂ) c y :=
    ((Manifold.contMDiff_circle_coe (n := ∞)).comp
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.contMDiff).mdifferentiableAt (by simp)
  have hfun : circleEmbedding ∘ circleRot t = (circleScale ∘ m) ∘ c := funext fun z => by
    show circleScale ((((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm
      (circleRot t z)) : Circle) : ℂ) = circleScale (e * c z)
    rw [circleRot, Diffeomorph.symm_apply_apply]
    rfl
  have hL : HasFDerivAt (circleScale ∘ m) (circleScaleLinear.comp m) (c y) :=
    (hasFDerivAt_circleScale _).comp (c y) m.hasFDerivAt
  have h1 := mfderiv_comp y
    (contMDiff_circleEmbedding.mdifferentiableAt (x := circleRot t y) (by simp)) hr
  rw [hfun, mfderiv_comp y hL.differentiableAt.mdifferentiableAt hc, mfderiv_eq_fderiv,
    hL.fderiv] at h1
  refine ((congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
    L (circleTangentFraming y v)) h1).symm).trans ?_
  show circleScaleLinear (m (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) c y (circleTangentFraming y v))) = _
  have h2 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) c y (circleTangentFraming y v) =
      v 0 • (Complex.I * c y) := by
    have h3 := mfderiv_comp y ((Manifold.contMDiff_circle_coe (n := ∞)).mdifferentiableAt
      (x := (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y) (by simp))
      ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.contMDiff.mdifferentiableAt
        (x := y) (by simp))
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ => L (circleTangentFraming y v))
      h3).trans ?_
    show mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) _
      (mfderiv (𝓡∂ 1) (𝓡 1) (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y
        (circleTangentFraming y v)) = _
    rw [mfderiv_symm_circleTangentFraming, map_smul, Surface.mfderiv_coe_circleTangent]
    rfl
  rw [h2, mfderiv_circleEmbedding_circleTangentFraming, circleScaleLinear_apply]
  have h4 : (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm (circleRot t y) : Circle) : ℂ) =
      e * c y := by
    rw [circleRot, Diffeomorph.symm_apply_apply]
    rfl
  rw [h4]
  refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
  · simp [m]
    ring
  · simp [m]
    ring

end HigherBord
