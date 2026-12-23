import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleModel

/-!
# Models of moving saddles

Intervals, critical values and frames of moving saddles, constant on each member, give fold models
and so families with one saddle.  Over intervals with the slots of a saddle the parabola with given
top which leaves the box at the nearest interval of the first time gives such a model.

## Main definitions

* `CobordismLow.Sites.parabola`: the parabola with given top over moving intervals.
* `CobordismLow.Sites.SaddleModel`: intervals, critical values and frames of moving saddles.

## Main results

* `CobordismLow.Sites.isSaddleGrid_parabola`: the parabola is the critical value of a saddle.
* `CobordismLow.Sites.SaddleModel.isSaddleAt_labelled`: a model gives families with one saddle.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Local (unitIndex vertexMap)
open CobordismLow.Opens (fieldBord)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismLow.Sites

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {k : Fin 2 → ℕ}
  {θ : ∀ i, Fin (k i + 1) →o Fin 2} {m : ℕ}

/-! ### Parabolas -/

/-- The distance from moving times to the intervals of the first direction, when outside. -/
def intervalDist (D : MovingGrid P k) (c : C(P, ℝ)) : C(P, ℝ) :=
  ⟨fun p ↦ Finset.univ.inf' Finset.univ_nonempty fun j ↦ max (D.lo 0 j p - c p) (c p - D.hi 0 j p),
    Continuous.finset_inf'_apply _ fun j _ ↦ ((D.lo 0 j).continuous.sub c.continuous).max
      (c.continuous.sub (D.hi 0 j).continuous)⟩

/-- The parabola with top `(c, v)` reaching the bottom of the box at the nearest interval of the
first time. -/
def parabola (D : MovingGrid P k) (c v : C(P, ℝ)) (q : ℝ × P) : ℝ :=
  v q.2 - (v q.2 - D.lo 1 0 q.2) / intervalDist D c q.2 ^ 2 * (q.1 - c q.2) ^ 2

/-- The parabola at its top. -/
theorem parabola_centre (D : MovingGrid P k) (c v : C(P, ℝ)) (p : P) :
    parabola D c v (c p, p) = v p := by simp [parabola]

/-- Parabolas with the same data at two parameters are equal there. -/
theorem parabola_congr {D : MovingGrid P k} {D' : MovingGrid Q k} {c v : C(P, ℝ)}
    {c' v' : C(Q, ℝ)} {p : P} {q : Q} (hlo : ∀ r j, D'.lo r j q = D.lo r j p)
    (hhi : ∀ r j, D'.hi r j q = D.hi r j p) (hc : c' q = c p) (hv : v' q = v p) (X : ℝ) :
    parabola D' c' v' (X, q) = parabola D c v (X, p) := by
  simp only [parabola, intervalDist, ContinuousMap.coe_mk, hlo, hhi, hc, hv]

/-- The derivative of a parabola. -/
theorem deriv_parabola (D : MovingGrid P k) (c v : C(P, ℝ)) (p : P) :
    deriv (fun X ↦ parabola D c v (X, p)) =
      fun X ↦ -(2 * ((v p - D.lo 1 0 p) / intervalDist D c p ^ 2)) * (X - c p) :=
  funext fun X ↦ ((((hasDerivAt_id' X).sub_const (c p)).pow 2).const_mul
    ((v p - D.lo 1 0 p) / intervalDist D c p ^ 2) |>.const_sub (v p) |>.congr_deriv
      (by ring)).deriv

variable {D : MovingGrid P k} {c v : C(P, ℝ)} (hs : HasSlots D θ fun p ↦ ![c p, v p])
include hs

/-- The distance is positive. -/
theorem intervalDist_pos (p : P) : 0 < intervalDist D c p := by
  refine (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ lt_max_iff.2 ?_
  have := hs p 0 j
  split_ifs at this
  · exact .inl (sub_pos.2 this)
  · exact .inr (sub_pos.2 this)

/-- A time with slots from zero is above the bottom of the box. -/
theorem bottom_lt_value (hθ : θ 1 0 = 0) (p : P) : D.lo 1 0 p < v p := by
  have := hs p 1 0
  rw [hθ, if_neg (by decide)] at this
  exact (D.lo_lt_hi 1 0 p).trans this

/-- A parabola gives intervals around a moving saddle. -/
theorem isSaddleGrid_parabola (hθ : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1) :
    IsSaddleGrid D (parabola D c v) c θ where
  smooth := IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.1 - z.2.2.2 * (z.1 - z.2.2.1) ^ 2) (by fun_prop)
    (φ := fun p ↦ (v p, c p, (v p - D.lo 1 0 p) / intervalDist D c p ^ 2))
    (v.continuous.prodMk (c.continuous.prodMk
      ((v.continuous.sub (D.lo 1 0).continuous).div ((intervalDist D c).continuous.pow 2)
        fun p ↦ pow_ne_zero 2 (intervalDist_pos hs p).ne'))) univ
  concave p x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_parabola]
    simp only [deriv_const_mul_field, deriv_sub_const, deriv_id'', mul_one]
    have := div_pos (sub_pos.2 (bottom_lt_value hs (hθ 1).1 p))
      (pow_pos (intervalDist_pos hs p) 2)
    linarith
  deriv_centre p := by simp [deriv_parabola]
  slots := by simpa only [parabola_centre] using hs
  ends := hθ
  le p j X hX := by
    have hd := intervalDist_pos hs p
    have hle : intervalDist D c p ≤ |X - c p| :=
      (Finset.inf'_le _ (Finset.mem_univ j)).trans (max_le
        ((sub_le_sub_right hX.1 _).trans (le_abs_self _))
        ((sub_le_sub_left hX.2 _).trans ((neg_sub X (c p)).symm.le.trans (neg_le_abs _))))
    have hκ := sub_nonneg.2 (bottom_lt_value hs (hθ 1).1 p).le
    have hsq : intervalDist D c p ^ 2 ≤ (X - c p) ^ 2 := by
      rw [← sq_abs (X - c p)]
      exact pow_le_pow_left₀ hd.le hle 2
    have key : v p - D.lo 1 0 p ≤
        (v p - D.lo 1 0 p) / intervalDist D c p ^ 2 * (X - c p) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd 2)]
      exact mul_le_mul_of_nonneg_left hsq hκ
    show v p - _ ≤ D.lo 1 0 p
    linarith

omit hs

/-! ### Models -/

/-- Intervals, critical values, critical times and frames of moving saddles, the frames constant
on each member and positively oriented. -/
structure SaddleModel (P : Type) [TopologicalSpace P] {k : Fin 2 → ℕ}
    (θ : ∀ i, Fin (k i + 1) →o Fin 2) where
  /-- The intervals. -/
  grid : MovingGrid P k
  /-- The critical values along the fold. -/
  profile : ℝ × P → ℝ
  /-- The critical point of the profile. -/
  centre : C(P, ℝ)
  /-- The frames. -/
  frame : C(P, Fin 2 → Fin 2 → ℝ)
  /-- The intervals surround the saddle. -/
  isSaddleGrid : IsSaddleGrid grid profile centre θ
  /-- The frames are positively oriented. -/
  det_pos : ∀ p, 0 < frameDet (frame p)

namespace SaddleModel

variable (S : SaddleModel P θ)

/-- The critical value. -/
def value : C(P, ℝ) :=
  ⟨fun p ↦ S.profile (S.centre p, p),
    (continuousOn_univ.1 S.isSaddleGrid.smooth.continuousOn).comp
      (S.centre.continuous.prodMk continuous_id)⟩

/-- The slots of the critical times. -/
theorem hasSlots : HasSlots S.grid θ fun p ↦ ![S.centre p, S.value p] :=
  S.isSaddleGrid.slots

/-- A model read along a map of parameters. -/
def comap (φ : C(Q, P)) : SaddleModel Q θ where
  grid := S.grid.comap φ
  profile q := S.profile (q.1, φ q.2)
  centre := S.centre.comp φ
  frame := S.frame.comp φ
  isSaddleGrid :=
    { smooth := (S.isSaddleGrid.smooth.pullback φ.continuous).mono fun _ _ ↦ trivial
      concave := fun q ↦ S.isSaddleGrid.concave (φ q)
      deriv_centre := fun q ↦ S.isSaddleGrid.deriv_centre (φ q)
      slots := fun q ↦ S.isSaddleGrid.slots (φ q)
      ends := S.isSaddleGrid.ends
      le := fun q ↦ S.isSaddleGrid.le (φ q) }
  det_pos q := S.det_pos (φ q)

/-- The model with the parabola. -/
def parabolic (D : MovingGrid P k) (c v : C(P, ℝ)) (F : C(P, Fin 2 → Fin 2 → ℝ))
    (hs : HasSlots D θ fun p ↦ ![c p, v p]) (hθ : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1)
    (hF : ∀ p, 0 < frameDet (F p)) : SaddleModel P θ where
  grid := D
  profile := parabola D c v
  centre := c
  frame := F
  isSaddleGrid := isSaddleGrid_parabola hs hθ
  det_pos := hF

/-- The fold model of a saddle model. -/
theorem isFoldModel (β : Fin m) :
    IsFoldModel S.grid S.profile 1 (fun q ↦ S.frame q.2) (some β) :=
  S.isSaddleGrid.isFoldModel (S.frame.continuous.comp continuous_snd).continuousOn
    (fun q _ ↦ linearIndependent_of_frameDet (S.det_pos q.2).ne') β

/-- The labels: the first coordinates of the frames. -/
def tag (q : (Fin 2 → ℝ) × P) : ℝ × ℝ := (S.frame q.2 0 0, S.frame q.2 1 0)

/-- The labels are continuous. -/
theorem continuous_tag : Continuous S.tag := by
  unfold tag
  fun_prop

variable [T2Space P] [T2Space Q] (β : Fin m) {a b : SimplexCategory}

/-- The labelled families of a model. -/
def labelled (g : C(Canon.TopologicalSimplex a.len, P)) :
    StructuredFamily (fieldStructure labelType) m k a :=
  (S.isFoldModel β).labelled (tag := S.tag) S.continuous_tag.continuousOn g

/-- They are families of saddles of the slots of the model. -/
theorem isSaddleAt_labelled (g : C(Canon.TopologicalSimplex a.len, P)) :
    IsSaddleAt β θ (S.labelled β g) :=
  S.isSaddleGrid.isSaddleAt (F := fun q ↦ S.frame q.2) (tag := S.tag)
    (S.frame.continuous.comp continuous_snd).continuousOn
    (fun q _ ↦ linearIndependent_of_frameDet (S.det_pos q.2).ne') β
    S.continuous_tag.continuousOn g
    fun p ↦ isConeLabel_slope (S.isSaddleGrid.concave p _) (S.det_pos p).ne'

/-- They are natural in the simplices. -/
theorem labelled_comp_map (g : C(Canon.TopologicalSimplex a.len, P)) (f : b ⟶ a) :
    S.labelled β (g.comp (Canon.TopologicalSimplex.map f)) =
      (S.labelled β g).reindex some (fun _ ↦ OrderHom.id) f :=
  (S.isFoldModel β).isPlaced.labelled_comp_map (fun _ ↦ S.continuous_tag.continuousOn) g f

/-- A model agrees with another along a map of parameters: the same intervals, critical times and
frames, and the same critical values over the spans of the first time. -/
structure AgreesAlong {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (S' : SaddleModel Q θ) (S : SaddleModel P θ) (φ : C(Q, P)) : Prop where
  /-- The left ends. -/
  lo : ∀ r j q, S'.grid.lo r j q = S.grid.lo r j (φ q)
  /-- The right ends. -/
  hi : ∀ r j q, S'.grid.hi r j q = S.grid.hi r j (φ q)
  /-- The critical points. -/
  centre : ∀ q, S'.centre q = S.centre (φ q)
  /-- The frames. -/
  frame : ∀ q, S'.frame q = S.frame (φ q)
  /-- The critical values. -/
  profile : ∀ q, ∀ X ∈ Ioo (S'.grid.lo 0 0 q) (S'.grid.hi 0 (Fin.last _) q),
    S'.profile (X, q) = S.profile (X, φ q)

omit [T2Space P] [T2Space Q] in
/-- A model agrees with what it is read from. -/
theorem agreesAlong_comap (φ : C(Q, P)) : (S.comap φ).AgreesAlong S φ :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

variable {S} {S' : SaddleModel Q θ} {φ : C(Q, P)}

omit [T2Space P] [T2Space Q] in
/-- Agreeing models have the same critical value. -/
theorem AgreesAlong.value_eq (h : S'.AgreesAlong S φ) (q : Q) : S'.value q = S.value (φ q) := by
  have hm := S'.hasSlots.mem_span S'.isSaddleGrid.ends q 0
  show S'.profile (S'.centre q, q) = S.profile (S.centre (φ q), φ q)
  rw [← h.centre, h.profile q (S'.centre q) hm]

/-- Agreeing models give the same families. -/
theorem AgreesAlong.labelled_eq (h : S'.AgreesAlong S φ)
    (g : C(Canon.TopologicalSimplex a.len, Q)) :
    S'.labelled β g = S.labelled β (φ.comp g) :=
  IsFoldModel.labelled_congr_on _ _ g (S.isFoldModel β) S.continuous_tag.continuousOn (φ.comp g)
    rfl (funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun s ↦ h.lo r j (g s))
      (funext fun j ↦ funext fun s ↦ h.hi r j (g s)))
    (fun s x hx ↦ (h.profile (g s) x hx).symm)
    fun u s _ ↦ ⟨(h.frame (g s)).symm, by simp [tag, h.frame]⟩

end SaddleModel

end CobordismLow.Sites
