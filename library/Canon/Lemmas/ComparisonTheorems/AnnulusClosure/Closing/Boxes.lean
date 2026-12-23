/-
Oriented tangles of the square as framed tangles in a box.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Wrap
import Canon.Lemmas.Tangle.FramedProductIsotopy

/-!
# Oriented tangles of the square and framed tangles in a box

The framed tangles of `Canon.Tangle.Framed` lie in the box `[0, w] × [-1, 1] × [0, h]`, over the
plane of the first and the last coordinate. A linear map that exchanges the last two coordinates and
scales the heights carries those of width `n + 1` and height `1` to framed tangles over the square.

## Main definitions

* `ComparisonTheorems.AnnulusClosure.fromBox M`: the linear map.
* `ComparisonTheorems.AnnulusClosure.curvesOf M X`: the framed curves of a framed tangle in a box.

## Main results

* `ComparisonTheorems.AnnulusClosure.isSurfaceTangle_curvesOf`: they form a tangle over the square.
* `ComparisonTheorems.AnnulusClosure.curvesOf_tangleOf`: every tangle over the square is of this form.
* `ComparisonTheorems.AnnulusClosure.points_curvesOf`: the framed points of a framed tangle in a box.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly
open scoped ContDiff

/-- The linear map `(x, y, z) ↦ (x, z, -M y)`: heights become depths. -/
def fromBox (M : ℝ) : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p.1, p.2.2, -(M * p.2.1)]
      map_add' := fun p q => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp; ring }

/-- The inverse of the linear map `fromBox M`. -/
def toBox (M : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p 0, -(p 2 / M), p 1)
      map_add' := fun p q => by ext <;> simp; ring
      map_smul' := fun r p => by ext <;> simp; ring }

variable {M : ℝ}

/-- `fromBox M` takes `(x, y, z)` to `(x, z, -M y)`. -/
@[simp]
theorem fromBox_apply (p : ℝ × ℝ × ℝ) : fromBox M p = !₂[p.1, p.2.2, -(M * p.2.1)] := rfl

/-- `toBox M` takes `(x, y, z)` to `(x, -z / M, y)`. -/
@[simp]
theorem toBox_apply (p : EuclideanSpace ℝ (Fin 3)) : toBox M p = (p 0, -(p 2 / M), p 1) := rfl

/-- `toBox M` is a right inverse of `fromBox M`. -/
theorem fromBox_toBox (hM : M ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) : fromBox M (toBox M p) = p := by
  ext i
  fin_cases i
  · simp
  · simp
  · simp [mul_div_cancel₀ _ hM]

/-- `toBox M` is a left inverse of `fromBox M`. -/
theorem toBox_fromBox (hM : M ≠ 0) (p : ℝ × ℝ × ℝ) : toBox M (fromBox M p) = p := by
  ext
  · simp
  · simp [neg_div, mul_div_cancel_left₀ _ hM]
  · simp

/-- `fromBox M` is injective if `M` is not zero. -/
theorem fromBox_injective (hM : M ≠ 0) : Function.Injective (fromBox M) :=
  Function.LeftInverse.injective (toBox_fromBox hM)

/-- The velocity of the image of a curve under a continuous linear map is the image of its velocity.
-/
theorem deriv_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {γ : ℝ → E} {t : ℝ} (h : DifferentiableAt ℝ γ t) :
    deriv (fun s => L (γ s)) t = L (deriv γ t) :=
  (L.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

variable {m c n : ℕ}

/-- The framed curves of a framed tangle in a box, drawn over the plane. -/
def curvesOf (M : ℝ) (X : FramedTangleB m c) : FramedCurves :=
  ⟨m, c, fun i => (fun t => fromBox M (X.arc i t), fun t => M⁻¹ • fromBox M (X.arcFrame i t)),
    fun j => (fun t => fromBox M (X.circle j t), fun t => M⁻¹ • fromBox M (X.circleFrame j t))⟩

/-- The framed tangle `X` has the box and the ends of an oriented tangle of the square with `n`
inputs and `n` outputs. -/
structure IsOverSquare (n : ℕ) (X : FramedTangleB m c) : Prop where
  width : X.width = n + 1
  height : X.height = 1
  zero : range (fun i => X.arc i 0) = range fun j : Fin n => ((j : ℝ) + 1, 0, 1)
  one : range (fun i => X.arc i 1) = range fun j : Fin n => ((j : ℝ) + 1, 0, 0)

/-- Points of the open box of width `n + 1` and height `1` go to points over the square. -/
theorem fromBox_mem_thickening {p : ℝ × ℝ × ℝ} (hp : p ∈ TangleB.openBox ((n : ℝ) + 1) 1) :
    fromBox M p ∈ thickening (PlanarAlgebra.standardBox n) :=
  (mem_thickening_standardBox n).2 ⟨⟨hp.1, hp.2.1⟩, hp.2.2.2.2⟩

/-- A vector `f` that is no multiple of `v` stays so when both are carried over by `fromBox M`, `f`
with the factor `M⁻¹`. -/
theorem fromBox_field_ne (hM : M ≠ 0) {f v : ℝ × ℝ × ℝ} (h : ∀ a : ℝ, f ≠ a • v) (a : ℝ) :
    M⁻¹ • fromBox M f ≠ a • fromBox M v := fun e => h (M * a) (fromBox_injective hM (by
  rw [map_smul, mul_smul, ← e, smul_inv_smul₀ hM]))

/-- **The framed curves of a framed tangle in a box form a tangle over the square.** -/
theorem isSurfaceTangle_curvesOf (hM : M ≠ 0) {X : FramedTangleB m c} (hX : IsOverSquare n X) :
    IsSurfaceTangle (PlanarAlgebra.standardBox n) (squareTop n) (squareBottom n)
      (curvesOf M X) := by
  have hda : ∀ i t, DifferentiableAt ℝ (X.arc i) t := fun i t =>
    (X.arc_contDiff i).differentiable (by simp) t
  have hdc : ∀ j t, DifferentiableAt ℝ (X.circle j) t := fun j t =>
    (X.circle_contDiff j).differentiable (by simp) t
  have hbox : ∀ {p}, p ∈ TangleB.openBox X.width X.height →
      fromBox M p ∈ thickening (PlanarAlgebra.standardBox n) := fun {p} hp => by
    rw [hX.width, hX.height] at hp
    exact fromBox_mem_thickening hp
  have hv : M⁻¹ • fromBox M (0, -1, 0) = vertical := by
    ext i
    fin_cases i <;> simp [vertical, hM]
  have hs : ∀ {f : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => M⁻¹ • fromBox M (f t) :=
    fun hf => ((fromBox M).contDiff.comp hf).const_smul M⁻¹
  have hr : ∀ z : ℝ, fromBox M '' range (fun j : Fin n => ((j : ℝ) + 1, 0, z)) =
      onPlane '' range fun j : Fin n => (⟨(j : ℝ) + 1, z⟩ : ℂ) := fun z => by
    rw [← range_comp, ← range_comp]
    refine congrArg range (funext fun j => ?_)
    ext i
    fin_cases i <;> simp [onPlane]
  refine ⟨fun i => ⟨(fromBox M).contDiff.comp (X.arc_contDiff i), hs (X.arcFrame_contDiff i),
      fun t ht => ?_⟩,
    fun j => ⟨(fromBox M).contDiff.comp (X.circle_contDiff j), hs (X.circleFrame_contDiff j),
      fun t => congrArg (fromBox M) (X.circle_periodic j t),
      fun t => congrArg (fun f => M⁻¹ • fromBox M f) (X.circleFrame_periodic j t), fun t => ?_⟩,
    fun i i' t ht t' ht' e => X.arc_injective i i' t ht t' ht' (fromBox_injective hM e),
    fun j j' t ht t' ht' e => X.circle_injective j j' t ht t' ht' (fromBox_injective hM e),
    fun i j t ht t' e => X.arc_ne_circle i j t ht t' (fromBox_injective hM e),
    fun i t ht => hbox (X.arc_mem_openBox i t ht), fun j t => hbox (X.circle_mem_openBox j t),
    ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · show deriv (fun t => fromBox M (X.arc i t)) t ≠ 0 ∧ ∀ a : ℝ,
      M⁻¹ • fromBox M (X.arcFrame i t) ≠ a • deriv (fun t => fromBox M (X.arc i t)) t
    rw [deriv_clm_comp _ (hda i t)]
    exact ⟨fun h => X.arc_deriv_ne_zero i t ht (fromBox_injective hM (h.trans (map_zero _).symm)),
      fromBox_field_ne hM (X.arcFrame_not_tangent i t ht)⟩
  · show deriv (fun t => fromBox M (X.circle j t)) t ≠ 0 ∧ ∀ a : ℝ,
      M⁻¹ • fromBox M (X.circleFrame j t) ≠ a • deriv (fun t => fromBox M (X.circle j t)) t
    rw [deriv_clm_comp _ (hdc j t)]
    exact ⟨fun h => X.circle_deriv_ne_zero j t (fromBox_injective hM (h.trans (map_zero _).symm)),
      fromBox_field_ne hM (X.circleFrame_not_tangent j t)⟩
  · show range (fun i => fromBox M (X.arc i 0)) = _
    rw [squareTop, ← hr 1, ← hX.zero, ← range_comp]
    rfl
  · show range (fun i => fromBox M (X.arc i 1)) = _
    rw [squareBottom, ← hr 0, ← hX.one, ← range_comp]
    rfl
  · exact (congrArg (fun f => M⁻¹ • fromBox M f) (X.arcFrame_zero i)).trans hv
  · exact (congrArg (fun f => M⁻¹ • fromBox M f) (X.arcFrame_one i)).trans hv

/-- A tangle over the square as a framed tangle in a box, once the heights are scaled so that it
fits in. -/
def tangleOf (hM : 0 < M)
    {A : Fin m → (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → EuclideanSpace ℝ (Fin 3))}
    {C : Fin c → (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → EuclideanSpace ℝ (Fin 3))}
    (hL : IsSurfaceTangle (PlanarAlgebra.standardBox n) (squareTop n) (squareBottom n) ⟨m, c, A, C⟩)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |(A i).1 t 2| < M) (hc : ∀ j t, |(C j).1 t 2| < M) :
    FramedTangleB m c :=
  have hi : Function.Injective (toBox M) :=
    Function.LeftInverse.injective (fromBox_toBox hM.ne')
  have hbox : ∀ {p}, p ∈ thickening (PlanarAlgebra.standardBox n) → |p 2| < M →
      toBox M p ∈ TangleB.openBox ((n : ℝ) + 1) 1 := fun {p} hp hz => by
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := (mem_thickening_standardBox n).1 hp
    obtain ⟨b5, b6⟩ := abs_lt.1 hz
    refine ⟨b1, b2, ?_, ?_, b3, b4⟩
    · show -1 < -(p 2 / M)
      rw [neg_lt_neg_iff, div_lt_one hM]
      exact b6
    · show -(p 2 / M) < 1
      rw [← neg_div, div_lt_one hM]
      linarith
  have hv : M • toBox M vertical = (0, -1, 0) := by
    simp [vertical, hM.ne']
  have hf : ∀ {f v : EuclideanSpace ℝ (Fin 3)}, (∀ a : ℝ, f ≠ a • v) → ∀ a : ℝ,
      M • toBox M f ≠ a • toBox M v := fun {f v} h a e => h (M⁻¹ * a) (hi (by
    rw [map_smul, mul_smul, ← e, inv_smul_smul₀ hM.ne']))
  have hda : ∀ i t, deriv (fun t => toBox M ((A i).1 t)) t = toBox M (deriv (A i).1 t) := fun i t =>
    deriv_clm_comp _ ((hL.1 i).1.differentiable (by simp) t)
  have hdc : ∀ j t, deriv (fun t => toBox M ((C j).1 t)) t = toBox M (deriv (C j).1 t) := fun j t =>
    deriv_clm_comp _ ((hL.2.1 j).1.differentiable (by simp) t)
  have hend : ∀ {p : EuclideanSpace ℝ (Fin 3)} {z : ℝ}, (z = 0 ∨ z = 1) →
      p ∈ onPlane '' range (fun j : Fin n => (⟨(j : ℝ) + 1, z⟩ : ℂ)) →
      toBox M p ∈ TangleB.endLines ((n : ℝ) + 1) 1 := by
    rintro _ z hz ⟨_, ⟨j, rfl⟩, rfl⟩
    have h1 : (j : ℝ) < n := Nat.cast_lt.2 j.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 0 < (j : ℝ) + 1
      positivity
    · show (j : ℝ) + 1 < n + 1
      linarith
    · simp [onPlane]
    · exact hz
  { width := n + 1
    height := 1
    width_pos := by positivity
    height_pos := one_pos
    arc := fun i t => toBox M ((A i).1 t)
    circle := fun j t => toBox M ((C j).1 t)
    arc_contDiff := fun i => (toBox M).contDiff.comp (hL.1 i).1
    circle_contDiff := fun j => (toBox M).contDiff.comp (hL.2.1 j).1
    circle_periodic := fun j t => congrArg (toBox M) ((hL.2.1 j).2.2.1 t)
    arc_deriv_ne_zero := fun i t ht e => ((hL.1 i).2.2 t ht).1
      (hi ((hda i t).symm.trans (e.trans (map_zero _).symm)))
    circle_deriv_ne_zero := fun j t e => ((hL.2.1 j).2.2.2.2 t).1
      (hi ((hdc j t).symm.trans (e.trans (map_zero _).symm)))
    arc_injective := fun i i' t ht t' ht' e => hL.2.2.1 i i' t ht t' ht' (hi e)
    circle_injective := fun j j' t ht t' ht' e => hL.2.2.2.1 j j' t ht t' ht' (hi e)
    arc_ne_circle := fun i j t ht t' e => hL.2.2.2.2.1 i j t ht t' (hi e)
    arc_mem_openBox := fun i t ht =>
      hbox (hL.2.2.2.2.2.1 i t ht) (ha i t (Ioo_subset_Icc_self ht))
    circle_mem_openBox := fun j t => hbox (hL.2.2.2.2.2.2.1 j t) (hc j t)
    arc_zero_mem := fun i =>
      hend (Or.inr rfl) (hL.2.2.2.2.2.2.2.1 ▸ mem_range_self (f := fun i => (A i).1 0) i)
    arc_one_mem := fun i =>
      hend (Or.inl rfl) (hL.2.2.2.2.2.2.2.2.1 ▸ mem_range_self (f := fun i => (A i).1 1) i)
    arcFrame := fun i t => M • toBox M ((A i).2 t)
    circleFrame := fun j t => M • toBox M ((C j).2 t)
    arcFrame_not_tangent := fun i t ht a => by
      rw [hda]
      exact hf ((hL.1 i).2.2 t ht).2 a
    arcFrame_zero := fun i =>
      (congrArg (fun f => M • toBox M f) (hL.2.2.2.2.2.2.2.2.2 i).1).trans hv
    arcFrame_one := fun i =>
      (congrArg (fun f => M • toBox M f) (hL.2.2.2.2.2.2.2.2.2 i).2).trans hv
    arcFrame_contDiff := fun i => ((toBox M).contDiff.comp (hL.1 i).2.1).const_smul M
    circleFrame_not_tangent := fun j t a => by
      rw [hdc]
      exact hf ((hL.2.1 j).2.2.2.2 t).2 a
    circleFrame_periodic := fun j t => congrArg (fun f => M • toBox M f) ((hL.2.1 j).2.2.2.1 t)
    circleFrame_contDiff := fun j => ((toBox M).contDiff.comp (hL.2.1 j).2.1).const_smul M }

section TangleOf

variable (hM : 0 < M)
  {A : Fin m → (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → EuclideanSpace ℝ (Fin 3))}
  {C : Fin c → (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → EuclideanSpace ℝ (Fin 3))}
  (hL : IsSurfaceTangle (PlanarAlgebra.standardBox n) (squareTop n) (squareBottom n) ⟨m, c, A, C⟩)
  (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |(A i).1 t 2| < M) (hc : ∀ j t, |(C j).1 t 2| < M)

/-- The framed tangle `tangleOf` has the box and the ends of a tangle of the square. -/
theorem isOverSquare_tangleOf : IsOverSquare n (tangleOf hM hL ha hc) := by
  have hr : ∀ z : ℝ, toBox M '' (onPlane '' range fun j : Fin n => (⟨(j : ℝ) + 1, z⟩ : ℂ)) =
      range fun j : Fin n => ((j : ℝ) + 1, 0, z) := fun z => by
    rw [← range_comp, ← range_comp]
    refine congrArg range (funext fun j => ?_)
    simp [onPlane]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [← hr 1, ← squareTop, ← hL.2.2.2.2.2.2.2.1, ← range_comp]
    rfl
  · rw [← hr 0, ← squareBottom, ← hL.2.2.2.2.2.2.2.2.1, ← range_comp]
    rfl

/-- **Every tangle over the square comes from a framed tangle in a box.** -/
theorem curvesOf_tangleOf : curvesOf M (tangleOf hM hL ha hc) = ⟨m, c, A, C⟩ := by
  have hp : ∀ p : ℝ → EuclideanSpace ℝ (Fin 3), (fun t => fromBox M (toBox M (p t))) = p := fun p =>
    funext fun t => fromBox_toBox hM.ne' _
  have hp' : ∀ f : ℝ → EuclideanSpace ℝ (Fin 3),
      (fun t => M⁻¹ • fromBox M (M • toBox M (f t))) = f := fun f => funext fun t => by
    rw [map_smul, inv_smul_smul₀ hM.ne', fromBox_toBox hM.ne']
  simp only [curvesOf, tangleOf, hp, hp', Prod.mk.eta]

end TangleOf

/-- The framed points that belong to a set of points with directions and a set of points with
framing vectors in a box. -/
def raysOf (M : ℝ) (O N : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ p v f : ℝ × ℝ × ℝ, ∃ e b : ℝ, (p, v) ∈ O ∧ (p, f) ∈ N ∧ 0 < e ∧
    q = (fromBox M p, fromBox M v, e • fromBox M f + b • fromBox M v)}

/-- The framed points are determined by the oriented image and the framing. -/
theorem points_curvesOf (hM : 0 < M) (X : FramedTangleB m c) :
    (curvesOf M X).points = raysOf M X.orientedCarrier X.framing := by
  have key : ∀ {γ f : ℝ → ℝ × ℝ × ℝ} {t : ℝ}, DifferentiableAt ℝ γ t →
      (γ t, deriv γ t) ∈ X.orientedCarrier → (γ t, f t) ∈ X.framing → ∀ {a e b : ℝ}, 0 < a → 0 < e →
      (fromBox M (γ t), a • deriv (fun t => fromBox M (γ t)) t, e • (M⁻¹ • fromBox M (f t)) +
          b • deriv (fun t => fromBox M (γ t)) t) ∈ raysOf M X.orientedCarrier X.framing := by
    intro γ f t hγ hO hN a e b ha he
    refine ⟨γ t, a • deriv γ t, f t, e * M⁻¹, b * a⁻¹,
      X.toTangleB.smul_mem_orientedCarrier hO ha, hN, by positivity, ?_⟩
    rw [deriv_clm_comp _ hγ, map_smul, smul_smul, smul_smul, inv_mul_cancel_right₀ ha.ne']
  have key' : ∀ {γ f : ℝ → ℝ × ℝ × ℝ} {t : ℝ}, DifferentiableAt ℝ γ t →
      (γ t, deriv γ t) ∈ X.orientedCarrier → ∀ {v : ℝ × ℝ × ℝ} {e b : ℝ},
      (γ t, v) ∈ X.orientedCarrier → 0 < e → ∃ a' e' b' : ℝ, 0 < a' ∧ 0 < e' ∧
      (fromBox M (γ t), fromBox M v, e • fromBox M (f t) + b • fromBox M v) =
        (fromBox M (γ t), a' • deriv (fun t => fromBox M (γ t)) t, e' • (M⁻¹ • fromBox M (f t)) +
          b' • deriv (fun t => fromBox M (γ t)) t) := by
    intro γ f t hγ hO v e b hv he
    obtain ⟨k, hk, rfl⟩ := X.toTangleB.exists_pos_smul_eq_of_mem_orientedCarrier hO hv
    refine ⟨k, e * M, b * k, hk, by positivity, ?_⟩
    rw [deriv_clm_comp _ hγ, map_smul, smul_smul, smul_smul, mul_inv_cancel_right₀ hM.ne']
  have hda : ∀ i t, DifferentiableAt ℝ (X.arc i) t := fun i t =>
    (X.arc_contDiff i).differentiable (by simp) t
  have hdc : ∀ j t, DifferentiableAt ℝ (X.circle j) t := fun j t =>
    (X.circle_contDiff j).differentiable (by simp) t
  have hOa : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (X.arc i t, deriv (X.arc i) t) ∈ X.orientedCarrier :=
    fun i t ht => by simpa using X.toTangleB.mem_orientedCarrier_arc i ht one_pos
  have hOc : ∀ j t, (X.circle j t, deriv (X.circle j) t) ∈ X.orientedCarrier :=
    fun j t => by simpa using X.toTangleB.mem_orientedCarrier_circle j t one_pos
  ext q
  constructor
  · rintro (hq | hq)
    · obtain ⟨i, t, ht, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
      exact key (hda i t) (hOa i t ht) (X.mem_framing_arc i ht) ha he
    · obtain ⟨j, t, -, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
      exact key (hdc j t) (hOc j t) (X.mem_framing_circle j t) ha he
  · rintro ⟨p, v, f, e, b, hv, ⟨i, t, ht, hq⟩ | ⟨j, t, hq⟩, he, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨a', e', b', h1, h2, h3⟩ :=
        key' (f := X.arcFrame i) (b := b) (hda i t) (hOa i t ht) hv he
      exact Or.inl (mem_iUnion.2 ⟨i, t, ht, a', e', b', h1, h2, h3⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain ⟨a', e', b', h1, h2, h3⟩ :=
        key' (f := X.circleFrame j) (b := b) (hdc j t) (hOc j t) hv he
      exact Or.inr (mem_iUnion.2 ⟨j, t, mem_univ _, a', e', b', h1, h2, h3⟩)

end ComparisonTheorems.AnnulusClosure
