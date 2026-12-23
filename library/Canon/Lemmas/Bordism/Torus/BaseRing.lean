import Canon.Lemmas.Bordism.Torus.BaseCentre
import Canon.Lemmas.Bordism.Torus.BasePolar

/-!
# The circle of a structure on a product with a plane

A structure on `B × ℝ²`, `B` a product of spheres, gives one on `B × S¹ × ℝ`: the tangent line of
the circle and the line are sent to the plane as for a round circle and its outward normal.  Round
every point of the plane, polar coordinates give the same structure up to paths.

## Main definitions

* `FurtherTheorems.TorusCircles.ringStr`: the structure on `B × S¹ × ℝ`.
* `FurtherTheorems.TorusCircles.CircleInvertible Z hn N hN`: this closed 1-morphism has an invertible
  value.

## Main results

* `FurtherTheorems.TorusCircles.CircleInvertible.axisInvertible_polarStr`: polar coordinates.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold
  HigherBord HigherBord.Torus
open scoped ContDiff Topology

namespace FurtherTheorems.TorusCircles

variable {κ : Type} {b : κ → ℕ}

/-- The spheres of a point of the product with a circle. -/
abbrev restPart (x : (o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ) :
    (i : κ) → Fin (b i + 1) → ℝ := fun i => x (some i)

/-- The circle of a point of the product with a circle. -/
abbrev loopPart (x : (o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ) : Fin (1 + 1) → ℝ := x none

variable [Fintype κ]

/-- The linear map at the point `θ` of the circle, scaled by `α` in the direction of the line and by
`β` in that of the circle. -/
def ringMap (α β : ℝ) (θ : Fin (1 + 1) → ℝ) : LineSpace (sphereDims b 1) →L[ℝ] PlaneSpace b :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (restPart u.1, β • loopPart u.1 + (α * u.2) • θ)
      map_add' := fun u v => Prod.ext rfl (by
        show β • (loopPart u.1 + loopPart v.1) + (α * (u.2 + v.2)) • θ = _
        simp only [Prod.mk_add_mk]
        module)
      map_smul' := fun c u => Prod.ext rfl (by
        show β • c • loopPart u.1 + (α * (c * u.2)) • θ =
          c • (β • loopPart u.1 + (α * u.2) • θ)
        module) }

/-- The linear map in coordinates. -/
theorem ringMap_apply (α β : ℝ) (θ : Fin (1 + 1) → ℝ) (u : LineSpace (sphereDims b 1)) :
    ringMap α β θ u = (restPart u.1, β • loopPart u.1 + (α * u.2) • θ) := rfl

/-- The linear maps depend continuously on the scales and the point. -/
theorem continuous_ringMap :
    Continuous fun z : ℝ × ℝ × (Fin (1 + 1) → ℝ) => ringMap (b := b) z.1 z.2.1 z.2.2 :=
  continuous_clm_apply.2 fun u => by
    simp only [ringMap_apply]
    fun_prop

/-- The linear maps keep tangent vectors. -/
theorem ringMap_mem {x : (o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ} {t : ℝ}
    (hx : x ∈ sphereProd (sphereDims b 1)) {u : LineSpace (sphereDims b 1)}
    (hu : u ∈ tangentSpace (sphereProd (sphereDims b 1) ×ˢ (univ : Set ℝ)) (x, t)) (α β : ℝ)
    (θ w : Fin (1 + 1) → ℝ) : ringMap α β θ u ∈
      tangentSpace (sphereProd b ×ˢ (univ : Set (Fin (1 + 1) → ℝ))) (restPart x, w) :=
  (mem_tangentSpace_sphereProd (z := (restPart x, w)) fun i => hx (some i)).2 fun i =>
    (mem_tangentSpace_sphereProd (z := (x, t)) hx).1 hu (some i)

/-- The linear maps are injective on the tangent spaces. -/
theorem ringMap_eq_zero {x : (o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ} {t : ℝ}
    (hx : x ∈ sphereProd (sphereDims b 1)) {u : LineSpace (sphereDims b 1)}
    (hu : u ∈ tangentSpace (sphereProd (sphereDims b 1) ×ˢ (univ : Set ℝ)) (x, t)) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (h : ringMap α β (loopPart x) u = 0) : u = 0 := by
  rw [ringMap_apply, Prod.mk_eq_zero] at h
  have hd : loopPart x 0 * loopPart u.1 0 + loopPart x 1 * loopPart u.1 1 = 0 :=
    (Fin.sum_univ_two _).symm.trans ((mem_tangentSpace_sphereProd (z := (x, t)) hx).1 hu none)
  have hs : loopPart x 0 ^ 2 + loopPart x 1 ^ 2 = 1 := (Fin.sum_univ_two _).symm.trans (hx none)
  have h2 : u.2 = 0 := by
    have e0 : β * loopPart u.1 0 + α * u.2 * loopPart x 0 = 0 := congrFun h.2 0
    have e1 : β * loopPart u.1 1 + α * u.2 * loopPart x 1 = 0 := congrFun h.2 1
    refine (mul_eq_zero.1 (?_ : α * u.2 = 0)).resolve_left hα
    linear_combination loopPart x 0 * e0 + loopPart x 1 * e1 - β * hd - α * u.2 * hs
  have h1 : loopPart u.1 = 0 := by simpa [h2, hβ] using h.2
  refine Prod.ext (funext fun o => ?_) h2
  rcases o with _ | i
  exacts [h1, congrFun h.1 i]

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- **The structure on the product with a circle**, of a structure on the product with a plane. -/
def ringStr (hn : n = ∑ i, b i + 2) (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) :
    StructuredSubset F E n (LineSpace (sphereDims b 1)) :=
  N.comap (isSubmanifold_sphereDims_line hn) (g := fun v => (restPart v.1, 0))
    (L := fun v => ringMap 1 1 (loopPart v.1))
    (fun v hv => hN ▸ ⟨fun i => hv.1 (some i), mem_univ _⟩)
    (fun v hv u hu => hN ▸ ringMap_mem hv.1 hu 1 1 _ _)
    (fun v hv u hu h => ringMap_eq_zero hv.1 hu one_ne_zero one_ne_zero h)
    (by fun_prop) (continuous_ringMap.comp (f := fun v : LineSpace (sphereDims b 1) =>
      ((1 : ℝ), (1 : ℝ), loopPart v.1)) (by fun_prop)).continuousOn

/-- The radius in polar coordinates increases. -/
theorem deriv_polarRadius_pos {μ : ℝ} (hμ : 0 < μ) {r : ℝ} (h : 1 / 8 < μ * r) :
    0 < deriv (polarRadius μ) r := by
  have hd := ((contDiff_polarRadius μ).differentiable (by simp) r).hasDerivAt
  have he : (fun x => polarRadius μ x ^ 2) =ᶠ[𝓝 r] fun x => x := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds h]
      with x hx
    exact polarRadius_sq hμ (le_of_lt hx)
  have h1 := he.deriv_eq
  rw [(hd.fun_pow 2).deriv, deriv_id''] at h1
  have h2 := polarRadius_pos hμ r
  by_contra hle
  norm_num at h1
  nlinarith [not_lt.1 hle]

/-- The derivative of the point with given polar coordinates. -/
theorem fderiv_polarParam (q : Fin (1 + 1) → ℝ) (L μ : ℝ) (z : LineSpace (sphereDims b 1)) :
    fderiv ℝ (polarParam q L μ) z =
      ringMap (deriv (polarRadius μ) (z.2 + L)) (polarRadius μ (z.2 + L)) (loopPart z.1) := by
  let A : LineSpace (sphereDims b 1) →L[ℝ] ((i : κ) → Fin (b i + 1) → ℝ) :=
    (ContinuousLinearMap.pi fun i : κ => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun o => Fin (sphereDims b 1 o + 1) → ℝ) (some i)).comp (ContinuousLinearMap.fst ℝ _ ℝ)
  let B : LineSpace (sphereDims b 1) →L[ℝ] (Fin (1 + 1) → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (sphereDims b 1 o + 1) → ℝ) none).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)
  have h2 : HasFDerivAt (fun z : LineSpace (sphereDims b 1) => polarRadius μ (z.2 + L))
      (deriv (polarRadius μ) (z.2 + L) • ContinuousLinearMap.snd ℝ _ ℝ) z :=
    HasDerivAt.comp_hasFDerivAt (f := fun z : LineSpace (sphereDims b 1) => z.2 + L) z
      ((contDiff_polarRadius μ).differentiable (by simp) (z.2 + L)).hasDerivAt
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).add_const L)
  exact (A.hasFDerivAt.prodMk ((h2.smul B.hasFDerivAt).const_add q)).fderiv.trans
    (ContinuousLinearMap.ext fun u => rfl)

/-- **Polar coordinates round any point of the plane give the same structure**, up to homotopy. -/
theorem isCentrePath_polarStr (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) (hn : n = ∑ i, b i + 2) (q : Fin (1 + 1) → ℝ) (L : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ g L', IsCentrePath N (polarStr N hN hn q L hμ) (ringStr hn N hN) g L' := by
  let r : ℝ := max 0 (1 / (4 * μ) - L) + L
  have hr : 1 / 8 < μ * r := by
    have h1 : μ * (1 / (4 * μ) - L + L) ≤ μ * r :=
      mul_le_mul_of_nonneg_left (add_le_add (le_max_right _ _) le_rfl) hμ.le
    rw [sub_add_cancel, show μ * (1 / (4 * μ)) = 1 / 4 by field_simp] at h1
    linarith
  have hpos : ∀ {y p : ℝ}, 0 < y → p ∈ Icc (0 : ℝ) 1 → (1 - p) * y + p ≠ 0 := fun {y p} hy hp =>
    (show 0 < (1 - p) * y + p by simpa using lerp_lt_lerp hp.1 hp.2 hy one_pos).ne'
  have hc : Continuous fun z : ℝ × ((o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ) =>
      ((1 - z.1) * deriv (polarRadius μ) r + z.1, (1 - z.1) * polarRadius μ r + z.1,
        loopPart z.2) := by fun_prop
  refine ⟨fun p x => (restPart x, (1 - p) • (q + polarRadius μ r • loopPart x)),
    fun p x => ringMap ((1 - p) * deriv (polarRadius μ) r + p) ((1 - p) * polarRadius μ r + p)
      (loopPart x), rfl, rfl, by fun_prop, continuous_ringMap.comp hc,
    fun p _ x hx => hN ▸ ⟨fun i => hx (some i), mem_univ _⟩,
    fun p _ x hx u hu => hN ▸ ringMap_mem hx hu _ _ _ _,
    fun p hp x hx u hu h => ringMap_eq_zero hx hu (hpos (deriv_polarRadius_pos hμ hr) hp)
      (hpos (polarRadius_pos hμ r) hp) h, fun x u hv hu hv' hu' => ?_,
    fun x u hv hu hv' hu' => N.total_comap _ _ _ _ _ _ hv hu hv' hu' (by simp) (by simp)⟩
  refine N.total_congr ?_ ?_
  · show polarParam q L μ (polarClamp L μ (x, 0)) = _
    simp [polarParam, polarClamp, r]
  · show fderiv ℝ (polarParam q L μ) (polarClamp L μ (x, 0)) u = _
    rw [fderiv_polarParam]
    simp [polarClamp, r]

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- The circle of the structure `N` on `B × ℝ²` is, read inwards or outwards, a closed 1-morphism
with an invertible value. -/
def CircleInvertible (Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj)
    (hn : n = ∑ i, b i + 2) (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) : Prop :=
  AxisInvertible Z (ringStr hn N hN)

/-- All circles are invertible when all closed 1-morphisms `B × S¹` are. -/
theorem circleInvertible_of_closedInvertible (hC : IsSymmetricMonoidalComplete C)
    (hP : ClosedInvertible Z (sphereDims b 1)) (hn : n = ∑ i, b i + 2)
    (N : StructuredSubset F E n (PlaneSpace b)) (hN : N.carrier = sphereProd b ×ˢ univ) :
    CircleInvertible Z hn N hN :=
  hP.axisInvertible hC _ rfl

/-- **The circle round any point of the plane** has an invertible value. -/
theorem CircleInvertible.axisInvertible_polarStr (hC : IsSymmetricMonoidalComplete C)
    {hn : n = ∑ i, b i + 2} {N : StructuredSubset F E n (PlaneSpace b)}
    {hN : N.carrier = sphereProd b ×ˢ univ} (hP : CircleInvertible Z hn N hN)
    (q : Fin (1 + 1) → ℝ) (L : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    AxisInvertible Z (polarStr N hN hn q L hμ) :=
  have ⟨_, _, H⟩ := isCentrePath_polarStr N hN hn q L hμ
  (H.axisInvertible hC).2 hP

end FurtherTheorems.TorusCircles
