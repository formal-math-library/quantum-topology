import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Models.CircleOneType

open Topology unitInterval

namespace WeakHomotopyEquivRetractExamples

/-- The inclusion `f : X → Y` of a strong deformation retract is a weak homotopy equivalence: if
`r : Y → X` satisfies `r (f x) = x` and a homotopy `H` from the identity of `Y` to `f ∘ r` keeps
every point `f x` fixed, then `f` is a bijection on path components and on every `πₙ(X, x)`. -/
theorem isWeakHomotopyEquiv_of_deformationRetract {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (r : C(Y, X)) (hrf : ∀ x, r (f x) = x)
    (H : ContinuousMap.Homotopy (ContinuousMap.id Y) (f.comp r)) (hH : ∀ t x, H (t, f x) = f x) :
    f.IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b hab => ?_, fun a => ?_⟩, fun n x => ⟨fun a b hab => ?_, fun a => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    have h : ZerothHomotopy.mk (f a) = ZerothHomotopy.mk (f b) := hab
    have hj : Joined (f a) (f b) := Quotient.exact h
    have hp := hj.somePath.map r.continuous
    rw [hrf, hrf] at hp
    exact ZerothHomotopy.sound hp
  · obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective a
    refine ⟨.mk (r y), ZerothHomotopy.sound ?_⟩
    refine (⟨⟨fun t => H (t, y), by fun_prop⟩, ?_, ?_⟩ : Path y (f (r y))).symm
    · exact H.apply_zero y
    · exact H.apply_one y
  · revert hab
    refine Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun α β h => ?_
    obtain ⟨G⟩ := Quotient.exact h
    refine Quotient.sound (⟨{
      toFun := fun p => r (G p)
      continuous_toFun := by fun_prop
      map_zero_left := fun v => by simp [hrf]
      map_one_left := fun v => by simp [hrf]
      prop' := fun t v hv => ?_ }⟩ : GenLoop.Homotopic α β)
    show r (G (t, v)) = α.1 v
    rw [G.eq_fst t hv]
    exact hrf _
  · refine Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) (f x)) a fun γ => ?_
    refine ⟨Quotient.mk (GenLoop.Homotopic.setoid (Fin n) x)
      ⟨r.comp γ.1, fun v hv => by simp [γ.2 v hv, hrf]⟩, ?_⟩
    refine Quotient.sound (GenLoop.Homotopic.symm ⟨{
      toFun := fun p => H (p.1, γ.1 p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun v => H.apply_zero (γ.1 v)
      map_one_left := fun v => H.apply_one (γ.1 v)
      prop' := fun t v hv => ?_ }⟩)
    show H (t, γ.1 v) = γ.1 v
    rw [γ.2 v hv]
    exact hH t x

/-- The punctured plane `ℂ ∖ {0}`. -/
abbrev PuncturedPlane : Type := {z : ℂ // z ≠ 0}

/-- The inclusion of the unit circle into the punctured plane. -/
def circleToPunctured : C(Circle, PuncturedPlane) where
  toFun z := ⟨z, Circle.coe_ne_zero z⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The radial retraction `z ↦ z / |z|` of the punctured plane onto the unit circle. -/
noncomputable def puncturedToCircle : C(PuncturedPlane, Circle) where
  toFun z := ⟨((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * z, mem_sphere_zero_iff_norm.2 (by
    rw [norm_mul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)])⟩
  continuous_toFun := ((Complex.continuous_ofReal.comp
    (continuous_subtype_val.norm.inv₀ fun z => norm_ne_zero_iff.2 z.2)).mul
      continuous_subtype_val).subtype_mk _

/-- The weight `(1 - t) + t / |z|` of the straight-line homotopy is positive. -/
theorem weight_pos (t : I) (z : PuncturedPlane) : 0 < (1 - (t : ℝ)) + t * ‖(z : ℂ)‖⁻¹ := by
  have hc : 0 < ‖(z : ℂ)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 z.2)
  rcases eq_or_lt_of_le t.2.2 with h | h
  · rw [h]
    linarith
  · have : 0 ≤ (t : ℝ) * ‖(z : ℂ)‖⁻¹ := mul_nonneg t.2.1 hc.le
    linarith

/-- The straight-line homotopy `(t, z) ↦ ((1 - t) + t / |z|) z` in the punctured plane, from the
identity to the radial retraction onto the circle. -/
noncomputable def radialHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id PuncturedPlane)
      (circleToPunctured.comp puncturedToCircle) where
  toFun p := ⟨(((1 - (p.1 : ℝ)) + p.1 * ‖(p.2 : ℂ)‖⁻¹ : ℝ) : ℂ) * p.2,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (weight_pos p.1 p.2).ne') p.2.2⟩
  continuous_toFun := ((Complex.continuous_ofReal.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_subtype_val.comp continuous_snd).norm.inv₀ fun p =>
          norm_ne_zero_iff.2 p.2.2)))).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  map_zero_left z := Subtype.ext (by simp)
  map_one_left z := Subtype.ext (by
    change _ = ((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * (z : ℂ)
    simp)

/-- The inclusion `S¹ → ℂ ∖ {0}` is a weak homotopy equivalence: the circle is a strong
deformation retract of the punctured plane. -/
theorem isWeakHomotopyEquiv_circleToPunctured : circleToPunctured.IsWeakHomotopyEquiv :=
  isWeakHomotopyEquiv_of_deformationRetract circleToPunctured puncturedToCircle
    (fun z => Circle.ext (by
      change ((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * (z : ℂ) = z
      simp [Circle.norm_coe]))
    radialHomotopy
    (fun t z => Subtype.ext (by
      change ((((1 - (t : ℝ)) + t * ‖(z : ℂ)‖⁻¹ : ℝ)) : ℂ) * (z : ℂ) = z
      simp [Circle.norm_coe]))

/-- The inclusion `S¹ → ℂ ∖ {0}` is not onto: `2` has norm `2`, so it is not on the circle. So
this weak homotopy equivalence is not a homeomorphism. -/
theorem circleToPunctured_not_surjective : ¬ Function.Surjective circleToPunctured := by
  intro h
  obtain ⟨z, hz⟩ := h ⟨2, two_ne_zero⟩
  have h2 : (z : ℂ) = 2 := congrArg Subtype.val hz
  have := Circle.norm_coe z
  rw [h2] at this
  norm_num at this

/-- The fundamental group of the punctured plane at `1` is infinite: the inclusion of the circle
maps `π₁(S¹, 1)`, which is infinite, onto it, and the map is injective. So the bijection on `π₁`
in the example above is one between infinite groups. -/
theorem infinite_pi_one_puncturedPlane :
    Infinite (π_ 1 PuncturedPlane (circleToPunctured 1)) :=
  @Infinite.of_injective _ _ CircleOneType.infinite_pi_one_circle _
    (isWeakHomotopyEquiv_circleToPunctured.2 1 1).1

/-- The inclusion of the unit circle into the plane `ℂ`. -/
def circleToPlane : C(Circle, ℂ) where
  toFun z := z
  continuous_toFun := continuous_subtype_val

/-- The inclusion `S¹ → ℂ` is a bijection on path components: both spaces are path-connected. -/
theorem circleToPlane_bijective_pi_zero :
    Function.Bijective (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ circleToPlane)
      fun _ _ p => ZerothHomotopy.sound (p.map circleToPlane.continuous)) := by
  refine ⟨fun a b _ => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact ZerothHomotopy.sound (PathConnectedSpace.somePath a b)
  · obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective z
    exact ⟨.mk 1, ZerothHomotopy.sound (PathConnectedSpace.somePath _ z)⟩

/-- The inclusion `S¹ → ℂ` is not a weak homotopy equivalence: every two based maps of a cube
into `ℂ` are homotopic relative to the boundary by the straight line between them, so `π₁(ℂ, 1)`
has one element, while `π₁(S¹, 1)` is infinite; the map on `π₁` is not injective. -/
theorem not_isWeakHomotopyEquiv_circleToPlane : ¬ circleToPlane.IsWeakHomotopyEquiv := by
  intro h
  have : Subsingleton (π_ 1 ℂ (circleToPlane 1)) :=
    ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin 1) (circleToPlane 1))
      (s₂ := GenLoop.Homotopic.setoid (Fin 1) (circleToPlane 1)) a b fun α β =>
        Quotient.sound (⟨{
          toFun := fun p => (1 - ((p.1 : ℝ) : ℂ)) * α.1 p.2 + ((p.1 : ℝ) : ℂ) * β.1 p.2
          continuous_toFun := by fun_prop
          map_zero_left := fun v => by simp
          map_one_left := fun v => by simp
          prop' := fun t v hv => by
            show (1 - ((t : ℝ) : ℂ)) * α.1 v + ((t : ℝ) : ℂ) * β.1 v = α.1 v
            rw [α.2 v hv, β.2 v hv]
            ring }⟩ : GenLoop.Homotopic α β)⟩
  have hinf : Infinite (π_ 1 ℂ (circleToPlane 1)) :=
    @Infinite.of_injective _ _ CircleOneType.infinite_pi_one_circle _ (h.2 1 1).1
  exact not_finite (π_ 1 ℂ (circleToPlane 1))

end WeakHomotopyEquivRetractExamples
