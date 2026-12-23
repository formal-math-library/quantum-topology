import Canon.Geometry.Manifold.Bordism.UnstablyFramedIdentity
import Canon.Models.FramedTwoPoints
import Canon.Models.FramedTwoPointsCylinder

open Set Topology Manifold FramedTwoPoints
open scoped ContDiff

noncomputable section

universe u

namespace ClosedFramedManifold

variable {n : ℕ}

/-- In a framed cylinder `V : Y → Y`, the incoming point over `y` is joined by a path (the time
line `t ↦ F (y, t)`) to the outgoing point over `y`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem Cobordism.joined_of_isCylinder {Y : ClosedFramedManifold.{u} n} {V : Cobordism Y Y}
    (h : V.IsCylinder) (y : Y.carrier) : Joined (V.inclIn y) (V.inclOut y) := by
  obtain ⟨F, h0, h1, -⟩ := h
  rw [← h0, ← h1]
  exact ⟨{ toFun := fun t => F (y, t)
           continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
           source' := rfl
           target' := rfl }⟩

/-- Over a discrete `Y` (a closed framed `0`-manifold), a framed cylinder `V : Y → Y` joins the
incoming point over `y` to no outgoing point over `y' ≠ y`: its boundary identifications are the
identity of `Y`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem Cobordism.not_joined_of_isCylinder {Y : ClosedFramedManifold.{u} n}
    [DiscreteTopology Y.carrier] {V : Cobordism Y Y} (h : V.IsCylinder) {y y' : Y.carrier}
    (hne : y ≠ y') : ¬ Joined (V.inclIn y) (V.inclOut y') := by
  obtain ⟨F, h0, h1, -⟩ := h
  rintro ⟨γ⟩
  have hc : Continuous fun t : unitInterval => (F.symm (γ t)).1 :=
    continuous_fst.comp (F.symm.continuous.comp γ.continuous)
  have hk := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval) hc
    (x := 0) (y := 1)
  simp only [Path.source, Path.target] at hk
  rw [← h0, ← h1, F.symm_apply_apply, F.symm_apply_apply] at hk
  exact hne hk

/-- Over an empty `Y` a framed cylinder `V : Y → Y` is empty.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem Cobordism.isEmpty_of_isCylinder {Y : ClosedFramedManifold.{u} n} [IsEmpty Y.carrier]
    {V : Cobordism Y Y} (h : V.IsCylinder) : IsEmpty V.W := by
  obtain ⟨F, -, -, -⟩ := h
  exact ⟨fun w => isEmptyElim (F.symm w).1⟩

/-- At `pt₊ ⊔ pt₊`: a framed cylinder joins the first incoming point to the first outgoing point
and not to the second.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem Cobordism.twoPoints_isCylinder {V : Cobordism twoPoints twoPoints} (h : V.IsCylinder) :
    Joined (V.inclIn first) (V.inclOut first) ∧ ¬ Joined (V.inclIn first) (V.inclOut second) :=
  ⟨Cobordism.joined_of_isCylinder h first,
    Cobordism.not_joined_of_isCylinder h first_ne_second⟩

/-- The framed cylinder `(pt₊ ⊔ pt₊) × [0, 1]` with the product framing (`c = 1`) is a cylinder:
the identity diffeomorphism sends `(y, 0)`, `(y, 1)` to the incoming and outgoing points over `y`
and carries the framing to the product framing, the time vector `∂_t` to the unit vector.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem Cobordism.cylinder_one_isCylinder : (FramedTwoPoints.cylinder one_pos).IsCylinder := by
  refine ⟨Diffeomorph.refl _ _ ∞, fun _ => rfl, fun _ => rfl, fun y₀ t a v => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : FramedTwoPoints.Carrier, y = y₀ := ⟨y₀, rfl⟩
  refine Prod.ext (Subsingleton.elim _ _) ?_
  change ((1 * FramedTwoPoints.sgn t) •
      ((∑ i, WithLp.ofLp a i) • (mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1))
          (fun s : ℝ => ((y, projIcc 0 1 zero_le_one s) : FramedTwoPoints.Cyl)) (Icc 0 1)
          (t : ℝ) 1 : FramedTwoPoints.ECyl).2 +
        (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1))
          (Diffeomorph.refl ((𝓡 0).prod (𝓡∂ 1)) FramedTwoPoints.Cyl ∞)
          ((y, t) : FramedTwoPoints.Cyl) (v, 0) : FramedTwoPoints.ECyl).2) :
        EuclideanSpace ℝ (Fin 1)) =
    WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp a i
  have hid : (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1))
      (Diffeomorph.refl ((𝓡 0).prod (𝓡∂ 1)) FramedTwoPoints.Cyl ∞)
      ((y, t) : FramedTwoPoints.Cyl) (v, 0) : FramedTwoPoints.ECyl).2 = 0 := by
    rw [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  rw [FramedTwoPoints.mfderivWithin_timeCurve, hid, add_zero]
  ext i
  simp [FramedTwoPoints.unitE]
  linear_combination (∑ x, WithLp.ofLp a x) * FramedTwoPoints.sgn_mul_self t

/-- The same cylinder `(pt₊ ⊔ pt₊) × [0, 1]` with the framing `∂_t ↦ 2` (`c = 2`), a framed
bordism whose ends carry the framings of `pt₊ ⊔ pt₊`, is not a cylinder: along a diffeomorphism
`F` fixing the ends, the framing clause forces the time coordinate of `s ↦ F (y, s)` to have
derivative `1/2` on `[0, 1]`, yet it runs from `0` to `1`. The framing clause refuses it.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem Cobordism.cylinder_two_not_isCylinder :
    ¬ (FramedTwoPoints.cylinder two_pos).IsCylinder := by
  rintro ⟨F, h0, h1, hfr⟩
  set y : FramedTwoPoints.Carrier := first with hy
  set g : ℝ → ℝ := fun s => ((F (y, projIcc 0 1 zero_le_one s)).2 : ℝ) with hg
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (1 / 2) (Icc 0 1) t := by
    intro t ht
    set t' : unitInterval := ⟨t, ht⟩ with ht'
    have hproj : projIcc 0 1 zero_le_one t = t' := projIcc_of_mem _ ht
    have hF : MDifferentiable ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) F :=
      F.contMDiff.mdifferentiable (by simp)
    have hcurve := (FramedTwoPoints.hasMFDerivWithinAt_timeCurve y t').mdifferentiableWithinAt
    have hG : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1))
        (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s)) (Icc 0 1) t :=
      (hF _).comp_mdifferentiableWithinAt t hcurve
    have hT := FramedTwoPoints.hasMFDerivAt_time (F (y, projIcc 0 1 zero_le_one t))
    have hcomp := hT.comp_hasMFDerivWithinAt t hG.hasMFDerivWithinAt
    have hd := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hcomp
    refine hasDerivWithinAt_iff_hasFDerivWithinAt.2 (hd.congr_fderiv ?_)
    refine ContinuousLinearMap.ext_ring ?_
    refine (?_ : _ = (1 / 2 : ℝ)).trans (one_smul ℝ (1 / 2 : ℝ)).symm
    set a : EuclideanSpace ℝ (Fin (0 + 1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))) :=
      WithLp.toLp 2 fun _ => 1 with ha
    have hS : ∑ i, WithLp.ofLp a i = 1 := by simp [ha]
    have hc := congrArg
      (fun w : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) => WithLp.ofLp w.2 0)
      (hfr y t' a 0)
    change 2 * FramedTwoPoints.sgn (F (y, t')).2 *
        ((∑ i, WithLp.ofLp a i) * WithLp.ofLp (mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1))
          (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s)) (Icc 0 1) t 1 :
            FramedTwoPoints.ECyl).2 0 +
          WithLp.ofLp (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) F (y, t') 0 :
            FramedTwoPoints.ECyl).2 0) = ∑ i, WithLp.ofLp a i at hc
    have hz : WithLp.ofLp (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) F (y, t') 0 :
        FramedTwoPoints.ECyl).2 0 = 0 := by
      rw [map_zero]
      rfl
    rw [hz, hS, ← hproj] at hc
    change FramedTwoPoints.sgn (F (y, projIcc 0 1 zero_le_one t)).2 *
      WithLp.ofLp (mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1))
          (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s)) (Icc 0 1) t 1 :
            FramedTwoPoints.ECyl).2 0 = 1 / 2
    linear_combination hc / 2
  have hd2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => g s - s / 2) ((fun _ => (0 : ℝ)) t) (Icc 0 1) t := by
    intro t ht
    exact ((hderiv t ht).sub ((hasDerivWithinAt_id t _).div_const 2)).congr_deriv (by norm_num)
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' hd2 (C := 0) (fun _ _ => by simp) 1
    ⟨zero_le_one, le_rfl⟩
  have hp0 : projIcc 0 1 zero_le_one 0 = (0 : unitInterval) :=
    projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩
  have hp1 : projIcc 0 1 zero_le_one 1 = (1 : unitInterval) :=
    projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩
  have hg0 : g 0 = 0 := by
    simp only [hg, hp0, h0 y]
    rfl
  have hg1 : g 1 = 1 := by
    simp only [hg, hp1, h1 y]
    rfl
  rw [hg0, hg1] at hb
  norm_num at hb

/-- The swap cylinder over `pt₊ ⊔ pt₊` (product framing, outgoing end `y ↦ (σ y, 1)` with `σ` the
swap of the two points, a framed bordism since `σ` preserves the framing) is not a cylinder: its
time line joins the first incoming point to the second outgoing point, which a cylinder's
obvious boundary identifications forbid.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem Cobordism.swapCylinder_not_isCylinder : ¬ FramedTwoPoints.swapCylinder.IsCylinder := by
  intro h
  apply (Cobordism.twoPoints_isCylinder h).2
  exact ⟨{ toFun := fun t => ((first, t) : FramedTwoPoints.Cyl)
           continuous_toFun := continuous_const.prodMk continuous_id
           source' := rfl
           target' := rfl }⟩

/-- The class of the cylinder framed by `∂_t ↦ 2`, which is not a cylinder
(`cylinder_two_not_isCylinder`), is the class of a cylinder (the classes do not see the speed of
the time vector): `IsCylinder` is not invariant under the relation of `CobordismClass`, and a
class may hold a cylinder although some of its members are not cylinders. A reading of the print
that asked every representative of the identity to be a cylinder would be refused by this class
wherever it is the identity (as `IdIsCylinder` makes it: `id_twoPoints_eq_of_idIsCylinder`).
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem Cobordism.exists_isCylinder_class_cylinder_two :
    ∃ V : Cobordism twoPoints twoPoints, V.IsCylinder ∧
      (Quot.mk _ V : CobordismClass twoPoints twoPoints) =
        Quot.mk _ (FramedTwoPoints.cylinder two_pos) ∧
      ¬ (FramedTwoPoints.cylinder two_pos).IsCylinder :=
  ⟨FramedTwoPoints.cylinder one_pos, Cobordism.cylinder_one_isCylinder,
    Quot.sound (FramedTwoPoints.cylinder_diffeomorphic one_pos two_pos),
    Cobordism.cylinder_two_not_isCylinder⟩

/-- Every framed cylinder `V : pt₊ ⊔ pt₊ → pt₊ ⊔ pt₊` is diffeomorphic, as a framed bordism, to the
product-framed cylinder `(pt₊ ⊔ pt₊) × [0, 1]`: the diffeomorphism of `IsCylinder` carries the
product framing to the framing of `V`, the framing clause read on the time vector (the tangent
part of a point vanishes).
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem Cobordism.cylinder_one_diffeomorphic_of_isCylinder {V : Cobordism twoPoints twoPoints}
    (h : V.IsCylinder) : (FramedTwoPoints.cylinder one_pos).Diffeomorphic V := by
  obtain ⟨F, h0, h1, hfr⟩ := h
  refine ⟨F, cylFraming one_ne_zero, cylIsotopy one_pos one_pos, funext h0, funext h1, ?_,
    fun t => ⟨(FramedTwoPoints.cylinder (convex_pos one_pos one_pos t)).restrictsTo_in,
      (FramedTwoPoints.cylinder (convex_pos one_pos one_pos t)).restrictsTo_out⟩⟩
  rintro ⟨y, t⟩ w
  have hF : MDifferentiable ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) F :=
    F.contMDiff.mdifferentiable (by simp)
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) (t : ℝ) :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one _ t.2)
  have hcomp := (hF ((y, projIcc 0 1 zero_le_one (t : ℝ)) : Cyl)).hasMFDerivAt
    |>.comp_hasMFDerivWithinAt (t : ℝ) (hasMFDerivWithinAt_timeCurve y t)
  have hdt : mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 0).prod (𝓡∂ 1))
      (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s)) (Icc 0 1) (t : ℝ) 1 =
      mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) F
        ((y, projIcc 0 1 zero_le_one (t : ℝ)) : Cyl)
        ((0 : EuclideanSpace ℝ (Fin 0)), sgn t • unitE) := by
    refine (congrArg (fun L => L (1 : ℝ)) (hcomp.mfderivWithin hU)).trans ?_
    exact congrArg (mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) F
      ((y, projIcc 0 1 zero_le_one (t : ℝ)) : Cyl))
      (one_smul ℝ (((0 : EuclideanSpace ℝ (Fin 0)), sgn t • unitE) : ECyl))
  have hp : projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) = t := projIcc_val zero_le_one t
  rw [hp] at hdt
  set a : EuclideanSpace ℝ (Fin (0 + 1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)))) :=
    WithLp.toLp 2 fun _ => sgn t * WithLp.ofLp w.2 0 with ha
  have key := hfr y t a 0
  let L : ECyl →L[ℝ] ECyl := mfderiv ((𝓡 0).prod (𝓡∂ 1)) ((𝓡 0).prod (𝓡∂ 1)) F (y, t)
  let v : ECyl := ((0 : EuclideanSpace ℝ (Fin 0)), sgn t • unitE)
  let z : ECyl := ((0 : EuclideanSpace ℝ (Fin 0)), (0 : EuclideanSpace ℝ (Fin 1)))
  have key' : (V.framing.toFraming.toTrivialization
      ⟨F (y, t), (0, (∑ i, WithLp.ofLp a i) • L v + L z)⟩).2.2 =
      ((twoPoints.framing.toFraming.toTrivialization
          ⟨y, (a, (0 : EuclideanSpace ℝ (Fin 0)))⟩).2.2,
        WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp (twoPoints.framing.toFraming.toTrivialization
          ⟨y, (a, (0 : EuclideanSpace ℝ (Fin 0)))⟩).2.1 i) := by
    refine Eq.trans ?_ key
    exact congrArg (fun X : ECyl => (V.framing.toFraming.toTrivialization
      ⟨F (y, t), (0, (∑ i, WithLp.ofLp a i) • X + L z)⟩).2.2) hdt.symm
  have hw : L w = (∑ i, WithLp.ofLp a i) • L v + L z := by
    rw [← L.map_smul, ← L.map_add]
    congr 1
    refine Prod.ext (Subsingleton.elim _ _) ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [v, z, ha, unitE]
    linear_combination (-(WithLp.ofLp w.2 0)) * sgn_mul_self t
  have hK : Module.finrank ℝ ECyl = 1 := by simp
  have hsub : Subsingleton KCyl := by
    unfold KCyl
    rw [hK]
    show Subsingleton (EuclideanSpace ℝ (Fin 0))
    infer_instance
  refine Eq.trans (congrArg (fun X : ECyl =>
    (V.framing.toFraming.toTrivialization ⟨F (y, t), (0, X)⟩).2) hw) ?_
  refine Prod.ext (hsub.elim _ _) ?_
  refine key'.trans ?_
  refine Prod.ext (Subsingleton.elim _ _) ?_
  change (WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp a i : EuclideanSpace ℝ (Fin 1)) =
    (1 * sgn t) • w.2
  ext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [ha]

/-- The class of a framed cylinder `pt₊ ⊔ pt₊ → pt₊ ⊔ pt₊` is the class of the cylinder framed by
`∂_t ↦ c`, for every `c > 0`: all framed cylinders over `pt₊ ⊔ pt₊` lie in one morphism of
`Bord^fr⟨0, 1⟩` (a class that also holds non-cylinders).
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem Cobordism.class_eq_of_isCylinder {V : Cobordism twoPoints twoPoints} (h : V.IsCylinder)
    {c : ℝ} (hc : 0 < c) :
    (Quot.mk _ V : CobordismClass twoPoints twoPoints) =
      Quot.mk _ (FramedTwoPoints.cylinder hc) :=
  (Quot.sound (Cobordism.cylinder_one_diffeomorphic_of_isCylinder h)).symm.trans
    (Quot.sound (FramedTwoPoints.cylinder_diffeomorphic one_pos hc))

end ClosedFramedManifold

namespace UnstablyFramedBordismCategory

open ClosedFramedManifold

variable {n : ℕ}

/-- `IdIsCylinder C` says exactly that for every `Y` the class of some framed cylinder `Y → Y` is
a left unit for the composition of `C` (identities being unique in a category).
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem idIsCylinder_iff (C : UnstablyFramedBordismCategory.{u} n) :
    C.IdIsCylinder ↔ ∀ Y : ClosedFramedManifold.{u} n, ∃ V : Cobordism Y Y, V.IsCylinder ∧
      ∀ (Y' : ClosedFramedManifold.{u} n) (f : CobordismClass Y Y'),
        C.comp (Quot.mk _ V) f = f := by
  constructor
  · intro h Y
    obtain ⟨V, hV, hid⟩ := h Y
    refine ⟨V, hV, fun _ f => ?_⟩
    rw [← hid]
    exact C.id_comp f
  · intro h Y
    obtain ⟨V, hV, hl⟩ := h Y
    exact ⟨V, hV, (hl Y (C.id Y)).symm.trans (C.comp_id _)⟩

/-- In a framed bordism category whose identities are cylinders, the identity of `pt₊ ⊔ pt₊` is
the class of a framed bordism joining the first incoming point to the first outgoing point and
not to the second.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem id_twoPoints_of_idIsCylinder (C : UnstablyFramedBordismCategory.{0} 0)
    (hC : C.IdIsCylinder) :
    ∃ V : Cobordism twoPoints twoPoints, C.id twoPoints = Quot.mk _ V ∧
      Joined (V.inclIn first) (V.inclOut first) ∧
      ¬ Joined (V.inclIn first) (V.inclOut second) := by
  obtain ⟨V, hV, hid⟩ := hC twoPoints
  exact ⟨V, hid, Cobordism.twoPoints_isCylinder hV⟩

/-- What a framed bordism category with cylinder identities must be at `pt₊ ⊔ pt₊`: its identity
there is the class of the cylinder framed by `∂_t ↦ c`, for every `c > 0` (the product-framed
cylinder among them). The value of `1_{pt₊ ⊔ pt₊}` is determined by `IdIsCylinder`.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
theorem id_twoPoints_eq_of_idIsCylinder (C : UnstablyFramedBordismCategory.{0} 0)
    (hC : C.IdIsCylinder) {c : ℝ} (hc : 0 < c) :
    C.id twoPoints = Quot.mk _ (FramedTwoPoints.cylinder hc) := by
  obtain ⟨V, hV, hid⟩ := hC twoPoints
  exact hid.trans (Cobordism.class_eq_of_isCylinder hV hc)

end UnstablyFramedBordismCategory

end
