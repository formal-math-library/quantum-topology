/-
The balance and the degree on the meridian disc of an adapted field.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.ExteriorRim
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeSeifert

/-!
# Adapted fields

A field adapted to a surgery gluing by positive tubes runs against the cores in the new solid
tori.  On the rim it is minus the axis in the frames, on a meridian disc its degree is that of
the turn, one, and its balance is the linking of the zeros of the transverse field with the
component: the charge.

## Main results

* `Canon.Link.IsChargeField.isRimConstant`
* `Canon.Link.IsChargeField.hasBalance`
* `Canon.Link.IsChargeField.hasDiscDegree`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Metric Function

namespace Canon.Link.IsChargeField

open FieldDegree IsSurgeryGluing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L C : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {v : NonsingularVectorField 3 M}
  {w : ∀ x : M, TangentSpace (𝓡 3) x}
  (g : L.IsSurgeryGluing o τ ψ σ) (hc : L.IsChargeField τ ψ σ v w C)
  (hs : ∀ i, tubeSign (τ i) = 1)
include g hc hs

/-- In the new solid tori the field runs against the axis. -/
theorem coordField_left (i : Fin L.numComponents) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) :
    coordField (σ i) (fun q => v q) p = -axis := by
  rw [axis, neg_vec, neg_zero]
  refine g.coordField_eq ((hc.2.1 i p hp).trans ?_)
  rw [hs i, ← map_smul]
  simp only [Prod.smul_mk, smul_eq_mul, neg_mul, one_mul, smul_zero]
  rfl

omit hs in
/-- In the new solid tori the transverse field is radial. -/
theorem coordField_right (i : Fin L.numComponents) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) :
    coordField (σ i) w p = vec 0 p.2 :=
  g.coordField_eq (hc.2.2.1 i p hp)

/-- On the rim the adapted field is minus the axis. -/
theorem isRimConstant {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    g.IsRimConstant hr (pullVector (ψ ∘ toSphereThree) fun q => v q) (-axis) := by
  refine ⟨fun i a => ?_, fun j a => ?_⟩
  · rw [g.pullVector_longPoint i hr, hc.coordField_left g hs i (by
      simpa [Circle.norm_coe, abs_of_pos hr] using hr1), twisted_apply, rot_neg_axis]
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
    rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, g.pullVector_merPoint j hr,
      hc.coordField_left g hs j (by simpa [abs_of_pos hr] using hr1)]

/-- On a meridian disc an adapted field has the degree of the turn. -/
theorem hasDiscDegree (i : Fin L.numComponents) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {W : C(ℂ, E3)}
    (hW : ∀ z : ℂ, ‖z‖ ≤ 1 →
      W z = coordField (σ i) (fun q => v q) (0, (r : ℂ) * z)) :
    HasDiscDegree (g.longFrame i hr) W (-axis) 1 :=
  HasDiscDegree.of_radial_neg_axis (g.isFrame_longFrame i hr) (ContinuousMap.const ℝ (-axis))
    (fun a t ht => by
      have hn : ‖(t : ℂ) * a‖ ≤ 1 := by simp [Circle.norm_coe, abs_of_nonneg ht.1, ht.2]
      rw [hW _ hn, hc.coordField_left g hs i]
      · simp [rot_neg_axis]
      · calc ‖(r : ℂ) * ((t : ℂ) * a)‖ = r * ‖(t : ℂ) * a‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
          _ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hr.le hn) hr1)
    (fun _ _ => neg_axis_ne_zero) rfl (g.hasTurnDegree_longFrame i hr (hs i))

omit hc hs
/-- **The turn raised to the half turn.**  Raising the weight of a turn to one changes the degree
on the chain by the turn along the rim, if that is constant in the frames. -/
theorem _root_.Canon.Link.IsSurgeryGluing.degreeClass_neg_sub_turned (i : Fin L.numComponents)
    (c : Fin L.numComponents → ℤ) {r : ℝ} (hr : 0 < r) {Z : Set E3} {V U : E3 → E3}
    {ρ : E3 → ℝ} (hT : IsTurn L.complement Z V U ρ) {S : singularChains E3 2}
    (hS : S ∈ chainsWithin L.complement 2)
    (hSb : singularBoundary E3 1 S = tubeBoundary g.tubes i c r)
    (hrim : ∀ a x, g.rimLoop i r a x ∈ L.complement ∧ ρ (g.rimLoop i r a x) = 0)
    (γ : C(ℝ, E3)) (hγ : ∀ t, γ t ≠ 0)
    (hval : ∀ a x (t : ℝ), Real.cos (π * t) • V (g.rimLoop i r a x) +
      Real.sin (π * t) • U (g.rimLoop i r a x) = g.rimFrame i hr a (x, γ t)) :
    degreeClass (fieldPush (fun x => -V x) 2 S) -
        degreeClass (fieldPush (FieldDegree.turnedField V U ρ) 2 S) =
      g.rimArc i c hr (γ 0) (γ 1) := by
  let G : C(↥L.complement × ℝ, E3) :=
    ⟨fun q => Real.cos (π * ((1 - q.2) * ρ q.1 + q.2)) • V q.1 +
      Real.sin (π * ((1 - q.2) * ρ q.1 + q.2)) • U q.1, by
      have hV : Continuous fun x : L.complement => V x := hT.continuousOn_left.domRestrict
      have hU : Continuous fun x : L.complement => U x := hT.continuousOn_right.domRestrict
      have hρ : Continuous fun x : L.complement => ρ x := hT.continuousOn_weight.domRestrict
      have hw : Continuous fun q : ↥L.complement × ℝ => π * ((1 - q.2) * ρ q.1 + q.2) :=
        continuous_const.mul (((continuous_const.sub continuous_snd).mul
          (hρ.comp continuous_fst)).add continuous_snd)
      exact ((Real.continuous_cos.comp hw).smul (hV.comp continuous_fst)).add
        ((Real.continuous_sin.comp hw).smul (hU.comp continuous_fst))⟩
  have hG : ∀ q, G q ≠ 0 := fun q h0 => by
    by_cases hq : (q.1 : E3) ∈ Z
    · refine hT.ne_zero _ q.1.2 ?_
      have e : (1 - q.2) * ρ q.1 + q.2 = 1 := by
        rw [(hT.weight_eq_one _ hq).self_of_nhds]; ring
      change Real.cos (π * ((1 - q.2) * ρ q.1 + q.2)) • V q.1 + _ = 0 at h0
      rw [e] at h0
      simpa using h0
    · obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hT.independent _ q.1.2 hq) _ _ h0
      have := Real.sin_sq_add_cos_sq (π * ((1 - q.2) * ρ q.1 + q.2))
      rw [h1, h2] at this
      norm_num at this
  let l : Option (Fin L.numComponents) → C(Circle, ↥L.complement) := fun a =>
    ⟨fun x => ⟨g.rimLoop i r a x, (hrim a x).1⟩, (g.rimLoop i r a).continuous.subtype_mk _⟩
  rw [g.degreeClass_sub_eq_rimSum i c (f := FieldDegree.turnedField V U ρ)
    (f' := fun x => -V x) G hG (fun y => by simp [G, FieldDegree.turnedField])
    (fun y => by simp [G]) hS hSb l fun _ _ => rfl, g.rimArc_eq_rimSum]
  refine Finset.sum_congr rfl fun a _ => congrArg (rimCoef c a • ·) ?_
  refine cylinderClass_eq_arcClass (g.isFrame_rimFrame i hr a) γ (fun x t _ => ?_)
    (fun t _ => hγ t) rfl rfl singularBoundary_circleCycle
  rw [← hval]
  show Real.cos (π * ((1 - t) * ρ (g.rimLoop i r a x) + t)) • V (g.rimLoop i r a x) +
    Real.sin (π * ((1 - t) * ρ (g.rimLoop i r a x) + t)) • U (g.rimLoop i r a x) = _
  rw [(hrim a x).2, mul_zero, zero_add]

include hc hs

/-- The balance of an adapted field is the charge. -/
theorem hasBalance (h : ∀ i j, AreDisjointLoops (C.curve j) (L.curve i))
    (i : Fin L.numComponents) (c : Fin L.numComponents → ℤ) {r : ℝ} (hr : 0 < r)
    (hr4 : r < 1 / 4) {S : singularChains E3 2} (hS : S ∈ chainsWithin L.complement 2)
    (hSb : singularBoundary E3 1 S = tubeBoundary g.tubes i c r) :
    g.HasBalance i c hr (pullVector (ψ ∘ toSphereThree) fun q => v q) S (-axis)
      (locusCharge L C h i) := by
  have hT := hc.isTurn g
  -- a filling of the boundary
  have hl := g.tubes.tubeBoundary_mem_thinCollar i c hr hr4
  obtain ⟨cb, hcb, hb⟩ := g.tubes.exists_filling g.tubes.tubeSign_ne_zero hl
    (singularBoundary_tubeBoundary g.tubes i c r)
  have hbV : singularBoundary E3 1 cb = fieldPush (pullVector (ψ ∘ toSphereThree) fun q => v q) 1
      (singularBoundary E3 1 S) := by
    rw [hb, hSb]
    exact fieldPush_congr
      ((hc.eqOn_collarField g).mono (thinCollar_mono (by norm_num))).symm hl
  have hbT : singularBoundary E3 1 cb = fieldPush (FieldDegree.turnedField
      (pullVector (ψ ∘ toSphereThree) fun q => v q) (pullVector (ψ ∘ toSphereThree) w)
      (turnWeight τ)) 1 (singularBoundary E3 1 S) :=
    hbV.trans (fieldPush_congr (fun x hx => by
      simp [FieldDegree.turnedField, g.tubes.turnWeight_eq_zero hx]) (hSb ▸ hl))
  have deg : ∀ {F : E3 → E3}, ContinuousOn F L.complement → (∀ x ∈ L.complement, F x ≠ 0) →
      singularBoundary E3 1 cb = fieldPush F 1 (singularBoundary E3 1 S) →
      HasDegree (degreeClass (fieldPush F 2 S) - degreeClass cb) (fieldInvariant F S cb 0) := by
    intro F hF hF0 hFb
    refine ⟨fieldPush F 2 S - cb, sub_mem (fieldPush_mem hF (fun x hx => hF0 x hx) hS) hcb,
      by rw [map_sub, singularBoundary_fieldPush hF hS, hFb, sub_self], ?_,
      QuotientAddGroup.mk_sub _ _ _⟩
    simp [fieldInvariant]
  have hpart := (deg hT.continuousOn_left hT.ne_zero hbV).sub
    (deg hT.continuousOn_turnedField (fun x hx => hT.turnedField_ne_zero hx) hbT)
  rw [hc.fieldInvariant_sub_turned_tubeBoundary g h hr hr4 hS hSb hcb hbV, sub_sub_sub_cancel_right]
    at hpart
  -- the rim
  have hr1 : r < 1 := by linarith
  have key : ∀ k t (z : ℂ), ‖z‖ = r → τ k (t, z) ∈ L.complement ∧ turnWeight τ (τ k (t, z)) = 0 :=
    fun k t z hz => ⟨g.tubes.apply_notMem_image t (norm_pos_iff.1 (hz ▸ hr)),
      g.tubes.turnWeight_eq_zero ⟨k, (t, z), norm_pos_iff.1 (hz ▸ hr), hz.trans_lt hr4, rfl⟩⟩
  let γ : C(ℝ, E3) :=
    ⟨fun t => Real.cos (π * t) • (-axis) + Real.sin (π * t) • vec 0 (r : ℂ), by fun_prop⟩
  have hγ : ∀ t, γ t = vec (-Real.cos (π * t)) ((Real.sin (π * t) * r : ℝ) : ℂ) := fun t => by
    simp [γ, axis, vec, ← map_smul, ← map_neg, ← map_add]
  have harc := g.degreeClass_neg_sub_turned i c hr hT hS hSb
    (fun a x => by
      cases a with
      | none => exact key i (Complex.arg x / (2 * π)) _ (by simp [abs_of_pos hr])
      | some j => exact key j 0 _ (by simp [Circle.norm_coe, abs_of_pos hr]))
    γ (fun t h0 => by
      obtain ⟨h1, h2⟩ := vec_eq_zero.1 ((hγ t).symm.trans h0)
      have := Real.sin_sq_add_cos_sq (π * t)
      rw [neg_eq_zero.1 h1, (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 h2)).resolve_right hr.ne']
        at this
      norm_num at this)
    (fun a x t => by
      cases a with
      | none =>
        have hp : ‖((0 : ℝ), (r : ℂ) * x).2‖ < 1 := by
          simpa [Circle.norm_coe, abs_of_pos hr] using hr1
        show _ • pullVector _ _ (g.longPoint i r x) + _ • pullVector _ _ (g.longPoint i r x) =
          twisted (g.longFrame i hr) (x, γ t)
        rw [g.pullVector_longPoint i hr, g.pullVector_longPoint i hr,
          hc.coordField_left g hs i hp, hc.coordField_right g i hp, twisted_apply, hγ, rot_vec]
        show _ • solidReadMap ψ (σ i) _ _ _ + _ • solidReadMap ψ (σ i) _ _ _ =
          solidReadMap ψ (σ i) _ _ _
        rw [← map_smul, ← map_smul, ← map_add]
        refine congrArg _ ?_
        simp [axis, vec, ← map_smul, ← map_neg, ← map_add, mul_comm, mul_assoc]
      | some j =>
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
        have hp : ‖((θ / (2 * π) : ℝ), (r : ℂ)).2‖ < 1 := by simpa [abs_of_pos hr] using hr1
        show _ • pullVector _ _ (g.merPoint j r (Circle.exp θ)) +
            _ • pullVector _ _ (g.merPoint j r (Circle.exp θ)) =
          g.merFrame j hr (Circle.exp θ, γ t)
        rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, g.pullVector_merPoint j hr,
          g.pullVector_merPoint j hr, hc.coordField_left g hs j hp, hc.coordField_right g j hp]
        show _ • solidReadMap ψ (σ j) _ _ _ + _ • solidReadMap ψ (σ j) _ _ _ =
          solidReadMap ψ (σ j) _ _ (γ t)
        rw [← map_smul, ← map_smul, ← map_add]
        rfl)
  rw [show γ 0 = -axis by simp [γ], show γ 1 = axis by simp [γ]] at harc
  show HasDegree _ _
  rw [neg_neg, ← harc]
  convert hpart using 1
  abel

end Canon.Link.IsChargeField
