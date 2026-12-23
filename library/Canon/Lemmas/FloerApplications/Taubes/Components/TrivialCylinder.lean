/-
The trivial cylinder over the elliptic axis of the twist tube is a rigid current of sign one.
-/
import Canon.Lemmas.FloerApplications.Taubes.Components.Currents
import Canon.Lemmas.FloerApplications.Taubes.TwistCurrent
import Canon.Lemmas.FloerApplications.Taubes.TwistSpectator
import Canon.Lemmas.Manifold3.ReebReturn

/-!
# The trivial cylinder in a current

The trivial cylinder over the axis of the twist tube is rigid, and its sign is one.  A current keeps
its sign when that cylinder is joined to it.

## Main definitions

* `FarFloer.Taubes.renameEquiv`: sections along copies of one curve, with other names.

## Main results

* `FarFloer.Taubes.TwistCylinder.isRigidSign_cylinder`: the sign of the trivial cylinder.
* `FarFloer.Taubes.TwistCylinder.isGivenSign_add_cylinder`: a current keeps its sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact SingularInstanton FarTopology.InstantonClosed

noncomputable section

namespace FarFloer.Taubes

section Rename

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι κ : Type*}

/-- Sections and forms along copies of one curve correspond when the copies get other names. -/
def renameEquiv (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (e : ι ≃ κ)
    (v : Parametrisation M) : BorderEquiv (normalSections α J fun _ : ι => v)
      (normalTargets α J fun _ : ι => v) (normalForms fun _ : ι => v)
      (normalSections α J fun _ : κ => v) (normalTargets α J fun _ : κ => v)
      (normalForms fun _ : κ => v) where
  unknown := LinearEquiv.funCongrLeft ℝ (v.Domain → ℝ × Space) e.symm
  rhs := LinearEquiv.funCongrLeft ℝ (v.Domain → ℂ →L[ℝ] ℝ × Space) e.symm
  mem_unknown η := ⟨fun h k => by obtain ⟨l, rfl⟩ := e.symm.surjective k; exact h l,
    fun h k => h (e.symm k)⟩
  mem_rhs f := ⟨fun h k => by obtain ⟨l, rfl⟩ := e.symm.surjective k; exact h l,
    fun h k => h (e.symm k)⟩
  mem_form q := by
    let E := LinearEquiv.funCongrLeft ℝ (v.Domain → ℝ × Space) e.symm
    constructor
    · rintro ⟨k, z, hz, w, h⟩
      refine ⟨e.symm k, z, hz, w, funext fun η => ?_⟩
      exact (congrArg q (E.symm_apply_apply η)).symm.trans (congrFun h (E η))
    · rintro ⟨k, z, hz, w, rfl⟩
      exact ⟨e k, z, hz, w, rfl⟩

/-- The normal operators correspond. -/
theorem renameEquiv_normalOperator {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (e : ι ≃ κ)
    (v : Parametrisation M) (b : ι → v.Domain → ℝ) (η : SectionAlong fun _ : ι => v) :
    normalOperator α J (fun _ => v) (fun k => b (e.symm k)) ((renameEquiv α J e v).unknown η) =
      (renameEquiv α J e v).rhs (normalOperator α J (fun _ => v) b η) :=
  rfl

end Rename

namespace TwistCylinder

open SaddleCylinder (cylinder)
open AreaTube (origin far)

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

variable {κ : Type*} [Unique κ]

section Borders

variable {b c : Border (SectionAlong fun _ : κ => cylinder) (FormAlong fun _ : κ => cylinder)}

/-- A border without unknowns and equations is the empty one, with other names. -/
theorem push_emptyAlong (hb : b.m = 0 ∧ b.n = 0) :
    (renameEquiv (form 1) (str 1) (Equiv.ofUnique Unit κ) cylinder).push emptyAlong = b :=
  eq_of_level_zero ⟨rfl, rfl⟩ hb

/-- The operators of one cylinder correspond. -/
theorem renameEquiv_cylinder (s : κ → cylinder.Domain → ℝ)
    (η : SectionAlong fun _ : Unit => cylinder) :
    normalOperator (form 1) (str 1) (fun _ => cylinder) s
        ((renameEquiv (form 1) (str 1) (Equiv.ofUnique Unit κ) cylinder).unknown η) =
      (renameEquiv (form 1) (str 1) (Equiv.ofUnique Unit κ) cylinder).rhs
        (normalOperator (form 1) (str 1) (fun _ => cylinder) (fun _ => s default) η) := by
  rw [← renameEquiv_normalOperator]
  exact congrArg (fun s => normalOperator _ _ _ s _)
    (funext fun k => congrArg s (Unique.eq_default k))

/-- Every border without unknowns and equations frames the normal operators of the cylinder. -/
theorem isFraming_of_level_zero (hb : b.m = 0 ∧ b.n = 0) (s : κ → cylinder.Domain → ℝ) :
    b.IsFraming (normalOperator (form 1) (str 1) (fun _ => cylinder) s)
      (normalSections (form 1) (str 1) fun _ => cylinder)
      (normalTargets (form 1) (str 1) fun _ => cylinder) (normalForms fun _ => cylinder) := by
  rw [← push_emptyAlong hb]
  exact (BorderEquiv.isFraming_push_iff _ (renameEquiv_cylinder s) _).2 (isFraming_emptyAlong _)

/-- Borders without unknowns and equations are carried to each other with the sign one. -/
theorem transportSign_of_level_zero (hb : b.m = 0 ∧ b.n = 0) (hc : c.m = 0 ∧ c.n = 0)
    (s : ℝ → κ → cylinder.Domain → ℝ) :
    TransportSign (fun r => normalOperator (form 1) (str 1) (fun _ => cylinder) (s r))
      (normalSections (form 1) (str 1) fun _ => cylinder)
      (normalTargets (form 1) (str 1) fun _ => cylinder) (normalForms fun _ => cylinder) b c 1 := by
  have h := transportSign_emptyAlong fun r _ => s r default
  obtain ⟨-, F, hF⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
  rw [← push_emptyAlong hb, ← push_emptyAlong hc]
  refine BorderEquiv.transportSign_push _ (fun w hw w' hw' => ?_) (hF ▸ F.zero_mem)
    (fun r => renameEquiv_cylinder (s r)) h
  rw [← hF] at hw hw' ⊢
  exact F.sub_mem hw hw'

end Borders

variable (κ) in
/-- The labels of the ends of the cylinder: both run once round the axis, without a turn. -/
def endLabels : EndLabels fun _ : κ => cylinder := fun _ x =>
  (endSign x, range SaddleTube.axis, 1, 0)

/-- The labels are those of the ends, and each list has one end. -/
theorem isOrderedLabelling_endLabels : (endLabels κ).IsOrderedLabelling TwistModel.orientationData
    [⟨default, origin⟩] [⟨default, far⟩] := by
  have hflow : ∀ φ, IsReebFlow (form 1) φ → ∀ x ∈ some (SaddleTube.axis 0), ∀ a,
      φ a x = SaddleTube.axis a := fun φ hφ x hx a => by
    obtain rfl := Option.some_injective _ hx
    rw [Reeb.flow_unique (TwistTube.isContactForm_twistForm 1) hφ (TwistModel.isReebFlow_flow 1),
      TwistModel.flow_axis, zero_add]
  have hend : ∀ x ∈ cylinder.punctures,
      cylinder.IsEnd (form 1) x (endSign x) (range SaddleTube.axis) 1 ∧ ∀ r t : ℝ, 0 < r →
        (cylinder.map (cylinder.endPoint x (endSign x) (r, t))).2 = SaddleTube.axis t :=
      fun x hx => by
    rcases mem_punctures_iff.1 hx with rfl | rfl
    · rw [endSign_origin]
      exact ⟨(isEnd_cylinder 1).1, fun r t hr => congrArg Prod.snd (map_endPoint hr t).1⟩
    · rw [endSign_far]
      exact ⟨(isEnd_cylinder 1).2, fun r t hr => congrArg Prod.snd (map_endPoint hr t).2⟩
  refine ⟨fun k x hx => ⟨(hend x hx).1, fun φ hφ y hy W hW => ?_⟩,
    ⟨List.nodup_singleton _, fun e => ?_, List.pairwise_singleton _ _⟩,
    List.nodup_singleton _, fun e => ?_, List.pairwise_singleton _ _⟩
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) t
    refine subset_of_mem_nhdsSet hW (((hend x hx).2 r t hr).trans ?_)
    refine Eq.trans ?_ (hflow φ hφ y hy _).symm
    change SaddleTube.axis t = SaddleTube.axis (((1 : ℕ) : ℝ) * 1 * (t + 0))
    simp
  · obtain ⟨k, x⟩ := e
    obtain rfl := Unique.eq_default k
    exact List.mem_singleton.trans ⟨fun h => mem_punctures_and_endSign_iff.2.2
      (eq_of_heq (Sigma.mk.inj_iff.1 h).2), fun h => congrArg (Sigma.mk _)
        (mem_punctures_and_endSign_iff.2.1 h)⟩
  · obtain ⟨k, x⟩ := e
    obtain rfl := Unique.eq_default k
    exact List.mem_singleton.trans ⟨fun h => mem_punctures_and_endSign_iff.1.2
      (eq_of_heq (Sigma.mk.inj_iff.1 h).2), fun h => congrArg (Sigma.mk _)
        (mem_punctures_and_endSign_iff.1.1 h)⟩

/-- **The trivial cylinder is rigid and has the sign one.** -/
theorem isRigidSign_cylinder : IsRigidSign TwistModel.orientationData
    (Finsupp.single (range SaddleTube.axis) 1) (Finsupp.single (range SaddleTube.axis) 1)
    cylinderCurrent 1 := by
  have hs : (cylinderCurrent).support = {univ ×ˢ range SaddleTube.axis} :=
    Finsupp.support_single _ one_ne_zero
  have : Unique ↥(cylinderCurrent).support :=
    ⟨⟨⟨_, hs ▸ Finset.mem_singleton_self _⟩⟩,
      fun k => Subtype.ext (Finset.mem_singleton.1 (hs ▸ k.2))⟩
  have h0 : (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 := ⟨rfl, rfl⟩
  refine ⟨isUnit_one, fun _ => cylinder, parametrises_cylinder 1, fun _ _ => injective_curveDeriv,
    endLabels _, _, _, ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩,
    ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩, isOrderedLabelling_endLabels, rfl, rfl,
    isFraming_of_level_zero h0 _, ?_, 0, fun T _ => transportSign_of_level_zero
      (withEnds_level _ _ h0 _) (withEnds_level _ _ h0 _) _⟩
  exact ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0, eq_of_level_zero ⟨rfl, rfl⟩ ⟨rfl, rfl⟩,
    fun _ _ i => i.elim0, isFraming_of_level_zero h0 _⟩

/-- The axis is not hyperbolic: its return map is a rotation. -/
theorem not_isHyperbolicOrbit_axis : ¬ IsHyperbolicOrbit (form 1) (range SaddleTube.axis) := by
  intro hC
  obtain ⟨v, r, hv, hr, hr', hker, h⟩ := (Reeb.isHyperbolicOrbit_range_iff
    (TwistTube.isContactForm_twistForm 1) (TwistModel.isReebFlow_flow 1) (isReebOrbit_axis 1)).1 hC
  have e2 : v 2 = 0 := (pairing_axis 1 0 0 v).2.2.symm.trans hker
  have e := (TwistTube.mfderiv_flow 1 1 (SaddleTube.axis 0) v).symm.trans h
  have e0 : Real.cos 1 * v 0 + Real.sin 1 * v 1 = r * v 0 := by
    simpa using congrArg (fun w : Space => w 0) e
  have e1 : -(Real.sin 1 * v 0) + Real.cos 1 * v 1 = r * v 1 := by
    simpa using congrArg (fun w : Space => w 1) e
  have hn : (r * r - 1) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
    linear_combination
      -(Real.cos 1 * v 0 + Real.sin 1 * v 1 + r * v 0) * e0 -
        (-(Real.sin 1 * v 0) + Real.cos 1 * v 1 + r * v 1) * e1 +
          (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq 1
  rcases mul_eq_zero.1 hn with h | h
  · exact (mul_self_eq_one_iff.1 (sub_eq_zero.1 h)).elim hr hr'
  · obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    refine hv (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [pow_eq_zero_iff two_ne_zero |>.1 h0, pow_eq_zero_iff two_ne_zero |>.1 h1, e2]

/-- **A current keeps its sign when the trivial cylinder is joined to it.** -/
theorem isGivenSign_add_cylinder {p m : Set SolidTube →₀ ℕ} {𝒞 : Set (ℝ × SolidTube) →₀ ℕ} {σ : ℤ}
    (h : IsGivenSign TwistModel.orientationData p m 𝒞 σ)
    (hd : univ ×ˢ range SaddleTube.axis ∉ 𝒞.support) :
    IsGivenSign TwistModel.orientationData (p + Finsupp.single (range SaddleTube.axis) 1)
      (m + Finsupp.single (range SaddleTube.axis) 1) (𝒞 + cylinderCurrent) σ := by
  have hs : (cylinderCurrent).support = {univ ×ˢ range SaddleTube.axis} :=
    Finsupp.support_single _ one_ne_zero
  have hp : (Finsupp.single (range SaddleTube.axis) 1).support = {range SaddleTube.axis} :=
    Finsupp.support_single _ one_ne_zero
  refine mul_one σ ▸ isGivenSign_add (TwistModel.isReebFlow_flow 1) h isRigidSign_cylinder
    (hs ▸ Finset.disjoint_singleton_right.2 hd) fun C hC => ?_
  rw [hp, Finset.union_idempotent, Finset.mem_singleton] at hC
  exact hC ▸ not_isHyperbolicOrbit_axis

end TwistCylinder

end FarFloer.Taubes

end
