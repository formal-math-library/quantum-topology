/-
The cut complex of a critical connection from fields on the pieces.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CutSpaces

/-!
# The cut complex of a critical connection

Two open pieces cover the manifold and meet in a slab about a base point.  From global fields
which on the pieces and on the slab are the velocities of the two sides, parallel functions, forms
with given periods, their curvature and primitives of the jumps of the velocities, the
infinitesimal gauge action, its adjoint and the Hessian on forms form a complex cut along the
slab.  It is exact as soon as closed forms on the pieces are velocities up to based exact forms.

## Main definitions

* `FarTopology.InstantonClosed.Casson.CutFields`: the fields.
* `FarTopology.InstantonClosed.Casson.CutFields.cutData`: the complex.

## Main results

* `FarTopology.InstantonClosed.Casson.CutFields.isExact_cutData`: exactness.
-/

open Set Module InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F₀ F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃]

/-- The value of a function at a point, in coordinates. -/
def fieldValue (coord : ℍ[ℝ] →ₗ[ℝ] F₀) (x : M) : functionFields e →ₗ[ℝ] F₀ :=
  coord ∘ₗ LinearMap.proj x ∘ₗ LinearMap.fst ℝ (M → ℍ[ℝ]) (Form M) ∘ₗ toPair ∘ₗ
    (functionFields e).subtype

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The value at a point of a piece is read on the piece. -/
theorem vanishing_le_ker_fieldValue (coord : ℍ[ℝ] →ₗ[ℝ] F₀) {x : M} {S : Set M} (hx : x ∈ S) :
    vanishing (functionFields e) S ≤ LinearMap.ker (fieldValue coord x) := fun u hu => by
  show coord ((toPair u.1).1 x) = 0
  rw [show (toPair u.1).1 x = (u.1 x).1 0 from rfl, hu x hx]
  exact map_zero coord

variable {P : PerturbationFamily e} {π : P.Element} {A : Form M}

/-- **The fields of a cut critical connection**: global fields, of which only the values on the
pieces `U`, `V` and on the slab `U ∩ V` are used. -/
structure CutFields (hA : A ∈ criticalSet P π) (U V : Set M) (val : functionFields e →ₗ[ℝ] F₀)
    (F₁ F₂ F₃ : Type*)
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [NormedAddCommGroup F₂]
    [InnerProductSpace ℝ F₂] [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃] where
  /-- The first map of the finite complex. -/
  J : F₀ →ₗ[ℝ] F₁
  /-- The second map. -/
  D : F₁ →ₗ[ℝ] F₂
  /-- The last map. -/
  R : F₂ →ₗ[ℝ] F₃
  /-- The velocity on the first piece. -/
  velU : F₁ →ₗ[ℝ] formFields e
  /-- The velocity on the second piece. -/
  velV : F₁ →ₗ[ℝ] formFields e
  /-- The parallel extension over the first piece. -/
  parU : F₀ →ₗ[ℝ] functionFields e
  /-- The parallel extension over the second piece. -/
  parV : F₀ →ₗ[ℝ] functionFields e
  /-- Forms with given periods on the slab. -/
  cut : F₂ →ₗ[ℝ] formFields e
  /-- The exact part of the jump of the velocities on the slab. -/
  gap : F₁ →ₗ[ℝ] functionFields e
  /-- The curvature at the puncture. -/
  punct : F₃ →ₗ[ℝ] formFields e
  /-- The finite complex composes to zero. -/
  D_J : ∀ a, D (J a) = 0
  /-- Parallel extensions take their vector at the base point. -/
  val_parU : ∀ a, val (parU a) = a
  /-- The same on the second piece. -/
  val_parV : ∀ a, val (parV a) = a
  /-- They move the sides by conjugation. -/
  gauge_parU : ∀ a, ∀ x ∈ U, (gaugeEnd hA.1 (parU a)).1 x = (velU (J a)).1 x
  /-- The same on the second piece. -/
  gauge_parV : ∀ a, ∀ x ∈ V, (gaugeEnd hA.1 (parV a)).1 x = (velV (J a)).1 x
  /-- The exact part is based. -/
  val_gap : ∀ f, val (gap f) = 0
  /-- The jump of the velocities has the periods `D`. -/
  gauge_gap : ∀ f, ∀ x ∈ U ∩ V,
    (gaugeEnd hA.1 (gap f)).1 x = (velU f - velV f - cut (D f)).1 x
  /-- Only the form with no periods is based exact. -/
  eq_zero_cut : ∀ z γ, val γ = 0 → (∀ x ∈ U ∩ V, (gaugeEnd hA.1 γ).1 x = (cut z).1 x) → z = 0
  /-- Its linearised equation leaves the curvature at the puncture. -/
  hessian_cut : ∀ z, ∀ x ∈ U ∩ V, (formHessian P π hA.1 (cut z)).1 x = (punct (R z)).1 x
  /-- That curvature is closed. -/
  adjoint_punct : ∀ w, ∀ x ∈ U ∩ V, (gaugeAdjoint hA.1 (punct w)).1 x = 0

namespace CutFields

variable {hA : A ∈ criticalSet P π} {U V : Set M} {val : functionFields e →ₗ[ℝ] F₀}
  (c : CutFields hA U V val F₁ F₂ F₃) (hU : IsOpen U) (hV : IsOpen V)

omit [T2Space M] in
/-- A left inverse of the forms with given periods which kills based exact forms. -/
theorem exists_periods (hev : vanishing (functionFields e) (U ∩ V) ≤ LinearMap.ker val) :
    ∃ per : Restrictions (formFields e) (U ∩ V) →ₗ[ℝ] F₂,
      (∀ η, (vanishing (functionFields e) (U ∩ V)).liftQ val hev η = 0 →
        per ((isLocalOn_gaugeEnd hA.1 (hU.inter hV)).onPiece η) = 0) ∧
      ∀ z, per (restrict (formFields e) (U ∩ V) (c.cut z)) = z := by
  let W := (LinearMap.ker ((vanishing (functionFields e) (U ∩ V)).liftQ val hev)).map
    (isLocalOn_gaugeEnd hA.1 (hU.inter hV)).onPiece
  have hinj : LinearMap.ker (W.mkQ ∘ₗ restrict (formFields e) (U ∩ V) ∘ₗ c.cut) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    obtain ⟨η, hη, he⟩ := (Submodule.Quotient.mk_eq_zero W).1 hz
    induction η using Submodule.Quotient.induction_on with | H γ => ?_
    exact c.eq_zero_cut z γ hη (restrict_eq_iff.1 he)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨g ∘ₗ W.mkQ, fun η hη => ?_, fun z => LinearMap.congr_fun hg z⟩
  exact (congrArg g ((Submodule.Quotient.mk_eq_zero W).2 ⟨η, hη, rfl⟩)).trans (map_zero g)

variable (hcov : U ∪ V = univ) (hev : vanishing (functionFields e) (U ∩ V) ≤ LinearMap.ker val)
  (hPU : IsLocalOn (formHessian P π hA.1) U) (hPV : IsLocalOn (formHessian P π hA.1) V)

/-- **The complex cut along the slab.** -/
def cutData : CutData (functionFields e) (formFields e) F₀ F₁ F₂ F₃
    (Restrictions (functionFields e) U) (Restrictions (functionFields e) V)
    (Restrictions (functionFields e) (U ∩ V)) (Restrictions (formFields e) U)
    (Restrictions (formFields e) V) (Restrictions (formFields e) (U ∩ V)) where
  d := gaugeEnd hA.1
  δ := gaugeAdjoint hA.1
  P := formHessian P π hA.1
  J := c.J
  D := c.D
  R := c.R
  rU₀ := restrict _ U
  rV₀ := restrict _ V
  rU₁ := restrict _ U
  rV₁ := restrict _ V
  sU₀ := restrictMap _ inter_subset_left
  sV₀ := restrictMap _ inter_subset_right
  sU₁ := restrictMap _ inter_subset_left
  sV₁ := restrictMap _ inter_subset_right
  dU := (isLocalOn_gaugeEnd hA.1 hU).onPiece
  dV := (isLocalOn_gaugeEnd hA.1 hV).onPiece
  dS := (isLocalOn_gaugeEnd hA.1 (hU.inter hV)).onPiece
  PU := hPU.onPiece
  PV := hPV.onPiece
  δU := (isLocalOn_gaugeAdjoint hA.1 hU).onPiece
  δV := (isLocalOn_gaugeAdjoint hA.1 hV).onPiece
  ev := (vanishing (functionFields e) (U ∩ V)).liftQ val hev
  per := (c.exists_periods hU hV hev).choose
  velU := restrict _ U ∘ₗ c.velU
  velV := restrict _ V ∘ₗ c.velV
  parU := restrict _ U ∘ₗ c.parU
  parV := restrict _ V ∘ₗ c.parV
  cutU := restrict _ U ∘ₗ c.cut
  cutV := 0
  gapU := restrict _ U ∘ₗ c.gap
  gapV := 0
  punctU := restrict _ U ∘ₗ c.punct
  punctV := 0
  inner_δ := inner_gaugeAdjoint hA.1
  inner_P := inner_formHessian P π hA.1
  P_d := formHessian_gaugeEnd P π hA
  D_J := c.D_J
  glued₀ := isGlued_restrict mem_functionFields_iff_forall hU hV hcov
  glued₁ := isGlued_restrict mem_formFields_iff_forall hU hV hcov
  dU_rU _ := rfl
  dV_rV _ := rfl
  dS_sU a := (isLocalOn_gaugeEnd hA.1 hU).onPiece_restrictMap _ inter_subset_left a
  dS_sV a := (isLocalOn_gaugeEnd hA.1 hV).onPiece_restrictMap _ inter_subset_right a
  PU_rU _ := rfl
  PV_rV _ := rfl
  δU_rU _ := rfl
  δV_rV _ := rfl
  δU_PU b := by
    induction b using Submodule.Quotient.induction_on with
    | H b => exact (congrArg (restrict _ U) (gaugeAdjoint_formHessian P π hA b)).trans (map_zero _)
  δV_PV b := by
    induction b using Submodule.Quotient.induction_on with
    | H b => exact (congrArg (restrict _ V) (gaugeAdjoint_formHessian P π hA b)).trans (map_zero _)
  ev_parU := c.val_parU
  ev_parV := c.val_parV
  dU_parU a := restrict_eq_iff.2 (c.gauge_parU a)
  dV_parV a := restrict_eq_iff.2 (c.gauge_parV a)
  per_dS := (c.exists_periods hU hV hev).choose_spec.1
  per_cut z := by
    rw [LinearMap.zero_apply, map_zero, sub_zero]
    exact (c.exists_periods hU hV hev).choose_spec.2 z
  ev_gap f := by
    rw [LinearMap.zero_apply, map_zero, sub_zero]
    exact c.val_gap f
  dS_gap f := by
    simp only [LinearMap.zero_apply, map_zero, sub_zero, LinearMap.comp_apply,
      restrictMap_restrict, IsLocalOn.onPiece_restrict]
    rw [← map_sub, ← map_sub]
    exact restrict_eq_iff.2 (c.gauge_gap f)
  punct_eq z := by
    simp only [LinearMap.zero_apply, map_zero, sub_zero, LinearMap.comp_apply,
      IsLocalOn.onPiece_restrict, map_sub, restrictMap_restrict, sub_eq_zero]
    exact restrict_eq_iff.2 (c.hessian_cut z)
  punct_δ w := by
    simp only [LinearMap.zero_apply, map_zero, LinearMap.comp_apply,
      IsLocalOn.onPiece_restrict, restrictMap_restrict]
    rw [← map_zero (restrict (functionFields e) (U ∩ V)), restrict_eq_iff]
    exact c.adjoint_punct w

/-- **The cut complex is exact** if closed pairs are velocities up to based exact forms and based
parallel functions vanish on the slab. -/
theorem isExact_cutData
    (hdec : ∀ a b : formFields e, (∀ x ∈ U, (formHessian P π hA.1 a).1 x = 0) →
      (∀ x ∈ V, (formHessian P π hA.1 b).1 x = 0) →
      ∃ γU γV f, val γU = 0 ∧ val γV = 0 ∧
        (∀ x ∈ U, a.1 x = (gaugeEnd hA.1 γU + c.velU f).1 x) ∧
        ∀ x ∈ V, b.1 x = (gaugeEnd hA.1 γV + c.velV f).1 x)
    (hzero : ∀ γ, val γ = 0 → (∀ x ∈ U ∩ V, (gaugeEnd hA.1 γ).1 x = 0) →
      ∀ x ∈ U ∩ V, γ.1 x = 0) :
    (c.cutData hU hV hcov hev hPU hPV).IsExact := by
  refine ⟨fun a b ha hb => ?_, fun η h0 hd => ?_⟩
  · induction a using Submodule.Quotient.induction_on with | H a => ?_
    induction b using Submodule.Quotient.induction_on with | H b => ?_
    obtain ⟨γU, γV, f, hU0, hV0, eU, eV⟩ :=
      hdec a b (restrict_eq_iff.1 (ha.trans (map_zero (restrict _ U)).symm))
        (restrict_eq_iff.1 (hb.trans (map_zero (restrict _ V)).symm))
    exact ⟨restrict _ U γU, restrict _ V γV, f, hU0, hV0,
      (restrict_eq_iff.2 eU).trans (map_add _ _ _), (restrict_eq_iff.2 eV).trans (map_add _ _ _)⟩
  · induction η using Submodule.Quotient.induction_on with | H γ => ?_
    exact (restrict_eq_iff.2 (hzero γ h0
      (restrict_eq_iff.1 (hd.trans (map_zero (restrict _ _)).symm)))).trans
        (map_zero (restrict _ _))

end CutFields

end FarTopology.InstantonClosed.Casson

end
