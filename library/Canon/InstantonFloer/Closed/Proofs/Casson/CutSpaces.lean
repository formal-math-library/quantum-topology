/-
The deformation complex of a connection restricted to open pieces.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalOrbit
import Canon.InstantonFloer.Closed.Proofs.Gluing.SliceFields
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.Cut

/-!
# The deformation complex on pieces

Functions and forms on an open piece are taken as the global ones up to those which vanish on the
piece.  Two open pieces which cover the manifold, and their overlap, then give sheaf sequences.
The infinitesimal gauge action and its adjoint are local, the Hessian on forms is local wherever
the derivative of the perturbation is, and at a critical connection the adjoint kills the
Hessian on forms, so also on each piece.

## Main definitions

* `FarTopology.InstantonClosed.Casson.Restrictions`: fields on a piece.
* `FarTopology.InstantonClosed.Casson.gaugeAdjoint`: the adjoint of the gauge action.
* `FarTopology.InstantonClosed.Casson.IsLocalOn`: operators local on a piece.

## Main results

* `FarTopology.InstantonClosed.Casson.isGlued_restrict`: the sheaf sequence.
* `FarTopology.InstantonClosed.Casson.gaugeAdjoint_formHessian`: `δ` after `P` vanishes.
* `FarTopology.InstantonClosed.Casson.isLocalOn_formHessian`: locality.
-/

open Set Module Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable {W W' : Submodule ℝ (PairFields e)} {S T : Set M}

/-- The fields of `W` which vanish on `S`. -/
def vanishing (W : Submodule ℝ (PairFields e)) (S : Set M) : Submodule ℝ W where
  carrier := {u | ∀ x ∈ S, (u : PairFields e) x = 0}
  zero_mem' x _ := rfl
  add_mem' {u v} hu hv x hx := by simp [hu x hx, hv x hx]
  smul_mem' c u hu x hx := by simp [hu x hx]

/-- The fields of `W` on the piece `S`. -/
abbrev Restrictions (W : Submodule ℝ (PairFields e)) (S : Set M) : Type _ := W ⧸ vanishing W S

/-- The restriction to a piece. -/
def restrict (W : Submodule ℝ (PairFields e)) (S : Set M) : W →ₗ[ℝ] Restrictions W S :=
  (vanishing W S).mkQ

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Equal restrictions are equal values. -/
theorem restrict_eq_iff {u v : W} :
    restrict W S u = restrict W S v ↔ ∀ x ∈ S, (u : PairFields e) x = (v : PairFields e) x := by
  refine (Submodule.Quotient.eq _).trans ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · exact sub_eq_zero.1 (by simpa using h x hx)
  · simp [h x hx]

/-- The restriction from a piece to a smaller one. -/
def restrictMap (W : Submodule ℝ (PairFields e)) (h : T ⊆ S) :
    Restrictions W S →ₗ[ℝ] Restrictions W T :=
  (vanishing W S).mapQ (vanishing W T) LinearMap.id fun _ hu x hx => hu x (h hx)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Restriction in two steps. -/
@[simp]
theorem restrictMap_restrict (h : T ⊆ S) (u : W) :
    restrictMap W h (restrict W S u) = restrict W T u := rfl

/-- A linear map of fields is **local** on `S`: the values of the image there depend on the values
there. -/
def IsLocalOn (L : W →ₗ[ℝ] W') (S : Set M) : Prop :=
  vanishing W S ≤ (vanishing W' S).comap L

/-- The operator on a piece of a local linear map. -/
def IsLocalOn.onPiece {L : W →ₗ[ℝ] W'} (h : IsLocalOn L S) :
    Restrictions W S →ₗ[ℝ] Restrictions W' S :=
  (vanishing W S).mapQ (vanishing W' S) L h

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The operator on a piece commutes with the restriction. -/
@[simp]
theorem IsLocalOn.onPiece_restrict {L : W →ₗ[ℝ] W'} (h : IsLocalOn L S) (u : W) :
    h.onPiece (restrict W S u) = restrict W' S (L u) := rfl

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Local maps commute with the restrictions to smaller pieces. -/
theorem IsLocalOn.onPiece_restrictMap {L : W →ₗ[ℝ] W'} (hS : IsLocalOn L S) (hT : IsLocalOn L T)
    (h : T ⊆ S) (a : Restrictions W S) :
    hT.onPiece (restrictMap W h a) = restrictMap W' h (hS.onPiece a) := by
  induction a using Submodule.Quotient.induction_on with
  | H u => rfl

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Values taken pointwise in a subspace glue. -/
theorem isGlued_restrict {K : Submodule ℝ imaginaryValues}
    (hW : ∀ u : PairFields e, u ∈ W ↔ ∀ x, u x ∈ K) {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) :
    IsGlued (restrict W U) (restrict W V) (restrictMap W (inter_subset_left : U ∩ V ⊆ U))
      (restrictMap W (inter_subset_right : U ∩ V ⊆ V)) := by
  classical
  refine ⟨fun v => rfl, fun v hu hv => ?_, fun a b hab => ?_⟩
  · rw [← map_zero (restrict W U), restrict_eq_iff] at hu
    rw [← map_zero (restrict W V), restrict_eq_iff] at hv
    refine Subtype.ext (FrameFields.ext' (funext fun x => ?_))
    rcases hcov.ge (mem_univ x) with hx | hx
    exacts [hu x hx, hv x hx]
  · induction a using Submodule.Quotient.induction_on with | H a => ?_
    induction b using Submodule.Quotient.induction_on with | H b => ?_
    have h : ∀ x ∈ U ∩ V, (a : PairFields e) x = (b : PairFields e) x := restrict_eq_iff.1 hab
    set f : M → imaginaryValues :=
      fun x => if x ∈ U then (a : PairFields e) x else (b : PairFields e) x with hf
    have hfU : ∀ x ∈ U, f x = (a : PairFields e) x := fun x hx => if_pos hx
    have hfV : ∀ x ∈ V, f x = (b : PairFields e) x := fun x hx => by
      by_cases hxU : x ∈ U
      · rw [hfU x hxU, h x ⟨hxU, hx⟩]
      · exact if_neg hxU
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues) ∞ f := fun x => by
      rcases hcov.ge (mem_univ x) with hx | hx
      · exact a.1.contMDiff.contMDiffAt.congr_of_eventuallyEq
          (eventuallyEq_of_mem (hU.mem_nhds hx) hfU)
      · exact b.1.contMDiff.contMDiffAt.congr_of_eventuallyEq
          (eventuallyEq_of_mem (hV.mem_nhds hx) hfV)
    have hm : FrameFields.mk e.isFrame f hs ∈ W := (hW _).2 fun x => by
      rcases hcov.ge (mem_univ x) with hx | hx
      · show f x ∈ K
        rw [hfU x hx]
        exact (hW _).1 a.2 x
      · show f x ∈ K
        rw [hfV x hx]
        exact (hW _).1 b.2 x
    exact ⟨⟨_, hm⟩, restrict_eq_iff.2 hfU, restrict_eq_iff.2 hfV⟩

/-- The components of four imaginary quaternions. -/
def valueComponent (k : Fin 4) : imaginaryValues →ₗ[ℝ] ℍ[ℝ] where
  toFun v := v.1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Forms are taken pointwise. -/
theorem mem_formFields_iff_forall (u : PairFields e) :
    u ∈ formFields e ↔ ∀ x, u x ∈ LinearMap.ker (valueComponent 0) := by
  rw [mem_formFields, funext_iff]
  rfl

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Functions are taken pointwise. -/
theorem mem_functionFields_iff_forall (u : PairFields e) :
    u ∈ functionFields e ↔ ∀ x, u x ∈ ⨅ a : Fin 3, LinearMap.ker (valueComponent a.succ) := by
  simp only [mem_functionFields, funext_iff, Submodule.mem_iInf]
  exact ⟨fun h x a => h a x, fun h a x => h x a⟩

variable {A : Form M}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The extended Hessian is local. -/
theorem extendedHessianEnd_apply_eq_zero (hA : IsConnection A) (hS : IsOpen S) {u : PairFields e}
    (hu : ∀ x ∈ S, u x = 0) {x : M} (hx : x ∈ S) : extendedHessianEnd hA u x = 0 := by
  obtain ⟨Y, -, hY⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  have hev : ⇑u =ᶠ[𝓝 x] fun _ => (0 : imaginaryValues) :=
    eventuallyEq_of_mem (hS.mem_nhds hx) hu
  rw [hY]
  simp only [systemApply, hu x hx, map_zero, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hd : Manifold.frameDeriv e.toFun i (⇑u) x = 0 := by
    simp only [Manifold.frameDeriv, hev.mfderiv_eq, mfderiv_const]
    rfl
  rw [hd, map_zero]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The gauge action is local. -/
theorem isLocalOn_gaugeEnd (hA : IsConnection A) (hS : IsOpen S) :
    IsLocalOn (gaugeEnd (e := e) hA) S := fun u hu _ hx =>
  extendedHessianEnd_apply_eq_zero hA hS (u := u.1) hu hx

/-- The projection to the functions. -/
def functionProj : PairFields e →ₗ[ℝ] functionFields e :=
  (LinearMap.id - formPart).codRestrict (functionFields e) fun u => mem_functionFields.2 <| by
    simp [toPair_formPart]

/-- The adjoint of the gauge action. -/
def gaugeAdjoint (hA : IsConnection A) : formFields e →ₗ[ℝ] functionFields e :=
  functionProj ∘ₗ extendedHessianEnd hA ∘ₗ (formFields e).subtype

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The function of the adjoint. -/
theorem toPair_gaugeAdjoint (hA : IsConnection A) (b : formFields e) :
    (toPair (gaugeAdjoint hA b : PairFields e)).1 = covAdjoint e A (toPair b.1).2 := by
  simp [gaugeAdjoint, functionProj, toPair_formPart, toPair_extendedHessianEnd, extendedHessian]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The adjoint of the gauge action is local. -/
theorem isLocalOn_gaugeAdjoint (hA : IsConnection A) (hS : IsOpen S) :
    IsLocalOn (gaugeAdjoint (e := e) hA) S := fun u hu x hx => by
  show extendedHessianEnd hA u.1 x - formPart (extendedHessianEnd hA u.1) x = 0
  simp [formPart_apply, extendedHessianEnd_apply_eq_zero hA hS (u := u.1) hu hx]

variable [T2Space M]

omit [T2Space M] in
/-- Functions and forms are orthogonal. -/
theorem inner_eq_zero_of_mem {u v : PairFields e} (hu : u ∈ functionFields e)
    (hv : v ∈ formFields e) : ⟪u, v⟫ = 0 := by
  rw [inner_eq_integral_pairInner]
  simp [pairInner, mem_formFields.1 hv, mem_functionFields.1 hu]

/-- The adjoint is adjoint to the gauge action. -/
theorem inner_gaugeAdjoint (hA : IsConnection A) (b : formFields e) (γ : functionFields e) :
    ⟪gaugeAdjoint hA b, γ⟫ = ⟪b, gaugeEnd hA γ⟫ := by
  have hf : formPart (extendedHessianEnd hA b.1) ∈ formFields e :=
    mem_formFields.2 (congrArg Prod.fst (toPair_formPart _))
  rw [Submodule.coe_inner, Submodule.coe_inner]
  show ⟪extendedHessianEnd hA b.1 - formPart (extendedHessianEnd hA b.1), γ.1⟫ =
    ⟪b.1, extendedHessianEnd hA γ.1⟫
  rw [inner_sub_left, real_inner_comm γ.1 (formPart _), inner_eq_zero_of_mem γ.2 hf, sub_zero]
  exact isSymmetric_extendedHessianEnd hA b.1 γ.1

variable (P : PerturbationFamily e) (π : P.Element)

omit [T2Space M] in
/-- At a critical connection the Hessian on forms kills the gauge directions. -/
theorem formHessian_gaugeEnd (hA : A ∈ criticalSet P π) (γ : functionFields e) :
    formHessian P π hA.1 (gaugeEnd hA.1 γ) = 0 := by
  obtain ⟨h1, h2, -⟩ := isSmoothPair_toPair γ.1
  refine formFields_ext ?_
  rw [toPair_formHessian, show toPair (gaugeEnd hA.1 γ : PairFields e) =
      (0, covDeriv e A (toPair γ.1).1) from
    Prod.ext (mem_formFields.1 (gaugeEnd hA.1 γ).2) (toPair_gaugeEnd hA.1 γ),
    hessian_covDeriv_of_critical hA h1 h2]
  simp

/-- At a critical connection the adjoint kills the Hessian on forms. -/
theorem gaugeAdjoint_formHessian (hA : A ∈ criticalSet P π) (b : formFields e) :
    gaugeAdjoint hA.1 (formHessian P π hA.1 b) = 0 := by
  refine ext_inner_right ℝ fun γ => ?_
  rw [inner_gaugeAdjoint, inner_formHessian, formHessian_gaugeEnd P π hA, inner_zero_right,
    inner_zero_left]

omit [T2Space M] in
/-- The Hessian on forms is local where the derivative of the gradient is. -/
theorem isLocalOn_formHessian (hA : IsConnection A) (hS : IsOpen S)
    (hloc : ∀ b : Form M, IsConnection b → (∀ x ∈ S, ∀ a, b a x = 0) →
      ∀ x ∈ S, ∀ a, P.gradientDeriv π A b a x = 0) :
    IsLocalOn (formHessian P π hA) S := fun u hu x hx => by
  have hg : gradientDerivEnd P π hA u.1 x = 0 := by
    refine Subtype.ext (PiLp.ext (Fin.cases ?_ fun a => ?_))
    · rw [gradientDerivEnd_eq]
      exact congrFun (congrArg Prod.fst (toPair_formField (e := e)
        (isConnection_gradientDeriv P π hA (isSmoothPair_toPair u.1).2.2))) x
    · rw [gradientDerivEnd_eq]
      refine (congrFun (congrFun (congrArg Prod.snd (toPair_formField (e := e)
        (isConnection_gradientDeriv P π hA (isSmoothPair_toPair u.1).2.2))) a) x).trans
        (hloc _ (isSmoothPair_toPair u.1).2.2 (fun y hy c => ?_) x hx a)
      exact congrArg (fun v : imaginaryValues => v.1 c.succ) (hu y hy)
  show formPart (hessianEnd P π hA u.1) x = 0
  rw [formPart_apply, hessianEnd, LinearMap.add_apply, FrameFields.coe_add, Pi.add_apply, hg,
    extendedHessianEnd_apply_eq_zero hA hS hu hx, add_zero, map_zero]

end FarTopology.InstantonClosed.Casson

end
