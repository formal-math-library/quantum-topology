/-
Two cylinders with opposite polarisations and what is needed to glue them.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.FieldTheory.BVBFV.GradedWedge
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear
import Canon.Lemmas.Manifold.Integral.BoundaryParts
import Canon.Lemmas.Manifold.IntervalForms
import Canon.Lemmas.FurtherTheorems.StolzTeichner.TorusArea
import Canon.Lemmas.StatementNotions.SeamAgreement.BordismPieces

/-!
# Cylinders with opposite polarisations

Over a closed oriented manifold `M` there are the cylinder with both ends in the
`B`-representation and the one with both ends in the `A`-representation.  The end of the first and
the beginning of the second are identified with `M`, and a closed form on `M` is a residual field
of either, `a` on the first and `b` on the second.

## Main definitions

* `BVBFV.CylinderGluing.polarised M s`: the cylinder with `s` as `A`-part.
* `BVBFV.CylinderGluing.fieldA`, `fieldB`: a closed form on `M` as residual field.

## Main results

* `BVBFV.CylinderGluing.sum_integral_cylinders`: a sum over form degrees is an integral
  over `M`, whatever represents the classes.
* `BVBFV.CylinderGluing.integral_circle`, `integral_torus`: values of the integral.
-/

open scoped Manifold ContDiff
open Manifold Module Set
open BordismB (cylinder cylinderDiffeomorph)

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.CylinderGluing

variable {n : ℕ} (M : BordismB.ClosedOrientedManifold n) {q : ℕ}

/-- The projection of the cylinder. -/
def proj : (cylinder M).carrier → M.carrier :=
  Prod.snd ∘ cylinderDiffeomorph M

theorem contMDiff_proj : ContMDiff (𝓡∂ (n + 1)) (𝓡 n) ∞ (proj M) :=
  contMDiff_snd.comp (cylinderDiffeomorph M).contMDiff

/-- A closed form on `M`, on the cylinder. -/
def onCylinder (θ : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) :
    (z : (cylinder M).carrier) → TangentSpace (𝓡∂ (n + 1)) z [⋀^Fin q]→L[ℝ] ℝ :=
  pullback (𝓡∂ (n + 1)) (𝓡 n) (proj M) θ.1.1

theorem isSmoothForm_onCylinder (θ : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) :
    IsSmoothForm (𝓡∂ (n + 1)) (onCylinder M θ) :=
  θ.1.2.pullback (contMDiff_proj M)

theorem extDeriv_onCylinder (θ : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (onCylinder M θ) = 0 := by
  rw [onCylinder, extDeriv_pullback θ.1.2 (contMDiff_proj M),
    show Manifold.extDeriv (𝓡 n) θ.1.1 = 0 from LinearMap.mem_ker.1 θ.2, pullback_zero]

/-- Two cylinders are glued to one. -/
theorem exists_isGluing : ∃ (j₁ j₂ : (cylinder M).carrier → (cylinder M).carrier),
    (cylinder M).IsGluing (cylinder M) (cylinder M) j₁ j₂ :=
  BordismB.exists_isGluing_cylinder_right (cylinder M) (cylinder M) (cylinderDiffeomorph M)
    (fun _ => rfl) fun _ => rfl

/-- The first cylinder in the glued one. -/
def first : (cylinder M).carrier → (cylinder M).carrier :=
  (exists_isGluing M).choose

/-- The second cylinder in the glued one. -/
def second : (cylinder M).carrier → (cylinder M).carrier :=
  (exists_isGluing M).choose_spec.choose

theorem isGluing : (cylinder M).IsGluing (cylinder M) (cylinder M) (first M) (second M) :=
  (exists_isGluing M).choose_spec.choose_spec

variable [NeZero n]

/-- The cylinder over `M` with `s` as `A`-part. -/
def polarised (s : Set (M.carrier ⊕ M.carrier)) (hs : IsClopen s) : PolarisedManifold n :=
  { ofBordism (cylinder M) with
    aPart := s
    isClopen_aPart := hs }

/-- The cylinder with both ends in the `B`-representation. -/
abbrev bothB : PolarisedManifold n := polarised M ∅ isClopen_empty

/-- The cylinder with both ends in the `A`-representation. -/
abbrev bothA : PolarisedManifold n := polarised M univ isClopen_univ

/-- The glued cylinder, with the beginning in the `B`- and the end in the `A`-representation. -/
abbrev glued : PolarisedManifold n := polarised M (range Sum.inr) isClopen_range_inr

/-- The outer ends are those of the glued cylinder, with their polarisation. -/
theorem outer_spec :
    ContMDiff (𝓡 n) (𝓡 n) ∞
      (freeEnds : M.carrier ⊕ M.carrier → (M.carrier ⊕ M.carrier) ⊕ (M.carrier ⊕ M.carrier)) ∧
    Function.Injective
      (freeEnds : M.carrier ⊕ M.carrier → (M.carrier ⊕ M.carrier) ⊕ (M.carrier ⊕ M.carrier)) ∧
    range (freeEnds : M.carrier ⊕ M.carrier → (M.carrier ⊕ M.carrier) ⊕ (M.carrier ⊕ M.carrier)) =
      Sum.inl '' (range Sum.inr)ᶜ ∪ Sum.inr '' (range Sum.inl)ᶜ ∧
    (∀ z, (glued M).incl z =
      Sum.elim (first M) (second M) (Sum.map (bothB M).incl (bothA M).incl (freeEnds z))) ∧
    (glued M).aPart = freeEnds ⁻¹' (Sum.inl '' (bothB M).aPart ∪ Sum.inr '' (bothA M).aPart) := by
  refine ⟨(ContMDiff.inl (M := M.carrier ⊕ M.carrier) (M' := M.carrier ⊕ M.carrier)
      |>.comp ContMDiff.inl).sumElim (ContMDiff.inr (M := M.carrier ⊕ M.carrier)
        (M' := M.carrier ⊕ M.carrier) |>.comp ContMDiff.inr),
    injective_freeEnds, range_freeEnds, fun z => ?_, ?_⟩
  · obtain ⟨ε, hε, hin⟩ := (isGluing M).exists_inCollar
    obtain ⟨δ, hδ, hout⟩ := (isGluing M).exists_outCollar
    rcases z with x | y
    · exact (hin (Manifold.halfLineMk 0, x) (by simpa [Manifold.halfLineMk] using hε)).symm
    · exact (hout (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hδ)).symm
  · show range Sum.inr = freeEnds ⁻¹' (Sum.inl '' ∅ ∪ Sum.inr '' univ)
    ext (x | y) <;> simp [freeEnds]

/-- A closed form on `M` as `a` on the first cylinder. -/
def formA (θ : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) : (bothB M).closedA q :=
  ⟨⟨onCylinder M θ, isSmoothForm_onCylinder M θ, fun _ hy => absurd hy (notMem_empty _)⟩,
    LinearMap.mem_ker.2 (extDeriv_onCylinder M θ)⟩

/-- A closed form on `M` as `b` on the second cylinder. -/
def formB (θ : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) : (bothA M).closedB q :=
  ⟨⟨onCylinder M θ, isSmoothForm_onCylinder M θ, fun y hy => absurd (mem_univ y) hy⟩,
    LinearMap.mem_ker.2 (extDeriv_onCylinder M θ)⟩

/-- The residual field of a closed form on `M` as `a` on the first cylinder. -/
def fieldA (θ : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) :
    ResidualFields (bothB M) (1 - q) :=
  residualA (bothB M) q ((bothB M).classA q (formA M θ))

/-- The residual field of a closed form on `M` as `b` on the second cylinder. -/
def fieldB (θ : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) :
    ResidualFields (bothA M) ((n : ℤ) - 1 - q) :=
  residualB (bothA M) q ((bothA M).classB q (formB M θ))

/-- The end of the first cylinder gives the form on `M` back. -/
theorem pullback_formA (θ : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) ((bothB M).incl ∘ Sum.inr) (formA M θ).1.1 = θ.1.1 := by
  refine (pullback_comp ((contMDiff_proj M).mdifferentiable (by simp))
    ((cylinder M).contMDiff_outEnd.mdifferentiable (by simp)) θ.1.1).symm.trans ?_
  rw [show proj M ∘ (cylinder M).outEnd = id from
    funext fun x => congrArg Prod.snd (BordismB.outEnd_cylinder_apply M x), pullback_id]

/-- The beginning of the second cylinder gives the form on `M` back. -/
theorem pullback_formB (θ : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) ((bothA M).incl ∘ Sum.inl) (formB M θ).1.1 = θ.1.1 := by
  refine (pullback_comp ((contMDiff_proj M).mdifferentiable (by simp))
    ((cylinder M).contMDiff_inEnd.mdifferentiable (by simp)) θ.1.1).symm.trans ?_
  rw [show proj M ∘ (cylinder M).inEnd = id from
    funext fun x => congrArg Prod.snd (BordismB.inEnd_cylinder_apply M x), pullback_id]

section Seam

variable {n : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] (o : Manifold.Orientation (𝓡 n) S) {p q : ℕ}

/-- The integral of the differential of a product over a closed manifold is zero. -/
theorem integral_product {L : (x : S) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    {N : (x : S) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ} (hL : IsSmoothForm (𝓡 n) L)
    (hN : IsSmoothForm (𝓡 n) N) (h : q + p + 1 = n) :
    integral (𝓡 n) o (wedgeForms (Manifold.extDeriv (𝓡 n) L) N) =
      -((-1 : ℝ) ^ q * integral (𝓡 n) o (wedgeForms L (Manifold.extDeriv (𝓡 n) N))) := by
  have hdim : q + p + 1 = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact h
  rw [eq_neg_iff_add_eq_zero, ← integral_extDeriv_wedgeForms o hdim hL hN]
  exact integral_extDeriv_eq_zero o hdim (WedgeAlgebra.isSmoothForm_wedgeForms hL hN)

variable {P : PolarisedManifold n} {t : Set P.N} {ht : IsOpen t} {f : S → P.M}

/-- The restriction to a closed manifold of a form of class zero integrates to zero with closed
forms on the right. -/
theorem integral_left_eq_zero (hf : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ f)
    {θ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q)}
    (hθ : P.dirichletClass ⟨t, ht⟩ q θ = 0)
    {N : (x : S) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ} (hN : IsSmoothForm (𝓡 n) N)
    (hd : Manifold.extDeriv (𝓡 n) N = 0) :
    integral (𝓡 n) o (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) f θ.1.1) N) = 0 := by
  have h0 := (Submodule.Quotient.mk_eq_zero _ (x := θ)).1 hθ
  cases q with
  | zero =>
    rw [show θ.1.1 = 0 from (Submodule.mem_bot ℝ).1 h0, pullback_zero]
    exact BoundaryKernel.integral_eq_zero _ fun x => BoundaryKernel.wedgeForms_eq_zero_left rfl
  | succ l =>
    obtain ⟨⟨η, hη⟩, hdη⟩ := h0
    by_cases h : l + p + 1 = n
    · rw [← show Manifold.extDeriv (𝓡∂ (n + 1)) η = θ.1.1 from hdη, ← extDeriv_pullback hη.1 hf,
        integral_product o (hη.1.pullback hf) hN h, hd, BoundaryKernel.integral_eq_zero _
          fun x => BoundaryKernel.wedgeForms_eq_zero_right rfl, mul_zero, neg_zero]
    · exact integral_wedgeForms_eq_zero_of_ne o (by rw [finrank_euclideanSpace_fin]; omega)

/-- The same with closed forms on the left. -/
theorem integral_right_eq_zero (hf : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ f)
    {θ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t p)}
    (hθ : P.dirichletClass ⟨t, ht⟩ p θ = 0)
    {L : (x : S) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (hL : IsSmoothForm (𝓡 n) L)
    (hd : Manifold.extDeriv (𝓡 n) L = 0) :
    integral (𝓡 n) o (wedgeForms L (pullback (𝓡 n) (𝓡∂ (n + 1)) f θ.1.1)) = 0 := by
  have h0 := (Submodule.Quotient.mk_eq_zero _ (x := θ)).1 hθ
  cases p with
  | zero =>
    rw [show θ.1.1 = 0 from (Submodule.mem_bot ℝ).1 h0, pullback_zero]
    exact BoundaryKernel.integral_eq_zero _ fun x => BoundaryKernel.wedgeForms_eq_zero_right rfl
  | succ m =>
    obtain ⟨⟨η, hη⟩, hdη⟩ := h0
    by_cases h : q + m + 1 = n
    · have h' := integral_product o hL (hη.1.pullback hf) h
      rw [hd, BoundaryKernel.integral_eq_zero _
          fun x => BoundaryKernel.wedgeForms_eq_zero_left rfl, eq_comm, neg_eq_zero] at h'
      rw [← show Manifold.extDeriv (𝓡∂ (n + 1)) η = θ.1.1 from hdη, ← extDeriv_pullback hη.1 hf]
      exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero _ (by norm_num))
    · exact integral_wedgeForms_eq_zero_of_ne o (by rw [finrank_euclideanSpace_fin]; omega)

variable {P₁ P₂ : PolarisedManifold n} {f₁ : S → P₁.M} {f₂ : S → P₂.M}

/-- The integral of the product of the restrictions of two closed forms depends only on their
classes. -/
theorem integral_eq_of_class_eq (hf₁ : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ f₁)
    (hf₂ : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ f₂) {α α' : P₁.closedA p} {β β' : P₂.closedB q}
    (hα : P₁.classA p α = P₁.classA p α') (hβ : P₂.classB q β = P₂.classB q β') :
    integral (𝓡 n) o (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) f₂ β.1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) f₁ α.1.1)) =
      integral (𝓡 n) o (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) f₂ β'.1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) f₁ α'.1.1)) := by
  have hs₁ : ∀ α : P₁.closedA p, IsSmoothForm (𝓡 n) (pullback (𝓡 n) (𝓡∂ (n + 1)) f₁ α.1.1) ∧
      Manifold.extDeriv (𝓡 n) (pullback (𝓡 n) (𝓡∂ (n + 1)) f₁ α.1.1) = 0 := fun α =>
    ⟨α.1.2.1.pullback hf₁, by rw [extDeriv_pullback α.1.2.1 hf₁,
      show Manifold.extDeriv (𝓡∂ (n + 1)) α.1.1 = 0 from LinearMap.mem_ker.1 α.2, pullback_zero]⟩
  have hs₂ : ∀ β : P₂.closedB q, IsSmoothForm (𝓡 n) (pullback (𝓡 n) (𝓡∂ (n + 1)) f₂ β.1.1) ∧
      Manifold.extDeriv (𝓡 n) (pullback (𝓡 n) (𝓡∂ (n + 1)) f₂ β.1.1) = 0 := fun β =>
    ⟨β.1.2.1.pullback hf₂, by rw [extDeriv_pullback β.1.2.1 hf₂,
      show Manifold.extDeriv (𝓡∂ (n + 1)) β.1.1 = 0 from LinearMap.mem_ker.1 β.2, pullback_zero]⟩
  have e₁ : pullback (𝓡 n) (𝓡∂ (n + 1)) f₁ α.1.1 = pullback (𝓡 n) (𝓡∂ (n + 1)) f₁ α'.1.1 +
      pullback (𝓡 n) (𝓡∂ (n + 1)) f₁ (α - α').1.1 :=
    (congrArg _ (add_sub_cancel α'.1.1 α.1.1).symm).trans (pullback_add f₁ α'.1.1 (α - α').1.1)
  have e₂ : pullback (𝓡 n) (𝓡∂ (n + 1)) f₂ β.1.1 = pullback (𝓡 n) (𝓡∂ (n + 1)) f₂ β'.1.1 +
      pullback (𝓡 n) (𝓡∂ (n + 1)) f₂ (β - β').1.1 :=
    (congrArg _ (add_sub_cancel β'.1.1 β.1.1).symm).trans (pullback_add f₂ β'.1.1 (β - β').1.1)
  rw [e₂, integral_wedgeForms_add_left o (hs₂ β').1 (hs₂ (β - β')).1 (hs₁ α).1,
    integral_left_eq_zero o hf₂ (θ := β - β') ((map_sub _ _ _).trans (sub_eq_zero.2 hβ))
      (hs₁ α).1 (hs₁ α).2, add_zero, e₁,
    integral_wedgeForms_add_right o (hs₂ β').1 (hs₁ α').1 (hs₁ (α - α')).1,
    integral_right_eq_zero o hf₁ (θ := α - α') ((map_sub _ _ _).trans (sub_eq_zero.2 hα))
      (hs₂ β').1 (hs₂ β').2, add_zero]

/-- **A sum over form degrees has one term**, and it does not depend on the representatives. -/
theorem sum_integral_seam (hf₁ : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ f₁)
    (hf₂ : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ f₂) (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
    (σ : ℕ → ℕ → ℝ) (α : P₁.closedA p) (β : P₂.closedB q) :
    ∑ᶠ (k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - q)})
      (k' : {k : ℕ // (k : ℤ) = 1 - (1 - (p : ℤ))}), σ k.1 k'.1 *
        integral (𝓡 n) o (wedgeForms
          (pullback (𝓡 n) (𝓡∂ (n + 1)) f₂
            (G₂.repB k.1 ((residualB P₂ q (P₂.classB q β)).2 k)).1.1)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) f₁
            (G₁.repA k'.1 ((residualA P₁ p (P₁.classA p α)).1 k')).1.1)) =
      σ q p * integral (𝓡 n) o (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) f₂ β.1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) f₁ α.1.1)) := by
  have hq : (q : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - q) := by ring
  have hp : (p : ℤ) = 1 - (1 - (p : ℤ)) := by ring
  rw [finsum_eq_single _ ⟨q, hq⟩ fun k hk =>
      absurd (Subtype.ext (show k.1 = q by have := k.2; omega)) hk,
    finsum_eq_single _ ⟨p, hp⟩ fun k hk =>
      absurd (Subtype.ext (show k.1 = p by have := k.2; omega)) hk]
  refine congrArg _ (integral_eq_of_class_eq o hf₁ hf₂ ?_ ?_)
  · exact (G₁.classA_repA p _).trans (Pi.single_eq_same _ _)
  · exact (G₂.classB_repB q _).trans (Pi.single_eq_same _ _)

/-- In the other order all terms are zero. -/
theorem sum_integral_seam_zero (f₁ : S → P₁.M) (f₂ : S → P₂.M) (G₁ : GaugeFixing P₁)
    (G₂ : GaugeFixing P₂) (σ : ℕ → ℕ → ℝ) (g h : ℤ) :
    ∑ᶠ (k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g}) (k' : {k : ℕ // (k : ℤ) = 1 - h}), σ k.1 k'.1 *
      integral (𝓡 n) o (wedgeForms
        (pullback (𝓡 n) (𝓡∂ (n + 1)) f₂ (G₂.repB k.1 ((0 : ResidualFields P₂ g).2 k)).1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) f₁ (G₁.repA k'.1 ((0 : ResidualFields P₁ h).1 k')).1.1)) =
      0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun k => finsum_eq_zero_of_forall_eq_zero fun k' => ?_
  rw [BoundaryKernel.integral_eq_zero _ fun x => BoundaryKernel.wedgeForms_eq_zero_left ?_,
    mul_zero]
  rw [show (0 : ResidualFields P₂ g).2 k = 0 from rfl, map_zero]
  exact congrFun (pullback_zero ..) x

end Seam

/-- On the two cylinders a sum over form degrees, in both orders, is a signed integral over `M`. -/
theorem sum_integral_cylinders (G₁ : GaugeFixing (bothB M)) (G₂ : GaugeFixing (bothA M))
    (σ : ℕ → ℕ → ℝ) (ε : ℝ) {p : ℕ} (α : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier p))
    (β : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) :
    (∑ᶠ (k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - q)})
      (k' : {k : ℕ // (k : ℤ) = 1 - (1 - (p : ℤ))}), σ k.1 k'.1 *
        integral (𝓡 n) M.orientation (wedgeForms
          (pullback (𝓡 n) (𝓡∂ (n + 1)) ((bothA M).incl ∘ Sum.inl)
            (G₂.repB k.1 ((fieldB M β).2 k)).1.1)
          (pullback (𝓡 n) (𝓡∂ (n + 1)) ((bothB M).incl ∘ Sum.inr)
            (G₁.repA k'.1 ((fieldA M α).1 k')).1.1))) +
      ε * ∑ᶠ (k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - (1 - (p : ℤ))})
        (k' : {k : ℕ // (k : ℤ) = 1 - ((n : ℤ) - 1 - q)}), σ k.1 k'.1 *
          integral (𝓡 n) M.orientation (wedgeForms
            (pullback (𝓡 n) (𝓡∂ (n + 1)) ((bothA M).incl ∘ Sum.inl)
              (G₂.repB k.1 ((0 : ResidualFields (bothA M) (1 - p)).2 k)).1.1)
            (pullback (𝓡 n) (𝓡∂ (n + 1)) ((bothB M).incl ∘ Sum.inr)
              (G₁.repA k'.1 ((0 : ResidualFields (bothB M) ((n : ℤ) - 1 - q)).1 k')).1.1)) =
      σ q p * integral (𝓡 n) M.orientation (wedgeForms β.1.1 α.1.1) := by
  rw [sum_integral_seam_zero, mul_zero, add_zero, ← pullback_formA M α, ← pullback_formB M β]
  exact sum_integral_seam M.orientation (cylinder M).contMDiff_outEnd (cylinder M).contMDiff_inEnd
    G₁ G₂ σ (formA M α) (formB M β)

/-! ### Forms on tori -/

/-- The torus of dimension `n`. -/
abbrev torus (n : ℕ) : BordismB.ClosedOrientedManifold n where
  carrier := FlatTorus n
  orientation := FlatTorus.orientation n

/-- The form `dxᵢ` on the torus. -/
def dx {n : ℕ} (i : Fin n) : LinearMap.ker (extDerivLinear (𝓡 n) (torus n).carrier 1) :=
  ⟨⟨FlatTorus.constForm (Pi.single i (1 : ℝ)), FlatTorus.isSmoothForm_constForm _⟩,
    LinearMap.mem_ker.2 (FlatTorus.extDeriv_constForm _)⟩

/-- The constant function one on the torus. -/
def unitForm {n : ℕ} : LinearMap.ker (extDerivLinear (𝓡 n) (torus n).carrier 0) :=
  ⟨⟨_, isSmoothForm_constOfIsEmpty_const (1 : ℝ)⟩,
    LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const (1 : ℝ))⟩

/-- The volume of the torus is one: a constant form integrates to its value on the standard
basis. -/
theorem integral_const (n : ℕ) (c : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ) :
    integral (𝓡 n) (FlatTorus.orientation n) (fun _ : FlatTorus n => c) =
      c fun i => EuclideanSpace.single i (1 : ℝ) := by
  refine (integral_flatTorus_of_continuous n (α := fun _ : FlatTorus n => c)
    continuous_const).trans ?_
  change ∫ _ in _, c (fun i => EuclideanSpace.single i (1 : ℝ)) = _
  rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, volume_unitCube,
    ENNReal.toReal_one, one_smul]

theorem dx_apply (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    (dx (0 : Fin 1)).1.1 (0 : FlatTorus 1) v = v 0 0 := by
  rw [show v = ![v 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl]
  exact (FlatTorus.constForm_apply _ 0 (v 0)).trans (by simp)

/-- A product with one argument in all is the product of the values. -/
private theorem wedgeAt_one_zero_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 1]→L[ℝ] ℝ) (b : V [⋀^Fin 0]→L[ℝ] ℝ)
    (v : Fin (1 + 0) → V) : wedgeAt a b v = a v * b ![] := by
  have : Subsingleton (Fin (1 + 0)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum, Fintype.sum_subsingleton _ 1]
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.mul_one, Nat.cast_one, inv_one, one_smul,
    Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
    Function.comp_id]
  exact congrArg₂ (· * ·) (congrArg a (funext fun i => congrArg v (Subsingleton.elim _ _)))
    (congrArg b (Subsingleton.elim _ _))

/-- On the circle of length one `dx` integrates to one, on either side of the constant one. -/
theorem integral_circle :
    integral (𝓡 1) (torus 1).orientation (wedgeForms (dx (0 : Fin 1)).1.1 unitForm.1.1) = 1 ∧
      integral (𝓡 1) (torus 1).orientation (wedgeForms unitForm.1.1 (dx (0 : Fin 1)).1.1) = 1 := by
  constructor
  · refine (integral_const 1
      (wedgeForms (dx (0 : Fin 1)).1.1 unitForm.1.1 (0 : FlatTorus 1))).trans ?_
    refine (wedgeAt_one_zero_apply _ _ _).trans ((mul_one _).trans ((dx_apply _).trans ?_))
    simp
  · refine (integral_const 1
      (wedgeForms unitForm.1.1 (dx (0 : Fin 1)).1.1 (0 : FlatTorus 1))).trans ?_
    refine (LocalCohomology.wedgeAt_degree_zero _ _ _).trans
      ((one_mul _).trans ((dx_apply _).trans ?_))
    simp

/-- On the torus of area one `dx ∧ dy` integrates to one. -/
theorem integral_torus :
    integral (𝓡 2) (torus 2).orientation (wedgeForms (dx (0 : Fin 2)).1.1 (dx (1 : Fin 2)).1.1) =
      1 :=
  (congrArg _ (one_smul ℝ _).symm).trans (FurtherTheorems.StolzTeichner.integral_smul_dx_wedge_dy 1)

end BVBFV.CylinderGluing

end
