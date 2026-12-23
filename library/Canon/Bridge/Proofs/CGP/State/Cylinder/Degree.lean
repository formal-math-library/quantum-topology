/-
Degree shifts and degree cylinders read in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Cylinder.Reading
import Canon.Lemmas.CGP.DegreeCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShiftCalculus

/-!
# Degree shifts in the two parts of the library

The coboundary of a function is the connecting class of its restriction to the base points, and
the class is negated between the libraries.  So the shift of a cobordism by `φ` is read as the
shift of its reading by `-φ`, and a degree cylinder of `φ` goes to the degree cylinder of `-φ`.

## Main results

* `AlgebraicTopology.relativeCohomology.equivOther_coboundaryClass`: coboundary classes are
  connecting classes.
* `CGP.DecoratedCobordism.IsPlainReading.degreeShift`: the shift of a reading reads the shift.
* `CGP.DecoratedCobordism.IsPlainReading.isDiffeomorphic_degreeCylinder`: **degree cylinders go
  to degree cylinders of the opposite function**, up to diffeomorphism.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace AlgebraicTopology.relativeCohomology

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]

/-- **The coboundary class of a function is the connecting class of its restriction.** -/
theorem equivOther_coboundaryClass {S : Set X} (hS : ∀ x y : S, Joined x y → x = y) (g : X → A)
    (G : LocallyConstant S A) (hG : ∀ x : S, g x = G x) :
    relativeCohomology.equivOther S (coboundaryClass ℤ hS g) =
      Canon.RelativeCohomologyOne.connecting G := by
  classical
  let g₀ : X → A := fun x => if h : x ∈ S then G ⟨x, h⟩ else 0
  have h0 : coboundaryClass ℤ hS g = coboundaryClass ℤ hS g₀ := by
    refine eq_of_evalLoop_of_evalPath _ _ _ (fun y γ => ?_) fun x y hx hy γ => ?_
    · rw [evalLoop_coboundaryClass, evalLoop_coboundaryClass]
    · rw [evalPath_coboundaryClass, evalPath_coboundaryClass]
      show g y - g x = g₀ y - g₀ x
      rw [show g₀ x = G ⟨x, hx⟩ from dif_pos hx, show g₀ y = G ⟨y, hy⟩ from dif_pos hy,
        ← hG ⟨x, hx⟩, ← hG ⟨y, hy⟩]
  rw [h0, coboundaryClass, relativeCohomology.equivOther_mk]
  refine congrArg Canon.RelativeCohomologyOne.mk (Subtype.ext ?_)
  refine (cochainEquivOther_singularCoboundary 0 _).trans (congrArg _ (funext fun σ => ?_))
  show g₀ (SingularSimplex.toMap (SingularSimplex.ofMap σ) default) = _
  rw [SingularSimplex.toMap_ofMap, Subsingleton.elim (default : stdSimplex ℝ (Fin 1))
    (stdSimplex.vertex 0)]
  rfl

end AlgebraicTopology.relativeCohomology

namespace CGP

variable {r : ℕ} [r.AtLeastTwo]

/-- The degree on a component of the image is the value at the index of the component. -/
theorem DecoratedSurface.componentDegree_toOther (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (x : S.surface.carrier) :
    S.toOther.componentDegree φ x = φ (S.componentIndex x) := by
  refine congrArg φ ((Equiv.symm_apply_eq _).2 ?_)
  exact (ConnectedComponents.coe_eq_coe'.2 (S.base_componentIndex_mem x)).symm

namespace DecoratedCobordism

variable [NeZero r] {S S' : DecoratedSurface r} (M : DecoratedCobordism S S')
  (φ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

omit [r.AtLeastTwo] in
/-- The function of the opposite degree is the opposite function. -/
theorem outFunction_neg (x : ↥(M.graph.support)ᶜ) :
    M.outFunction (fun i => -φ i) x = -M.outFunction φ x := by
  rw [outFunction, outFunction]
  split_ifs
  · rfl
  · exact neg_zero.symm

omit [r.AtLeastTwo] in
/-- The class of the opposite degree is the opposite class. -/
theorem shiftClass_add_shiftClass_neg :
    M.shiftClass φ + M.shiftClass (fun i => -φ i) = 0 := by
  refine relativeCohomology.eq_of_evalLoop_of_evalPath _ _ _ (fun y γ => ?_)
    fun x y hx hy γ => ?_
  · rw [map_add, M.evalLoop_shiftClass, M.evalLoop_shiftClass, add_zero, map_zero]
  · rw [map_add, map_zero, shiftClass, shiftClass, relativeCohomology.evalPath_coboundaryClass,
      relativeCohomology.evalPath_coboundaryClass, M.outFunction_neg, M.outFunction_neg]
    abel

namespace IsPlainReading

variable {M φ} {W : Canon.DecoratedCobordism S.toOther S'.toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}
  (hW : M.IsPlainReading W J)
include hW

/-- Minus the coboundary class of `φ`, carried over, is the connecting class of `-φ`. -/
theorem neg_map_shiftClass (j : C(W.Complement, ↥(M.graph.support)ᶜ))
    (h : MapsTo j (Subtype.val ⁻¹' W.basePoints) M.graph.basePoints)
    (hj : ∀ p, J (j p).1 = p.1) :
    -Canon.RelativeCohomologyOne.map j h (relativeCohomology.equivOther _ (M.shiftClass φ)) =
      Canon.RelativeCohomologyOne.connecting
        (W.topFunction (fun i => -φ i) W.finite_basePoints) := by
  have : Finite M.graph.basePoints :=
    ((((finite_range S.base).image _).union ((finite_range S'.base).image _)).preimage
      Subtype.val_injective.injOn).to_subtype
  let G : LocallyConstant M.graph.basePoints (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
    ⟨fun x => M.outFunction φ x.1, IsLocallyConstant.of_discrete _⟩
  rw [shiftClass, relativeCohomology.equivOther_coboundaryClass _ _ G fun _ => rfl, ← map_neg]
  refine (congrArg (Canon.RelativeCohomologyOne.map j h)
    (map_neg (Canon.RelativeCohomologyOne.connecting (X := ↥(M.graph.support)ᶜ)) G).symm).trans ?_
  refine Canon.RelativeCohomologyOne.map_connecting_eq j h _ _ fun p hp => ?_
  show -M.outFunction φ (j p) = W.topDegree (fun i => -φ i) p.1
  have h0 : ∀ z : M.toBordismB.carrier, J z = p.1 → z = (j p).1 := fun z e =>
    J.injective (e.trans (hj p).symm)
  rcases hp with ⟨x, -, hx⟩ | ⟨y, -, hy⟩
  · rw [M.outFunction_inEnd φ ((toOtherDiffeomorph_symm_inFace _ x).symm.trans
      (h0 _ ((hW.inFace x).trans hx))), ← hx, Canon.DecoratedCobordism.topDegree_inFace, neg_zero]
  · rw [M.outFunction_outEnd φ ((toOtherDiffeomorph_symm_outFace _ y).symm.trans
      (h0 _ ((hW.outFace y).trans hy))), ← hy, Canon.DecoratedCobordism.topDegree_outFace]
    exact (DecoratedSurface.componentDegree_toOther S' (fun i => -φ i) y).symm

/-- **The shift of a reading by `-φ` reads the shift by `φ`.** -/
theorem degreeShift (φ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (M.degreeShift φ).IsPlainReading (W.degreeShift fun i => -φ i) J where
  weight := hW.weight
  preserves := hW.preserves
  inFace := hW.inFace
  outFace := hW.outFace
  image := hW.image
  coupons := hW.coupons
  band := hW.band
  omega j h hj := by
    have key : ∀ (j : C(W.Complement, ↥(M.graph.support)ᶜ))
        (h : MapsTo j (Subtype.val ⁻¹' W.basePoints) M.graph.basePoints),
        (∀ p, J (j p).1 = p.1) →
        W.omega + Canon.RelativeCohomologyOne.connecting
            (W.topFunction (fun i => -φ i) W.finite_basePoints) =
          -Canon.RelativeCohomologyOne.map j h
            (relativeCohomology.equivOther _ (M.cohomologyClass + M.shiftClass φ)) := by
      intro j h hj
      rw [map_add, map_add]
      exact (congrArg₂ (· + ·) (hW.omega j h hj) (hW.neg_map_shiftClass j h hj).symm).trans
        (neg_add _ _).symm
    exact key j h hj

end IsPlainReading

variable {M : DecoratedCobordism S S}
  {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {W : Canon.DecoratedCobordism S.toOther S.toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}

/-- **A degree cylinder goes to the degree cylinder of the opposite function**, up to
diffeomorphism. -/
theorem IsPlainReading.isDiffeomorphic_degreeCylinder (hW : M.IsPlainReading W J)
    (h : M.IsDegreeCylinder φ) :
    W.IsDiffeomorphic (S.toOther.degreeCylinder fun i => -φ i) := by
  obtain ⟨ψ, c, hψ, hfig, hw, hc, hM⟩ := h.exists_cohomologyClass_eq
  have hW₀ := hW.degreeShift fun i => -φ i
  have hclass : (M.degreeShift fun i => -φ i).cohomologyClass = c := by
    show M.cohomologyClass + M.shiftClass (fun i => -φ i) = c
    rw [hM, add_assoc, M.shiftClass_add_shiftClass_neg, add_zero]
  rw [← hclass] at hc
  have h₀ := IsPlainReading.isDiffeomorphic (M := M.degreeShift fun i => -φ i)
    (f := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (ψ := ψ) hW₀ hψ hfig S.toOther.carriesDecorations_refl hc hw
    S.toOther.isIdentity_identityCylinder
  have h₁ := h₀.degreeShift (fun i => -φ i)
  rw [Canon.DecoratedCobordism.degreeShift_degreeShift] at h₁
  have e : ((fun i => - -φ i) + fun i => -φ i :
      Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 := by
    funext i
    simp
  exact (congrArg (Canon.DecoratedCobordism.IsDiffeomorphic ·
      (S.toOther.degreeCylinder fun i => -φ i))
    ((congrArg W.degreeShift e).trans W.degreeShift_zero)).mp h₁

end DecoratedCobordism

end CGP

end
