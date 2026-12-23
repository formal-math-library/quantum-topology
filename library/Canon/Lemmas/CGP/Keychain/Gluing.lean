/-
The gluing of the keychain.
-/
import Canon.Lemmas.CGP.Keychain.BentSpheres
import Canon.Lemmas.CGP.Keychain.GluingClass
import Canon.Lemmas.CGP.Keychain.GluingGraph
import Canon.Lemmas.CGP.Keychain.Value

/-!
# The gluing of the keychain

The bent cylinder from the empty surface to the mirror sphere and `Ŝ_k`, with its degree shifted
by `φ`, composed with the bent cylinder back to the empty surface, is `S² × S¹` with the three
circles and the class of winding times `φ 1 - φ 0`.

## Main results

* `CGP.Keychain.isGluing_keychain`: the gluing.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Manifold QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace CGP

namespace Keychain

variable {r : ℕ} [NeZero r]

/-- The angle of a point of a half, in half turns, as a continuous function. -/
def halfHeight {β : ℝ → ℝ} (hβ : IsCylinderReparam β) : C((cylinder (ClosedOrientedManifold.sphere
    2)).carrier, ℝ) :=
  ⟨fun w => β ((cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).1 : ℝ),
      hβ.contDiff.continuous.comp
    (continuous_subtype_val.comp (continuous_fst.comp (cylinderDiffeomorph
        (ClosedOrientedManifold.sphere 2)).continuous))⟩

/-- The lower end of the cylinder has angle `0`. -/
theorem halfHeight_inEnd {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (x : ((ClosedOrientedManifold.sphere
    2)).carrier) :
    halfHeight hβ ((cylinder (ClosedOrientedManifold.sphere 2)).inEnd x) = 0 := by
  show β _ = 0
  rw [cylinder_inEnd_eq, cylinderDiffeomorph_cylinderPoint,
    projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩, hβ.apply_zero]

/-- The upper end of the cylinder has angle one half turn. -/
theorem halfHeight_outEnd {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (x :
    ((ClosedOrientedManifold.sphere 2)).carrier) :
    halfHeight hβ ((cylinder (ClosedOrientedManifold.sphere 2)).outEnd x) = 1 := by
  show β _ = 1
  rw [cylinder_outEnd_eq, cylinderDiffeomorph_cylinderPoint,
    projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩, hβ.apply_one]

variable {N : ℕ} {γ ν : Fin (N + 1) → ℝ → ℝ × ℝ × ℝ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
  {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Space}

/-- The value of the class of the closed keychain on a loop is minus its winding times `a`. -/
theorem evalLoop_closedKeychain
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 orientation ψ)
    (h : IsLoopSystem γ ν) (col : Fin (N + 1) → WeightModuleB r)
    (hann : IsAnnulusOf (fun x => Tb 0 x) (Diagram.ofLoops h col) (0 : Fin (N + 1)))
    (hdeg : ∀ j, WeightModuleB.hasDegree r 0 (Fin.tail col j))
    (hproj : ∃ j, CategoryTheory.Projective (Fin.tail col j)) (a : ℂ) (n : ℤ)
    {y : ↥((closedKeychain hψ h col hann hdeg hproj a n).graph.support)ᶜ} (δ : Path y y) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ δ
        (closedKeychain hψ h col hann hdeg hproj a n).cohomologyClass =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (winding y.1)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((δ.map continuous_subtype_val).map winding.continuous)))) •
        (-((a : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := by
  have : IsEmpty (DecoratedSurface.empty r).surface.carrier := inferInstance
  refine (singularCohomologyB.evalLoop_forget _ δ _).symm.trans ?_
  refine (congrArg (singularCohomologyB.evalLoop ℤ _ δ)
    (DecoratedCobordism.forget_negClass (BordismB.ofClosed Space orientation)
      (drawing hψ h col hann) _)).trans ?_
  refine (map_neg _ _).trans ((congrArg Neg.neg
    ((singularCohomologyB.evalLoop_map _ δ _).trans
      ((singularCohomologyB.evalLoop_map _ _ _).trans (evalLoop_windingClass _ _)))).trans ?_)
  exact (zsmul_neg _ _).symm

/-- **The gluing of the keychain.**  If the graph of the closed keychain is the three circles
and the degree shift changes by `-a` from the mirror sphere to `Ŝ_k`, then the closed keychain
of weight `0` is a composition of the two bent cylinders. -/
theorem isGluing_keychain (hr : Odd r) {k : ℤ} (hk : k ≠ 0) {β : ℝ → ℝ}
    (hβ : IsCylinderReparam β)
    (φ : Fin (surface hr k).numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 orientation ψ)
    (h : IsLoopSystem γ ν) (col : Fin (N + 1) → WeightModuleB r)
    (hann : IsAnnulusOf (fun x => Tb 0 x) (Diagram.ofLoops h col) (0 : Fin (N + 1)))
    (hdeg : ∀ j, WeightModuleB.hasDegree r 0 (Fin.tail col j))
    (hproj : ∃ j, CategoryTheory.Projective (Fin.tail col j)) {a : ℂ}
    (ha : φ (Fin.natAdd (mirrorSphere hr k).numComponentsB ⟨0, Nat.one_pos⟩) -
      φ (Fin.castAdd (sphere r k).numComponentsB ⟨0, Nat.one_pos⟩) =
        -(a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hfig : (closedKeychain hψ h col hann hdeg hproj a 0).graph.figure =
      ((circlesFigure r k univ, ∅) : ManifoldFigure r Space))
    (hsupp : (closedKeychain hψ h col hann hdeg hproj a 0).graph.support = circlesSupport r k) :
    ((inCobordism hr hk).degreeShift φ).IsGluing (outCobordism hr hk)
      (closedKeychain hψ h col hann hdeg hproj a 0) := by
  set X := closedKeychain hψ h col hann hdeg hproj a 0 with hX
  have hg := isGluing_halves hβ
  have hs := support_gluing (T₁ := (inCobordism hr hk).graph) (T₂ := (outCobordism hr hk).graph)
    (T := X.graph) hβ (mem_support_inCobordism hr hk) (mem_support_outCobordism hr hk) hsupp
  obtain ⟨hf₁, hf₂⟩ := figure_gluing (T₁ := (inCobordism hr hk).graph)
    (T₂ := (outCobordism hr hk).graph) (T := X.graph) hβ (figure_inCobordism hr hk)
    (figure_outCobordism hr hk) hfig
  obtain ⟨B, hB, hB0⟩ := exists_maslovIndexB_eq_zero hr k
  refine ⟨halfMap β 0, halfMap β 1, hg, hs, hf₁, hf₂, ?_, B, hB, ?_⟩
  · have : IsEmpty (DecoratedSurface.empty r).surface.carrier := inferInstance
    refine (inCobordism hr hk).exists_isPullbackOn_of_halfCircles (outCobordism hr hk) X φ
      hg.continuous_left hg.continuous_right (fun y => ?_) ?_ ?_ rfl rfl winding (halfHeight hβ)
      (fun w => ⟨hβ.nonneg (cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).1.2.1,
        hβ.le_one (cylinderDiffeomorph (ClosedOrientedManifold.sphere 2) w).1.2.2⟩) (fun w => ?_)
            (fun w => ?_)
      (Fin.append (fun _ => 0) fun _ => 1) (fun i => ?_)
      (-(a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (fun i j => ?_)
      (fun y δ => evalLoop_closedKeychain hψ h col hann hdeg hproj a 0 δ)
    · exact (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩
    · exact fun w hw => (mem_support_inCobordism hr hk w).2
        ((halfMap_mem_circlesSupport_iff β 0 k w).1 (hsupp ▸ hw))
    · exact fun w hw => (mem_support_outCobordism hr hk w).2
        ((halfMap_mem_circlesSupport_iff β 1 k w).1 (hsupp ▸ hw))
    · exact (winding_slice _ _).trans (congrArg Circle.exp (congrArg (Real.pi * ·) (zero_add _)))
    · show ((winding (slice _) : Circle) : ℂ).im ≤ 0
      rw [winding_slice, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, mul_add, mul_one,
        add_comm, Real.sin_add_pi, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_nonneg (hβ.nonneg (cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)
            w).1.2.1))
        (mul_le_of_le_one_right Real.pi_nonneg (hβ.le_one (cylinderDiffeomorph
            (ClosedOrientedManifold.sphere 2) w).1.2.2))
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right, Int.cast_zero, Int.cast_one]
      · have e : (surface hr k).base (Fin.castAdd _ i) = Sum.inl ((mirrorSphere hr k).base i) :=
          Fin.addCases_left
            (motive := fun _ => (mirrorSphere hr k).surface.carrier ⊕ (sphere r k).surface.carrier)
            (left := fun i => Sum.inl ((mirrorSphere hr k).base i))
            (right := fun j => Sum.inr ((sphere r k).base j)) i
        exact (congrArg (fun v => halfHeight hβ (inHalf.outEnd v)) e).trans
          (halfHeight_inEnd hβ (mirror ((mirrorSphere hr k).base i)))
      · have e : (surface hr k).base (Fin.natAdd _ i) = Sum.inr ((sphere r k).base i) :=
          Fin.addCases_right
            (motive := fun _ => (mirrorSphere hr k).surface.carrier ⊕ (sphere r k).surface.carrier)
            (left := fun i => Sum.inl ((mirrorSphere hr k).base i))
            (right := fun j => Sum.inr ((sphere r k).base j)) i
        exact (congrArg (fun v => halfHeight hβ (inHalf.outEnd v)) e).trans
          (halfHeight_outEnd hβ ((sphere r k).base i))
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        rw [show i = ⟨0, Nat.one_pos⟩ from Fin.ext (Nat.lt_one_iff.1 i.isLt),
          show j = ⟨0, Nat.one_pos⟩ from Fin.ext (Nat.lt_one_iff.1 j.isLt)] <;>
        simp only [Fin.append_left, Fin.append_right, sub_self, zero_zsmul, sub_zero, one_zsmul,
          zero_sub, neg_zsmul, ha]
      rw [← neg_sub, ha]
  · show (0 : ℤ) = 0 + 0 - _
    rw [hB0]
    rfl

end Keychain

end CGP
