import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementClasses
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementPresentation
import Canon.Bridge.Proofs.SpinModular.Link.ClassValue
import Canon.Bridge.Proofs.SpinModular.Link.StatementValue
import Canon.Bridge.Proofs.SpinModular.Pair.Presentations

/-!
# Graded evaluations of surgery presentations as graded values of classes

Every closed connected oriented manifold has a presentation with evaluations in all degrees.  An
evaluation on a presentation is the graded value, at the negated degrees, of a gluing in space on
which the structures have their meridian values as surgery values.  Two presentations of one class
give one value.

## Main results

* `Canon.SpinModular.exists_presentation_evaluation`
* `Canon.SpinModular.exists_gluing_of_evaluation`
* `Canon.SpinModular.gradedValue_eq_of_class`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Function
open scoped Manifold ContDiff

universe w v u

namespace Canon.SpinModular

open _root_.SpinModular

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RibbonCategory C] in
/-- **Every manifold has a presentation with evaluations in all degrees.** -/
theorem exists_presentation_evaluation [Finite (SimpleClass C)] (o : Manifold.Orientation (𝓡 3) M)
    {G : Type*} [Nonempty G] (θ : 𝟭 C ≅ 𝟭 C) (deg : TensorCat.SimpleClass C → G) :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Kirby.IsSurgeryExterior L T M o g ∧
        ∀ d : Fin m → G, ∃ F : ℂ, ReshetikhinTuraev.IsGradedEvaluation ℂ θ deg L d F := by
  classical
  obtain ⟨m, L, T, g, n, w, e, hex, hcl⟩ := exists_isSurgeryExterior_isFramedClosure o
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  have : Fintype (TensorCat.SimpleClass C) := Fintype.ofEquiv _ TensorCat.otherSimpleClassEquiv
  have := Abelian.hasFiniteBiproducts (C := C)
  refine ⟨m, L, T, g, hex, fun d => ?_⟩
  exact ⟨_, n, w, e, extend e d (fun _ => Classical.arbitrary G), hcl,
    hcl.bijective.1.extend_apply _ _, inferInstance, inferInstance, rfl⟩

variable [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep] [Fintype (SimpleClass C)] {G : Type w}
  [CommGroup G] {deg : TensorCat.SimpleClass C → G}

omit [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep] in
/-- **An evaluation on a presentation is the graded value of a gluing in space at the negated
degrees, and the meridian values of structures are surgery values there.** -/
theorem exists_gluing_of_evaluation [IsFusionCategory ℂ C] (hdeg : IsDegree ℂ (additiveDegree deg))
    {o : Manifold.Orientation (𝓡 3) M} {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L.toLink} {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hex : Kirby.IsSurgeryExterior L T M o g) {d : Fin m → G} {F : ℂ}
    (hF : ReshetikhinTuraev.IsGradedEvaluation ℂ (TensorCat.otherTwist C) deg L d F) :
    ∃ (L₀ : Knot.Link (𝓡 3) E3 m) (v : Fin m → ℝ → E3)
      (hv : ∀ i, IsFraming (L₀.toPeriodOne.curve i) (v i)) (τ : Fin m → ℝ × ℂ → E3)
      (ψ : SphereThree → M) (σ : Fin m → ℝ × ℂ → M),
      L₀.toPeriodOne.HasTubeFramings τ
        (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber ∧
      L₀.toPeriodOne.IsSurgeryGluing o.toOther τ ψ σ ∧
      L.toLink.linkingMatrix L.framing =
        (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).linkingMatrix ∧
      F = RibbonValue.weightedValue ℂ ⟨L₀.toPeriodOne, v, hv⟩ (fun s : SimpleClass C => s.rep)
        (fun i => degreeWeight ℂ (additiveDegree deg) (-Additive.ofMul (d i))) ∧
      ∀ {H : Type w} [CommGroup H] {c : H}, c * c = 1 →
        ∀ (p₀ : Manifold.OrientedFrameBundle o) (s : Manifold.GeneralisedSpinStructure o p₀ c)
          (d : Fin m → H),
          (∀ i, s.IsMeridianValue g T i (d i)) ↔
            HasSurgeryValues (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink) ψ (Additive.ofMul c)
              (frameClassEquiv finrank_euclideanSpace_fin p₀ s.1) (Additive.ofMul ∘ d) := by
  obtain ⟨L₀, v, hv, hiso, hfr, hmat, hval⟩ := exists_weightedValue_of_isGradedEvaluation hdeg hF
  obtain ⟨τ, ψ, σ, hτ, hg, hiff⟩ := exists_gluing_isMeridianValue_iff.{w} hex hiso hfr
  exact ⟨L₀, v, hv, τ, ψ, σ, hτ, hg, hmat, hval, hiff⟩

variable [IsModularCategory ℂ C] {o : ManifoldOrientation (𝓡 3) M} {A : Type*} [AddCommGroup A]
  {deg' : SimpleClass C → A} {c : A} {F F' : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {τ' : Fin F'.numComponents → ℝ × ℂ → E3}
  {ψ' : SphereThree → M} {σ' : Fin F'.numComponents → ℝ × ℂ → M}

omit [ConnectedSpace M] in
/-- **One class has one graded value.** -/
theorem gradedValue_eq_of_class [Finite A] (hdeg : IsDegree ℂ deg')
    (J : AddChar A ℂ → SimpleClass C) (hJ : ∀ χ, IsBraidingClass deg' χ (J χ))
    (hd : ∀ χ, deg' (J χ) = 0) (hθ : ∀ χ, twistScalar ℂ (J χ).rep = χ c) {D : ℂ}
    (hD : D * D = sphericalDim ℂ C) (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (hτ' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing o τ' ψ' σ')
    {s : singularHomology 1 (PositiveFrames o 3) →+ A}
    (hs : ∀ γ : C(Circle, PositiveFrames o 3), IsPlaneTurn γ → s (closedCurveClass γ) = c)
    {v : Fin F.numComponents → A} {v' : Fin F'.numComponents → A}
    (hv : HasSurgeryValues F ψ c s v) (hv' : HasSurgeryValues F' ψ' c s v') :
    gradedValue ℂ D deg' F v = gradedValue ℂ D deg' F' v' := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hS : IsUnit (sMatrix ℂ C) := by
    have h := IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)
    convert h
    rfl
  refine gradedValue_eq_of_loopValues_of_class hS hdeg J hJ hd hθ D
    hτ g hτ' g' (fun K K' h h' e hread col => ?_) hs hv hv'
  let X : ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have hdisj : ∀ {K F : SpatialFramedLink}, K.IsApart F →
      Disjoint K.toFramedLink.image F.toFramedLink.image := disjoint_image_of_isApart
  exact RibbonValue.kirbyValue_eq_of_gluings (M := X) hτ g hτ' g' K K' (hdisj h) (hdisj h') e
    hread (fun i => (col i).rep) D hD

end Canon.SpinModular

end
