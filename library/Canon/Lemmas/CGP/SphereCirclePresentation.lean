/-
Computable surgery presentations of the product of the 2-sphere and the circle.
-/
import Canon.Lemmas.CGP.Keychain.Instance
import Canon.Lemmas.CGP.PresentationMeridian
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.RibbonGraph.InManifoldFigure

/-!
# Computable presentations of `S² × S¹`

The surgery on the unknot with framing `0` gives `S² × S¹`, and the meridians of the unknot become
the circles over the points of the sphere.  So for a class `w` of `S² × S¹` the presentation of
the empty graph by the unknot is computable exactly when the value of `w` on these circles is not
the class of an integer.

## Main definitions

* `CGP.sphereCircleMap`: the surgery map of the 3-sphere to `S² × S¹`.

## Main results

* `CGP.isSurgeryPresentation_sphereCircleMap`: the surgery presentation of `S² × S¹`.
* `CGP.evalLoop_sphereCircleMap`: the value of a class on the meridians of the unknot.
* `CGP.isPresentationColouring_sphereCircleMap_iff`: the colouring that a class induces.
* `CGP.isComputablePresentation_sphereCircleMap_iff`: when the presentation is computable.
* `CGP.exists_isComputablePresentation_sphereCircleMap`: classes for which it is.
-/

open AlgebraicTopology RibbonGraphB CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace CGP

/-- The surgery map of the round circle of the cube onto `S² × S¹`.  Its values on the circle play
no role. -/
def sphereCircleMap (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  Keychain.ofProd.symm (Keychain.surgeryMap y)

/-- A class of the circle is the winding class with its value on the circle run once. -/
theorem circleValueClass_singularCohomologyOneCircle {A : Type*} [AddCommGroup A]
    (b : singularCohomologyB ℤ Circle A 1) :
    circleValueClass A (singularCohomologyOneCircle ℤ A b) = b := by
  refine (singularCohomologyOneCircle ℤ A).injective ?_
  generalize singularCohomologyOneCircle ℤ A b = a
  have h := evalLoop_map_circleValueClass (ContinuousMap.id Circle) a (Circle.loop 0 1)
  rw [singularCohomologyB.evalLoop_map] at h
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (circleValueClass A a)
  rw [← hφ] at h ⊢
  rw [singularCohomologyOneCircle_mk]
  exact Eq.trans h ((congrArg (fun g => Multiplicative.toAdd g • a)
    (Circle.fundamentalGroupEquiv_loop 0 1)).trans (one_zsmul a))

/-- The class of winding along a map `ℓ` to the circle takes its coefficient on a closed curve that
`ℓ` carries to the circle run once. -/
theorem evalLoop_map_circleValueClass_of_section {A : Type*} [AddCommGroup A] {Y : Type}
    [TopologicalSpace Y] {ℓ : C(Y, Circle)} {c : C(Circle, Y)} (hc : ∀ z, ℓ (c z) = z) (a : A) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop c)
      (singularCohomologyB.map ℤ A 1 ℓ (circleValueClass A a)) = a := by
  have h := evalLoop_map_circleValueClass (ContinuousMap.id Circle) a
    (FundamentalGroup.circleLoop (ContinuousMap.id Circle))
  rw [singularCohomologyB.evalLoop_map] at h ⊢
  exact (singularCohomologyB.evalLoop_congr _ _ (fun s => hc _) _).trans
    (h.trans ((congrArg (fun g => Multiplicative.toAdd g • a)
      Circle.fundamentalGroupEquiv_circleClass_id).trans (one_zsmul a)))

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The meridians of the unknot in `S² × S¹`.**  Every class of `S² × S¹` takes on the image of
the boundary of a meridian disc of the round annulus its value on the circles over the points of
the sphere. -/
theorem evalLoop_sphereCircleMap {A : Type*} [AddCommGroup A]
    (w : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) A 1)
    (X : C) {ρ : Fin (Diagram.roundAnnulus X true).graph.ribbons} {p u v : ℝ × ℝ × ℝ}
    (hd : (Diagram.roundAnnulus X true).IsMeridianDisc ρ p u v)
    {μ c : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)}
    (hμ : ∀ z : Circle,
      μ z = sphereCircleMap (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v)))
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hc : ∀ z, c z = (q, z)) :
    singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) w =
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop c) w := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨⟨b', b⟩, rfl⟩ := (singularCohomologyOneProdEquiv ℤ A).surjective w
  obtain rfl : b' = 0 := (subsingleton_singularCohomology_one ℤ _ A).elim _ _
  have hw : singularCohomologyOneProdEquiv ℤ A (0, b) =
      singularCohomologyB.map ℤ A 1 (ContinuousMap.snd :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle, Circle)) b := by
    show singularCohomologyOneProdMap ℤ A (0, b) = _
    rw [singularCohomologyOneProdMap, LinearMap.coprod_apply, map_zero, zero_add]
  rw [hw, ← circleValueClass_singularCohomologyOneCircle b]
  generalize singularCohomologyOneCircle ℤ A b = a
  have h := Keychain.evalLoop_meridian_of_axis (r := 1) (φ := Keychain.surgeryMap)
    isLoopSystem_roundStrand (fun _ => QuantumGroup.UnrolledSl2.typicalModule 1 0) a
    (ψ := roundSimilarity.toHomeomorph) roundSimilarity_stereoInv Keychain.surgeryComplMap
    (fun _ => rfl) (m := 1) (fun θ y hy => by
      rw [Int.cast_one, one_mul]
      exact Keychain.winding_surgeryMap_of_axis hy) rfl (p := p) (u := u) (v := v) ?_
    ((Keychain.ofProd : C(_, Keychain.Space)).comp μ) fun z => ?_
  · rw [evalLoop_map_circleValueClass_of_section (c := c) (fun z => congrArg Prod.snd (hc z)),
      singularCohomologyB.evalLoop_map]
    rw [Keychain.windingClass, singularCohomologyB.evalLoop_map, one_zsmul] at h
    exact (singularCohomologyB.evalLoop_congr _ _ (fun s =>
      (congrArg Prod.snd (Keychain.ofProd.symm_apply_apply (μ _))).symm) _).trans h
  · obtain rfl : ρ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hd
  · exact (congrArg Keychain.ofProd (hμ z)).trans (Keychain.ofProd.apply_symm_apply _)

variable {T : InManifold C ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)}

/-- The surgery on the unknot with framing `0` presents the empty graph of `S² × S¹`. -/
theorem isSurgeryPresentation_sphereCircleMap (X : C) (hT : T.support = ∅) :
    IsSurgeryPresentation Keychain.tube sphereCircleMap (Diagram.roundAnnulus X true)
      (fun _ => (0 : Fin 1)) T := by
  refine ⟨Keychain.isSurgeryMap_surgeryMap.comp_diffeomorph Keychain.ofProd.symm
      Keychain.preserves_ofProd.diffeomorph_symm, Function.injective_of_subsingleton _,
    fun i => ⟨rfl, rfl, Subsingleton.elim 0 i ▸
      Keychain.isAnnulusOf_tube (fun _ => rfl) fun _ => rfl⟩, ?_⟩
  have he : ({z ∈ (Diagram.roundAnnulus X true).figure.1 | ∀ (i : Fin 1) s,
      z.1 ≠ (Diagram.roundAnnulus X true).strand ((fun _ => (0 : Fin 1)) i) s},
      (Diagram.roundAnnulus X true).figure.2) = ((∅, ∅) : Figure C) := by
    refine Prod.ext (eq_empty_iff_forall_notMem.2 ?_) (eq_empty_iff_forall_notMem.2 ?_)
    · rintro z ⟨⟨r, s, -, a, -, b, -, c, rfl⟩, hz⟩
      exact hz 0 s rfl
    · rintro z ⟨c, -⟩
      exact c.elim0
  rw [he, Figure.image_empty, T.figure_eq_empty_of_support_eq_empty hT]

/-- The colouring that a class of `S² × S¹` induces on the surgery presentation by the unknot with
framing `0` is its value on the circles over the points of the sphere. -/
theorem isPresentationColouring_sphereCircleMap_iff (X : C) (hT : T.support = ∅) {A : Type*}
    [AddCommGroup A] (w : singularCohomologyB ℤ ↥(T.support)ᶜ A 1)
    (g : Fin (Diagram.roundAnnulus X true).graph.ribbons → A) {c : C(Circle, ↥(T.support)ᶜ)}
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hc : ∀ z, (c z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) = (q, z)) :
    IsPresentationColouring Keychain.tube sphereCircleMap (Diagram.roundAnnulus X true)
        (fun _ => (0 : Fin 1)) T w g ↔
      ∀ ρ, g ρ = singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop c) w := by
  have hP := isSurgeryPresentation_sphereCircleMap X hT
  let i : C(↥(T.support)ᶜ, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle, ↥(T.support)ᶜ) :=
    ⟨fun x => ⟨x, fun hx => by simp [hT] at hx⟩, continuous_id.subtype_mk _⟩
  have hw : ∀ μ : C(Circle, ↥(T.support)ᶜ),
      singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop (i.comp μ))
          (singularCohomologyB.map ℤ A 1 j w) =
        singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) w := fun μ => by
    rw [singularCohomologyB.evalLoop_map]
    exact singularCohomologyB.evalLoop_congr _ _ (fun s => rfl) w
  have key : ∀ (ρ : Fin (Diagram.roundAnnulus X true).graph.ribbons) (p a b : ℝ × ℝ × ℝ),
      (Diagram.roundAnnulus X true).IsMeridianDisc ρ p a b → ∀ μ : C(Circle, ↥(T.support)ᶜ),
        (∀ z : Circle, (μ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) =
          sphereCircleMap (sphereChart (p + (z : ℂ).re • a + (z : ℂ).im • b))) →
        singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop μ) w =
          singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop c) w :=
    fun ρ p a b hd μ hμ => (hw μ).symm.trans
      ((evalLoop_sphereCircleMap _ X hd (μ := i.comp μ) (c := i.comp c) hμ hc).trans (hw c))
  constructor
  · intro h ρ
    obtain ⟨p, a, b, μ, hd, hμ⟩ := hP.exists_meridian ρ
    rw [← h.2 ρ p a b hd μ hμ, key ρ p a b hd μ hμ]
  · exact fun h => ⟨hP, fun ρ p a b hd μ hμ => (key ρ p a b hd μ hμ).trans (h ρ).symm⟩

/-- **Computable presentations of `S² × S¹`.**  For the empty graph and a class `w`, the surgery
presentation by the unknot with framing `0` is computable exactly when its component has as colour
the value of `w` on the circles over the points of the sphere and this value is not the class of
an integer. -/
theorem isComputablePresentation_sphereCircleMap_iff (X : C) (hT : T.support = ∅)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (g : Fin (Diagram.roundAnnulus X true).graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {c : C(Circle, ↥(T.support)ᶜ)} {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hc : ∀ z, (c z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) = (q, z)) :
    IsComputablePresentation T w Keychain.tube sphereCircleMap (Diagram.roundAnnulus X true)
        (fun _ => (0 : Fin 1)) g ↔
      (∀ ρ, g ρ = singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop c) w) ∧
      ∀ k : ℤ, singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop c) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  have h := isPresentationColouring_sphereCircleMap_iff X hT w g hc
  constructor
  · rintro ⟨hg, h' | h'⟩
    · exact ⟨h.1 hg, fun k => h.1 hg (0 : Fin 1) ▸ h'.2 0 k⟩
    · exact absurd h'.1 one_ne_zero
  · exact fun ⟨hg, h'⟩ => ⟨h.2 hg, Or.inl ⟨one_ne_zero, fun _ k => (hg (0 : Fin 1)).symm ▸ h' k⟩⟩

/-- **A class for which the presentation is computable.**  For every `a` in `ℂ/2ℤ` that is not the
class of an integer there is a class of `S² × S¹` with the value `a` on the meridians of the unknot,
and with this class the surgery presentation of the empty graph by the unknot with framing `0` is
computable. -/
theorem exists_isComputablePresentation_sphereCircleMap (X : C) (hT : T.support = ∅)
    {a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (ha : ∀ k : ℤ, a ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      IsComputablePresentation T w Keychain.tube sphereCircleMap (Diagram.roundAnnulus X true)
        (fun _ => (0 : Fin 1)) fun _ => a := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨q⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
  let ℓ : C(↥(T.support)ᶜ, Circle) := ⟨fun y => y.1.2, by fun_prop⟩
  let c : C(Circle, ↥(T.support)ᶜ) :=
    ⟨fun z => ⟨(q, z), fun hx => by simp [hT] at hx⟩, by fun_prop⟩
  have hv := evalLoop_map_circleValueClass_of_section (ℓ := ℓ) (c := c) (fun _ => rfl) a
  refine ⟨singularCohomologyB.map ℤ _ 1 ℓ (circleValueClass _ a),
    (isComputablePresentation_sphereCircleMap_iff X hT _ _ (c := c) fun _ => rfl).2 ?_⟩
  rw [hv]
  exact ⟨fun _ => rfl, ha⟩

end CGP
