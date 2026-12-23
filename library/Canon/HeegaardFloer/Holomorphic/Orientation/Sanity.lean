import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.Brouwer.OnePoint
import Canon.Lemmas.FloerApplications.Signs.Transport.PotentialSegment
import Canon.Lemmas.FloerApplications.Signs.Triangle.LocalLinearisation
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.FloerAnalysis.Orientation.SphereSumClass
import Canon.Lemmas.FloerAnalysis.Orientation.SphereSumModel
import Canon.Lemmas.FloerAnalysis.Orientation.Stabilisation
import Canon.Lemmas.HeegaardFloer.LineSphereModel
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Lemmas.Links2.KnotHomology.PlaneOrientation
import Mathlib.Analysis.Complex.CoveringMap
import Canon.Lemmas.Links2.HatFloer.PlaneOrientation

/-!
# Tests for coherent orientations

In dimension zero, the symmetric product of no circles, a framing is an invertible square matrix.
Its sign, the sign of the determinant, is a coherent system of orientations; the opposite signs
are not, because gluing multiplies signs.  The complex then has no differential, so its homology
is free on the generators.  On the Riemann sphere the strip that goes once over the sphere is the
sum of the constant strip with one sphere, with two points; it is no sum with no points, and the
constant strip is not itself with that sphere spliced in.  Between two axes both strips lie over
classes of disks once the frames are adapted to the axes.

In the plane coherent systems exist for the real axis and the punctured circle.  Every system counts
the bigon between them as `1` or `-1`, and both signs occur.
-/

namespace HeegaardFloer.OrientationTest

open scoped Manifold ContDiff
open Set SingularInstanton PointOrientation

noncomputable section

section Example

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X] (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X))
  (Tα Tβ : Set X)

/-- The empty framing is positive. -/
theorem pointOrientation_empty {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X) (r : StripRep 0 X) :
    (pointOrientation 𝒥 Tα Tβ).sign φ J r emptyBorder = 1 :=
  relSign_self_null isFraming_empty

theorem signedDifferential_eq_zero (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) (G : Set ↥(Tα ∩ Tβ)) :
    o.signedDifferential J P G = 0 := by
  have h : ∀ x y, o.signedCount J x y (P x y) = 0 := fun x y =>
    signedCount_zeroDim rfl o J x y _
  refine Finsupp.lhom_ext fun x c => ?_
  simp [CoherentOrientation.signedDifferential, h]

/-- The homology is free on the generators. -/
theorem nonempty_signedHomology_equiv (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) (G : Set ↥(Tα ∩ Tβ)) :
    Nonempty (o.signedHomology J P G ≃+ (↥G →₀ ℤ)) := by
  unfold CoherentOrientation.signedHomology
  rw [signedDifferential_eq_zero]
  refine ⟨((Submodule.quotEquivOfEqBot _ ?_).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)).toAddEquiv⟩
  simp [Submodule.submoduleOf, LinearMap.range_zero]

end Example

/-- The sign of an orbit of disks is `1` or `-1`. -/
theorem hasDiskSign_eq_one_or {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ} (h : o.HasDiskSign J φ O ε) :
    ε = 1 ∨ ε = -1 := by
  obtain ⟨hJ, -, -, -, r, b, hr, -, -, -, -, hb, -, rfl⟩ := h
  exact o.sign_eq_one_or φ J r b hJ hr.1 hb

/-- Only the disks that are holomorphic for a path of the system have signs: the orbit belongs to
the unparametrised moduli space of such a path. -/
theorem mem_of_hasDiskSign {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ} (h : o.HasDiskSign J φ O ε) :
    J ∈ 𝒥 ∧ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ :=
  ⟨h.1, h.2.1⟩

/-- An orbit counts with the sign it has, whichever sign that is. -/
theorem diskSign_of_hasDiskSign {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ} (h : o.HasDiskSign J φ O ε) :
    o.diskSign J φ O = ε :=
  FloerAnalysis.Orientation.diskSign_eq o h

/-- The disk of the orbit, the origin of time, the frame along it and the framing do not matter:
an orbit has at most one sign. -/
theorem hasDiskSign_unique {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {ε ε' : ℤ} (h : o.HasDiskSign J φ O ε)
    (h' : o.HasDiskSign J φ O ε') : ε = ε' :=
  FloerAnalysis.Orientation.hasDiskSign_unique o h h'

/-- A rigid disk has exactly one sign in every system: its linearised operator is onto and the
velocity of translation spans its kernel. -/
theorem existsUnique_sign_of_rigid {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y} (hJ : J ∈ 𝒥)
    {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (r : StripRep d X)
    (hr : r.IsSmoothlyOver φ)
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hlin : r.IsLinearization J) {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d)
    (hvel : r.IsTranslationVelocity J v) (hv0 : v ≠ 0)
    (honto : Set.SurjOn (r.operator J) (stripSections d) (stripTargets d))
    (hker : ∀ ξ ∈ stripSections d, r.operator J ξ = 0 → ∃ a : ℝ, ξ = a • v) :
    ∃! ε : ℤ, o.HasDiskSign J φ {w | IsTranslate u w} ε :=
  FloerAnalysis.Orientation.existsUnique_hasDiskSign o hJ hu r hr hmap hlin hv hvel hv0 honto hker

/-- Reversing the orientation of a generator reverses the signs of the disks that start or end
there. -/
theorem hasDiskSign_changeAtGenerators {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o : CoherentOrientation 𝒥 Tα Tβ) (f : ↥(Tα ∩ Tβ) → ℤˣ) {x y : ↥(Tα ∩ Tβ)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ} (h : o.HasDiskSign J φ O ε) :
    (FloerAnalysis.Orientation.changeAtGenerators o f).HasDiskSign J φ O
      (((f x * f y : ℤˣ) : ℤ) * ε) := by
  obtain ⟨h1, h2, u, hu, r, b, hr, hmap, hl, hm, hn, hb, hv, rfl⟩ := h
  exact ⟨h1, h2, u, hu, r, b, hr, hmap, hl, hm, hn, hb, hv, rfl⟩

open FloerAnalysis.Orientation in
/-- The sign of gluing is forced: the framings of an operator of index zero by nothing and by one
unknown equal to one equation agree, but followed by a framing of index one they differ, and so
does the sign read in them. -/
theorem gluingSign_stabilised (z : ℤ) :
    relSign (fun _ => 0) ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _)
        ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _) univ emptyFraming stabilisedFraming = 1 ∧
      StripRep.gluingSign emptyFraming valueFraming z =
        StripRep.gluingSign stabilisedFraming valueFraming z *
          relSign (fun _ => 0) (constantSections : Set _)
            ((⊥ : Submodule ℝ (ℝ × ℝ → Fin 1 → ℂ)) : Set _) univ
            (stabilisedFraming.append valueFraming) (emptyFraming.append valueFraming) ∧
      StripRep.gluingSign emptyFraming valueFraming z = z := by
  refine ⟨relSign_stabilised, ?_, by simp [emptyFraming, valueFraming, Border.m]⟩
  rw [relSign_append_stabilised]
  simp [emptyFraming, stabilisedFraming, valueFraming, Border.m, Border.n]

section Point

/-- The space with one point, as a manifold of complex dimension zero. -/
abbrev Point : Type := Fin 0 → ℂ

instance : Subsingleton (StripRep 0 Point) :=
  inferInstanceAs (Subsingleton ((ℝ × ℝ → Point) × _ × _ × _))

/-- The class of the constant disk. -/
def pointClass (x : ↥((univ : Set Point) ∩ univ)) :
    WhitneyClass (univ : Set Point) univ (x : Point) x :=
  Quot.mk _ ⟨ContinuousMap.const _ 0, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩

/-- Every representative over the point lies over the class of the constant disk. -/
theorem isOver_point (r : StripRep 0 Point) (x : ↥((univ : Set Point) ∩ univ)) :
    r.IsOver (pointClass x) := by
  have hv : ∀ (T : Set Point) (q : Point), q ∈ T → tangentVectors (d := 0) T q = univ := fun T q hq =>
    eq_univ_of_forall fun v => ⟨fun _ => q, contMDiff_const, by simp [hq], rfl,
      Subsingleton.elim _ _⟩
  have hi : ∀ A : (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ), A '' realVectors 0 = univ := fun A =>
    eq_univ_of_forall fun v => ⟨0, fun k => k.elim0, Subsingleton.elim _ _⟩
  have he : ∀ σ, r.HasEnd (x : Point) σ := fun σ =>
    ⟨0, 0, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, contDiffOn_const, ⟨0, fun _ _ _ => by simp only [extChartAt_source, chartAt_self_eq]; exact mem_univ _⟩,
      convergesAtEnd_subsingleton _ _ σ, convergesAtEnd_subsingleton _ _ σ,
      convergesAtEnd_subsingleton _ _ σ⟩
  refine ⟨⟨_, _, rfl, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_, ?_,
    fun t => ⟨by rw [hi, hv _ _ (mem_univ _)], by rw [hi, hv _ _ (mem_univ _)]⟩, he _, he _⟩
  · exact contMDiffOn_const.congr fun a _ =>
      show _ = (⟨0, 0⟩ : TangentBundle 𝓘(ℝ, Fin 0 → ℂ) Point) from
        Bundle.TotalSpace.ext (Subsingleton.elim _ _) (heq_of_eq (Subsingleton.elim (α := Fin 0 → ℂ) _ _))
  · exact contDiffOn_const.congr fun a _ => show _ = (0 : _ →L[ℝ] _) from Subsingleton.elim _ _

/-- Over the point the laws leave no choice: every coherent system is the one of determinants, so
the system of the opposite signs is not coherent. -/
theorem eq_pointOrientation (o : CoherentOrientation univ (univ : Set Point) univ)
    (x : ↥((univ : Set Point) ∩ univ)) (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) Point)
    (r : StripRep 0 Point) (b : StripBorder 0)
    (hb : b.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0)) :
    o.sign (pointClass x) J r b = nullSign b := by
  have hr := fun r => isOver_point r x
  have hop := operator_eq r J
  have key : ∀ b', b'.IsFraming nullOperator (stripSections 0) (stripTargets 0) (stripForms 0) →
      o.sign (pointClass x) J r b' = o.sign (pointClass x) J r emptyBorder * nullSign b' :=
    fun b' hb' => by
      have := o.sign_mul_relSign (pointClass x) J r emptyBorder b' (mem_univ _) (hr _)
        (hop ▸ isFraming_empty) (hop ▸ hb')
      rwa [hop] at this
  have he : nullSign emptyBorder = 1 := relSign_self_null isFraming_empty
  obtain ⟨T₀, hT⟩ := o.sign_glue (pointClass x) (pointClass x) J r r emptyBorder emptyBorder 0
    (mem_univ _) (hr _) (hr _) (fun _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩) (fun _ _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩) (fun _ _ => Subsingleton.elim _ _)
    (hop ▸ isFraming_empty) (hop ▸ isFraming_empty)
  have hglue := hT T₀ le_rfl (pointClass x) (hr _)
  rw [transport_eq, transport_eq, Subsingleton.elim (r.glue r T₀) r,
    key _ (nullSign_append isFraming_empty isFraming_empty).1,
    (nullSign_append isFraming_empty isFraming_empty).2, he] at hglue
  rcases o.sign_eq_one_or (pointClass x) J r emptyBorder (mem_univ _) (hr _)
      (hop ▸ isFraming_empty) with h | h
  · rw [key b hb, h, one_mul]
  · rw [h] at hglue
    norm_num at hglue

/-- Signs are units: no coherent system on the point assigns zero everywhere. -/
theorem not_exists_zero_sign :
    ¬ ∃ o : CoherentOrientation (univ : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ)))
        (univ : Set (Fin 0 → ℂ)) univ,
      ∀ (x y : ↥((univ : Set (Fin 0 → ℂ)) ∩ univ))
        (φ : WhitneyClass (univ : Set (Fin 0 → ℂ)) univ (x : Fin 0 → ℂ) y)
        (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ)) (r : StripRep 0 (Fin 0 → ℂ))
        (b : StripBorder 0), o.sign φ J r b = 0 := by
  rintro ⟨o, h⟩
  let x : ↥((univ : Set Point) ∩ univ) := ⟨0, mem_univ _, mem_univ _⟩
  let J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) Point := fun _ _ => 0
  let r : StripRep 0 Point := (fun _ => 0, 0, 0, 0)
  rcases o.sign_eq_one_or (pointClass x) J r emptyBorder (mem_univ _) (isOver_point r x)
      (operator_eq r J ▸ isFraming_empty) with e | e <;>
    simp [h] at e

/-- A value: the framing by the matrix `-1` is negative. -/
theorem pointOrientation_neg_one (x : ↥((univ : Set Point) ∩ univ))
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) Point) (r : StripRep 0 Point) :
    (pointOrientation univ (univ : Set Point) univ).sign (pointClass x) J r
      ⟨1, 1, fun _ => 0, fun _ _ => 0, -1⟩ = -1 := by
  refine (nullSign_eq_sign_det _ _ _ ((isFraming_iff _).2 ⟨fun _ => ⟨0, 0, ?_, rfl⟩, ?_⟩)).trans ?_
  · simp [strip]
  · have h : IsUnit (-1 : Matrix (Fin 1) (Fin 1) ℝ) := isUnit_one.neg
    exact ⟨Matrix.mulVec_injective_iff_isUnit.2 h, Matrix.mulVec_surjective_iff_isUnit.2 h⟩
  · simp

/-- Two framings of one operator can have different signs. -/
theorem exists_sign_ne :
    ∃ (o : CoherentOrientation (univ : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ)))
          (univ : Set (Fin 0 → ℂ)) univ) (x : ↥((univ : Set (Fin 0 → ℂ)) ∩ univ))
      (φ : WhitneyClass (univ : Set (Fin 0 → ℂ)) univ (x : Fin 0 → ℂ) x)
      (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ)) (r : StripRep 0 (Fin 0 → ℂ))
      (b b' : StripBorder 0), r.IsOver φ ∧
      b.IsFraming (r.operator J) (stripSections 0) (stripTargets 0) (stripForms 0) ∧
      b'.IsFraming (r.operator J) (stripSections 0) (stripTargets 0) (stripForms 0) ∧
      o.sign φ J r b ≠ o.sign φ J r b' := by
  let x : ↥((univ : Set Point) ∩ univ) := ⟨0, mem_univ _, mem_univ _⟩
  let r : StripRep 0 Point := (fun _ => 0, 0, 0, 0)
  let J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) Point := fun _ _ => 0
  refine ⟨pointOrientation univ univ univ, x, pointClass x, J, r, emptyBorder,
    ⟨1, 1, fun _ => 0, fun _ _ => 0, -1⟩, isOver_point r x, operator_eq r J ▸ isFraming_empty,
    operator_eq r J ▸ (isFraming_iff _).2 ⟨fun _ => ⟨0, 0, ?_, rfl⟩, ?_⟩, ?_⟩
  · simp [strip]
  · have h : IsUnit (-1 : Matrix (Fin 1) (Fin 1) ℝ) := isUnit_one.neg
    exact ⟨Matrix.mulVec_injective_iff_isUnit.2 h, Matrix.mulVec_surjective_iff_isUnit.2 h⟩
  · rw [pointOrientation_empty, pointOrientation_neg_one]
    decide

/-- The operator with no kernel and no cokernel is oriented positively by its empty framing. -/
theorem exists_sign_empty_eq_one :
    ∃ o : CoherentOrientation (univ : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ)))
        (univ : Set (Fin 0 → ℂ)) univ,
      ∀ (x : ↥((univ : Set (Fin 0 → ℂ)) ∩ univ))
        (φ : WhitneyClass (univ : Set (Fin 0 → ℂ)) univ (x : Fin 0 → ℂ) x)
        (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ)) (r : StripRep 0 (Fin 0 → ℂ)),
        o.sign φ J r ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ = 1 :=
  ⟨pointOrientation univ univ univ, fun _ φ J r => pointOrientation_empty univ univ univ φ J r⟩

/-- A constant disk is not rigid modulo translation: it has no sign. -/
theorem exists_forall_not_hasDiskSign :
    ∃ o : CoherentOrientation (univ : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ)))
        (univ : Set (Fin 0 → ℂ)) univ,
      ∀ (x : ↥((univ : Set (Fin 0 → ℂ)) ∩ univ))
        (φ : WhitneyClass (univ : Set (Fin 0 → ℂ)) univ (x : Fin 0 → ℂ) x)
        (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ))
        (O : Set C(Metric.closedBall (0 : ℂ) 1, Fin 0 → ℂ)) (ε : ℤ),
        ¬ o.HasDiskSign J φ O ε :=
  ⟨pointOrientation univ univ univ, fun _ φ J O ε => not_hasDiskSign univ univ univ _ J φ O ε⟩

/-- A single generator on the point has nonzero homology. -/
theorem exists_signedHomology_nontrivial :
    ∃ (o : CoherentOrientation (univ : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ)))
          (univ : Set (Fin 0 → ℂ)) univ) (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (Fin 0 → ℂ))
      (x : ↥((univ : Set (Fin 0 → ℂ)) ∩ univ)),
      Nontrivial (o.signedHomology J (fun _ _ _ => True) {x}) := by
  let x : ↥((univ : Set Point) ∩ univ) := ⟨0, mem_univ _, mem_univ _⟩
  let J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) Point := fun _ _ => 0
  refine ⟨pointOrientation univ univ univ, J, x, ?_⟩
  obtain ⟨e⟩ := nonempty_signedHomology_equiv univ univ univ (pointOrientation univ univ univ) J
    (fun _ _ _ => True) {x}
  exact e.symm.injective.nontrivial

end Point

end

end HeegaardFloer.OrientationTest

namespace HeegaardFloer.OrientationTest

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis.SphereSumModel Canon.Models.RiemannSphereOnePoint

noncomputable section

/-! ### Sums with spheres

On the Riemann sphere with its complex structure, multiplication by `-(z - a)(z + a)` is the
model of a sphere of degree one, of first Chern number two, spliced in at the middle. -/

/-- The inversion of the Riemann sphere, the sphere that is spliced in. -/
def inversion : C(OnePoint ℂ, Line) := ⟨fun x => (show Line from sphereInv x), continuous_sphereInv⟩

/-- The distance from the middle is the absolute value of the offset. -/
theorem distFrom_middle (q : ℝ × ℝ) : StripRep.distFrom middle q = ‖offset q‖ := rfl

/-- The homotopy of the model starts at the constant map with the inversion attached. -/
theorem attachSphere_inversion (q : ℝ × ℝ) :
    StripRep.attachSphere (fun _ => finite 0) inversion middle (1 / 4) q = homotopy 0 q := by
  unfold StripRep.attachSphere
  simp only [show Complex.equivRealProd.symm q - Complex.equivRealProd.symm middle = offset q
    from rfl]
  have hb : blend (0, q) = max (1 / 8 - ‖offset q‖) 0 := by simp [blend]
  rcases lt_or_ge ‖offset q‖ (1 / 8) with h | h
  · rw [if_neg (by linarith), if_neg (by linarith)]
    show (show Line from sphereInv ((offset q / ((1 / 4 / 2 - ‖offset q‖ : ℝ) : ℂ) : ℂ) :
      OnePoint ℂ)) = _
    rcases eq_or_ne (offset q) 0 with h0 | h0
    · simp [homotopy, h0, infinity]
      rfl
    · have hne : ((1 / 4 / 2 - ‖offset q‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (by linarith)
      rw [sphereInv_coe_of_ne (div_ne_zero h0 hne), inv_div]
      have h2 : blend (0, q) = 1 / 8 - ‖offset q‖ := hb.trans (max_eq_left (by linarith))
      simp [homotopy, h0, h2]
      norm_num [finite]
      rfl
  · have h0 : offset q ≠ 0 := norm_pos_iff.1 (by linarith)
    have hm : homotopy 0 q = finite 0 := by
      have h2 : blend (0, q) = 0 := hb.trans (max_eq_right (by linarith))
      simp [homotopy, h0, h2]
    rw [hm]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact absurd h2 (by linarith)

/-- Example: the strip that goes once over the sphere is the constant strip with the inversion
spliced in. -/
theorem isSpliced_sphereRep (a : ℝ) :
    StripRep.IsSpliced pointRep.map (sphereRep a).map inversion middle (1 / 4) := by
  refine ⟨by norm_num, fun q hq => ⟨?_, mem_univ _⟩, rfl, homotopy, continuousOn_homotopy,
    fun q _ => ⟨(attachSphere_inversion q).symm, homotopy_one q,
      fun h τ _ => homotopy_of_le h τ⟩⟩
  rw [distFrom_middle] at hq
  have h1 := (Complex.abs_re_le_norm (offset q)).trans hq
  rw [offset_eq] at h1
  simp at h1
  constructor <;> linarith [abs_le.1 h1]

/-- Both strips of the model have smooth invertible frames. -/
theorem isFramed_model {a : ℝ} (ha : |a| ≤ 1 / 24) :
    pointRep.IsFramed ∧ (sphereRep a).IsFramed :=
  ⟨⟨fun _ _ => ⟨rfl, rfl⟩, contMDiffOn_pointRep⟩,
    ⟨fun q _ => sphereRep_frame_coframe ha q, contMDiffOn_sphereRep ha⟩⟩

/-- The standard structure of the model is almost complex. -/
theorem lineStructure_sq (w : Fin 1 → ℂ) : Complex.I • Complex.I • w = -w := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

/-- Example: the strip that goes once over the sphere is the sum of the constant strip with one
sphere, with two simple zeros, the first Chern number of the tangent bundle of the sphere. -/
theorem isSphereSum_twist {a : ℝ} (ha : |a| ≤ 1 / 24) (h0 : a ≠ 0) :
    pointRep.IsSphereSum lineStructure (sphereRep a) (twist a) (zeros a)
      fun _ => ContinuousLinearMap.proj 0 where
  almostComplex _ _ _ w := lineStructure_sq w
  isFramed := isFramed_model ha
  exists_sphere := by
    refine ⟨inversion, middle, 1 / 4, isSpliced_sphereRep a, fun k => ?_, fun q _ hq => ?_⟩
    · rw [distFrom_middle]
      fin_cases k <;>
        simp [(offset_zeros a).1, (offset_zeros a).2] <;> linarith
    · exact ⟨sphereMap_of_le hq, (sphereRep_coframe_of_le a hq).symm⟩
  injective i j e := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrArg offset e) (by
      simp [(offset_zeros a).1, (offset_zeros a).2, h0, eq_neg_iff_add_eq_zero,
        neg_eq_iff_add_eq_zero])
  contDiffOn := (contDiff_twist a).contDiffOn
  map_complexStructure q _ w := twist_complexStructure ha q w
  bijective _ _ hq := bijective_twist hq
  surjective _ z := ⟨fun _ => z, rfl⟩
  eq_zero_iff k w := by
    simp [twist_zeros, funext_iff, Fin.forall_fin_one, eq_comm]
  simpleZero k := by
    refine ⟨fun _ => 1, by simp [twist_zeros], ?_, ?_⟩ <;>
      rw [fderivWithin_twist a (zeros_mem_strip ha k)]
    · fin_cases k <;>
        simp [(offset_zeros a).1, (offset_zeros a).2, h0, Complex.ext_iff]
    · rw [fderivWithin_twist a (zeros_mem_strip ha k)]
      have e1 : Complex.equivRealProd.symm ((1, 0) : ℝ × ℝ) = (1 : ℂ) := by
        apply Complex.ext <;> simp
      have e2 : Complex.equivRealProd.symm ((0, 1) : ℝ × ℝ) = Complex.I := by
        apply Complex.ext <;> simp
      rw [e1, e2]
      simp [mul_comm]
  apply_complexStructure k w := by
    rw [sphereRep_complexStructure ha]
    simp
  operator_comp _ hξ := operator_twist ha hξ

open FloerAnalysis.SphereSumClass in
/-- Example over classes: between the real and the imaginary axis of the sphere the constant disk
and the disk that covers the sphere once have representatives, over their classes, of which the
second is the sum of the first with a sphere, with two points.  The law of coherent orientations
for sums with spheres has such pairs. -/
theorem exists_isSphereSum_between_classes :
    ∃ (φ φ' : WhitneyClass (axis 1) (axis Complex.I) (finite 0) (finite 0))
      (r r' : StripRep 1 Line) (M : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
      (p : Fin 2 → ℝ × ℝ) (v : Fin 2 → (Fin 1 → ℂ) →L[ℝ] ℂ),
      r.IsOver φ ∧ r'.IsOver φ' ∧ r.IsSphereSum lineStructure r' M p v := by
  obtain ⟨φ, hφ⟩ := exists_isOver_constantRep
  obtain ⟨φ', hφ'⟩ := exists_isOver_coveringRep
  refine ⟨φ, φ', constantRep, coveringRep, bundleMap, points,
    fun _ => ContinuousLinearMap.proj 0, hφ, hφ', ?_⟩
  exact {
    almostComplex := fun _ _ _ w => lineStructure_sq w
    isFramed := ⟨⟨hφ.2.1, hφ.2.2.1⟩, ⟨hφ'.2.1, hφ'.2.2.1⟩⟩
    exists_sphere := by
      refine ⟨inversion, middle, 1 / 4, isSpliced_sphereRep 0, fun k => ?_, fun q _ hq => ?_⟩
      · rw [distFrom_middle]
        fin_cases k <;> simp [offset_points.1, offset_points.2] <;> norm_num
      · exact ⟨sphereMap_of_le hq, bundleMap_eq hq⟩
    injective := fun i j e => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrArg Prod.fst e) (by
        norm_num [points, zeros])
    contDiffOn := (contDiff_factor.smul contDiff_const).contDiffOn
    map_complexStructure := fun q hq w => by
      rw [constantRep_complexStructure, coveringRep_complexStructure hq]
      exact smul_comm (factor q) Complex.I w
    bijective := fun _ hq h => bijective_bundleMap hq h
    surjective := fun _ z => ⟨fun _ => z, rfl⟩
    eq_zero_iff := fun k w => by
      simp [bundleMap_apply, factor_points, funext_iff, Fin.forall_fin_one, eq_comm]
    simpleZero := fun k => by
      obtain ⟨c, hc, hd⟩ := fderivWithin_bundleMap_points k
      refine ⟨fun _ => 1, by simp [bundleMap_apply, factor_points], ?_, ?_⟩
      · rw [hd]
        simp [hc]
      · rw [hd, hd]
        simp [mul_comm]
    apply_complexStructure := fun k w => by
      rw [coveringRep_complexStructure (points_mem_strip k)]
      simp
    operator_comp := fun _ hξ => operator_bundleMap hξ }

/-- Non-example: a double zero does not count as one point. -/
theorem not_isSphereSum_doubleZero :
    ¬ pointRep.IsSphereSum lineStructure (sphereRep 0) (twist 0) (fun _ : Fin 1 => middle)
      fun _ => ContinuousLinearMap.proj 0 := by
  intro h
  obtain ⟨w, -, hw, -⟩ := h.simpleZero 0
  rw [fderivWithin_twist 0 (by norm_num [middle, strip])] at hw
  simp [offset] at hw

/-- Non-example: the conjugate coordinate on the cokernel is not complex linear. -/
theorem not_isSphereSum_conj (r r' : StripRep 1 Line)
    (M : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (p : Fin 1 → ℝ × ℝ)
    (v : Fin 1 → (Fin 1 → ℂ) →L[ℝ] ℂ) (h : r.IsSphereSum lineStructure r' M p v) :
    ¬ r.IsSphereSum lineStructure r' M p fun k => (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (v k) := by
  intro h'
  obtain ⟨w, hw⟩ := h.surjective 0 1
  have := h'.apply_complexStructure 0 w
  simp [h.apply_complexStructure 0 w, hw, Complex.ext_iff] at this
  norm_num at this

/-- Non-example: a map that vanishes on a strip without points is no sum with spheres. -/
theorem not_isSphereSum_zero (J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) Line)
    (r r' : StripRep 1 Line) :
    ¬ r.IsSphereSum (n := 0) J r' (fun _ => 0) Fin.elim0 Fin.elim0 := by
  intro h
  have := (h.bijective middle (by norm_num [strip, middle]) (by simp)).1 (a₁ := 0) (a₂ := 1) rfl
  simp at this

/-- Non-example: a representative of a map that differs everywhere is no sum with spheres, as
nothing changes outside the disc. -/
theorem not_isSphereSum_of_map_ne (r r' : StripRep 1 Line)
    (M : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (hmap : ∀ q, r'.map q ≠ r.map q) :
    ¬ r.IsSphereSum (n := 0) lineStructure r' M Fin.elim0 Fin.elim0 := by
  intro h
  obtain ⟨S, c, ρ, ⟨hρ, hin, -⟩, -, heq⟩ := h.exists_sphere
  refine hmap (0, 0) (heq (0, 0) (by norm_num [strip]) ?_).1
  by_contra hlt
  exact lt_irrefl (0 : ℝ) (hin (0, 0) (le_of_not_ge hlt)).1.1

/-- A point of the plane of `s + i t` at the complex position `x`. -/
theorem distFrom_equivRealProd (c : ℝ × ℝ) (x : ℂ) :
    StripRep.distFrom c (Complex.equivRealProd x) = ‖x - Complex.equivRealProd.symm c‖ := by
  simp [StripRep.distFrom]

/-- Non-example, and the tie of the points to the Chern number: with no zero the map over the
sphere is no sum of the constant one with spheres, whatever map of bundles is tried. -/
theorem not_isSphereSum_sphereRep_zero {a : ℝ} (ha : |a| ≤ 1 / 24) :
    ¬ ∃ M, pointRep.IsSphereSum (n := 0) lineStructure (sphereRep a) M Fin.elim0 Fin.elim0 := by
  rintro ⟨M, h⟩
  obtain ⟨S, c, ρ, ⟨hρ, hin, -, -⟩, -, heq⟩ := h.exists_sphere
  set C : ℂ := Complex.equivRealProd.symm c with hC
  have hout : ∀ q ∈ strip, ρ ≤ StripRep.distFrom c q → 1 / 4 ≤ ‖offset q‖ := fun q hq hd =>
    not_lt.1 fun hlt => sphereMap_ne hlt (heq q hq hd).1
  have hsmall : ∀ x : ℂ, ‖x‖ < 1 / 4 → ‖x + Complex.equivRealProd.symm middle - C‖ < ρ := by
    intro x hx
    let q := Complex.equivRealProd (x + Complex.equivRealProd.symm middle)
    have hoq : offset q = x := by
      show Complex.equivRealProd.symm (Complex.equivRealProd _) - _ = x
      rw [Equiv.symm_apply_apply, add_sub_cancel_right]
    have hs : q ∈ strip := by
      have := abs_le.1 ((Complex.abs_re_le_norm x).trans hx.le)
      simp [q, strip, middle]
      constructor <;> linarith
    rw [← distFrom_equivRealProd c]
    refine not_le.1 fun hle => ?_
    have := hout q hs hle
    rw [hoq] at this
    linarith
  have hdisc : ∀ x : ℂ, ‖x - C‖ ≤ ρ → Complex.equivRealProd x ∈ strip := fun x hx => by
    have := hin _ ((distFrom_equivRealProd c x).trans_le hx)
    exact ⟨Ioo_subset_Icc_self this.1, mem_univ _⟩
  let m : ℝ × ℝ → ℂ := fun q => M q (fun _ => 1) 0
  have hm0 : ∀ q ∈ strip, m q ≠ 0 := fun q hq e => by
    have h1 : M q (fun _ => 1) = M q 0 := by
      rw [map_zero]
      funext k
      rw [Subsingleton.elim k 0]
      exact e
    exact one_ne_zero (congrFun ((h.bijective q hq (by simp)).1 h1) 0)
  have hmc : ContinuousOn m strip :=
    ((continuous_apply (0 : Fin 1)).comp_continuousOn
      (h.contDiffOn.continuousOn.clm_apply continuousOn_const))
  have hmem : ∀ b : unitInterval × Circle,
      Complex.equivRealProd (C + ((b.1 : ℝ) * ρ : ℝ) * (b.2 : ℂ)) ∈ strip := fun b => by
    refine hdisc _ ?_
    simp [abs_of_nonneg hρ.le, abs_of_nonneg b.1.2.1, Circle.norm_coe]
    exact mul_le_of_le_one_left hρ.le b.1.2.2
  let K : C(unitInterval × Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun b => ⟨m (Complex.equivRealProd (C + ((b.1 : ℝ) * ρ : ℝ) * (b.2 : ℂ))), hm0 _ (hmem b)⟩,
      (hmc.comp_continuous (Complex.equivRealProdCLM.continuous.comp (by fun_prop)) hmem
        ).subtype_mk _⟩
  have hC0 : m c ≠ 0 := by
    simpa [hC] using hm0 _ (hdisc C (by simp [hρ.le]))
  let f : C(Circle, ℂ) := ContinuousMap.const _ (Complex.log (m c))
  have hf : ∀ e : Circle, K (0, e) = (⟨_, Complex.exp_ne_zero (f e)⟩ : {z : ℂ // z ≠ 0}) :=
    fun e => Subtype.ext (by simp [K, f, hC, Complex.exp_log hC0])
  let L := Complex.isCoveringMap_exp.liftHomotopy K f hf
  have hL : ∀ e : Circle,
      Complex.exp (L (1, e)) = m (Complex.equivRealProd (C + (ρ : ℂ) * (e : ℂ))) := fun e => by
    have := congrArg Subtype.val
      (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts K f hf) (1, e))
    simpa [K, L] using this
  let k : ℂ → ℂ := fun x => (C - Complex.equivRealProd.symm middle - x) / (ρ : ℂ)
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hk : ∀ x : ℂ, ‖x‖ < 1 / 4 → ∀ e : Circle, ‖k x * ((e : ℂ))⁻¹‖ < 1 := fun x hx e => by
    have := hsmall x hx
    rw [show x + Complex.equivRealProd.symm middle - C =
      -(C - Complex.equivRealProd.symm middle - x) by ring, norm_neg] at this
    simpa [k, abs_of_pos hρ, div_lt_one hρ, Circle.norm_coe] using this
  have ha1 : ‖(a : ℂ)‖ < 1 / 4 := by simp; linarith
  have ha2 : ‖-(a : ℂ)‖ < 1 / 4 := by rwa [norm_neg]
  let F : ℝ → ℂ := fun θ => L (1, Circle.exp θ) -
    Complex.log (1 + k a * ((Circle.exp θ : Circle) : ℂ)⁻¹) -
    Complex.log (1 + k (-(a : ℂ)) * ((Circle.exp θ : Circle) : ℂ)⁻¹)
  have hFc : Continuous F := by
    have hexp : Continuous fun θ : ℝ => ((Circle.exp θ : Circle) : ℂ) := by fun_prop
    refine ((L.continuous.comp (by fun_prop)).sub ?_).sub ?_
    · exact (continuous_const.add (continuous_const.mul (hexp.inv₀ fun θ => Circle.coe_ne_zero _))
        ).clog fun θ => Complex.mem_slitPlane_of_norm_lt_one (hk _ ha1 _)
    · exact (continuous_const.add (continuous_const.mul (hexp.inv₀ fun θ => Circle.coe_ne_zero _))
        ).clog fun θ => Complex.mem_slitPlane_of_norm_lt_one (hk _ ha2 _)
  have hFexp : ∀ θ : ℝ, Complex.exp (F θ) = -((ρ : ℂ) * ((Circle.exp θ : Circle) : ℂ)) ^ 2 := by
    intro θ
    set e : Circle := Circle.exp θ
    have he : ((e : ℂ)) ≠ 0 := Circle.coe_ne_zero e
    let q := Complex.equivRealProd (C + (ρ : ℂ) * (e : ℂ))
    have hn : ‖C + (ρ : ℂ) * (e : ℂ) - C‖ = ρ := by simp [abs_of_pos hρ, Circle.norm_coe]
    have hq : q ∈ strip := hdisc _ hn.le
    have hd : ρ ≤ StripRep.distFrom c q := ((distFrom_equivRealProd c _).trans hn).ge
    have ho : offset q = C + (ρ : ℂ) * (e : ℂ) - Complex.equivRealProd.symm middle :=
      congrArg (· - _) (Complex.equivRealProd.symm_apply_apply _)
    have hmq : m q = -(offset q ^ 2 - (a : ℂ) ^ 2) := by
      show M q (fun _ => 1) 0 = _
      rw [(heq q hq hd).2, sphereRep_coframe_of_le a (hout q hq hd)]
      show ((-(offset q ^ 2 - (a : ℂ) ^ 2)) • fun _ : Fin 1 => (1 : ℂ)) 0 = _
      simp
    have h1 : 1 + k a * (e : ℂ)⁻¹ ≠ 0 :=
      Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (hk _ ha1 _))
    have h2 : 1 + k (-(a : ℂ)) * (e : ℂ)⁻¹ ≠ 0 :=
      Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (hk _ ha2 _))
    simp only [F, Complex.exp_sub, hL]
    rw [show (Circle.exp θ : Circle) = e from rfl, Complex.exp_log h1, Complex.exp_log h2,
      show m (Complex.equivRealProd (C + (ρ : ℂ) * (e : ℂ))) = m q from rfl, hmq, ho,
      div_div, div_eq_iff (mul_ne_zero h1 h2)]
    simp only [k]
    field_simp
    ring
  let G : ℝ → ℂ := fun θ => F 0 + 2 * θ * Complex.I
  have hFG : F = G := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq hFc (by fun_prop) (funext fun θ =>
      Subtype.ext ?_) 0 (by simp [G])
    show Complex.exp (F θ) = Complex.exp (G θ)
    simp only [G, Complex.exp_add, hFexp, Circle.exp_zero, Circle.coe_one, mul_one, Circle.coe_exp]
    rw [mul_pow, ← Complex.exp_nat_mul, neg_mul]
    congr 3
    push_cast
    ring
  have hp : F (2 * Real.pi) = F 0 := by simp [F, Circle.exp_two_pi]
  rw [hFG] at hp
  simp [G, Real.pi_ne_zero, Complex.I_ne_zero] at hp

open Classical in
/-- The disc as the sphere with its boundary collapsed to the point at infinity. -/
def collapse (z : Metric.closedBall (0 : ℂ) 1) : OnePoint ℂ :=
  if (z : ℂ) = 0 then ((0 : ℂ) : OnePoint ℂ)
  else sphereInv (((1 - ‖(z : ℂ)‖ : ℝ) / (z : ℂ) : ℂ) : OnePoint ℂ)

/-- Inside the disc the collapse is `z / (1 - |z|)`. -/
theorem collapse_of_lt {z : Metric.closedBall (0 : ℂ) 1} (h : ‖(z : ℂ)‖ < 1) :
    collapse z = (((z : ℂ) / (1 - ‖(z : ℂ)‖ : ℝ) : ℂ) : OnePoint ℂ) := by
  unfold collapse
  split_ifs with h0
  · simp [h0]
  · rw [sphereInv_coe_of_ne (div_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) h0), inv_div]

/-- On the circle the collapse is infinity. -/
theorem collapse_of_eq {z : Metric.closedBall (0 : ℂ) 1} (h : ‖(z : ℂ)‖ = 1) :
    collapse z = OnePoint.infty := by
  have h0 : (z : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
  simp [collapse, h0, h]

/-- The collapse is continuous. -/
theorem continuous_collapse : Continuous collapse := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  have hn : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖ := by fun_prop
  rcases eq_or_ne ((z₀ : ℂ)) 0 with h | h
  · have h1 : ∀ᶠ z : Metric.closedBall (0 : ℂ) 1 in 𝓝 z₀, ‖(z : ℂ)‖ < 1 :=
      Tendsto.eventually_lt_const (show ‖(z₀ : ℂ)‖ < 1 by rw [h]; simp) (hn.tendsto z₀)
    refine ContinuousAt.congr (OnePoint.continuous_coe.continuousAt.comp
      (continuous_subtype_val.continuousAt.div
        (Complex.continuous_ofReal.comp ((continuous_const (y := (1 : ℝ))).sub hn)).continuousAt
          (by simp [h])))
      (h1.mono fun z hz => (collapse_of_lt hz).symm)
  · refine ContinuousAt.congr ((continuous_sphereInv.comp OnePoint.continuous_coe).continuousAt.comp
      ((Complex.continuous_ofReal.comp ((continuous_const (y := (1 : ℝ))).sub hn)).continuousAt.div
        continuous_subtype_val.continuousAt h)) ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually_ne h] with z hz
    simp [collapse, hz]

/-- A family of maps of the disc that is constant on the circle for each parameter gives a
homotopy of maps of the sphere. -/
theorem homotopic_of_disc {A B : C(OnePoint ℂ, Line)}
    (G : C(unitInterval × Metric.closedBall (0 : ℂ) 1, Line)) (w : Line)
    (hG : ∀ τ (z : Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → G (τ, z) = w) (h0 : ∀ z, G (0, z) = A (collapse z))
    (h1 : ∀ z, G (1, z) = B (collapse z)) : A.Homotopic B := by
  have hs : Function.Surjective collapse := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨⟨1, by simp⟩, collapse_of_eq (by simp)⟩
    | coe y =>
      have hy : 0 ≤ ‖y‖ := norm_nonneg y
      have hn : ‖y / (1 + ‖y‖ : ℝ)‖ = ‖y‖ / (1 + ‖y‖) := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have hlt : ‖y / (1 + ‖y‖ : ℝ)‖ < 1 := by
        rw [hn, div_lt_one (by linarith)]
        linarith
      refine ⟨⟨_, mem_closedBall_zero_iff.2 hlt.le⟩, ?_⟩
      rw [collapse_of_lt hlt]
      congr 1
      simp only [hn]
      have h1' : (1 + ‖y‖ : ℝ) ≠ 0 := by linarith
      rw [show (1 - ‖y‖ / (1 + ‖y‖) : ℝ) = (1 + ‖y‖)⁻¹ by field_simp; ring, div_div,
        ← Complex.ofReal_mul, mul_inv_cancel₀ h1', Complex.ofReal_one, div_one]
  let p : C(unitInterval × Metric.closedBall (0 : ℂ) 1, unitInterval × OnePoint ℂ) :=
    (ContinuousMap.id _).prodMap ⟨collapse, continuous_collapse⟩
  have hp : Topology.IsQuotientMap p :=
    IsClosedMap.isQuotientMap p.continuous.isClosedMap p.continuous
      (Function.surjective_id.prodMap hs)
  have hfac : ∀ x y, p x = p y → G x = G y := by
    rintro ⟨τ, z⟩ ⟨σ, y⟩ e
    obtain ⟨rfl, he⟩ : τ = σ ∧ collapse z = collapse y := Prod.ext_iff.1 e
    clear e
    rename' he => e
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
    · rcases (mem_closedBall_zero_iff.1 y.2).lt_or_eq with hy | hy
      · rw [collapse_of_lt hz, collapse_of_lt hy] at e
        have e' : (z : ℂ) / (1 - ‖(z : ℂ)‖ : ℝ) = (y : ℂ) / (1 - ‖(y : ℂ)‖ : ℝ) :=
          OnePoint.coe_injective e
        have en := congrArg (‖·‖) e'
        simp only [norm_div, Complex.norm_real, Real.norm_eq_abs] at en
        rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - ‖(z : ℂ)‖),
          abs_of_pos (by linarith : (0 : ℝ) < 1 - ‖(y : ℂ)‖),
          div_eq_div_iff (by linarith) (by linarith)] at en
        have en' : ‖(z : ℂ)‖ = ‖(y : ℂ)‖ := by linarith
        rw [en', div_left_inj' (Complex.ofReal_ne_zero.2 (by linarith))] at e'
        rw [Subtype.ext e']
      · rw [collapse_of_lt hz, collapse_of_eq hy] at e
        exact absurd e (OnePoint.coe_ne_infty _)
    · rcases (mem_closedBall_zero_iff.1 y.2).lt_or_eq with hy | hy
      · rw [collapse_of_eq hz, collapse_of_lt hy] at e
        exact absurd e (OnePoint.infty_ne_coe _)
      · rw [hG τ z hz, hG τ y hy]
  refine ⟨⟨hp.lift G hfac, fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := hs x
    exact (DFunLike.congr_fun (hp.lift_comp G hfac) (0, z)).trans (h0 z)
  · obtain ⟨z, rfl⟩ := hs x
    exact (DFunLike.congr_fun (hp.lift_comp G hfac) (1, z)).trans (h1 z)

/-- Non-example: the constant map is not itself with the sphere of degree one spliced in, as the
identity of the sphere is not null homotopic. -/
theorem not_isSpliced_const (c : ℝ × ℝ) (ρ : ℝ) :
    ¬ StripRep.IsSpliced (fun _ => finite 0) (fun _ => finite 0) inversion c ρ := by
  rintro ⟨hρ, hin, -, H, hc, hH⟩
  set C : ℂ := Complex.equivRealProd.symm c with hC
  let pt : ℝ → Metric.closedBall (0 : ℂ) 1 → ℝ × ℝ :=
    fun R z => Complex.equivRealProd (C + (R : ℂ) * (z : ℂ))
  have hd : ∀ (R : ℝ) (z : Metric.closedBall (0 : ℂ) 1), 0 ≤ R → StripRep.distFrom c (pt R z) = R * ‖(z : ℂ)‖ := fun R z hR => by
    rw [distFrom_equivRealProd, ← hC, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hR]
  have hmem : ∀ (R : ℝ) (z : Metric.closedBall (0 : ℂ) 1), 0 ≤ R → R ≤ ρ → pt R z ∈ strip := fun R z h0 hR => by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have := hin (pt R z) (by rw [hd R z h0]; nlinarith [norm_nonneg (z : ℂ)])
    exact ⟨Ioo_subset_Icc_self this.1, mem_univ _⟩
  have hcont : Continuous fun b : ℝ × Metric.closedBall (0 : ℂ) 1 => pt b.1 b.2 :=
    Complex.equivRealProdCLM.continuous.comp (by fun_prop)
  have hatt : ∀ (R : ℝ) (z : Metric.closedBall (0 : ℂ) 1), ρ / 2 ≤ R → R ≤ ρ → ‖(z : ℂ)‖ = 1 →
      StripRep.attachSphere (fun _ => finite 0) inversion c ρ (pt R z) = finite 0 :=
    fun R z h1 h2 hz => by
    have h := hd R z (by linarith)
    rw [hz, mul_one] at h
    unfold StripRep.attachSphere
    unfold StripRep.distFrom at h
    simp only [h]
    split_ifs <;> rfl
  let rad : unitInterval → ℝ := fun σ => ρ / 2 + (σ : ℝ) * (ρ / 2)
  have hrad : ∀ σ, ρ / 2 ≤ rad σ ∧ rad σ ≤ ρ := fun σ => by
    obtain ⟨h1, h2⟩ := σ.2
    simp only [rad]
    constructor <;> nlinarith
  let G₁ : C(unitInterval × Metric.closedBall (0 : ℂ) 1, Line) :=
    ⟨fun b => H 0 (pt (rad b.1) b.2), hc.comp_continuous
      (continuous_const.prodMk (hcont.comp (by fun_prop : Continuous fun b :
        unitInterval × Metric.closedBall (0 : ℂ) 1 => (rad b.1, b.2))))
      fun b => ⟨⟨le_rfl, zero_le_one⟩,
        hmem _ _ (by linarith [(hrad b.1).1]) (hrad b.1).2⟩⟩
  let G₂ : C(unitInterval × Metric.closedBall (0 : ℂ) 1, Line) :=
    ⟨fun b => H (b.1 : ℝ) (pt ρ b.2), hc.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (hcont.comp (by fun_prop :
        Continuous fun b : unitInterval × Metric.closedBall (0 : ℂ) 1 => (ρ, b.2))))
      fun b => ⟨b.1.2, hmem _ _ hρ.le le_rfl⟩⟩
  -- the middle stage, as a map of the sphere
  have hA : ∀ z, G₁ (0, z) = inversion (collapse z) := fun z => by
    show H 0 (pt (rad 0) z) = _
    rw [(hH _ (hmem _ _ (by linarith [(hrad 0).1]) (hrad 0).2)).1]
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
    · have h := hd (ρ / 2) z (by linarith)
      have h' : Complex.equivRealProd.symm (pt (ρ / 2) z) - Complex.equivRealProd.symm c =
          ((ρ / 2 : ℝ) : ℂ) * (z : ℂ) := by
        rw [← hC]
        show Complex.equivRealProd.symm (Complex.equivRealProd _) - C = _
        rw [Equiv.symm_apply_apply, add_sub_cancel_left]
      have hr : rad 0 = ρ / 2 := by simp [rad]
      rw [hr]
      unfold StripRep.attachSphere
      unfold StripRep.distFrom at h
      simp only [h]
      rw [if_neg (by nlinarith), if_neg (by nlinarith)]
      rw [h', collapse_of_lt hz]
      congr 2
      push_cast
      rw [show (ρ : ℂ) / 2 - (ρ : ℂ) / 2 * ((‖(z : ℂ)‖ : ℝ) : ℂ) =
        (ρ : ℂ) / 2 * (1 - ((‖(z : ℂ)‖ : ℝ) : ℂ)) by ring, mul_div_mul_left]
      simp [hρ.ne']
    · rw [hatt _ z (hrad 0).1 (hrad 0).2 hz, collapse_of_eq hz]
      rfl
  have hb1 : ∀ τ (z : Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → G₁ (τ, z) = finite 0 := fun τ z hz => by
    show H 0 (pt (rad τ) z) = _
    rw [(hH _ (hmem _ _ (by linarith [(hrad τ).1]) (hrad τ).2)).1]
    exact hatt _ z (hrad τ).1 (hrad τ).2 hz
  have hb2 : ∀ τ (z : Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → G₂ (τ, z) = finite 0 := fun τ z hz => by
    refine (hH _ (hmem _ z hρ.le le_rfl)).2.2 ?_ _ τ.2
    rw [hd ρ z hρ.le, hz, mul_one]
  let K : C(OnePoint ℂ, Line) := ContinuousMap.const _ (finite 0)
  let G : C(unitInterval × Metric.closedBall (0 : ℂ) 1, Line) :=
    (ContinuousMap.Homotopy.trans
      (⟨G₁, fun _ => rfl, fun _ => rfl⟩ : ContinuousMap.Homotopy
        ⟨fun z => G₁ (0, z), by fun_prop⟩ ⟨fun z => G₁ (1, z), by fun_prop⟩)
      (⟨G₂, fun z => by simp [G₁, G₂, rad], fun _ => rfl⟩ : ContinuousMap.Homotopy
        ⟨fun z => G₁ (1, z), by fun_prop⟩ ⟨fun z => G₂ (1, z), by fun_prop⟩)).toContinuousMap
  have hhom : inversion.Homotopic K := by
    refine homotopic_of_disc G (finite 0) (fun τ z hz => ?_) (fun z => ?_) fun z => ?_
    · simp only [G, ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.coe_toContinuousMap]
      split_ifs <;> first | exact hb1 _ z hz | exact hb2 _ z hz
    · simpa [G] using hA z
    · simpa [G, G₂, K] using (hH _ (hmem _ z hρ.le le_rfl)).2.1
  refine Brouwer.not_nullhomotopic_id_onePoint ℂ ⟨sphereInv ((0 : ℂ) : OnePoint ℂ), ?_⟩
  let inv' : C(Line, OnePoint ℂ) := ⟨fun x => sphereInv x, continuous_sphereInv⟩
  have e1 : inv'.comp inversion = ContinuousMap.id _ := ContinuousMap.ext sphereInv_sphereInv
  have e2 : inv'.comp K = ContinuousMap.const _ (sphereInv ((0 : ℂ) : OnePoint ℂ)) := rfl
  have h := (ContinuousMap.Homotopic.refl inv').comp hhom
  rw [e1, e2] at h
  have h' : (ContinuousMap.id (OnePoint ℂ)).Homotopic
      (ContinuousMap.const _ (sphereInv ((0 : ℂ) : OnePoint ℂ))) := h
  exact h'

/-- Values: attaching keeps the map outside, squeezes the outer half to the centre and covers
the sphere from `0` at the centre to infinity, in the orientation of `s + i t`. -/
theorem attachSphere_values :
    let u : ℝ × ℝ → OnePoint ℂ := fun q => (Complex.equivRealProd.symm q : OnePoint ℂ)
    let A := StripRep.attachSphere u id (1 / 2, 0) (1 / 4)
    A (1 / 2, 0) = ((0 : ℂ) : OnePoint ℂ) ∧
      A (1 / 2 + 1 / 16, 0) = ((1 : ℂ) : OnePoint ℂ) ∧
      A (1 / 2, 1 / 16) = ((Complex.I : ℂ) : OnePoint ℂ) ∧
      A (1 / 2 + 1 / 10, 0) = ((4 : ℂ) : OnePoint ℂ) ∧
      A (1 / 2 + 1 / 8, 0) = u (1 / 2, 0) ∧ A (1 / 2, 3) = u (1 / 2, 3) := by
  intro u A
  have hx : ∀ x : ℝ, Complex.equivRealProd.symm ((1 / 2 + x, 0) : ℝ × ℝ) -
      Complex.equivRealProd.symm ((1 / 2, 0) : ℝ × ℝ) = (x : ℂ) := fun x => by
    apply Complex.ext <;> simp
  have hy : ∀ y : ℝ, Complex.equivRealProd.symm ((1 / 2, y) : ℝ × ℝ) -
      Complex.equivRealProd.symm ((1 / 2, 0) : ℝ × ℝ) = (y : ℂ) * Complex.I := fun y => by
    apply Complex.ext <;> simp
  simp only [A, StripRep.attachSphere]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · rw [hx]
    norm_num
  · rw [hy]
    norm_num
  · rw [hx]
    norm_num
  · rw [hx]
    norm_num
  · rw [hy]
    norm_num

/-- The sphere is attached at its point at infinity: in a Hausdorff space the map with the sphere
attached is continuous only if that point goes to the image of the centre. -/
theorem map_infty_of_attachSphere {X : Type*} [TopologicalSpace X] [T2Space X] {u : ℝ × ℝ → X}
    {S : C(OnePoint ℂ, X)} {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    (h : ContinuousOn (StripRep.attachSphere u S c ρ) strip) : S OnePoint.infty = u c := by
  let q : ℝ → ℝ × ℝ := fun r => (c.1 + r, c.2)
  have hz : ∀ r, Complex.equivRealProd.symm (q r) - Complex.equivRealProd.symm c = (r : ℂ) :=
    fun r => by apply Complex.ext <;> simp [q]
  have hn : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ)‖ = r := fun r hr => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hq : ∀ r ∈ Icc 0 (ρ / 2), q r ∈ strip := fun r hr => by
    have := hc (q r) (by rw [StripRep.distFrom, hz, hn r hr.1]; linarith [hr.2])
    exact ⟨Ioo_subset_Icc_self this.1, this.2⟩
  have hnear : ∀ᶠ r in 𝓝[<] (ρ / 2), r ∈ Ioo 0 (ρ / 2) := Ioo_mem_nhdsLT (by positivity)
  have hlim : Tendsto (fun r => StripRep.attachSphere u S c ρ (q r)) (𝓝[<] (ρ / 2)) (𝓝 (u c)) := by
    have e : StripRep.attachSphere u S c ρ (q (ρ / 2)) = u c := by
      have h2 : ρ / (ρ / 2) = 2 := by field_simp
      simp only [StripRep.attachSphere, hz, hn _ (half_pos hρ).le, h2, le_refl, if_true]
      rw [if_neg (by linarith), sub_self, zero_smul, add_zero]
    rw [← e]
    exact (h _ (hq _ ⟨by positivity, le_rfl⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((by fun_prop : Continuous q).tendsto _).mono_left nhdsWithin_le_nhds,
        hnear.mono fun r hr => hq r (Ioo_subset_Icc_self hr)⟩)
  refine tendsto_nhds_unique (f := fun r : ℝ => S ((r / ((ρ / 2 - r : ℝ) : ℂ) : ℂ) : OnePoint ℂ))
    ?_ (hlim.congr' (hnear.mono fun r hr => ?_))
  · refine (S.continuous.tendsto _).comp (OnePoint.tendsto_coe_infty.comp ?_)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun r : ℝ => (ρ / 2 - r)⁻¹) (𝓝[<] (ρ / 2)) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨((by fun_prop : Continuous fun r : ℝ => ρ / 2 - r).tendsto' _ _ (sub_self _)).mono_left
          nhdsWithin_le_nhds, hnear.mono fun r hr => sub_pos.2 hr.2⟩)
    refine (Tendsto.pos_mul_atTop (half_pos hρ) (tendsto_id.mono_left nhdsWithin_le_nhds)
      h1).congr' (hnear.mono fun r hr => ?_)
    show r * (ρ / 2 - r)⁻¹ = ‖(r : ℂ) / ((ρ / 2 - r : ℝ) : ℂ)‖
    rw [norm_div, hn r hr.1.le, hn _ (sub_pos.2 hr.2).le]
    exact (div_eq_mul_inv _ _).symm
  · simp only [StripRep.attachSphere, hz, hn r hr.1.le]
    rw [if_neg (by linarith [hr.2]), if_neg (by linarith [hr.2])]

/-- Non-example: in the contractible line no sphere has a Chern number other than zero.
Multiplication by `z - 1/2` with one zero needs a frame that jumps at the zero, so it is no sum
with spheres. -/
theorem not_isSphereSum_line :
    ¬ LineSphereModel.plainRep.IsSphereSum LineSphereModel.lineStructure LineSphereModel.twistedRep
      LineSphereModel.twist (fun _ : Fin 1 => LineSphereModel.middle)
      fun _ => ContinuousLinearMap.proj 0 := by
  intro h
  have hm : LineSphereModel.middle ∈ strip := by norm_num [LineSphereModel.middle, strip]
  have hsnd : ∀ {q : ℝ × ℝ}, q ≠ LineSphereModel.middle →
      LineSphereModel.twistedRep.frame q (fun _ => 1) 0 = (LineSphereModel.zeroFunction q)⁻¹ :=
    fun hq => by simp [LineSphereModel.twistedRep, StripRep.frame, hq]
  have hc : ContinuousWithinAt (fun q => LineSphereModel.twistedRep.frame q (fun _ => 1) 0)
      strip LineSphereModel.middle := by
    have h1 := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 1 → ℂ)).continuous.comp_continuousOn
      h.isFramed.2.2.continuousOn).comp
      ((continuous_id.prodMk continuous_const).continuousOn (s := strip))
      (fun q hq => ⟨hq, mem_univ (fun _ => (1 : ℂ))⟩)
    exact ((continuous_apply (0 : Fin 1)).comp continuous_snd).comp_continuousOn h1 _ hm
  have ht : ∀ᶠ q in 𝓝[strip] LineSphereModel.middle,
      ‖LineSphereModel.twistedRep.frame q (fun _ => 1) 0‖ < 2 := by
    refine hc.norm.eventually_lt_const ?_
    simp [LineSphereModel.twistedRep, StripRep.frame]
  have hz : ∀ᶠ q in 𝓝[strip] LineSphereModel.middle,
      ‖LineSphereModel.zeroFunction q‖ < 1 / 2 := by
    refine Tendsto.eventually_lt_const ?_ (tendsto_nhdsWithin_of_tendsto_nhds
      ((by unfold LineSphereModel.zeroFunction; fun_prop : Continuous fun q =>
        ‖LineSphereModel.zeroFunction q‖).tendsto _))
    norm_num [LineSphereModel.zeroFunction, LineSphereModel.middle]
  obtain ⟨U, hU, hUs⟩ := Metric.mem_nhdsWithin_iff.1 (ht.and hz)
  obtain ⟨h2, h3⟩ := hUs (show ((1 / 2, U / 2) : ℝ × ℝ) ∈ _ by
    refine ⟨?_, by norm_num [strip]⟩
    simp [LineSphereModel.middle, Prod.dist_eq, abs_of_pos hU, hU])
  have hne : ((1 / 2, U / 2) : ℝ × ℝ) ≠ LineSphereModel.middle := by
    simp [LineSphereModel.middle, hU.ne']
  rw [hsnd hne, norm_inv] at h2
  have h4 : 0 < ‖LineSphereModel.zeroFunction (1 / 2, U / 2)‖ :=
    norm_pos_iff.2 (mt (LineSphereModel.zeroFunction_eq_zero_iff _).1 hne)
  have h5 := inv_lt_of_inv_lt₀ h4 h2
  linarith

/-- Non-example: without almost complex structures there is no sum with spheres, not even the
trivial one. -/
theorem not_isSphereSum_zeroStructure :
    ¬ pointRep.IsSphereSum (n := 0) (fun _ _ => 0) pointRep
      (fun _ => ContinuousLinearMap.id ℝ _) Fin.elim0 Fin.elim0 := fun h => by
  have := congrFun (h.almostComplex 0 (by norm_num) (finite 0) fun _ => 1) 0
  simp at this
  exact one_ne_zero (neg_eq_zero.1 this.symm)

open FloerAnalysis.Orientation in
/-- Non-example: the map must carry the one operator to the other.  With a term of order zero the
constant strip has another operator, so it is not the plain constant strip with no sphere. -/
theorem not_isSphereSum_potential :
    ¬ pointRep.IsSphereSum (n := 0) lineStructure
      (pointRep.map, pointRep.frame, pointRep.coframe, fun _ => ContinuousLinearMap.id ℝ _)
      (fun _ => ContinuousLinearMap.id ℝ _) Fin.elim0 Fin.elim0 := fun h => by
  refine bigonVelocity_ne_zero (funext fun q => ?_)
  by_cases hq : q ∈ strip
  · have e := congrFun (h.operator_comp _ bigonVelocity_mem) q
    simp only [StripRep.operator, hq, if_true, pointRep, StripRep.potential, Pi.zero_apply,
      ContinuousLinearMap.id_apply, zero_apply, add_zero] at e
    exact add_eq_left.1 e
  · exact bigonVelocity_mem.1.1 q hq

/-- Non-example: the coframe must be the inverse of the frame.  With twice the inverse the constant
strip is not itself with no sphere, though all other laws hold. -/
theorem not_isSphereSum_doubleCoframe :
    let r : StripRep 1 Line := (pointRep.map, pointRep.frame,
      fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ _, pointRep.potential)
    ¬ r.IsSphereSum (n := 0) lineStructure r (fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ _)
      Fin.elim0 Fin.elim0 := by
  intro r h
  have := congrFun (DFunLike.congr_fun (h.isFramed.1.1 middle (by norm_num [middle, strip])).1
    fun _ => 1) 0
  simp [r, StripRep.coframe, StripRep.frame, pointRep] at this

/-- Property: at each of the points the map between the bundles loses one complex dimension,
whatever the dimension of the manifold. -/
theorem finrank_range_of_isSphereSum {d n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X}
    {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (h : r.IsSphereSum J r' M p v) (k : Fin n) :
    Module.finrank ℝ (LinearMap.range (M (p k)).toLinearMap) + 2 = 2 * d := by
  have h1 : LinearMap.ker (v k).toLinearMap = LinearMap.range (M (p k)).toLinearMap :=
    Submodule.ext (h.eq_zero_iff k)
  have h2 := LinearMap.finrank_range_add_finrank_ker (v k).toLinearMap
  rw [LinearMap.range_eq_top.2 (h.surjective k), finrank_top, Complex.finrank_real_complex, h1,
    Module.finrank_pi_fintype] at h2
  simp at h2
  omega

/-- That the map between the bundles is complex linear follows from the other laws: outside the disc
it is a change of frame, and inside the leading terms of the two operators agree. -/
theorem map_complexStructure_of_operator_comp {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X}
    {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {S : C(OnePoint ℂ, X)} {c : ℝ × ℝ} {ρ : ℝ}
    (hr : r.IsFramed ∧ r'.IsFramed) (hS : StripRep.IsSpliced r.map r'.map S c ρ)
    (hout : ∀ q ∈ strip, ρ ≤ StripRep.distFrom c q →
      r'.map q = r.map q ∧ M q = (r'.coframe q).comp (r.frame q))
    (hM : ContDiffOn ℝ ∞ M strip)
    (hop : ∀ ξ ∈ stripSections d,
      r'.operator J (fun q => M q (ξ q)) = fun q => M q (r.operator J ξ q))
    {q : ℝ × ℝ} (hq : q ∈ strip) (w : Fin d → ℂ) :
    M q (r.coframe q (J q.1 (r.map q) (r.frame q w))) =
      r'.coframe q (J q.1 (r'.map q) (r'.frame q (M q w))) := by
  rcases le_or_gt ρ (StripRep.distFrom c q) with h | h
  · obtain ⟨h1, h2⟩ := hout q hq h
    have e1 (v : Fin d → ℂ) : r.frame q (r.coframe q v) = v :=
      DFunLike.congr_fun (hr.1.1 q hq).1 v
    have e2 (v : Fin d → ℂ) : r'.frame q (r'.coframe q v) = v :=
      DFunLike.congr_fun (hr.2.1 q hq).1 v
    rw [h1, h2]
    exact (congrArg (r'.coframe q) (e1 _)).trans
      (congrArg (fun v => r'.coframe q (J q.1 (r.map q) v)) (e2 (r.frame q w)).symm)
  · have hq' := hS.2.1 q h.le
    obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq')
    let χ : ContDiffBump q := ⟨ε / 2, ε, by positivity, by linarith⟩
    let ξ : ℝ × ℝ → Fin d → ℂ := fun p => (χ p * (p.2 - q.2)) • w
    have hξ : ξ ∈ stripSections d := by
      refine FarFloer.Signs.mem_stripSections_of_support
        ((χ.contDiff.mul (contDiff_snd.sub contDiff_const)).smul contDiff_const)
        (isCompact_closedBall q ε) hεs fun p hp => ?_
      have : χ p = 0 := χ.zero_of_le_dist (not_le.1 hp).le
      simp [ξ, this]
    have h0 : ξ q = 0 := by simp [ξ]
    have hd : HasFDerivAt ξ ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) q := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => (p.2 - q.2) • w)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) q :=
        (hasFDerivAt_snd.sub_const q.2).smul_const w
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [χ.eventuallyEq_one] with p hp
      simp [ξ, hp]
    have hs : strip ∈ 𝓝 q := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq')
      (prod_mono Ioo_subset_Icc_self subset_rfl)
    have hu := uniqueDiffWithinAt_of_mem_nhds (𝕜 := ℝ) hs
    have hd' := (((hM.contDiffAt hs).differentiableAt (by simp)).hasFDerivAt).clm_apply hd
    have key := congrFun (hop ξ hξ) q
    simp only [StripRep.operator, if_pos hq, hd.hasFDerivWithinAt.fderivWithin hu,
      hd'.hasFDerivWithinAt.fderivWithin hu, h0] at key
    simpa using key.symm

/-- Non-example: a zero is listed once. -/
theorem not_isSphereSum_repeated (r r' : StripRep 1 Line)
    (M : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (z : ℝ × ℝ)
    (v : Fin 2 → (Fin 1 → ℂ) →L[ℝ] ℂ) :
    ¬ r.IsSphereSum lineStructure r' M (fun _ : Fin 2 => z) v := fun h =>
  Fin.zero_ne_one (h.injective rfl)

/-- A representative over a class of disks is framed. -/
theorem isFramed_of_isOver {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
    {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} (h : r.IsOver φ) : r.IsFramed :=
  ⟨h.2.1, h.2.2.1⟩

/-- The equations of a sum with one sphere: those of the border, then the real part and then the
imaginary part of the coordinate. -/
theorem sphereSumBorder_values (M : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (z : ℝ × ℝ)
    (Q : (ℝ × ℝ → Fin 1 → ℂ) → Fin 1 → ℝ) (ξ : ℝ × ℝ → Fin 1 → ℂ) :
    let b := StripRep.sphereSumBorder (⟨0, 1, Fin.elim0, fun _ _ => 0, 0⟩ : StripBorder 1) M Q
      (fun _ : Fin 1 => z) fun _ => ContinuousLinearMap.proj 0
    (b.m = 0 ∧ b.n = 3) ∧ b.Q ξ ⟨0, Nat.succ_pos _⟩ = Q ξ 0 ∧
      b.Q ξ ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ = (ξ z 0).re ∧
      b.Q ξ ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))⟩ = (ξ z 0).im :=
  ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-! ### Uniform convergence at the ends -/

/-- A family that is zero after time zero and one before it converges uniformly at both ends. -/
theorem hasUniformEnd_step :
    let r : StripRep 1 (Fin 1 → ℂ) :=
      (fun q _ => if q.2 ≤ 0 then 1 else 0, fun _ => ContinuousLinearMap.id ℝ _,
        fun _ => ContinuousLinearMap.id ℝ _, 0)
    StripRep.HasUniformEnd (fun _ => r) (0 : Fin 1 → ℂ) 1 := by
  intro r ε hε
  refine ⟨1, fun τ _ s _ t t' ht ht' => ?_⟩
  simp only [Units.val_one, Int.cast_one, one_mul] at ht ht'
  have h : ∀ u : ℝ, 1 ≤ u → r.map (s, u) = 0 := fun u hu => funext fun _ => by
    simp [r, StripRep.map, show ¬u ≤ 0 by linarith]
  refine ⟨by simp only [extChartAt_source, chartAt_self_eq]; exact mem_univ _, ?_, ?_, ?_⟩
  · rw [h t ht, h t' ht', sub_self, norm_zero]
    exact hε
  · rw [show r.frameInChart 0 (s, t) = r.frameInChart 0 (s, t') by
      simp only [StripRep.frameInChart]
      rw [h t ht, h t' ht']
      rfl, sub_self, norm_zero]
    exact hε
  · simp [r, StripRep.potential, hε]

/-- The constant family of a representative over a class of disks from `x` to `y` is a
deformation: it settles at `x` in the past and at `y` in the future. -/
theorem isContinuousFamily_const {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
    {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} (h : r.IsOver φ) :
    StripRep.IsContinuousFamily (fun _ => r) x y := by
  convert FarFloer.Signs.isContinuousFamily_potentialSegment h h rfl rfl using 1
  funext τ
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun p => ?_)))
  show r.potential p = (1 - τ) • r.potential p + τ • r.potential p
  module

/-- A map that leaves every bounded set in the past is no deformation between two points. -/
theorem not_isContinuousFamily_past :
    let r : StripRep 1 (Fin 1 → ℂ) :=
      (fun q _ => (min q.2 0 : ℝ), fun _ => ContinuousLinearMap.id ℝ _,
        fun _ => ContinuousLinearMap.id ℝ _, 0)
    ¬ StripRep.IsContinuousFamily (fun _ => r) (0 : Fin 1 → ℂ) 0 := by
  intro r h
  obtain ⟨R, hR⟩ := h.2.2.1 1 one_pos
  set t := min (-R) 0 with ht
  have h1 : t ≤ -R := min_le_left _ _
  have h2 : t ≤ 0 := min_le_right _ _
  obtain ⟨-, h3, -⟩ := hR 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ t (t - 2)
    (by push_cast; linarith) (by push_cast; linarith)
  have e : ∀ u : ℝ, u ≤ 0 → extChartAt 𝓘(ℝ, Fin 1 → ℂ) (0 : Fin 1 → ℂ) (r.map (0, u)) =
      fun _ => (u : ℂ) := fun u hu => by
    funext k
    simp [r, StripRep.map, hu, chartAt_self_eq]
  rw [e t h2, e (t - 2) (by linarith)] at h3
  have h4 := (norm_le_pi_norm _ (0 : Fin 1)).trans_lt h3
  simp at h4

/-- With a constant map, and frames and potentials that are constant along the strip, a deformation
is a continuous path of frames and potentials. -/
theorem isContinuousFamily_constant_iff {d : ℕ} (x : Fin d → ℂ)
    (f g P : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    StripRep.IsContinuousFamily
        (fun τ => (fun _ => x, fun _ => f τ, fun _ => g τ, fun _ => P τ)) x x ↔
      ContinuousOn f (Icc 0 1) ∧ ContinuousOn P (Icc 0 1) := by
  have hend : ∀ σ : ℤˣ, StripRep.HasUniformEnd (X := Fin d → ℂ)
      (fun τ => (fun _ => x, fun _ => f τ, fun _ => g τ, fun _ => P τ)) x σ := by
    intro σ ε hε
    refine ⟨0, fun τ _ s _ t t' _ _ => ⟨mem_extChartAt_source x, ?_, ?_, ?_⟩⟩ <;>
      exact (congrArg norm (sub_self _)).trans_lt (norm_zero.trans_lt hε)
  have hmap : ContinuousOn (fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) =>
      (⟨x, f a.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)))
      (Icc 0 1 ×ˢ (strip ×ˢ univ)) ↔ ContinuousOn f (Icc 0 1) := by
    rw [← (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin d → ℂ)).comp_continuousOn_iff]
    refine ⟨fun h => continuousOn_clm_apply.2 fun v => ?_, fun h => ?_⟩
    · exact continuous_snd.comp_continuousOn (h.comp (f := fun τ => (τ, (0, 0), v)) (by fun_prop)
        fun τ hτ => ⟨hτ, ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, mem_univ _⟩)
    · exact continuousOn_const.prodMk ((h.comp continuousOn_fst fun a ha => ha.1).clm_apply
        (continuousOn_snd.comp continuousOn_snd fun _ _ => mem_univ _))
  have hpot : ContinuousOn (fun a : ℝ × ℝ × ℝ => P a.1) (Icc 0 1 ×ˢ strip) ↔
      ContinuousOn P (Icc 0 1) := by
    refine ⟨fun h => ?_, fun h => h.comp continuousOn_fst fun a ha => ha.1⟩
    exact h.comp (f := fun τ => (τ, 0, 0)) (by fun_prop) fun τ hτ =>
      ⟨hτ, ⟨le_rfl, zero_le_one⟩, mem_univ _⟩
  exact ⟨fun h => ⟨hmap.1 h.1, hpot.1 h.2.1⟩, fun h => ⟨hmap.2 h.1, hpot.2 h.2, hend _, hend _⟩⟩

/-- A map that leaves every bounded set in the future is no deformation between two points. -/
theorem not_isContinuousFamily_future :
    let r : StripRep 1 (Fin 1 → ℂ) :=
      (fun q _ => (max q.2 0 : ℝ), fun _ => ContinuousLinearMap.id ℝ _,
        fun _ => ContinuousLinearMap.id ℝ _, 0)
    ¬ StripRep.IsContinuousFamily (fun _ => r) (0 : Fin 1 → ℂ) 0 := by
  intro r h
  obtain ⟨R, hR⟩ := h.2.2.2 1 one_pos
  set t := max R 0 with ht
  have h1 : R ≤ t := le_max_left _ _
  have h2 : 0 ≤ t := le_max_right _ _
  obtain ⟨-, h3, -⟩ := hR 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ t (t + 2)
    (by push_cast; linarith) (by push_cast; linarith)
  have e : ∀ u : ℝ, 0 ≤ u → extChartAt 𝓘(ℝ, Fin 1 → ℂ) (0 : Fin 1 → ℂ) (r.map (0, u)) =
      fun _ => (u : ℂ) := fun u hu => by
    funext k
    simp [r, StripRep.map, hu, chartAt_self_eq]
  rw [e t h2, e (t + 2) (by linarith)] at h3
  have h4 := (norm_le_pi_norm _ (0 : Fin 1)).trans_lt h3
  simp at h4

/-! ### The velocity of translation -/

/-- The map `(s, t) ↦ t` of the strip into the line has the velocity one, not minus one: the
direction of translation is that of increasing `t`. -/
theorem isTranslationVelocity_time :
    let r : StripRep 1 (Fin 1 → ℂ) :=
      (fun q _ => (q.2 : ℂ), fun _ => ContinuousLinearMap.id ℝ _,
        fun _ => ContinuousLinearMap.id ℝ _, 0)
    r.IsTranslationVelocity LineSphereModel.lineStructure (fun _ _ => 1) ∧
      ¬ r.IsTranslationVelocity LineSphereModel.lineStructure (fun _ _ => -1) := by
  intro r
  have hd : ∀ q : ℝ × ℝ, fderiv ℝ
      (fun q' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (r.map q) (r.map q')) q (0, 1) = fun _ => 1 := by
    intro q
    have e : (fun q' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (r.map q) (r.map q')) =
        ⇑(ContinuousLinearMap.pi fun _ : Fin 1 =>
          Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      funext q' k
      simp [r, StripRep.map, chartAt_self_eq]
    rw [e, ContinuousLinearMap.fderiv]
    funext k
    simp
  refine ⟨⟨fun q _ => (hd q).symm, funext fun q => ?_⟩, fun h => ?_⟩
  · by_cases hq : q ∈ strip
    · simp only [StripRep.operator, if_pos hq, fderivWithin_const_apply]
      simp [r, StripRep.coframe, StripRep.frame, StripRep.potential, LineSphereModel.lineStructure]
      exact map_zero _
    · simp [StripRep.operator, hq]
  · have := congrFun ((h.1 middle ⟨by norm_num [middle], mem_univ _⟩).trans (hd middle)) 0
    norm_num [r, StripRep.frame] at this

/-- A potential with a bump that runs off to the end as `τ → 0`, where it is gone: it does not vary
continuously up to the end. -/
theorem not_isContinuousFamily_escaping :
    let r : ℝ → StripRep 1 (Fin 1 → ℂ) := fun τ =>
      (fun _ => 0, fun _ => ContinuousLinearMap.id ℝ _, fun _ => ContinuousLinearMap.id ℝ _,
        fun q => max 0 (1 - |τ * q.2 - 1|) • ContinuousLinearMap.id ℝ _)
    ¬ StripRep.IsContinuousFamily r (0 : Fin 1 → ℂ) 0 := by
  intro r h
  obtain ⟨R, hR⟩ := h.2.2.2 1 one_pos
  have hp : 0 < |R| + 1 := by positivity
  obtain ⟨-, -, -, h2⟩ := hR (|R| + 1)⁻¹
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [abs_nonneg R])⟩ 0 ⟨le_rfl, zero_le_one⟩
    (|R| + 1) (2 * (|R| + 1)) (by simp; linarith [le_abs_self R])
    (by simp; linarith [le_abs_self R, abs_nonneg R])
  have e : (|R| + 1)⁻¹ * (2 * (|R| + 1)) = 2 := by field_simp
  have e1 : (r (|R| + 1)⁻¹).potential (0, |R| + 1) = ContinuousLinearMap.id ℝ _ := by
    simp [r, StripRep.potential, inv_mul_cancel₀ hp.ne']
  have e2 : (r (|R| + 1)⁻¹).potential (0, 2 * (|R| + 1)) = 0 := ContinuousLinearMap.ext fun v => by
    change max 0 (1 - |(|R| + 1)⁻¹ * (2 * (|R| + 1)) - 1|) • v = 0
    rw [e]
    norm_num
  rw [e1, e2, sub_zero, ContinuousLinearMap.norm_id] at h2
  exact h2.false

/-- A nonzero number lies in the chart at infinity. -/
theorem finite_mem_source {z : ℂ} (hz : z ≠ 0) :
    finite z ∈ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) infinity).source := by
  rw [extChartAt_source, chartAt_infinity]
  show (z : OnePoint ℂ) ∈ chartInfty.source
  rw [chartInfty_source]
  exact ⟨z⁻¹, (sphereInv_coe_of_ne hz).symm⟩

/-- The derivative of the coordinate `1 / z` at a number. -/
theorem hasMFDerivAt_extChartAt_infinity {z : ℂ} (hz : z ≠ 0) :
    HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) infinity) (finite z)
      (-(z ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) := by
  refine ⟨continuousAt_extChartAt' (finite_mem_source hz), HasFDerivAt.hasFDerivWithinAt ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (finite z)
      (extChartAt 𝓘(ℝ, Fin 1 → ℂ) infinity) =ᶠ[𝓝 fun _ => z]
      fun W : Fin 1 → ℂ => fun _ => (W 0)⁻¹ := by
    filter_upwards [(continuous_apply (0 : Fin 1)).continuousAt.eventually_ne hz] with W hW
    show chartAtInfinity (finite (W 0)) = _
    rw [chartAtInfinity_finite hW]
  have hd : HasFDerivAt (fun W : Fin 1 → ℂ => fun _ : Fin 1 => (W 0)⁻¹)
      (-(z ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) fun _ => z := by
    refine hasFDerivAt_pi'.2 fun k => ?_
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine (HasFDerivAt.comp (fun _ : Fin 1 => z)
      ((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ)
      (hasFDerivAt_apply (0 : Fin 1) _)).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [mul_comm]
  have e : extChartAt 𝓘(ℝ, Fin 1 → ℂ) (finite z) (finite z) = fun _ => z := chartFinite_finite z
  rw [e]
  exact hd.congr_of_eventuallyEq hev

/-- The derivative of the coordinate `z` at a number. -/
theorem hasMFDerivAt_extChartAt_finite (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (finite 0)) (finite z)
      (ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) := by
  have hs : finite z ∈ (extChartAt 𝓘(ℝ, Fin 1 → ℂ) (finite 0)).source :=
    mem_extChartAt_source (finite z)
  refine ⟨continuousAt_extChartAt' hs, HasFDerivAt.hasFDerivWithinAt ?_⟩
  refine (hasFDerivAt_id _).congr_of_eventuallyEq (.of_eq (funext fun W => ?_))
  show chartFinite (finite (W 0)) = W
  rw [chartFinite_finite]
  exact funext fun k => by rw [Subsingleton.elim k 0]

/-- A strip that runs over the sphere from `0` to `∞` along the half line, in a frame that settles
at both ends, and does not change with `τ`, is a continuous family from `0` to `∞`; it is none from
`∞` to `0`. -/
theorem isContinuousFamily_rising :
    let r : StripRep 1 Line :=
      (fun q => finite (Real.exp q.2),
        fun q => Real.exp (2 * max q.2 0) • ContinuousLinearMap.id ℝ _,
        fun q => Real.exp (-(2 * max q.2 0)) • ContinuousLinearMap.id ℝ _, 0)
    StripRep.IsContinuousFamily (fun _ => r) (finite 0) infinity ∧
      ¬ StripRep.IsContinuousFamily (fun _ => r) infinity (finite 0) := by
  intro r
  have hexp : ∀ t : ℝ, ((Real.exp t : ℝ) : ℂ) ≠ 0 := fun t => by exact_mod_cast (Real.exp_pos t).ne'
  have hinf : ∀ q : ℝ × ℝ, extChartAt 𝓘(ℝ, Fin 1 → ℂ) infinity (r.map q) =
      fun _ => ((Real.exp (-q.2) : ℝ) : ℂ) := fun q => by
    show chartAtInfinity (finite (Real.exp q.2)) = _
    rw [chartAtInfinity_finite (hexp _), Real.exp_neg, Complex.ofReal_inv]
  have hdist : ∀ ε > 0, ∀ u u' : ℝ, u ≤ Real.log ε → u' ≤ Real.log ε →
      ‖(fun _ => ((Real.exp u : ℝ) : ℂ) : Fin 1 → ℂ) - fun _ => ((Real.exp u' : ℝ) : ℂ)‖ < ε := by
    intro ε hε u u' hu hu'
    have h1 := (Real.le_log_iff_exp_le hε).1 hu
    have h2 := (Real.le_log_iff_exp_le hε).1 hu'
    refine (pi_norm_lt_iff hε).2 fun _ => ?_
    rw [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [Real.exp_pos u, Real.exp_pos u']
  refine ⟨⟨?_, continuousOn_const, fun ε hε => ?_, fun ε hε => ?_⟩, fun h => ?_⟩
  · refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun a => ?_)
    refine (FiberBundle.continuousAt_totalSpace (Fin 1 → ℂ) _).2 ⟨?_, ?_⟩
    · exact (OnePoint.continuous_coe.comp (by fun_prop)).continuousAt
    · have h : Continuous fun b : ℝ × (ℝ × ℝ) × (Fin 1 → ℂ) =>
          Real.exp (2 * max b.2.1.2 0) • b.2.2 := by fun_prop
      refine h.continuousAt.congr (.of_eq (funext fun b => ?_))
      exact (tangentCoordChange_self (I := 𝓘(ℝ, Fin 1 → ℂ)) (x := finite (Real.exp b.2.1.2))
        (mem_extChartAt_source _)).symm
  · have hframe : ∀ s t : ℝ, t ≤ 0 →
        r.frameInChart (finite 0) (s, t) = ContinuousLinearMap.id ℝ _ := fun s t ht => by
      have := (hasMFDerivAt_extChartAt_finite (Real.exp t)).mfderiv
      refine ContinuousLinearMap.ext fun w => ?_
      show mfderiv _ _ _ (finite (Real.exp t)) (Real.exp (2 * max t 0) • w) = w
      rw [this, max_eq_right ht, mul_zero, Real.exp_zero, one_smul]
      rfl
    refine ⟨max 0 (-Real.log ε), fun τ _ s _ t t' ht ht' => ?_⟩
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      max_le_iff] at ht ht'
    refine ⟨mem_extChartAt_source (finite (Real.exp t)), ?_, ?_, ?_⟩
    · show ‖chartFinite (finite (Real.exp t)) - chartFinite (finite (Real.exp t'))‖ < ε
      rw [chartFinite_finite, chartFinite_finite]
      exact hdist ε hε t t' (by linarith) (by linarith)
    · rwa [hframe s t (by linarith), hframe s t' (by linarith), sub_self, norm_zero]
    · exact (congrArg norm (sub_self _)).trans_lt (norm_zero.trans_lt hε)
  · have hframe : ∀ s t : ℝ, 0 ≤ t →
        r.frameInChart infinity (s, t) = -ContinuousLinearMap.id ℝ _ := fun s t ht => by
      have := (hasMFDerivAt_extChartAt_infinity (hexp t)).mfderiv
      refine ContinuousLinearMap.ext fun w => ?_
      show mfderiv _ _ _ (finite (Real.exp t)) (Real.exp (2 * max t 0) • w) = -w
      rw [this, max_eq_left ht, two_mul, Real.exp_add]
      refine funext fun k => ?_
      show -(((Real.exp t : ℝ) : ℂ) ^ 2)⁻¹ * ((Real.exp t * Real.exp t : ℝ) • w k) = -w k
      have := hexp t
      rw [Complex.real_smul]
      push_cast at this ⊢
      field_simp
    refine ⟨max 0 (-Real.log ε), fun τ _ s _ t t' ht ht' => ?_⟩
    simp only [Units.val_one, Int.cast_one, one_mul, max_le_iff] at ht ht'
    refine ⟨finite_mem_source (hexp t), ?_, ?_, ?_⟩
    · rw [hinf, hinf]
      exact hdist ε hε (-t) (-t') (by linarith) (by linarith)
    · rwa [hframe s t (by linarith), hframe s t' (by linarith), sub_self, norm_zero]
    · exact (congrArg norm (sub_self _)).trans_lt (norm_zero.trans_lt hε)
  · obtain ⟨R, hR⟩ := h.2.2.1 1 one_pos
    obtain ⟨-, h1, -⟩ := hR 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ (-|R| - 1) (-|R|)
      (by push_cast; linarith [le_abs_self R]) (by push_cast; linarith [le_abs_self R])
    rw [hinf, hinf] at h1
    have h2 := (norm_le_pi_norm _ (0 : Fin 1)).trans_lt h1
    rw [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h2
    have h3 : Real.exp (-(-|R| - 1)) = Real.exp |R| * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3, neg_neg] at h2
    nlinarith [Real.add_one_le_exp (1 : ℝ), Real.one_le_exp (abs_nonneg R), h2.2]

end

end HeegaardFloer.OrientationTest

namespace HeegaardFloer.OrientationTest

open scoped Manifold ContDiff
open Set SingularInstanton

noncomputable section EveryDimension

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- In every dimension an invertible operator of a class from a point to itself that does not
depend on time is positive: gluing it to itself gives it back. -/
theorem sign_static_eq_one (o : CoherentOrientation 𝒥 Tα Tβ) {x : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) x} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r : StripRep d X} (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (h : ∀ p : ℝ × ℝ, ∀ t : ℝ, r.map p = r.map (p.1, t) ∧
      r.frame p = r.frame (p.1, t) ∧ r.coframe p = r.coframe (p.1, t) ∧
      r.potential p = r.potential (p.1, t))
    (hb : Border.IsFraming (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : StripBorder d)
      (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign φ J r ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ = 1 :=
  FloerAnalysis.Orientation.sign_noBorder o hJ hr h hb

/-- Splicing determines a system: two systems that agree on one framing of each factor agree on
every framing of the glued operator, as for a complete set of paths. -/
theorem sign_glue_determined (o o' : CoherentOrientation 𝒥 Tα Tβ) {x y z : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα Tβ (y : X) z}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {b b' : StripBorder d} {R : ℝ}
    (hJ : J ∈ 𝒥) (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hR : r.IsStaticBeyond R)
    (hR' : r'.IsStaticBeyond R)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (h : o.sign φ J r b = o'.sign φ J r b) (h' : o.sign φ' J r' b' = o'.sign φ' J r' b') :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ ψ : WhitneyClass Tα Tβ (x : X) z, (r.glue r' T).IsOver ψ →
      ∀ c : StripBorder d, c.IsFraming ((r.glue r' T).operator J) (stripSections d)
          (stripTargets d) (stripForms d) →
        ((b.transport (stripShift (-T)) (stripShift T)).append
            (b'.transport (stripShift T) (stripShift (-T)))).IsFraming
          ((r.glue r' T).operator J) (stripSections d) (stripTargets d) (stripForms d) →
        o.sign ψ J (r.glue r' T) c = o'.sign ψ J (r.glue r' T) c :=
  FloerAnalysis.Orientation.sign_eq_of_glue o o' hJ hr hr' hR hR' hm hb hb' h h'

/-- The other two steps by which orientations on a complete set of paths determine a system:
agreement on a glued operator and its first factor gives agreement on the second, as for the
inverse of a path, and agreement passes along deformations within a class. -/
theorem sign_determined_steps (o o' : CoherentOrientation 𝒥 Tα Tβ) {x y z : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα Tβ (y : X) z}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {b b' : StripBorder d} {R : ℝ}
    (hJ : J ∈ 𝒥) (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hR : r.IsStaticBeyond R)
    (hR' : r'.IsStaticBeyond R)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|))
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (h : o.sign φ J r b = o'.sign φ J r b) :
    (∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ ψ : WhitneyClass Tα Tβ (x : X) z, (r.glue r' T).IsOver ψ →
      o.sign ψ J (r.glue r' T) ((b.transport (stripShift (-T)) (stripShift T)).append
          (b'.transport (stripShift T) (stripShift (-T)))) =
        o'.sign ψ J (r.glue r' T) ((b.transport (stripShift (-T)) (stripShift T)).append
          (b'.transport (stripShift T) (stripShift (-T)))) →
      o.sign φ' J r' b' = o'.sign φ' J r' b') ∧
    ∀ (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (q : ℝ → StripRep d X) (c c' : StripBorder d)
      (σ : ℤ), (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥 ∧ (q τ).IsOver φ) → ContinuousOn K (Icc 0 1) →
      StripRep.IsContinuousFamily q (x : X) y →
      c.IsFraming ((q 0).operator (K 0)) (stripSections d) (stripTargets d) (stripForms d) →
      c'.IsFraming ((q 1).operator (K 1)) (stripSections d) (stripTargets d) (stripForms d) →
      TransportSign (fun τ => (q τ).operator (K τ)) (stripSections d) (stripTargets d)
        (stripForms d) c c' σ →
      o.sign φ (K 0) (q 0) c = o'.sign φ (K 0) (q 0) c →
        o.sign φ (K 1) (q 1) c' = o'.sign φ (K 1) (q 1) c' :=
  ⟨FloerAnalysis.Orientation.sign_eq_of_glue_factor o o' hJ hr hr' hR hR' hm hb hb' h,
    fun _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 =>
      FloerAnalysis.Orientation.sign_eq_of_transport o o' h1 h2 h3 h4 h5 h6 h7⟩

/-- Spheres tell no two systems apart: if two systems agree on one framing of an operator, they
agree on every framing of its sum with spheres, whatever the class of the sum is.  The covering
strip of `exists_isSphereSum_between_classes` is such a sum. -/
theorem sign_sphereSum_determined (o o' : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {φ φ' : WhitneyClass Tα Tβ (x : X) y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r r' : StripRep d X} {b c : StripBorder d} {n : ℕ}
    {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} {Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ}
    (hJ : J ∈ 𝒥) (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hs : r.IsSphereSum J r' M p v)
    (hQ : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = b.Q ξ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : (StripRep.sphereSumBorder b M Q p v).IsFraming (r'.operator J) (stripSections d)
      (stripTargets d) (stripForms d))
    (hc : c.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (h : o.sign φ J r b = o'.sign φ J r b) : o.sign φ' J r' c = o'.sign φ' J r' c := by
  rw [o.sign_mul_relSign φ' J r' _ c hJ hr' hb' hc, o'.sign_mul_relSign φ' J r' _ c hJ hr' hb' hc,
    o.sign_sphereSum φ φ' J r r' b n M p v Q hJ hr hr' hs hQ hb hb',
    o'.sign_sphereSum φ φ' J r r' b n M p v Q hJ hr hr' hs hQ hb hb', h]

/-- The smooth limits of the frame that the sign of a disk asks for are those of every
representative over a class, so they single out none of the frames along a disk. -/
theorem isSmoothlyOver_iff {x y : X} (r : StripRep d X)
    (φ : WhitneyClass Tα Tβ x y) : r.IsSmoothlyOver φ ↔ r.IsOver φ :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ hz => by
    obtain ⟨l, _, _, hl, _, _, hc, _⟩ := hz
    exact ⟨l, hl, hc⟩⟩⟩

/-- Systems are not unique: the signs of a class from `x` to `y ≠ x` can be reversed, keeping
those of all classes from a point to itself. -/
theorem exists_reversed (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)} (hxy : x ≠ y) :
    ∃ o' : CoherentOrientation 𝒥 Tα Tβ,
      (∀ (φ : WhitneyClass Tα Tβ (x : X) y) J r b, o'.sign φ J r b = -o.sign φ J r b) ∧
        ∀ (z : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (z : X) z) J r b,
          o'.sign φ J r b = o.sign φ J r b := by
  classical
  refine ⟨FloerAnalysis.Orientation.changeAtGenerators o fun z => if z = x then -1 else 1,
    fun φ J r b => ?_,
    fun z φ J r b => FloerAnalysis.Orientation.changeAtGenerators_sign_self o _ φ J r b⟩
  simp [FloerAnalysis.Orientation.changeAtGenerators, hxy.symm]

/-- The border chosen for the sign of a rigid disk does not matter: two framings by one equation,
both positive on a velocity in the kernel, have one sign. -/
theorem sign_eq_of_isPositiveOn (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r : StripRep d X} {b b' : StripBorder d} (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hm : b.m = 0) (hn : b.n = 1) (hm' : b'.m = 0) (hn' : b'.n = 1)
    {v : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d) (hker : r.operator J v = 0)
    (hbv : CoherentOrientation.IsPositiveOn b v) (hbv' : CoherentOrientation.IsPositiveOn b' v) :
    o.sign φ J r b' = o.sign φ J r b := by
  have h : relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d) b b' = 1 :=
    FloerAnalysis.Orientation.relSign_eq_one_of_pos
      (U0 := FloerAnalysis.Orientation.sectionSubmodule d)
      (T0 := FloerAnalysis.Orientation.targetSubmodule d)
      (FloerAnalysis.Orientation.isLinearMap_operator r J) hb hb' hm hn hm' hn' hv hker hbv hbv'
  rw [o.sign_mul_relSign φ J r b b' hJ hr hb hb', h, mul_one]

end EveryDimension

end HeegaardFloer.OrientationTest

namespace HeegaardFloer.OrientationTest

open scoped Manifold ContDiff
open Set SingularInstanton PointOrientation

noncomputable section Harmless

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- The values of a system off the framings of operators over the classes do not matter: systems
that agree on these framings give the disks the same signs and have the same differential. -/
theorem signs_congr (o o' : CoherentOrientation 𝒥 Tα Tβ)
    (h : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d),
      J ∈ 𝒥 → r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
        o.sign φ J r b = o'.sign φ J r b)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    (∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) O ε,
        o.HasDiskSign J φ O ε ↔ o'.HasDiskSign J φ O ε) ∧
      ∀ P G, o.signedDifferential J P G = o'.signedDifferential J P G := by
  have key : ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) O ε,
      o.HasDiskSign J φ O ε ↔ o'.HasDiskSign J φ O ε := fun x y φ O ε => by
    constructor
    · rintro ⟨hJ, hO, u, hu, r, b, hr, hmap, hl, hm, hn, hb, hv, rfl⟩
      exact ⟨hJ, hO, u, hu, r, b, hr, hmap, hl, hm, hn, hb, hv, (h φ J r b hJ hr.1 hb).symm⟩
    · rintro ⟨hJ, hO, u, hu, r, b, hr, hmap, hl, hm, hn, hb, hv, rfl⟩
      exact ⟨hJ, hO, u, hu, r, b, hr, hmap, hl, hm, hn, hb, hv, h φ J r b hJ hr.1 hb⟩
  refine ⟨key, fun P G => ?_⟩
  have hc : ∀ (x y : ↥(Tα ∩ Tβ)) (Q : WhitneyClass Tα Tβ (x : X) y → Prop),
      o.signedCount J x y Q = o'.signedCount J x y Q := fun x y Q => by
    have hs : ∀ (φ : WhitneyClass Tα Tβ (x : X) y) O,
        o.diskSign J φ O = o'.diskSign J φ O := fun φ O => by
      classical
      unfold CoherentOrientation.diskSign
      rw [if_congr (key x y φ O 1) rfl rfl, if_congr (key x y φ O (-1)) rfl rfl]
    simp only [CoherentOrientation.signedCount, hs]
  simp only [CoherentOrientation.signedDifferential, hc]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- On framings the sign of gluing is in every dimension the sign of passing the unknowns of the
first border over the index of the second. -/
theorem gluingSign_eq (r' : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (b b' : StripBorder d) (z : ℤ)
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    StripRep.gluingSign b b' z = (-1) ^ (b.m * (b'.m + b'.n)) * z := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [operator_eq] at hb'
    have e := m_eq_n hb'
    rw [StripRep.gluingSign, if_pos rfl, ← e, ← two_mul, mul_left_comm, pow_mul, neg_one_sq,
      one_pow, one_mul]
  · rw [StripRep.gluingSign, if_neg hd.ne']

/-- One more unknown in the first border changes the sign of gluing by the parity of the index of
the second, its unknowns counted as well as its equations. -/
theorem gluingSign_succ (hd : 0 < d) (b b₁ b' : StripBorder d) (z : ℤ) (h : b₁.m = b.m + 1) :
    StripRep.gluingSign b₁ b' z = (-1) ^ (b'.m + b'.n) * StripRep.gluingSign b b' z := by
  rw [StripRep.gluingSign, StripRep.gluingSign, if_neg hd.ne', if_neg hd.ne', h, add_mul, one_mul,
    pow_add]
  ring

end Harmless

end HeegaardFloer.OrientationTest

namespace HeegaardFloer.OrientationTest

open scoped Manifold ContDiff
open Set SingularInstanton FloerAnalysis.Orientation PlaneModel

noncomputable section Models

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}

/-- The constant disk where the real and the imaginary axis cross has an invertible linearised
operator that does not depend on time; in every system its empty framing is positive, so not every
sign is free in dimension one. -/
theorem sign_crossing (o : CoherentOrientation 𝒥 realAxis imaginaryAxis)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥) :
    crossingRep.IsSmoothlyOver crossingClass ∧ crossingRep.IsLinearization standardStructure ∧
      (noBorder 1).IsFraming (crossingRep.operator standardStructure) (stripSections 1)
        (stripTargets 1) (stripForms 1) ∧
      o.sign (x := ⟨0, Complex.zero_im, Complex.zero_re⟩)
        (y := ⟨0, Complex.zero_im, Complex.zero_re⟩)
        crossingClass standardStructure crossingRep (noBorder 1) = 1 :=
  ⟨isSmoothlyOver_crossingRep, isLinearization_crossingRep, isFraming_crossingRep,
    sign_static_eq_one o hJ isSmoothlyOver_crossingRep.1 crossingRep_static
      isFraming_crossingRep⟩

/-- The first symmetric product of the plane with the tori of the real axis and of the punctured
circle: the bigon from `-1` to `1` is the only rigid disk of its class, and every system gives it
exactly one sign, which is `1` or `-1`. -/
theorem bigon_hasDiskSign (o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥) :
    IsSymmetricProduct (fun p : Fin 1 → ℂ => p) ∧
      unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus puncturedCircleTorus
        (fun _ => -1) (fun _ => 1) bigonClass = {{w | IsTranslate (planeDisk bigonDisk) w}} ∧
      (∃! ε : ℤ, o.HasDiskSign (x := bigonStart) (y := bigonEnd) standardStructure bigonClass
        {w | IsTranslate (planeDisk bigonDisk) w} ε) ∧
      (o.diskSign (x := bigonStart) (y := bigonEnd) standardStructure bigonClass
          {w | IsTranslate (planeDisk bigonDisk) w} = 1 ∨
        o.diskSign (x := bigonStart) (y := bigonEnd) standardStructure bigonClass
          {w | IsTranslate (planeDisk bigonDisk) w} = -1) := by
  refine ⟨isSymmetricProduct_id, unparametrizedModuli_bigonClass, existsUnique_sign_bigon o hJ, ?_⟩
  obtain ⟨ε, hε, -⟩ := existsUnique_sign_bigon o hJ
  rw [diskSign_of_hasDiskSign o hε]
  exact hasDiskSign_eq_one_or o hε

/-- The bigon is the only rigid disk of its class, so the class counts with its sign. -/
theorem signedCount_bigon (o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus) {ε : ℤ}
    (hε : o.HasDiskSign (x := bigonStart) (y := bigonEnd) standardStructure bigonClass
      {w | IsTranslate (planeDisk bigonDisk) w} ε) :
    o.signedCount standardStructure bigonStart bigonEnd (fun φ => φ = bigonClass) = ε := by
  classical
  unfold CoherentOrientation.signedCount
  refine (finsum_eq_single _ bigonClass fun φ hφ => if_neg hφ).trans ((if_pos rfl).trans ?_)
  erw [unparametrizedModuli_bigonClass, finsum_mem_singleton, diskSign_of_hasDiskSign o hε]

/-- The bigon is counted, with its sign: the number of rigid disks in its class is not zero. -/
theorem signedCount_bigon_ne_zero (o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥) :
    o.signedCount standardStructure bigonStart bigonEnd (fun φ => φ = bigonClass) ≠ 0 := by
  obtain ⟨ε, hε, -⟩ := existsUnique_sign_bigon o hJ
  rw [signedCount_bigon o hε]
  rcases hasDiskSign_eq_one_or o hε with rfl | rfl <;> decide

/-- For the standard complex structure of the plane there are coherent systems. Neither sign of the
bigon is distinguished: it counts as `1` in one of them and as `-1` in another. -/
theorem exists_signedCount_bigon_eq (ε : ℤˣ) :
    ∃ o : CoherentOrientation ({standardStructure} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ)
        (Fin 1 → ℂ))) realAxisTorus puncturedCircleTorus,
      o.signedCount standardStructure bigonStart bigonEnd (fun φ => φ = bigonClass) = ε := by
  classical
  obtain ⟨o⟩ := Published2.KnotHomologyLemmas.nonempty_coherentOrientation_plane
  obtain ⟨_, h, -⟩ := existsUnique_sign_bigon o (mem_singleton _)
  have hne : bigonEnd ≠ bigonStart := fun h => by
    have := congrFun (congrArg Subtype.val h) 0
    norm_num [bigonStart, bigonEnd] at this
  have hs (δ : ℤˣ) := signedCount_bigon _
    (hasDiskSign_changeAtGenerators o (Function.update 1 bigonStart δ) h)
  simp only [Function.update_self, Function.update_of_ne hne, Pi.one_apply, mul_one] at hs
  rcases hasDiskSign_eq_one_or o h with rfl | rfl
  · exact ⟨_, (hs ε).trans (mul_one _)⟩
  · exact ⟨_, (hs (-ε)).trans (by simp)⟩

/-- Along the bigon the velocity of translation is `1 / cosh (π t / 2)` in the frame, pointing to
the corner `1`; its negative is not the velocity, so it does not orient the kernel. -/
theorem isTranslationVelocity_bigon_iff :
    bigonRep.IsTranslationVelocity standardStructure bigonVelocity ∧
      ¬ bigonRep.IsTranslationVelocity standardStructure (-bigonVelocity) :=
  ⟨isTranslationVelocity_bigon, not_isTranslationVelocity_bigon_neg⟩

/-- Evaluation at the middle of the strip frames every operator with the coefficient of the bigon,
whose kernel is spanned by `1 / cosh (π t / 2)`; it is positive on this section and not on its
negative. -/
theorem isPositiveOn_bigon_evaluation :
    (∀ (r : StripRep 1 (Fin 1 → ℂ)) (J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)),
        IsScalarRep r J bigonFun →
          Border.IsFraming (⟨0, 1, Fin.elim0, fun ξ _ => (ξ ((2⁻¹ : ℝ), 0) 0).re, 0⟩ :
              StripBorder 1)
            (r.operator J) (stripSections 1) (stripTargets 1) (stripForms 1)) ∧
      CoherentOrientation.IsPositiveOn
          (⟨0, 1, Fin.elim0, fun ξ _ => (ξ ((2⁻¹ : ℝ), 0) 0).re, 0⟩ : StripBorder 1)
          (toSection fun p => (((Real.cosh (Real.pi / 2 * p.2))⁻¹ : ℝ) : ℂ)) ∧
        ¬ CoherentOrientation.IsPositiveOn
          (⟨0, 1, Fin.elim0, fun ξ _ => (ξ ((2⁻¹ : ℝ), 0) 0).re, 0⟩ : StripBorder 1)
          (-toSection fun p => (((Real.cosh (Real.pi / 2 * p.2))⁻¹ : ℝ) : ℂ)) := by
  have hp₀ : ((2⁻¹ : ℝ), (0 : ℝ)) ∈ strip := ⟨by norm_num, mem_univ _⟩
  have hv₀ : bigonVelocity ((2⁻¹ : ℝ), 0) 0 = 1 := by simp [bigonVelocity, toSection, hp₀]
  refine ⟨fun r J h => ?_, fun _ => ?_, fun h => ?_⟩
  rotate_left
  · show (0 : ℝ) < (bigonVelocity ((2⁻¹ : ℝ), 0) 0).re
    simp [hv₀]
  · have h' : (0 : ℝ) < (-bigonVelocity ((2⁻¹ : ℝ), 0) 0).re := h (0 : Fin 1)
    simp [hv₀] at h'
    linarith
  have hker₀ : r.operator J bigonVelocity = 0 := funext fun p => by
    by_cases hp : p ∈ strip
    · funext k
      rw [Subsingleton.elim k 0]
      refine (h.operator_apply (bigonVelocity_mem.1.2.1.differentiableOn (by simp)) hp).trans ?_
      have he : EqOn (fun q => bigonVelocity q 0)
          (fun q => (((Real.cosh (Real.pi / 2 * q.2))⁻¹ : ℝ) : ℂ)) strip := fun q hq => by
        simp [bigonVelocity, toSection, hq]
      have hd := ((hasDerivAt_inv_cosh p.2).ofReal_comp.hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_strip p hp)
      simp only [modeOperator, dsWithin, dtWithin, fderivWithin_congr he (he hp)]
      rw [show bigonVelocity p 0 = (((Real.cosh (Real.pi / 2 * p.2))⁻¹ : ℝ) : ℂ) from he hp]
      erw [hd]
      simp
    · simp [StripRep.operator, hp]
  have hlin := isLinearMap_operator r J
  refine ⟨fun j => j.elim0,
    fun _ => ⟨((2⁻¹ : ℝ), 0), Complex.reCLM.comp (ContinuousLinearMap.proj 0), hp₀, rfl⟩,
    fun ξ _ η _ => funext fun _ => ?_, fun a ξ _ => funext fun _ => ?_, fun f hf w => ?_⟩
  · show ((ξ + η) ((2⁻¹ : ℝ), 0) 0).re =
        (ξ ((2⁻¹ : ℝ), 0) 0).re + (η ((2⁻¹ : ℝ), 0) 0).re
    simp
  · show ((a • ξ) ((2⁻¹ : ℝ), 0) 0).re = a * (ξ ((2⁻¹ : ℝ), 0) 0).re
    simp
  obtain ⟨ξ₁, hξ₁, hf₁⟩ := h.surjOn bigonCoefficient hf
  set a := w 0 - (ξ₁ ((2⁻¹ : ℝ), 0) 0).re with ha
  have hav : a • bigonVelocity ∈ stripSections 1 :=
    (sectionSubmodule 1).smul_mem a bigonVelocity_mem
  refine ⟨(ξ₁ + a • bigonVelocity, Fin.elim0),
    ⟨(sectionSubmodule 1).add_mem hξ₁ hav, Prod.ext ?_ ?_⟩, ?_⟩
  · show r.operator J (ξ₁ + a • bigonVelocity) + _ = f
    have e₁ : r.operator J (ξ₁ + a • bigonVelocity) =
        r.operator J ξ₁ + r.operator J (a • bigonVelocity) :=
      hlin.map_add ⟨ξ₁, hξ₁⟩ ⟨_, hav⟩
    have e₂ : r.operator J (a • bigonVelocity) = a • r.operator J bigonVelocity :=
      hlin.map_smul a ⟨_, bigonVelocity_mem⟩
    rw [e₁, e₂, hker₀, hf₁]
    simp
  · funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    show ((ξ₁ + a • bigonVelocity) ((2⁻¹ : ℝ), 0) 0).re + _ = w 0
    simp [Border.M, ha, hv₀]
  rintro ⟨η, q⟩ ⟨hη, hηe⟩
  have h1 : r.operator J η = f := by
    simpa [Border.extend] using congrArg Prod.fst hηe
  have h2 : (η ((2⁻¹ : ℝ), 0) 0).re = w 0 := by
    simpa [Border.extend, Border.Q, Border.M] using congrFun (congrArg Prod.snd hηe) 0
  have hd : η - ξ₁ ∈ stripSections 1 := (sectionSubmodule 1).sub_mem hη hξ₁
  obtain ⟨c, hc, -, hcη⟩ := h.exists_kernel bigonCoefficient hd (by
    have e : r.operator J (η - ξ₁) = r.operator J η - r.operator J ξ₁ :=
      hlin.map_sub ⟨η, hη⟩ ⟨ξ₁, hξ₁⟩
    rw [e, h1, hf₁, sub_self])
  have hη' : η = ξ₁ + c 0 • bigonVelocity := by
    refine (sub_eq_iff_eq_add'.1 ?_)
    rw [hcη]
    funext p k
    by_cases hp : p ∈ strip
    · simp [toSection, bigonVelocity, hp, bigonCoefficient_eq_mul hc p.2]
    · simp [toSection, bigonVelocity, hp]
  have hca : c 0 = a := by
    have := h2
    rw [hη'] at this
    simp [hv₀] at this
    rw [ha]
    linarith
  exact Prod.ext (by rw [hη', hca]) (funext fun i => i.elim0)

/-- So the sign of the bigon is the sign that a system gives to this framing in the frame along
the bigon. -/
theorem bigon_hasDiskSign_evaluation
    (o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥) :
    o.HasDiskSign (x := bigonStart) (y := bigonEnd) standardStructure bigonClass
      {w | IsTranslate (planeDisk bigonDisk) w}
      (o.sign (x := bigonStart) (y := bigonEnd) bigonClass standardStructure bigonRep
        (⟨0, 1, Fin.elim0, fun ξ _ => (ξ ((2⁻¹ : ℝ), 0) 0).re, 0⟩ : StripBorder 1)) :=
  ⟨hJ, ⟨_, planeDisk_bigonDisk_mem, rfl⟩, planeDisk bigonDisk,
    ⟨0, by simp, fun z z' h => by
      have : z' = z := Subtype.ext (by simpa using h)
      rw [this]⟩,
    bigonRep, _, isSmoothlyOver_bigonRep, fun _ hp => (bigonMap_stripPoint hp).symm,
    isLinearization_bigonRep, rfl, rfl,
    isPositiveOn_bigon_evaluation.1 _ _ (isScalarRep_planeRep fun _ hq => bigonFrame_ne_zero hq),
    ⟨bigonVelocity, bigonVelocity_mem, isTranslationVelocity_bigon,
      isPositiveOn_bigon_evaluation.2.1⟩, rfl⟩

/-- Systems exist in dimension one, with nothing assumed, and the sign of a rigid disk is a choice:
for the real axis and the punctured unit circle one system counts the bigon with the sign `1`, and
another one with the sign `-1`. -/
theorem exists_diskSign_bigon_eq (ε : ℤˣ) :
    ∃ o : CoherentOrientation
        ({standardStructure} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)))
        realAxisTorus puncturedCircleTorus,
      o.diskSign (x := bigonStart) (y := bigonEnd) standardStructure bigonClass
        {w | IsTranslate (planeDisk bigonDisk) w} = ε := by
  classical
  obtain ⟨o⟩ := Published2.HatFloer.nonempty_coherentOrientation_plane
  obtain ⟨-, -, ⟨δ, hδ, -⟩, -⟩ := bigon_hasDiskSign o rfl
  obtain ⟨δ, rfl⟩ : ∃ δ' : ℤˣ, (δ' : ℤ) = δ := by
    rcases hasDiskSign_eq_one_or o hδ with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
  have hne : bigonEnd ≠ bigonStart := fun h => by
    have := congrFun (congrArg Subtype.val h) 0
    norm_num [bigonStart, bigonEnd] at this
  refine ⟨_, (diskSign_of_hasDiskSign _ (hasDiskSign_changeAtGenerators o
    (fun z => if z = bigonStart then ε * δ else 1) hδ)).trans ?_⟩
  rw [if_pos rfl, if_neg hne, mul_one, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]

/-- A computed homology with a differential that is not zero: the real axis and the punctured unit
circle cross twice, every system cancels the two crossings over the integers by the bigon, and the
homology is zero, as for curves that can be moved apart. -/
theorem subsingleton_signedHomology_bigon
    (o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥) :
    o.signedDifferential standardStructure (fun x y _ => x ≠ y) univ ≠ 0 ∧
      Subsingleton (o.signedHomology standardStructure (fun x y _ => x ≠ y) univ) := by
  obtain ⟨ε, hε⟩ := Published2.HatFloer.exists_signedDifferential_plane o hJ
  let m : ↥(univ : Set ↥(realAxisTorus ∩ puncturedCircleTorus)) := ⟨genMinus, trivial⟩
  let p : ↥(univ : Set ↥(realAxisTorus ∩ puncturedCircleTorus)) := ⟨genPlus, trivial⟩
  have hmp : m ≠ p := fun h => genMinus_ne_genPlus (congrArg Subtype.val h)
  let D := o.signedDifferential standardStructure (fun x y _ => x ≠ y) univ
  have hm : D (Finsupp.single m 1) = Finsupp.single p (ε : ℤ) :=
    (hε (fun x y _ => x ≠ y) fun _ _ h => h rfl).1 genMinus_ne_genPlus
  have hp : D (Finsupp.single p 1) = 0 := (hε (fun x y _ => x ≠ y) fun _ _ h => h rfl).2.2
  refine ⟨fun h => ε.ne_zero ?_,
    Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · have h0 : D = 0 := h
    rw [h0] at hm
    simpa using (DFunLike.congr_fun hm p).symm
  · have hx : (x : ↥univ →₀ ℤ) = x.1 m • Finsupp.single m 1 + x.1 p • Finsupp.single p 1 := by
      ext z
      obtain rfl | rfl : z = m ∨ z = p :=
        (eq_genMinus_or_eq_genPlus z.1).imp Subtype.ext Subtype.ext
      · simp [hmp]
      · simp [hmp.symm]
    have h0 : D x = 0 := x.2
    rw [hx, map_add, map_zsmul, map_zsmul, hm, hp, smul_zero, add_zero] at h0
    have h1 : x.1 m = 0 := by simpa using DFunLike.congr_fun h0 p
    refine ⟨(x.1 p * ε) • Finsupp.single m 1, ?_⟩
    change D _ = (x : ↥univ →₀ ℤ)
    rw [map_zsmul, hm, hx, h1]
    simp [mul_assoc]

end Models

end HeegaardFloer.OrientationTest
