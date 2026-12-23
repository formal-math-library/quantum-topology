/-
The sign of a rotation does not depend on the choice of the normal planes.
-/
import Canon.Lemmas.BareCurves.Linear.BorderSign
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.BareCurves.Linear.FieldEquiv
import Canon.Lemmas.BareCurves.Linear.Rotation
import Canon.Lemmas.BareCurves.Linear.TangentFields

/-!
# Changes of the normal planes

Two rotations of normal planes of a holomorphic curve that differ by tangent vectors are conjugate
by a field of automorphisms that are the identity up to tangent vectors.  It carries the normal
fields, the forms and the normal operators of one rotation to those of the other.

## Main result

* `BareCurves.HasBorderSign.of_sub_mem_range`: both rotations have the same signs.
-/

open FarTopology.InstantonClosed (BorderEquiv)
open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The identity on the kernel of `a`, and the projection along it to the image of `b` on the image
of `a`. -/
private def planeChange (a b : E →L[ℝ] E) : E →L[ℝ] E :=
  .id ℝ E + a.comp a - b.comp b

variable {a b : E →L[ℝ] E} (ha : ∀ e, a (a (a e)) = -a e) (hb : ∀ e, b (b (b e)) = -b e)
  (hab : ∀ e, a (b e) = a (a e)) (hba : ∀ e, b (a e) = b (b e))
include ha hb hba

private theorem planeChange_apply_apply (e : E) : planeChange a b (a e) = b e := by
  simp [planeChange, ha, hb, hba]

omit ha in
private theorem apply_planeChange (e : E) : b (planeChange a b e) = b e := by
  simp [planeChange, hb, hba]

include hab

private theorem planeChange_planeChange (e : E) : planeChange b a (planeChange a b e) = e := by
  simp [planeChange, ha, hb, hab, hba]

end Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I I' : S → E →L[ℝ] E}

/-- The normal part of the linearised equation depends only on the normal part of the field. -/
theorem apply_linearisedEquation_congr [BorderedRiemannSurface S] [FiniteDimensional ℝ E]
    (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I) {w w' : S → E}
    (hw : IsSmoothAlong u w) (hw' : IsSmoothAlong u w') (h : ∀ p, I p (w p) = I p (w' p)) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) :
    I p (linearisedEquation J u w p v) = I p (linearisedEquation J u w' p v) := by
  have h2 : IsSmoothAlong u ((-1 : ℝ) • w') := contMDiff_field_smul (-1) hw'
  have h3 := linearisedEquation_mem_range hu.isAlmostComplexStructure hu.isHolomorphic
    hu.injective (w := w + (-1 : ℝ) • w') (contMDiff_field_add hw h2)
    (fun p => (hI.2 p _).1.1 (by simp [h])) p v
  rw [← (hI.2 p _).1, linearisedEquation_add hw h2, linearisedEquation_smul hw'] at h3
  simpa [← sub_eq_add_neg, sub_eq_zero] using h3

section Spaces

variable (hI : IsNormalRotation J u I) (hI' : IsNormalRotation J u I')
  (hr : ∀ p e, I' p e - I p e ∈ range (curveDeriv (E := E) u p))
include hI hI'

/-- The change of planes keeps smooth fields. -/
private theorem isSmoothAlong_planeChange {w : S → E} (hw : IsSmoothAlong u w) :
    IsSmoothAlong u fun p => planeChange (I p) (I' p) (w p) := by
  have h (p : S) : planeChange (I p) (I' p) (w p) =
      w p + I p (I p (w p)) + (-1 : ℝ) • I' p (I' p (w p)) := by
    simp [planeChange, sub_eq_add_neg]
  exact (contMDiff_field_add (contMDiff_field_add hw (hI.1 _ (hI.1 w hw)))
    (contMDiff_field_smul (-1) (hI'.1 _ (hI'.1 w hw)))).congr fun p =>
      congrArg (Bundle.TotalSpace.mk _) (h p)

include hr

/-- The change of planes conjugates the rotations, and it is the identity up to tangent vectors. -/
private theorem planeChange_apply (p : S) (e : E) : planeChange (I p) (I' p) (I p e) = I' p e ∧
    I' p (planeChange (I p) (I' p) e) = I' p e ∧ I' p (I p e) = I' p (I' p e) ∧
      planeChange (I' p) (I p) (planeChange (I p) (I' p) e) = e := by
  have ha (e) := (hI.2 p e).2.1
  have hb (e) := (hI'.2 p e).2.1
  have hab (e) : I p (I' p e) = I p (I p e) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (hI.2 p _).1.2 (hr p e)
  have hba (e) : I' p (I p e) = I' p (I' p e) := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    exact (hI'.2 p _).1.2 (hr p e)
  exact ⟨planeChange_apply_apply ha hb hba e, apply_planeChange hb hba e, hba e,
    planeChange_planeChange ha hb hab hba e⟩

/-- The planes of one rotation go to those of the other. -/
private theorem apply_apply_planeChange (p : S) {e : E} (he : I p (I p e) = -e) :
    planeChange (I p) (I' p) e = -I' p (I' p e) ∧
      I' p (I' p (planeChange (I p) (I' p) e)) = -planeChange (I p) (I' p) e := by
  have h (e) := planeChange_apply hI hI' hr p e
  have h1 : planeChange (I p) (I' p) e = -I' p (I' p e) := by
    rw [← (h e).2.2.1, ← (h _).1, he, map_neg, neg_neg]
  exact ⟨h1, by rw [(h e).2.1, h1, neg_neg]⟩

/-- The normal fields of one rotation go to those of the other. -/
private theorem mem_normalSections {w : S → E} (hw : w ∈ normalSections u i I) :
    (fun p => planeChange (I p) (I' p) (w p)) ∈ normalSections u i I' := by
  refine ⟨isSmoothAlong_planeChange hI hI' hw.1,
    fun p => (apply_apply_planeChange hI hI' hr p (hw.2.1 p)).2, fun p hp => ?_⟩
  obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hp
  refine ⟨m, hm, v, ?_⟩
  have h (e) := planeChange_apply hI hI' hr p e
  beta_reduce
  rw [hv, map_neg, (h _).1, (h _).2.2.1]

/-- The forms with values in the planes of one rotation go to those of the other. -/
private theorem mem_bundleForms [BorderedRiemannSurface S] [FiniteDimensional ℝ E]
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hf : f ∈ bundleForms J u fun p => -(I p).comp (I p)) :
    (fun p => (planeChange (I p) (I' p)).comp (f p)) ∈
      bundleForms J u fun p => -(I' p).comp (I' p) := by
  refine ⟨contMDiff_field_apply hu (fun w => isSmoothAlong_planeChange hI hI')
    (Bundle.contMDiff_proj _) hf.1, fun p v => ⟨neg_eq_iff_eq_neg.2
      (apply_apply_planeChange hI hI' hr p (neg_eq_iff_eq_neg.1 (hf.2 p v).1)).2, ?_⟩⟩
  simp only [ContinuousLinearMap.comp_apply, (hf.2 p v).2, planeChange, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, (hI.2 p _).2.2, (hI'.2 p _).2.2, map_neg, map_sub, map_add]

/-- The forms that vanish near the boundary go to such forms. -/
private theorem mem_normalForms [BorderedRiemannSurface S] [FiniteDimensional ℝ E]
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hf : f ∈ normalForms J u I) :
    (fun p => (planeChange (I p) (I' p)).comp (f p)) ∈ normalForms J u I' := by
  rw [mem_normalForms_iff] at hf ⊢
  exact ⟨mem_bundleForms hI hI' hr hu hf.1,
    hf.2.mono fun p hp => by rw [hp, ContinuousLinearMap.comp_zero]⟩

/-- The normal operators correspond. -/
private theorem normalOperator_planeChange [BorderedRiemannSurface S] (hu : IsBorderedCurve J i u)
    [FiniteDimensional ℝ E]
    {w : S → E} (hw : IsSmoothAlong u w) (r : ℝ) :
    normalOperator J u I' r (fun p => planeChange (I p) (I' p) (w p)) =
      fun p => (planeChange (I p) (I' p)).comp (normalOperator J u I r w p) := by
  have h (p e) := planeChange_apply hI hI' hr p e
  funext p
  ext1 v
  simp only [normalOperator, neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    map_neg, map_add, map_smul, h]
  rw [apply_linearisedEquation_congr hu hI' (isSmoothAlong_planeChange hI hI' hw) hw
      (fun p => (h p _).2.1),
    apply_linearisedEquation_congr hu hI' (hI'.1 w hw) (hI.1 w hw) fun p => (h p _).2.2.1.symm]

end Spaces

variable [BorderedRiemannSurface S] [FiniteDimensional ℝ E]

/-- The change of planes on fields and forms. -/
private def planeChangeEquiv (i : M → X) (hI : IsNormalRotation J u I)
    (hI' : IsNormalRotation J u I')
    (hr : ∀ p e, I' p e - I p e ∈ range (curveDeriv (E := E) u p))
    (hr' : ∀ p e, I p e - I' p e ∈ range (curveDeriv (E := E) u p))
    {T T' : Set (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hT : ∀ f ∈ T, (fun p => (planeChange (I p) (I' p)).comp (f p)) ∈ T')
    (hT' : ∀ f ∈ T', (fun p => (planeChange (I' p) (I p)).comp (f p)) ∈ T) :
    BorderEquiv (normalSections u i I) T (pointForms S E) (normalSections u i I') T'
      (pointForms S E) :=
  have h (p e) := (planeChange_apply hI hI' hr p e).2.2.2
  fieldEquiv (fun p => .equivOfInverse (planeChange (I p) (I' p)) (planeChange (I' p) (I p)) (h p)
      fun e => (planeChange_apply hI' hI hr' p e).2.2.2)
    (fun w => ⟨fun hw => by simpa [h] using mem_normalSections hI' hI hr' hw,
      mem_normalSections hI hI' hr⟩)
    fun f => ⟨fun hf => (funext fun p => ContinuousLinearMap.ext fun _ => h p _ :
      (fun p => (planeChange (I' p) (I p)).comp ((planeChange (I p) (I' p)).comp (f p))) = f) ▸
        hT' _ hf, hT f⟩

/-- **The sign does not depend on the normal planes**, if the border is carried to the other
planes. -/
theorem HasBorderSign.of_sub_mem_range (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (hI' : IsNormalRotation J u I')
    (hr : ∀ p e, I' p e - I p e ∈ range (curveDeriv (E := E) u p)) {m n : ℕ}
    {ψ : Fin m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {Q : (S → E) → Fin n → ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {σ : ℤˣ}
    (h : HasBorderSign J i u I ⟨m, n, fun j p => (-(I p).comp (I p)).comp (ψ j p), Q, B⟩ σ) :
    ∃ Q' : (S → E) → Fin n → ℝ,
      (∀ w : S → E, Q' (fun p => -I' p (I' p (w p))) = Q fun p => -I p (I p (w p))) ∧
        HasBorderSign J i u I' ⟨m, n, fun j p => (-(I' p).comp (I' p)).comp (ψ j p), Q', B⟩ σ := by
  have hr' (p e) : I p e - I' p e ∈ range (curveDeriv (E := E) u p) := by
    obtain ⟨a, ha⟩ := hr p e
    exact ⟨-a, by rw [map_neg, ha, neg_sub]⟩
  obtain ⟨c, hc, ht⟩ := h
  let C₁ := planeChangeEquiv i hI hI' hr hr' (fun _ => mem_normalForms hI hI' hr hu.contMDiff)
    fun _ => mem_normalForms hI' hI hr' hu.contMDiff
  let C := planeChangeEquiv i hI hI' hr hr' (fun _ => mem_bundleForms hI hI' hr hu.contMDiff)
    fun _ => mem_bundleForms hI' hI hr' hu.contMDiff
  have hD (r : ℝ) (w) (hw : w ∈ normalSections u i I) :
      normalOperator J u I' r (C.unknown w) = C.rhs (normalOperator J u I r w) :=
    normalOperator_planeChange hI hI' hr hu hw.1 r
  have hA (p e) : I' p (planeChange (I p) (I' p) e) = planeChange (I p) (I' p) (I p e) :=
    (planeChange_apply hI hI' hr p e).2.1.trans (planeChange_apply hI hI' hr p e).1.symm
  have hB (p e) : planeChange (I p) (I' p) (-I p (I p e)) = -I' p (I' p e) := by
    have h (e) := planeChange_apply hI hI' hr p e
    rw [map_neg, (h _).1, (h e).2.2.1]
  obtain ⟨-, T0, hT⟩ := ht.1 1 (right_mem_Icc.2 zero_le_one)
  have h1 := C.transportSign_push_on (by
    rw [← hT]
    exact fun w hw w' hw' => sub_mem hw hw') (by rw [← hT]; exact T0.zero_mem) hD ht
  refine ⟨fun w => Q (C.unknown.symm w), fun w => congrArg Q (C.unknown.symm_apply_eq.2
    (funext fun p => (hB p (w p)).symm)), C.push c,
    C₁.isComplexFraming_push (hD 1) (fun w => funext fun p => hA p (w p))
      (fun f => funext fun p => ContinuousLinearMap.ext fun v => hA p (f p v)) hc, ?_⟩
  have h2 : (fun j p => (-(I' p).comp (I' p)).comp (ψ j p)) =
      fun j => C.rhs fun p => (-(I p).comp (I p)).comp (ψ j p) :=
    funext fun j => funext fun p => ContinuousLinearMap.ext fun v => (hB p (ψ j p v)).symm
  rwa [h2]

end BareCurves

end
