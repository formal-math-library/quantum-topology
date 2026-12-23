/-
The orientation of a representative glued at the first or at the last corner of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Base
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerLaw
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.SideFields
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Families
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Fredholm
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.ScaledBound
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue

/-!
# The laws of gluing at the outer corners

A representative that stands still near an outer corner and a strip that meets it there with the
same frame have all values in common there.  So the scaled fields of the glued triangle agree with
those of the two pieces on overlapping parts, the appended borders are transported by the product
of the transported signs, and the orientations multiply as they do at the complex family.

## Main results

* `FarFloer.Signs.eq_of_common_end`: the values at a common end.
* `FarFloer.Signs.eq_at_firstSeam`, `FarFloer.Signs.eq_at_lastSeam`: those at the outer corners.
* `FarFloer.Signs.eventually_transportSign_scaled_side`: the transport along the scaling.
* `FarFloer.Signs.exists_triangleOrientationSign_glueIncoming`,
  `FarFloer.Signs.exists_triangleOrientationSign_glueOutgoing`: the two laws.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Punctured (moveTime)
open FloerAnalysis.Orientation (orientationSign orientationSign_eq IsTamedPath IsSignSystem lead
  exists_transportSign_scaling scalingOperator scalingOperator_zero complexPath exists_rep_end
  isSupContinuous_lead continuousOn_coefficients_scaled isContinuousFamily_const frameInChart_eq
  operator_eq_fieldOperator two_lt_four four_ne_top IsFredholmField IsSupContinuous)
open FarFloer.ContactIndependence (IsOverTriangle IsTriangleStatic triangleOperator
  triangleSections triangleTargets triangleForms triangleStrip)
open FarFloer.ContactIndependence.TriangleOrientation (glueIncoming glueOutgoing incomingBorder
  outgoingBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A scaled family read in a frame is the lead of the scaled path that it is there. -/
theorem frameStructure_scaledFamily_eq_lead {q q' : StripRep d X}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {p p' : ℝ × ℝ} (hm : q.map p = q'.map p') (hf : q.frame p = q'.frame p')
    (hc : q.coframe p = q'.coframe p') (hK : K (stripPoint p) = J p'.1) (τ : ℝ) :
    ContactIndependence.frameStructure q (scaledFamily τ K) p =
      lead q' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) J) p' := by
  show (q.coframe p).comp ((FloerAnalysis.Scaling.scaleToI (E := Fin d → ℂ) τ
    (FloerAnalysis.Scaling.modelMap (K (stripPoint p) (q.map p)))).comp (q.frame p)) = _
  rw [hf, hc, hK, hm]
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **At a common end** two representatives that stand still there, with one frame at one time
each, have all values in common. -/
theorem eq_of_common_end {T₁ T₂ T₃ T₄ : Set X} {a₁ b₁ a₂ b₂ z : X}
    {φ₁ : WhitneyClass T₁ T₂ a₁ b₁} {φ₂ : WhitneyClass T₃ T₄ a₂ b₂} {q₁ q₂ : StripRep d X}
    (h₁ : q₁.IsOver φ₁) (h₂ : q₂.IsOver φ₂) {σ₁ σ₂ : ℤˣ} (e₁ : q₁.HasEnd z σ₁)
    (e₂ : q₂.HasEnd z σ₂) {M : ℝ}
    (st₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ ((σ₁ : ℤ) : ℝ) * t → M ≤ ((σ₁ : ℤ) : ℝ) * t' →
      q₁.map (s, t) = q₁.map (s, t') ∧ q₁.frame (s, t) = q₁.frame (s, t') ∧
        q₁.potential (s, t) = q₁.potential (s, t'))
    (st₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ ((σ₂ : ℤ) : ℝ) * t → M ≤ ((σ₂ : ℤ) : ℝ) * t' →
      q₂.map (s, t) = q₂.map (s, t') ∧ q₂.frame (s, t) = q₂.frame (s, t') ∧
        q₂.potential (s, t) = q₂.potential (s, t'))
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1,
      q₁.frame (s, ((σ₁ : ℤ) : ℝ) * M) = q₂.frame (s, ((σ₂ : ℤ) : ℝ) * M))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (ht : M ≤ ((σ₁ : ℤ) : ℝ) * t)
    (ht' : M ≤ ((σ₂ : ℤ) : ℝ) * t') :
    q₁.map (s, t) = q₂.map (s, t') ∧ q₁.frame (s, t) = q₂.frame (s, t') ∧
      q₁.coframe (s, t) = q₂.coframe (s, t') ∧ q₁.potential (s, t) = q₂.potential (s, t') := by
  have hσ : ∀ (σ : ℤˣ) (u : ℝ), ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * u) = u := fun σ u => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have key : ∀ {Ta Tb : Set X} {a b : X} {φ : WhitneyClass Ta Tb a b} {q : StripRep d X}
      {σ : ℤˣ}, q.IsOver φ → q.HasEnd z σ →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ ((σ : ℤ) : ℝ) * t → M ≤ ((σ : ℤ) : ℝ) * t' →
        q.map (s, t) = q.map (s, t') ∧ q.frame (s, t) = q.frame (s, t') ∧
          q.potential (s, t) = q.potential (s, t')) →
      ∃ l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, M ≤ ((σ : ℤ) : ℝ) * u → q.map (s, u) = z ∧
          q.frameInChart z (s, u) = l s ∧
          q.potential (s, u) = Ring.inverse (l s) * derivWithin l (Icc 0 1) s := by
    intro Ta Tb a b φ q σ hq he hst
    obtain ⟨R, l, hR, -, hm, hf, hp⟩ := exists_rep_end hq he
    refine ⟨l, fun s hs u hu => ⟨?_, hf.eq_of_static hs (fun w w' hw hw' => ?_) hu,
      hp.eq_of_static hs (fun w w' hw hw' => (hst s hs w w' hw hw').2.2) hu⟩⟩
    · have hm1 : M ≤ ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * max M R) := by
        rw [hσ]
        exact le_max_left _ _
      refine (extChartAt 𝓘(ℝ, Fin d → ℂ) z).injOn ?_ (mem_extChartAt_source z)
        (hm.eq_of_static hs (fun w w' hw hw' => by rw [(hst s hs w w' hw hw').1]) hu)
      rw [(hst s hs u _ hu hm1).1]
      exact hR _ ⟨hs, mem_univ _⟩ (by rw [hσ]; exact le_max_right _ _)
    · rw [frameInChart_eq, frameInChart_eq, (hst s hs w w' hw hw').1, (hst s hs w w' hw hw').2.1]
  obtain ⟨l₁, k₁⟩ := key h₁ e₁ st₁
  obtain ⟨l₂, k₂⟩ := key h₂ e₂ st₂
  have hframe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u u', M ≤ ((σ₁ : ℤ) : ℝ) * u → M ≤ ((σ₂ : ℤ) : ℝ) * u' →
      q₁.frame (s, u) = q₂.frame (s, u') := fun s hs u u' hu hu' => by
    rw [(st₁ s hs u _ hu (hσ σ₁ M).ge).2.1, hseam s hs,
      (st₂ s hs u' _ hu' (hσ σ₂ M).ge).2.1]
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, l₁ s = l₂ s := fun s hs => by
    have h₁' := k₁ s hs _ (hσ σ₁ M).ge
    have h₂' := k₂ s hs _ (hσ σ₂ M).ge
    rw [← h₁'.2.1, ← h₂'.2.1, frameInChart_eq, frameInChart_eq, h₁'.1, h₂'.1, hseam s hs]
  refine ⟨(k₁ s hs t ht).1.trans (k₂ s hs t' ht').1.symm, hframe s hs t t' ht ht', ?_, ?_⟩
  · refine left_inv_eq_right_inv (a := q₁.frame (s, t)) (h₁.2.1 _ ⟨hs, mem_univ _⟩).2 ?_
    rw [hframe s hs t t' ht ht']
    exact (h₂.2.1 _ ⟨hs, mem_univ _⟩).1
  · rw [(k₁ s hs t ht).2.2, (k₂ s hs t' ht').2.2, hl s hs, derivWithin_congr hl (hl s hs)]

variable {Tα Tβ Tγ : Set X} {x' x y v v' : X} {r r' : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R : ℝ}

/-- **At the first corner** a disc and a triangle that stand still, with one frame at one time each,
have all values in common. -/
theorem eq_at_firstSeam {φ : WhitneyClass Tα Tβ x' x} (hr' : r'.IsOver φ)
    (hr : IsOverTriangle r K ψ) (hst' : r'.IsStaticBeyond R)
    (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hseam : ∀ u ∈ Icc (0 : ℝ) 1, r'.frame (u, R) = r.frame (u, -R)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (ht : R ≤ t) (ht' : t' ≤ -R) :
    r'.map (u, t) = r.map (u, t') ∧ r'.frame (u, t) = r.frame (u, t') ∧
      r'.coframe (u, t) = r.coframe (u, t') ∧ r'.potential (u, t) = r.potential (u, t') := by
  have hR1 : 1 ≤ R := hst.1
  obtain ⟨φl, hφl⟩ := exists_isOver_leftFold hr (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hl : ∀ (u : ℝ) {t : ℝ}, t ≤ -R → leftFold (1 / 4) (u, t) = (u, t) := fun u {t} ht =>
    (leftFold_eq (by norm_num) (by norm_num) _).1 (Or.inl (by show t ≤ _; linarith))
  have h := eq_of_common_end hr' hφl hr'.2.2.2.2.2.2 hφl.2.2.2.2.2.1 (M := R)
    (fun w _ a a' ha ha' => by
      simp only [Units.val_one, Int.cast_one, one_mul] at ha ha'
      exact hst' w a a' (mul_nonneg (by linarith) (by linarith))
        (ha.trans (le_abs_self a)) (ha'.trans (le_abs_self a')))
    (fun w hw a a' ha ha' => by
      obtain ⟨c1, c2, -, c4⟩ := (still_of_isTriangleStatic hr hst hw (t := a) (t' := a')).1 (-1)
        ha ha'
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at ha ha'
      simp only [reparam, StripRep.map, StripRep.frame, StripRep.potential, Function.comp_apply,
        hl w (show a ≤ -R by linarith), hl w (show a' ≤ -R by linarith)]
      exact ⟨c1, c2, c4⟩)
    (fun w hw => by
      simp only [reparam, StripRep.frame, Function.comp_apply, Units.val_one, Units.val_neg,
        Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, hl w le_rfl]
      exact hseam w hw)
    hu (t := t) (t' := t') (by simpa using ht) (by simp; linarith)
  simpa only [reparam, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
    Function.comp_apply, hl u ht'] using h

/-- **At the last corner** a triangle and a disc that stand still, with one frame at one time each,
have all values in common. -/
theorem eq_at_lastSeam {φ : WhitneyClass Tα Tγ v v'} (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ u ∈ Icc (0 : ℝ) 1, r.frame (u, R) = r'.frame (u, -R)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (ht : R ≤ t) (ht' : t' ≤ -R) :
    r.map (u, t) = r'.map (u, t') ∧ r.frame (u, t) = r'.frame (u, t') ∧
      r.coframe (u, t) = r'.coframe (u, t') ∧ r.potential (u, t) = r'.potential (u, t') := by
  have hR1 : 1 ≤ R := hst.1
  obtain ⟨φr, hφr⟩ := exists_isOver_rightFold hr (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hl : ∀ (u : ℝ) {t : ℝ}, R ≤ t → rightFold (1 / 4) (u, t) = (u, t) := fun u {t} ht =>
    (rightFold_eq (by norm_num) (by norm_num) _).1 (Or.inl (by show _ ≤ t; linarith))
  have h := eq_of_common_end hφr hr' hφr.2.2.2.2.2.2 hr'.2.2.2.2.2.1 (M := R)
    (fun w hw a a' ha ha' => by
      obtain ⟨c1, c2, -, c4⟩ := (still_of_isTriangleStatic hr hst hw (t := a) (t' := a')).1 1
        ha ha'
      simp only [Units.val_one, Int.cast_one, one_mul] at ha ha'
      simp only [reparam, StripRep.map, StripRep.frame, StripRep.potential, Function.comp_apply,
        hl w ha, hl w ha']
      exact ⟨c1, c2, c4⟩)
    (fun w _ a a' ha ha' => by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at ha ha'
      exact hst' w a a' (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        (ha.trans (neg_le_abs a)) (ha'.trans (neg_le_abs a')))
    (fun w hw => by
      simp only [reparam, StripRep.frame, Function.comp_apply, Units.val_one, Units.val_neg,
        Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, hl w le_rfl]
      exact hseam w hw)
    hu (t := t) (t' := t') (by simpa using ht) (by simp; linarith)
  simpa only [reparam, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
    Function.comp_apply, hl u ht] using h

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTriple (d := d) Tα Tβ Tγ}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} {b b' : StripBorder d}

-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Transport along the scaling at an outer end.**  A triangle that agrees with the representative
`r` up to the time `3T/2` of the end `σ` and with the moved strip `r'` from the time `T/2` on
transports the appended borders by the product of the two transported signs. -/
theorem eventually_transportSign_scaled_side {σ : ℤˣ} {Ta Tb : Set X}
    {F' : FloerAnalysis.Orientation.FramedTori (d := d) Ta Tb}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {a e : X} {φ : WhitneyClass Ta Tb a e} (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hF : F.ExtendsLocally)
    (hJ : IsTamedPath Ta Tb J) (hF' : F'.ExtendsLocally) (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) {Q : ℝ → StripRep d X}
    (hagree : ∀ᶠ T in atTop, ∀ p ∈ interior strip,
      (((σ : ℤ) : ℝ) * p.2 ≤ 3 * T / 2 → (Q T).map p = r.map p ∧ (Q T).frame p = r.frame p ∧
        (Q T).coframe p = r.coframe p ∧ (Q T).potential p = r.potential p) ∧
      (T / 2 ≤ ((σ : ℤ) : ℝ) * p.2 →
        ((Q T).map p = r'.map (moveTime (sideShift σ T) p) ∧
          (Q T).frame p = r'.frame (moveTime (sideShift σ T) p) ∧
          (Q T).coframe p = r'.coframe (moveTime (sideShift σ T) p) ∧
          (Q T).potential p = r'.potential (moveTime (sideShift σ T) p)) ∧
        K (stripPoint p) = J p.1))
    {f f' : StripBorder d}
    (hf : f.IsFraming (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hf' : f'.IsFraming (r'.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d))
    {τ τ' : ℤ}
    (hσ : TransportSign (triangleScalingOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) f b τ)
    (hσ' : TransportSign (scalingOperator r' J) (stripSections d) (stripTargets d) (stripForms d)
      f' b' τ') (x₁ y₁ v₁ : X) :
    ∀ᶠ T in atTop, ∀ χ : TriangleClass Tα Tβ Tγ x₁ y₁ v₁, IsOverTriangle (Q T) K χ →
      (TransportSign (triangleScalingOperator (Q T) K) (triangleSections d) (triangleTargets d)
          (triangleForms d) (f.append (sideBorder σ f' T)) (b.append (sideBorder σ b' T))
          ((-1) ^ (f.m * (f'.m + f'.n) + b.m * (b'.m + b'.n)) * τ * τ') ∧
        (f.append (sideBorder σ f' T)).IsFraming (triangleScalingOperator (Q T) K 0)
          (triangleSections d) (triangleTargets d) (triangleForms d)) ∧
      TransportSign (triangleScalingOperator (Q T) K) (triangleSections d) (triangleTargets d)
          (triangleForms d) ((sideBorder σ f' T).append f) ((sideBorder σ b' T).append b)
          ((-1) ^ (f'.m * (f.m + f.n) + b'.m * (b.m + b.n)) * τ' * τ) ∧
        ((sideBorder σ f' T).append f).IsFraming (triangleScalingOperator (Q T) K 0)
          (triangleSections d) (triangleTargets d) (triangleForms d) := by
  set S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun c =>
    FloerAnalysis.Scaling.scaledPath (fun _ _ => c) J
  set good : Set ℝ := {T | ∃ χ : TriangleClass Tα Tβ Tγ x₁ y₁ v₁, IsOverTriangle (Q T) K χ}
  have hfield : ∀ {x y v : X} {χ : TriangleClass Tα Tβ Tγ x y v} {q : StripRep d X},
      IsOverTriangle q K χ → ∀ c ∈ Icc (0 : ℝ) 1,
        IsTriangleField
          (ContactIndependence.frameStructure (scaledTriangleRep q K c) (scaledFamily c K))
          (scaledTriangleRep q K c).potential ∧ (triangleScalingMap q K c).IsFredholm :=
    fun hq c hc => ⟨(hK.scaled hc).isTriangleField hF (hK.isOverTriangle_scaled hq hc),
      (hK.scaled hc).isFredholm hF (hK.isOverTriangle_scaled hq hc)⟩
  -- the strip
  have hadm : ∀ c ∈ Icc (0 : ℝ) 1,
      IsFredholmField 4 two_lt_four four_ne_top (lead r' (S c)) r'.potential := fun c hc =>
    (hJ.scaled hc).isFredholmField hF' hr'
  have hcA : IsSupContinuous (fun c => lead r' (S c)) (Icc 0 1) :=
    isSupContinuous_lead (r := fun _ => r') (g := fun _ : ℝ => (0 : ℝ)) continuousOn_const
      (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hr') (isContinuousFamily_const hr')
      (fun w => continuousOn_coefficients_scaled (J := fun _ : ℝ => J) (c := fun t => t)
        continuousOn_const (fun _ _ => hJ) continuousOn_id (mapsTo_id _) w) isCompact_Icc
  have hcB : IsSupContinuous (fun _ : ℝ => r'.potential) (Icc 0 1) :=
    fun τ₀ _ ε hε => Eventually.of_forall fun τ p _ => by simpa using hε.le
  obtain ⟨C, -, hC⟩ := hK.exists_bound_scaled hr
  obtain ⟨C', -, hC'⟩ := hcA.exists_bound isCompact_Icc
    fun c hc => (hadm c hc).exists_bound.imp fun _ h p hp => (h p hp).1
  have hint : ∀ p ∈ interior strip, p ∈ triangleStrip := fun p hp => by
    refine ⟨interior_subset hp, fun h => ?_⟩
    rw [mem_singleton_iff] at h
    subst h
    rw [strip, interior_prod_eq, interior_Icc] at hp
    exact lt_irrefl _ hp.1.1
  have main := exists_transportSign_sideFields (σ := σ) (r := max (max C C') 0)
    (l := atTop ⊓ 𝓟 good)
    (A := fun c => ContactIndependence.frameStructure (scaledTriangleRep r K c) (scaledFamily c K))
    (B := fun c => (scaledTriangleRep r K c).potential)
    (A' := fun c => lead r' (S c)) (B' := fun _ => r'.potential)
    (AT := fun T c =>
      ContactIndependence.frameStructure (scaledTriangleRep (Q T) K c) (scaledFamily c K))
    (BT := fun T c => (scaledTriangleRep (Q T) K c).potential)
    (le_max_right _ _) (fun c hc => hfield hr c hc) (hK.continuousOn_triangleFieldMap_scaled hF hr)
    hadm hcA hcB
    (fun c hc p hp w => ((ContactIndependence.frameStructure r (scaledFamily c K) p).le_opNorm w)
      |>.trans (mul_le_mul_of_nonneg_right
        (((hC c hc p (hint p hp)).trans (le_max_left _ _)).trans (le_max_left _ _))
        (norm_nonneg w)))
    (fun c hc p hp w => ((lead r' (S c) p).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (((hC' c hc p hp).trans (le_max_right _ _)).trans (le_max_left _ _)) (norm_nonneg w)))
    (eventually_inf_principal.2 <| Eventually.of_forall fun T ⟨χ, hχ⟩ =>
      ⟨fun c hc => hfield hχ c hc, hK.continuousOn_triangleFieldMap_scaled hF hχ⟩)
    (((hagree.and (eventually_ge_atTop 2)).filter_mono inf_le_left).mono
      fun T ⟨hT, hT2⟩ c _ p hp => ⟨fun h => ?_, fun h => ?_⟩)
    hf (by
      show b.IsFraming (triangleScalingOperator r K 1) _ _ _
      rw [show triangleScalingOperator r K 1 = triangleOperator r K from
        hK.triangleOperator_scaled_one hr]
      exact hb)
    (by
      rw [← operator_eq_fieldOperator]
      show f'.IsFraming (scalingOperator r' J 0) _ _ _
      rw [scalingOperator_zero]
      exact hf')
    (by
      rw [← operator_eq_fieldOperator]
      show b'.IsFraming (scalingOperator r' J 1) _ _ _
      rw [hJ.scalingOperator_one]
      exact hb')
    hσ
    (FloerAnalysis.Orientation.transportSign_congr
      (fun c _ u _ => by rw [← operator_eq_fieldOperator]) hσ')
    inf_le_left
  · exact (eventually_inf_principal.1 main).mono fun T hT χ hχ => hT ⟨χ, hχ⟩
  · obtain ⟨e1, e2, e3, e4⟩ := (hT p hp).1 h
    exact ⟨frameStructure_congr_point e1 e2 e3 _, scaledTriangleRep_potential_congr e1 e2 e3 e4⟩
  · obtain ⟨⟨e1, e2, e3, e4⟩, e5⟩ := (hT p hp).2 h
    refine ⟨frameStructure_scaledFamily_eq_lead e1 e2 e3 e5 c, ?_⟩
    rw [scaledTriangleRep_potential_of_le (neg_one_le_snd_cornerCoordinate (p := p) ?_)]
    · exact e4
    · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))

variable (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hF : F.ExtendsLocally) (hs : IsSignSystem s)
  (hsgn : IsTriangleSignSystem s sgn)
include hK hF hs hsgn

omit hs hsgn in
/-- The scaled pairs of a tamed pair are a Fredholm family. -/
theorem isTriangleFredholmFamily_scaling {x y v : X} {χ : TriangleClass Tα Tβ Tγ x y v}
    {q : StripRep d X} (hq : IsOverTriangle q K χ) :
    IsTriangleFredholmFamily (triangleScalingOperator q K) (Icc 0 1) :=
  ⟨_, hK.continuousOn_triangleFieldMap_scaled hF hq, fun _ hc =>
    have ho := hK.isOverTriangle_scaled hq hc
    have hf := (hK.scaled hc).isFredholm hF ho
    ⟨((hK.scaled hc).isTriangleField hF ho).realises_triangleFieldMap hf, hf⟩⟩

/-- **The law of gluing at the first corner.** -/
theorem exists_triangleOrientationSign_glueIncoming {φ : WhitneyClass Tα Tβ x' x}
    (hJ : IsTamedPath Tα Tβ Jab) (hr' : r'.IsOver φ) (hr : IsOverTriangle r K ψ)
    (hst' : r'.IsStaticBeyond R) (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hseam : ∀ u ∈ Icc (0 : ℝ) 1, r'.frame (u, R) = r.frame (u, -R))
    (hb' : b'.IsFraming (r'.operator Jab) (stripSections d) (stripTargets d) (stripForms d))
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ x' y v,
      IsOverTriangle (glueIncoming r' r T) K χ →
        triangleOrientationSign sgn F x' y v K (glueIncoming r' r T)
            ((incomingBorder b' T).append b) =
          StripRep.gluingSign b' b (orientationSign s F.ab x' x Jab r' b' *
            triangleOrientationSign sgn F x y v K r b) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h0 := hK.isOverTriangle_scaled hr m0
  have hfam := fun {x y v : X} {χ : TriangleClass Tα Tβ Tγ x y v} {q : StripRep d X}
    (hq : IsOverTriangle q K χ) => isTriangleFredholmFamily_scaling hK hF hq
  obtain ⟨k', k, G', G, f', f, ρ, hG', hG, hf', hf, -, -, T₁, hT₁⟩ :=
    exists_base_incoming hJ.complex hF hs hsgn hr' h0 hst' hst hseam
  obtain ⟨τ, hτ⟩ := (hfam hr).exists_transportSign f b
  obtain ⟨τ', hτ'⟩ := exists_transportSign_scaling hJ hF.1 hr' f' b'
  have hR1 : 1 ≤ R := hst.1
  have hseam' := fun u (hu : u ∈ Icc (0 : ℝ) 1) t t' (ht : R ≤ t) (ht' : t' ≤ -R) =>
    eq_at_firstSeam hr' hr hst' hst hseam hu ht ht'
  have hmain := eventually_transportSign_scaled_side (σ := -1) hK hF hJ hF.1 hr hr'
    (Q := glueIncoming r' r) (by
      filter_upwards [eventually_ge_atTop (2 * R)] with T hT p hp
      have hp1 : p.1 ∈ Icc (0 : ℝ) 1 := (interior_subset hp).1
      have hsh : moveTime (sideShift (-1) T) p = (p.1, p.2 + 2 * T) := by
        simp [moveTime, sideShift]
      rw [hsh]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      refine ⟨fun h => ?_, fun h => ⟨?_, (hst.2 p.1 hp1 p.2 (by linarith)).1.2.2.2⟩⟩
      · by_cases hle : p.2 ≤ -T
        · have e := hseam' p.1 hp1 (p.2 + 2 * T) p.2 (by linarith) (by linarith)
          simpa [glueIncoming, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle] using e
        · simp [glueIncoming, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle]
      · by_cases hle : p.2 ≤ -T
        · simp [glueIncoming, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle]
        · obtain ⟨c1, c2, c3, c4⟩ :=
            hseam' p.1 hp1 (p.2 + 2 * T) p.2 (by linarith [not_le.1 hle]) (by linarith)
          simpa [glueIncoming, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle] using ⟨c1.symm, c2.symm, c3.symm, c4.symm⟩)
    hf hb hf' hb' hτ hτ' x' y v
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hmain
  refine ⟨max T₁ T₂, fun T hT χ hχ => ?_⟩
  obtain ⟨-, hσg, hfg⟩ := hT₂ T ((le_max_right _ _).trans hT) χ hχ
  rw [sideBorder_neg_one] at hfg
  rw [sideBorder_neg_one, sideBorder_neg_one] at hσg
  have h0χ := hK.isOverTriangle_scaled hχ m0
  obtain ⟨G'', hG'', hv⟩ := hT₁ T ((le_max_left _ _).trans hT) χ h0χ
  have hms := hsgn.isModelSign
  rw [triangleOrientationSign_eq h0χ (hfam hχ) hms hG'' hfg hσg, hv,
    triangleOrientationSign_eq h0 (hfam hr) hms hG hf hτ,
    orientationSign_eq hJ hF.1 hr' hs.isModelSign hG' hf' hτ',
    FloerAnalysis.Orientation.gluingSign_eq_pow fun hd => even_of_isFraming_triangle_dim_zero hd
      ((hfam hr).isLinearMap (right_mem_Icc.2 zero_le_one)) (by
        show b.IsFraming (triangleScalingOperator r K 1) _ _ _
        rw [show triangleScalingOperator r K 1 = triangleOperator r K from
          hK.triangleOperator_scaled_one hr]
        exact hb),
    pow_add]
  rcases neg_one_pow_eq_or ℤ (f'.m * (f.m + f.n)) with h | h <;> rw [h] <;> ring

/-- **The law of gluing at the last corner.** -/
theorem exists_triangleOrientationSign_glueOutgoing {φ : WhitneyClass Tα Tγ v v'}
    (hJ : IsTamedPath Tα Tγ Jac) (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ u ∈ Icc (0 : ℝ) 1, r.frame (u, R) = r'.frame (u, -R))
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (r'.operator Jac) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ x y v',
      IsOverTriangle (glueOutgoing r r' T) K χ →
        triangleOrientationSign sgn F x y v' K (glueOutgoing r r' T)
            (b.append (outgoingBorder b' T)) =
          StripRep.gluingSign b b' (triangleOrientationSign sgn F x y v K r b *
            orientationSign s F.ac v v' Jac r' b') := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h0 := hK.isOverTriangle_scaled hr m0
  have hfam := fun {x y v : X} {χ : TriangleClass Tα Tβ Tγ x y v} {q : StripRep d X}
    (hq : IsOverTriangle q K χ) => isTriangleFredholmFamily_scaling hK hF hq
  obtain ⟨k, k', G, G', f, f', ρ, hG, hG', hf, hf', -, -, T₁, hT₁⟩ :=
    exists_base_outgoing hJ.complex hF hs hsgn h0 hr' hst hst' hseam
  obtain ⟨τ, hτ⟩ := (hfam hr).exists_transportSign f b
  obtain ⟨τ', hτ'⟩ := exists_transportSign_scaling hJ hF.2.2 hr' f' b'
  have hR1 : 1 ≤ R := hst.1
  have hseam' := fun u (hu : u ∈ Icc (0 : ℝ) 1) t t' (ht : R ≤ t) (ht' : t' ≤ -R) =>
    eq_at_lastSeam hr hr' hst hst' hseam hu ht ht'
  have hmain := eventually_transportSign_scaled_side (σ := 1) hK hF hJ hF.2.2 hr hr'
    (Q := glueOutgoing r r') (by
      filter_upwards [eventually_ge_atTop (2 * R)] with T hT p hp
      have hp1 : p.1 ∈ Icc (0 : ℝ) 1 := (interior_subset hp).1
      have hsh : moveTime (sideShift 1 T) p = (p.1, p.2 - 2 * T) := by
        simp [moveTime, sideShift]
      rw [hsh]
      simp only [Units.val_one, Int.cast_one, one_mul]
      refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
      · by_cases hle : T ≤ p.2
        · obtain ⟨c1, c2, c3, c4⟩ :=
            hseam' p.1 hp1 p.2 (p.2 - 2 * T) (by linarith) (by linarith)
          simpa [glueOutgoing, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle] using ⟨c1.symm, c2.symm, c3.symm, c4.symm⟩
        · simp [glueOutgoing, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle]
      · by_cases hle : T ≤ p.2
        · simp [glueOutgoing, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle]
        · have e := hseam' p.1 hp1 p.2 (p.2 - 2 * T) (by linarith) (by linarith [not_le.1 hle])
          simpa [glueOutgoing, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle] using e
      · have hk := (hst.2 p.1 hp1 (-p.2) (by linarith)).2.1.2.2.2
        rwa [neg_neg] at hk)
    hf hb hf' hb' hτ hτ' x y v'
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hmain
  refine ⟨max T₁ T₂, fun T hT χ hχ => ?_⟩
  obtain ⟨⟨hσg, hfg⟩, -⟩ := hT₂ T ((le_max_right _ _).trans hT) χ hχ
  rw [sideBorder_one] at hfg
  rw [sideBorder_one, sideBorder_one] at hσg
  have h0χ := hK.isOverTriangle_scaled hχ m0
  obtain ⟨G'', hG'', hv⟩ := hT₁ T ((le_max_left _ _).trans hT) χ h0χ
  have hms := hsgn.isModelSign
  have hlin := (hJ.realises two_lt_four four_ne_top hF.2.2 hr').isLinearMap
  rw [triangleOrientationSign_eq h0χ (hfam hχ) hms hG'' hfg hσg, hv,
    triangleOrientationSign_eq h0 (hfam hr) hms hG hf hτ,
    orientationSign_eq hJ hF.2.2 hr' hs.isModelSign hG' hf' hτ',
    FloerAnalysis.Orientation.gluingSign_eq_pow fun hd =>
      FloerAnalysis.Orientation.IsFraming.even_of_dim_zero hd hlin hb',
    pow_add]
  rcases neg_one_pow_eq_or ℤ (f.m * (f'.m + f'.n)) with h | h <;> rw [h] <;> ring

end FarFloer.Signs
