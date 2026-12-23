/-
Readings of maps of the strip at a point, their borders, and pairs of them positive along a disk.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFraming
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation

/-!
# Readings at points of the strip

A form applied in a chart of the target to the value at a point of the strip reads the maps of
the strip.  Its derivative along the sections of a representative is an evaluation, so two
readings give a border with two equations.  A pair `a`, `b` is positive along a disk when this
border frames the linearisation along it and its sign times the speed of `a` under translation is
positive: then, with `a` kept constant, the orbits near that of the disk are oriented by `b`.  A
pair positive along a translate is, moved in time, positive along the disk in every
representative.

## Main definitions

* `FarFloer.Signs.PointReading`: a point of the strip, a chart and a form.
* `FarFloer.Signs.pairBorder`: the border of two readings.
* `FarFloer.Signs.IsPositiveReading`: positive pairs.

## Main results

* `FarFloer.Signs.isFraming_pairBorder_iff`: framing is bijectivity with the two evaluations.
* `FarFloer.Signs.IsPositiveReading.of_translate`: positivity moved to any representative.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer SingularInstanton

noncomputable section

namespace FarFloer.Signs

open FloerAnalysis (translate stripForm)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A point of the strip, the centre of a chart of the target and a form on the model. -/
structure PointReading (d : ℕ) (X : Type*) where
  /-- The point of the strip. -/
  point : ℝ × ℝ
  /-- The centre of the chart. -/
  centre : X
  /-- The form. -/
  form : (Fin d → ℂ) →L[ℝ] ℝ

namespace PointReading

variable (a : PointReading d X)

/-- The form applied to the value of the map at the point, read in the chart. -/
def value (u : C(Metric.closedBall (0 : ℂ) 1, X)) : ℝ :=
  a.form (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre (stripForm u a.point))

/-- The change of the value under translation. -/
def speed (u : C(Metric.closedBall (0 : ℂ) 1, X)) : ℝ :=
  a.form (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre (stripForm u q)) a.point (0, 1))

/-- The derivative of the value along the sections of a representative, at the point. -/
def inFrame (r : StripRep d X) : (Fin d → ℂ) →L[ℝ] ℝ :=
  a.form.comp (r.frameInChart a.centre a.point)

/-- The reading moved in time. -/
def shift (c : ℝ) : PointReading d X :=
  ⟨(a.point.1, a.point.2 + c), a.centre, a.form⟩

/-- The value at a translate is the value of the reading moved in time. -/
theorem value_translate {u : C(Metric.closedBall (0 : ℂ) 1, X)} (c : ℝ)
    (ha : a.point ∈ strip) : a.value (translate c u) = (a.shift c).value u := by
  simp only [value, shift, FloerAnalysis.NICE.stripForm_translate c u ha]

/-- The speed at a translate is the speed of the reading moved in time. -/
theorem speed_translate {u : C(Metric.closedBall (0 : ℂ) 1, X)} (c : ℝ)
    (ha : a.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    a.speed (translate c u) = (a.shift c).speed u := by
  have he : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre (stripForm (translate c u) q))
      =ᶠ[𝓝 a.point] fun q : ℝ × ℝ => (fun q₀ => extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre
        (stripForm u q₀)) (q.1, q.2 - -c) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ha] with q hq
    rw [FloerAnalysis.NICE.stripForm_translate c u ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩]
    simp
  simp only [speed, shift]
  rw [he.fderiv_eq]
  erw [FloerAnalysis.Orientation.fderiv_moved
    (fun q₀ => extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre (stripForm u q₀)) (-c) a.point]
  simp

end PointReading

/-- An operator bordered by equations alone is bijective exactly when it is so with their
forms. -/
theorem bijective_bordered_iff {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : W →L[ℝ] E} {n : ℕ} (e : Fin 0 → E)
    (l : Fin n → W →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin 0) ℝ) :
    Function.Bijective (FloerAnalysis.Orientation.bordered L e l M) ↔
      Function.Bijective fun w => (L w, fun i => l i w) := by
  have e₁ : ⇑(FloerAnalysis.Orientation.bordered L e l M) =
      (fun w => (L w, fun i => l i w)) ∘ (Equiv.prodUnique W (Fin 0 → ℝ)) := funext fun z => by
    simp [FloerAnalysis.Orientation.bordered_apply, Subsingleton.elim z.2 0]
  rw [e₁]
  exact Function.Bijective.of_comp_iff _ (Equiv.prodUnique W (Fin 0 → ℝ)).bijective

/-- The border of two evaluations: no unknown and the two forms at the two points. -/
def evalPair (q₁ : ℝ × ℝ) (ℓ₁ : (Fin d → ℂ) →L[ℝ] ℝ) (q₂ : ℝ × ℝ)
    (ℓ₂ : (Fin d → ℂ) →L[ℝ] ℝ) : StripBorder d :=
  ⟨0, 2, Fin.elim0, fun ξ => ![ℓ₁ (ξ q₁), ℓ₂ (ξ q₂)], 0⟩

/-- The border of two readings along a representative: no unknown and the two evaluations. -/
def pairBorder (r : StripRep d X) (a b : PointReading d X) : StripBorder d :=
  ⟨0, 2, Fin.elim0, fun ξ => ![a.inFrame r (ξ a.point), b.inFrame r (ξ b.point)], 0⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- Two evaluations frame the operator of a representative exactly when its completion by them is
bijective. -/
theorem isFraming_evalPair_iff [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {x y : X}
    {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
    {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
    (hK : FloerAnalysis.Orientation.IsTamedJoining Tα Tβ (fun _ => J) T) (hr : r.IsOver φ)
    {q₁ q₂ : ℝ × ℝ} (h₁ : q₁ ∈ strip) (h₂ : q₂ ∈ strip) {ℓ₁ ℓ₂ : (Fin d → ℂ) →L[ℝ] ℝ} :
    (evalPair q₁ ℓ₁ q₂ ℓ₂).IsFraming (r.operator J) (stripSections d) (stripTargets d)
        (stripForms d) ↔
      Function.Bijective fun w : FloerAnalysis.TR.StripSections d p =>
        (FloerAnalysis.TR.linOperator (FloerAnalysis.Orientation.familyLead r fun _ => J)
            r.potential w,
          ![ℓ₁ (FloerAnalysis.CR.rep w q₁), ℓ₂ (FloerAnalysis.CR.rep w q₂)]) := by
  have : CompleteSpace (FloerAnalysis.TR.StripSections d p) :=
    FloerAnalysis.completeSpace_stripBoundarySpace hp hp' _ _
  have h := (FloerAnalysis.Orientation.stripRealisation hp hp').isFraming_iff
    (hK.realises hp hp' hF hr) (hK.isFredholm hp hp' hF hr) (evalPair q₁ ℓ₁ q₂ ℓ₂)
    (fun j => j.elim0)
    (fun i => by fin_cases i; exacts [⟨q₁, ℓ₁, h₁, rfl⟩, ⟨q₂, ℓ₂, h₂, rfl⟩])
    ![FloerAnalysis.Orientation.evalForm hp hp' ⟨q₁, h₁⟩ ℓ₁,
      FloerAnalysis.Orientation.evalForm hp hp' ⟨q₂, h₂⟩ ℓ₂] (fun i u => by
      fin_cases i <;> simp [evalPair, Border.Q, FloerAnalysis.Orientation.rep_sectionEmb,
        FloerAnalysis.Orientation.stripRealisation])
  rw [FloerAnalysis.Orientation.fieldOperator_familyLead_const] at h
  refine h.trans ?_
  refine (bijective_bordered_iff _ _ _).trans (iff_of_eq (congrArg Function.Bijective
    (funext fun w => Prod.ext rfl (funext fun i => ?_))))
  fin_cases i <;> rfl

/-- Two readings, evaluated along some representative, frame the operator of another exactly when
its completion by their two evaluations is bijective. -/
theorem isFraming_pairBorder_iff [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {x y : X}
    {φ : WhitneyClass Tα Tβ x y} {r r' : StripRep d X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
    {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
    (hK : FloerAnalysis.Orientation.IsTamedJoining Tα Tβ (fun _ => J) T) (hr : r.IsOver φ)
    {a b : PointReading d X} (ha : a.point ∈ strip) (hb : b.point ∈ strip) :
    (pairBorder r' a b).IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ↔
      Function.Bijective fun w : FloerAnalysis.TR.StripSections d p =>
        (FloerAnalysis.TR.linOperator (FloerAnalysis.Orientation.familyLead r fun _ => J)
            r.potential w,
          ![a.inFrame r' (FloerAnalysis.CR.rep w a.point),
            b.inFrame r' (FloerAnalysis.CR.rep w b.point)]) :=
  isFraming_evalPair_iff hp hp' hF hK hr ha hb

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}

/-- The readings `a`, `b` are positive along `u`: at interior points, with values in the charts,
their border frames some linearisation along `u`, and its sign times the speed of `a` is
positive. -/
structure IsPositiveReading (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (φ : WhitneyClass Tα Tβ (x : X) y)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (a b : PointReading d X) : Prop where
  /-- The first point is interior. -/
  point_fst : a.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  /-- The second point is interior. -/
  point_snd : b.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  /-- The first value lies in its chart. -/
  mem_fst : stripForm u a.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source
  /-- The second value lies in its chart. -/
  mem_snd : stripForm u b.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source
  /-- A linearisation framed with positive sign. -/
  exists_rep : ∃ r : StripRep d X, r.IsOver φ ∧ (∀ q ∈ strip, r.map q = stripForm u q) ∧
    r.IsLinearization J ∧
    (pairBorder r a b).IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) ∧
    0 < (o.sign φ J r (pairBorder r a b) : ℝ) * a.speed u

/-- **A pair positive along a translate is, moved in time, positive in every linearisation along
the disk.** -/
theorem IsPositiveReading.of_translate {o : CoherentOrientation 𝒥 Tα Tβ}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} {a b : PointReading d X} {c : ℝ}
    (h : IsPositiveReading o J φ (translate c u) a b) (hJ : J ∈ 𝒥)
    (hJc : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {r : StripRep d X} (hr : r.IsOver φ)
    (hmap : ∀ q ∈ strip, r.map q = stripForm u q) (hlin : r.IsLinearization J) :
    (pairBorder r (a.shift c) (b.shift c)).IsFraming (r.operator J) (stripSections d)
        (stripTargets d) (stripForms d) ∧
      0 < (o.sign φ J r (pairBorder r (a.shift c) (b.shift c)) : ℝ) * (a.shift c).speed u := by
  obtain ⟨r', hr', hmap', hlin', hb, hpos⟩ := h.exists_rep
  have hrs := FloerAnalysis.Orientation.isSmoothlyOver_of_isOver hr
  have hrs' := FloerAnalysis.Orientation.isSmoothlyOver_of_isOver hr'
  have hm : ∀ q ∈ strip, r.map q = r'.map (q.1, q.2 - c) := fun q hq => by
    have hq' := FloerAnalysis.Orientation.shift_mem_strip hq c
    rw [hmap q hq, hmap' _ hq', FloerAnalysis.NICE.stripForm_translate c u hq']
    simp
  have key : ∀ (e : PointReading d X), e.point ∈ strip → ∀ ξ : ℝ × ℝ → Fin d → ℂ,
      e.inFrame r' (r.reframe r' (-c) ξ e.point) = (e.shift c).inFrame r (ξ (e.shift c).point) := by
    intro e he ξ
    have he' : (e.point.1, e.point.2 + c) ∈ strip := ⟨he.1, mem_univ _⟩
    have h₁ := DFunLike.congr_fun (hr'.2.1 e.point he).1
      (r.frame (e.point.1, e.point.2 + c) (ξ (e.point.1, e.point.2 + c)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h₁
    show e.form ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre) (r'.map e.point) :
          (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
        (r'.frame e.point (r'.coframe e.point (r.frame (e.point.1, e.point.2 - -c)
          (ξ (e.point.1, e.point.2 - -c)))))) =
      e.form ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre) (r.map (e.point.1, e.point.2 + c)) :
          (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
        (r.frame (e.point.1, e.point.2 + c) (ξ (e.point.1, e.point.2 + c))))
    rw [sub_neg_eq_add, h₁, show r'.map e.point = r.map (e.point.1, e.point.2 + c) by
      rw [hm _ he']; simp]
  have heq : (pairBorder r' a b).transport (r'.reframe r c) (r.reframe r' (-c)) =
      pairBorder r (a.shift c) (b.shift c) := by
    show (⟨0, 2, fun j => r'.reframe r c (Fin.elim0 j), fun ξ =>
        ![a.inFrame r' (r.reframe r' (-c) ξ a.point),
          b.inFrame r' (r.reframe r' (-c) ξ b.point)], 0⟩ : StripBorder d) =
      ⟨0, 2, Fin.elim0, fun ξ => ![(a.shift c).inFrame r (ξ (a.shift c).point),
        (b.shift c).inFrame r (ξ (b.shift c).point)], 0⟩
    have hQ : (fun ξ => ![a.inFrame r' (r.reframe r' (-c) ξ a.point),
          b.inFrame r' (r.reframe r' (-c) ξ b.point)]) =
        fun ξ => ![(a.shift c).inFrame r (ξ (a.shift c).point),
          (b.shift c).inFrame r (ξ (b.shift c).point)] := funext fun ξ => by
      rw [key a ⟨Ioo_subset_Icc_self h.point_fst.1, mem_univ _⟩ ξ,
        key b ⟨Ioo_subset_Icc_self h.point_snd.1, mem_univ _⟩ ξ]
    rw [hQ]
    rw [show (fun j : Fin 0 => r'.reframe r c (Fin.elim0 j)) = Fin.elim0 from
      funext fun j => j.elim0]
  have hF := FloerAnalysis.Orientation.isFraming_transport hrs' hrs hm hJc hlin' hlin hb
  have hsign := o.sign_reframe φ J r' (r, c) (pairBorder r' a b) hJ hr' hr hm
    (fun ξ hξ => FloerAnalysis.Orientation.operator_reframe hrs' hrs hm hJc hlin' hlin hξ) hb
  simp only [heq] at hF hsign
  refine ⟨hF, ?_⟩
  rw [hsign, ← a.speed_translate c h.point_fst]
  exact hpos

end FarFloer.Signs
