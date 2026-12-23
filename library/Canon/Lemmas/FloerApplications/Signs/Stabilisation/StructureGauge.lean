/-
The orientation of the operator of a path read in a frame that is complex linear for the path.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.GaugedTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported

/-!
# Gauges for an almost complex structure along a representative

Let a path `J` of tamed structures be `i` along a representative on the edges and at late times.
A field that carries `i` to `J` along the representative and is a gauge there computes the
transported orientation: the field and the gauge it gives for `i` are joined by the intertwining
parts of the scaled structures, and along these the normal forms vary continuously with fixed ends.

## Main definitions

* `FarFloer.Signs.IsStructureGauge`: such a field.

## Main results

* `FarFloer.Signs.orientationSign_eq_of_structureGauge`: it computes the orientation.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The field `G` carries `i` to `J` along `r`, where `J` is `i` on the edges and at late times, and
has the edges and the ends of a gauge for `F`. -/
structure IsStructureGauge {Tα Tβ : Set X} (F : FramedTori (d := d) Tα Tβ) (r : StripRep d X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : X) (k : ℤ)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G HeegaardFloer.strip
  bijective : ∀ p ∈ HeegaardFloer.strip, Function.Bijective (G p)
  intertwines : ∀ p ∈ HeegaardFloer.strip, lead r J p * G p = G p * Gauge.mulI d
  exists_time : ∃ T : ℝ, ∀ p ∈ HeegaardFloer.strip, (p.1 = 0 ∨ p.1 = 1 ∨ T < |p.2|) →
    GLUB.flatPath J p.1 (r.map p) = Gauge.mulI d
  edge_zero : ∀ t v, r.frame (0, t) (G (0, t) v) = F.frameβ (r.map (0, t)) v
  edge_one : ∀ t v, r.frame (1, t) (G (1, t) v) = F.frameα (r.map (1, t)) v
  left : ConvergesAtEnd (fun p => (r.frameInChart x p).comp (G p))
    (fun s => ((F.frameβ x).restrictScalars ℝ).comp (TR.endRotation (F.angle x) s)) (-1)
  right : ConvergesAtEnd (fun p => (r.frameInChart y p).comp (G p))
    (fun s => ((F.frameβ y).restrictScalars ℝ).comp
      (TR.endRotation (shiftEnd k (F.angle y)) s)) 1

/-- The structure of the path scaled by `u` along the representative, in its frame. -/
abbrev scaledLead (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (u : ℝ) :
    ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  lead r (Scaling.scaledPath (fun _ _ => u) J)

/-- The parts of `G` that carry `i` to the scaled structures. -/
def joiningField (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (u : ℝ) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  intertwinePart (scaledLead r J u p) (G p)

/-- A family that agrees at late times with its first member varies uniformly on the strip. -/
theorem isSupContinuous_of_late {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℝ → ℝ × ℝ → E} {T : ℝ}
    (hS : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => S a.1 a.2) (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip))
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, T < |p.2| → S u p = S 0 p) :
    IsSupContinuous S (Icc 0 1) := by
  refine ((isSupContinuous_of_static (G := fun a => S a.1 a.2 - S 0 a.2) (c := 0)
    (hS.sub (hS.comp (continuous_const.prodMk continuous_snd).continuousOn
      fun a ha => ⟨left_mem_Icc.2 zero_le_one, ha.2⟩))
    fun u hu p hp hp' => sub_eq_zero.2 (hT u hu p hp hp')).add
      (isSupContinuous_const (S 0))).congr fun u _ p _ => ?_
  simp

/-- A smooth family of invertible fields that differ from the first neither on the edges nor at
late times is, with one term of order zero, a path of operators in gauges when the first is one. -/
theorem isGaugedPath_of_late {a b : Fin d → ℝ}
    {Q : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {m l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T : ℝ}
    (hQ : ContDiffOn ℝ ∞ (fun c : ℝ × (ℝ × ℝ) => Q c.1 c.2)
      (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip))
    (hunit : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ HeegaardFloer.strip, IsUnit (Q u q))
    (heq : ∀ (u : ℝ), ∀ q ∈ HeegaardFloer.strip,
      (q.1 = 0 ∨ q.1 = 1 ∨ T < |q.2|) → Q u q = Q 0 q)
    (hreal : ∀ q ∈ HeegaardFloer.strip, q.1 = 0 ∨ q.1 = 1 → ∀ v ∈ realVectors d,
      Q 0 q v ∈ realVectors d ∧ Ring.inverse (Q 0 q) v ∈ realVectors d)
    (hm : EndLimit (Q 0) m 1) (hmu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s))
    (hl : EndLimit (Q 0) l (-1)) (hlu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s))
    (hS : IsPotential a b (gaugedPotential (Q 0) B))
    (hB : HasBoundedDeriv B HeegaardFloer.strip) :
    IsGaugedPath a b Q fun _ => B := by
  set I := Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip
  have hQu : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (Q u) HeegaardFloer.strip := fun u hu =>
    hQ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨hu, hq⟩
  have hlate : ∀ u, ∀ q ∈ HeegaardFloer.strip, T < |q.2| → Q u q = Q 0 q := fun u q hq h =>
    heq u q hq (Or.inr (Or.inr h))
  have hlate' : ∀ u, ∀ q ∈ HeegaardFloer.strip, T < |q.2| →
      fderivWithin ℝ (Q u) HeegaardFloer.strip q = fderivWithin ℝ (Q 0) HeegaardFloer.strip q :=
    fun u q hq h => by
      have hev : Q u =ᶠ[nhdsWithin q HeegaardFloer.strip] Q 0 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_lt continuous_const
          (continuous_abs.comp continuous_snd)).mem_nhds h)] with z hz hzT
        exact hlate u z hz hzT
      exact hev.fderivWithin_eq (hlate u q hq h)
  have hlead : ∀ u, ∀ q ∈ HeegaardFloer.strip, T < |q.2| →
      gaugedLead (Q u) q = gaugedLead (Q 0) q := fun u q hq h => by
    simp only [gaugedLead, hlate u q hq h]
  have hpot : ∀ u, ∀ q ∈ HeegaardFloer.strip, T < |q.2| →
      gaugedPotential (Q u) B q = gaugedPotential (Q 0) B q := fun u q hq h => by
    simp only [gaugedPotential, gaugedLead, hlate u q hq h, hlate' u q hq h]
  have habs : ∀ (σ : ℤˣ) (q : ℝ × ℝ), ((σ : ℤ) : ℝ) * q.2 ≤ |q.2| := fun σ q => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa using le_abs_self q.2
    · simpa using neg_le_abs q.2
  have e : ∀ (u : ℝ) (σ : ℤˣ), ∀ q ∈ HeegaardFloer.strip, T + 1 ≤ ((σ : ℤ) : ℝ) * q.2 →
      Q u q = Q 0 q := fun u σ q hq h => hlate u q hq (by linarith [habs σ q])
  have hU : UniqueDiffOn ℝ I := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_strip
  have hder : ∀ v : ℝ × ℝ, ContinuousOn (fun c : ℝ × (ℝ × ℝ) =>
      fderivWithin ℝ (Q c.1) HeegaardFloer.strip c.2 v) I := fun v => by
    refine ((hQ.continuousOn_fderivWithin hU (by simp)).clm_apply
      (continuousOn_const (c := ((0 : ℝ), v)))).congr fun c hc => ?_
    have h1 : HasFDerivWithinAt (fun q => Q c.1 q)
        ((fderivWithin ℝ (fun w : ℝ × (ℝ × ℝ) => Q w.1 w.2) I (c.1, c.2)).comp
          ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (.id ℝ _))) HeegaardFloer.strip c.2 :=
      ((hQ.differentiableOn (by simp)) (c.1, c.2) ⟨hc.1, hc.2⟩).hasFDerivWithinAt.comp c.2
        ((hasFDerivWithinAt_const c.1 c.2 _).prodMk (hasFDerivWithinAt_id c.2 _))
        fun q hq => ⟨hc.1, hq⟩
    rw [h1.fderivWithin (uniqueDiffOn_strip c.2 hc.2)]
    rfl
  have hinv : ContinuousOn (fun c : ℝ × (ℝ × ℝ) => Ring.inverse (Q c.1 c.2)) I := fun c hc => by
    obtain ⟨w, hw⟩ := hunit c.1 hc.1 c.2 hc.2
    exact ((hw ▸ (w.contDiffAt_ringInverse (n := ∞)).continuousAt :
      ContinuousAt Ring.inverse (Q c.1 c.2)).comp_continuousWithinAt
        (f := fun w : ℝ × (ℝ × ℝ) => Q w.1 w.2) (hQ.continuousOn c hc))
  have hleadc : ContinuousOn (fun c : ℝ × (ℝ × ℝ) => gaugedLead (Q c.1) c.2) I :=
    (hQ.continuousOn.clm_comp continuousOn_const).clm_comp hinv
  have hpotc : ContinuousOn (fun c : ℝ × (ℝ × ℝ) => gaugedPotential (Q c.1) B c.2) I :=
    hinv.clm_comp (((hder (1, 0)).add (hleadc.clm_comp (hder (0, 1)))).add
      ((hB.1.continuousOn.comp continuous_snd.continuousOn fun c hc => hc.2).clm_comp
        hQ.continuousOn))
  refine ⟨hunit, fun u hu => ⟨?_, ?_, hB⟩, fun u hu q hq he v hv => ?_, fun u hu => ?_,
    isSupContinuous_of_late hQ.continuousOn fun u _ q hq h => hlate u q hq h,
    isSupContinuous_of_late hleadc fun u _ q hq h => hlead u q hq h,
    isSupContinuous_const _, isSupContinuous_of_late hpotc fun u _ q hq h => hpot u q hq h⟩
  · exact hasBoundedDeriv_of_endLimits (hQu u hu) (hm.congr (e u 1)) (hl.congr (e u (-1)))
  · exact hasBoundedDeriv_of_endLimits (contDiffOn_inverse (hQu u hu) (hunit u hu))
      ((hm.inverse hmu).congr fun q hq h => congrArg Ring.inverse (e u 1 q hq h))
      ((hl.inverse hlu).congr fun q hq h => congrArg Ring.inverse (e u (-1) q hq h))
  · rw [heq u q hq (he.elim Or.inl fun h => Or.inr (Or.inl h))]
    exact hreal q hq he v hv
  · exact isPotential_of_endLimits (contDiffOn_gaugedPotential (hQu u hu) (hunit u hu) hB.1)
      (hS.endLimit_left.congr (T₀ := T + 1)
        fun q hq h => hpot u q hq (by linarith [habs (-1) q]))
      (hS.endLimit_right.congr (T₀ := T + 1)
        fun q hq h => hpot u q hq (by linarith [habs 1 q]))

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {u : ℝ} {p : ℝ × ℝ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A part that carries `i` to the structure carried there by `G` is `G`. -/
theorem intertwinePart_eq_self {A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : A * B = B * Gauge.mulI d) : intertwinePart A B = B := by
  ext v : 1
  have h' := DFunLike.congr_fun h (Gauge.mulI d v)
  simp only [mul_apply_eq_comp, Gauge.mulI_apply, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg] at h'
  simp [intertwinePart, h', smul_smul, ← two_smul ℝ]

variable (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hG : IsStructureGauge F r J x y k G)
include hJ hr hG

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hJ hr hG in
/-- Where the path is `i` all the scaled structures are `i`. -/
theorem scaledLead_eq_frameStructure (hp : GLUB.flatPath J p.1 (r.map p) = Gauge.mulI d) :
    scaledLead r J u p = frameStructure r p := by
  show (r.coframe p).comp ((Scaling.scaleToI u (GLUB.flatPath J p.1 (r.map p))).comp
    (r.frame p)) = _
  rw [hp, show Gauge.mulI d = Scaling.mulI (Fin d → ℂ) from rfl, Scaling.scaleToI_mulI]
  rfl

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hJ hr in
/-- Where the path is `i` the joining fields are `G`. -/
theorem joiningField_eq (hp : p ∈ HeegaardFloer.strip)
    (hi : GLUB.flatPath J p.1 (r.map p) = Gauge.mulI d) : joiningField r J G u p = G p := by
  refine intertwinePart_eq_self ?_
  rw [scaledLead_eq_frameStructure hi, ← hG.intertwines p hp]
  congr 1
  show _ = (r.coframe p).comp ((GLUB.flatPath J p.1 (r.map p)).comp (r.frame p))
  rw [hi]
  rfl

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hG in
/-- The scaled structures square to minus one. -/
theorem scaledLead_mul_self [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hu : u ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ HeegaardFloer.strip) : scaledLead r J u p * scaledLead r J u p = -1 :=
  ContinuousLinearMap.ext (lead_lead hr (hJ.scaled hu).1 hp)

omit hG in
/-- The joining fields carry `i` to the scaled structures. -/
theorem scaledLead_mul_joiningField (hu : u ∈ Icc (0 : ℝ) 1) (hp : p ∈ HeegaardFloer.strip) :
    scaledLead r J u p * joiningField r J G u p = joiningField r J G u p * Gauge.mulI d :=
  mul_intertwinePart (scaledLead_mul_self hJ hr hu hp) (G p)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The joining fields are invertible. -/
theorem isUnit_joiningField [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hu : u ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ HeegaardFloer.strip) :
    IsUnit (joiningField r J G u p) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  suffices hinj : Function.Injective (joiningField r J G u p) from
    ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (joiningField r J G u p).toLinearMap)).1 hinj⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set w := G p (Complex.I • v) with hw
  have h1 : scaledLead r J u p w = G p v := by
    have h : (1 / 2 : ℝ) • (G p v - scaledLead r J u p w) = 0 := hv
    rw [smul_eq_zero] at h
    exact (sub_eq_zero.1 (h.resolve_left (by norm_num))).symm
  have h2 : lead r J p w = -G p v := by
    have h := DFunLike.congr_fun (hG.intertwines p hp) (Complex.I • v)
    simp only [mul_apply_eq_comp, Gauge.mulI_apply, smul_smul, Complex.I_mul_I, neg_one_smul,
      map_neg] at h
    exact h
  obtain ⟨β, hβ, -⟩ := hJ.exists_form (r.map p)
  have hb := hβ p.1 hp.1
  set z := r.frame p w with hz
  have hcanc : ∀ a, r.frame p (r.coframe p a) = a := fun a => DFunLike.congr_fun (hr.2.1 p hp).1 a
  have e : Scaling.scaleToI u (GLUB.flatPath J p.1 (r.map p)) z =
      -GLUB.flatPath J p.1 (r.map p) z := by
    have a := congrArg (r.frame p) h1
    have b := congrArg (r.frame p) h2
    rw [map_neg] at b
    rw [show r.frame p (scaledLead r J u p w) =
      Scaling.scaleToI u (GLUB.flatPath J p.1 (r.map p)) z from hcanc _] at a
    rw [show r.frame p (lead r J p w) = GLUB.flatPath J p.1 (r.map p) z from hcanc _] at b
    rw [a, b, neg_neg]
  have hz0 : z = 0 := by
    by_contra h0
    have p1 := (hb.scale hu).pos z h0
    have p2 := hb.pos z h0
    rw [e, map_neg] at p1
    linarith
  have hw0 : w = 0 := by
    rw [← show r.coframe p (r.frame p w) = w from DFunLike.congr_fun (hr.2.1 p hp).2 w, ← hz, hz0,
      map_zero]
  have := (hG.bijective p hp).1 (hw0.trans (map_zero (G p)).symm)
  simpa [Complex.I_ne_zero] using this

/-- The first joining field is a gauge. -/
theorem isGauge_joiningField : IsGauge F r x y k (joiningField r J G 0) := by
  obtain ⟨T, hT⟩ := hG.exists_time
  have h0 : ∀ q, scaledLead r J 0 q = frameStructure r q := fun q => by
    rw [scaledLead, scaledPath_zero]
    rfl
  have hA : ContDiffOn ℝ ∞ (fun q => joiningField r J G 0 q) HeegaardFloer.strip :=
    ((hG.contDiffOn.sub (((contDiffOn_frameStructure hr).clm_comp hG.contDiffOn).clm_comp
      contDiffOn_const)).const_smul (1 / 2 : ℝ)).congr fun q _ => by
      simp only [joiningField, intertwinePart, h0]
      rfl
  refine ⟨hA, fun q hq => ContinuousLinearMap.isUnit_iff_bijective.1
    (isUnit_joiningField hJ hr hG (left_mem_Icc.2 zero_le_one) hq), fun q hq v => ?_,
    fun t v => ?_, fun t v => ?_,
    convergesAtEnd_congr_tail hG.left (R₀ := T) fun q hq h => ?_,
    convergesAtEnd_congr_tail hG.right (R₀ := T) fun q hq h => ?_⟩
  · have h := DFunLike.congr_fun
      (scaledLead_mul_joiningField (G := G) hJ hr (left_mem_Icc.2 zero_le_one) hq) v
    rw [h0] at h
    rw [show joiningField r J G 0 q (Complex.I • v) =
      frameStructure r q (joiningField r J G 0 q v) from h.symm, frame_frameStructure hr hq]
  · rw [joiningField_eq hG ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
      (hT _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ (Or.inl rfl))]
    exact hG.edge_zero t v
  · rw [joiningField_eq hG ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
      (hT _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩ (Or.inr (Or.inl rfl)))]
    exact hG.edge_one t v
  · rw [joiningField_eq hG hq (hT q hq (Or.inr (Or.inr ?_)))]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
    linarith [neg_le_abs q.2]
  · rw [joiningField_eq hG hq (hT q hq (Or.inr (Or.inr ?_)))]
    simp only [Units.val_one, Int.cast_one, one_mul] at h
    linarith [le_abs_self q.2]

/-- The joining fields depend smoothly on the parameter and the point. -/
theorem contDiffOn_joiningField :
    ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × ℝ) => joiningField r J G a.1 a.2)
      (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) := by
  have hG0 := isGauge_joiningField hJ hr hG
  set Q := joiningField r J G 0
  have hfield := hJ.isTamedField hr hG0
  have hsnd : MapsTo (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip)
      HeegaardFloer.strip := fun a ha => ha.2
  have hQ := hG0.contDiffOn.comp contDiff_snd.contDiffOn hsnd
  have hQi := (contDiffOn_inverse hG0.contDiffOn fun q hq => hG0.isUnit hq).comp
    contDiff_snd.contDiffOn hsnd
  have hS : ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × ℝ) =>
      Scaling.scaleToI a.1 (pathInGauge r J Q a.2)) (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) :=
    fun a ha => (hfield.contDiffAt_scaleToI ha.1 ha.2).comp_contDiffWithinAt a
      (f := fun b : ℝ × (ℝ × ℝ) => (b.1, pathInGauge r J Q b.2))
      (contDiffWithinAt_fst.prodMk ((hfield.contDiffOn.comp contDiff_snd.contDiffOn hsnd) a ha))
  have hA : ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × ℝ) => scaledLead r J a.1 a.2)
      (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) := by
    refine ((hQ.clm_comp hS).clm_comp hQi).congr fun a ha => ?_
    obtain ⟨β, hβ, -⟩ := hJ.exists_form (r.map a.2)
    have e : pathInGauge r (Scaling.scaledPath (fun _ _ => a.1) J) Q a.2 =
        Scaling.scaleToI a.1 (pathInGauge r J Q a.2) := by
      rw [pathInGauge_eq (J := Scaling.scaledPath (fun _ _ => a.1) J) hr hG0 ha.2,
        pathInGauge_eq (J := J) hr hG0 ha.2,
        (hβ a.2.1 ha.2.1).scaleToI_conj ((isUnit_frame hr ha.2).mul (hG0.isUnit ha.2))
          (fun v => hG0.map_smul_I a.2 ha.2 v) ha.1]
      rfl
    show _ = Q a.2 * Scaling.scaleToI a.1 (pathInGauge r J Q a.2) * Ring.inverse (Q a.2)
    rw [← e]
    show _ = Q a.2 * (Ring.inverse (Q a.2) * scaledLead r J a.1 a.2 * Q a.2) * Ring.inverse (Q a.2)
    rw [← mul_assoc (Q a.2), ← mul_assoc (Q a.2),
      Ring.mul_inverse_cancel _ (hG0.isUnit ha.2), one_mul, mul_assoc,
      Ring.mul_inverse_cancel _ (hG0.isUnit ha.2), mul_one]
  exact ((((hG.contDiffOn.comp contDiff_snd.contDiffOn hsnd).sub
    ((hA.clm_comp (hG.contDiffOn.comp contDiff_snd.contDiffOn hsnd)).clm_comp
      contDiffOn_const))).const_smul (1 / 2 : ℝ))

/-- The joining fields form a path of operators in gauges. -/
theorem isGaugedPath_joiningField :
    IsGaugedPath (F.angle x) (shiftEnd k (F.angle y)) (joiningField r J G)
      fun _ => r.potential := by
  have hG0 := isGauge_joiningField hJ hr hG
  obtain ⟨T, hT⟩ := hG.exists_time
  have heq : ∀ (u : ℝ), ∀ q ∈ HeegaardFloer.strip,
      (q.1 = 0 ∨ q.1 = 1 ∨ T < |q.2|) → joiningField r J G u q = joiningField r J G 0 q :=
    fun u q hq h => by rw [joiningField_eq hG hq (hT q hq h), joiningField_eq hG hq (hT q hq h)]
  obtain ⟨m, hmu, hm, -⟩ := hG0.exists_limits hr 1
  obtain ⟨l, hlu, hl, -⟩ := hG0.exists_limits hr (-1)
  exact isGaugedPath_of_late (T := T) (contDiffOn_joiningField hJ hr hG)
    (fun u hu q hq => isUnit_joiningField hJ hr hG hu hq) heq
    (fun q hq he v hv => hG0.mem_realVectors hr hq he hv) hm hmu hl hlu
    ((hG0.isPotential hr).congr (hG0.gaugedPotential_eq hr))
    (hasBoundedDeriv_of_uniform (hasUniformDerivBounds_coefficients hr hJ.1).2)

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
  (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {b : StripBorder d}

/-- **A gauge for the path computes its orientation.** -/
theorem orientationSign_eq_of_structureGauge (hF : F.ExtendsLocally) (hsgn : IsModelSigns sgn)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    orientationSign sgn F x y J r b =
      sgn (F.angle x) (shiftEnd k (F.angle y)) (gaugedPotential G r.potential)
        (changeBorder G (fun p => Ring.inverse (G p)) b) := by
  have hG0 := isGauge_joiningField hJ hr hG
  have h := isGaugedPath_joiningField hJ hr hG
  have hI := hJ.complex
  obtain ⟨ha, hb'⟩ := isGeneric_ends (F := F) hr k
  have hs := hsgn _ _ ha hb'
  obtain ⟨f, hf⟩ := hI.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaling hJ hF hr f b
  rw [orientationSign_eq hJ hF hr hsgn hG0 hf hσ]
  have hop : ∀ u ∈ Icc (0 : ℝ) 1, scalingOperator r J u =
      gaugedOperator (joiningField r J G) (fun _ => r.potential) u := fun u hu => by
    refine (operator_eq_fieldOperator r _).trans ?_
    funext ξ q
    by_cases hq : q ∈ HeegaardFloer.strip
    · simp only [gaugedOperator, fieldOperator_apply _ _ _ hq, gaugedLead,
        ← scaledLead_mul_joiningField hJ hr hu hq, mul_assoc,
        Ring.mul_inverse_cancel _ (isUnit_joiningField hJ hr hG hu hq), mul_one]
    · simp only [gaugedOperator, fieldOperator_of_notMem _ _ _ hq]
  have h0 := hop 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hop 1 (right_mem_Icc.2 zero_le_one)
  have hf0 : f.IsFraming (gaugedOperator (joiningField r J G) (fun _ => r.potential) 0)
      (stripSections d) (stripTargets d) (stripForms d) := by
    rwa [← h0, scalingOperator_zero]
  have hb1 : b.IsFraming (gaugedOperator (joiningField r J G) (fun _ => r.potential) 1)
      (stripSections d) (stripTargets d) (stripForms d) := by
    rwa [← h1, hJ.scalingOperator_one]
  have key := sign_gaugedPath_transport ha hb' hs h hf0 hb1
    (transportSign_congr (fun u hu ξ _ => congrFun (hop u hu) ξ) hσ)
  have hone : EqOn G (joiningField r J G 1) HeegaardFloer.strip := fun q hq => by
    refine (intertwinePart_eq_self ?_).symm
    rw [← hG.intertwines q hq]
    congr 1
    show (r.coframe q).comp ((Scaling.scaleToI 1 (GLUB.flatPath J q.1 (r.map q))).comp
      (r.frame q)) = _
    obtain ⟨β, hβ, -⟩ := hJ.exists_form (r.map q)
    rw [Scaling.scaleToI_one (hβ q.1 hq.1).sq
      ((hβ q.1 hq.1).isUnit (right_mem_Icc.2 zero_le_one)).1]
    rfl
  rw [gaugeSign, ← hs.congr ha hb' (hG0.isPotential hr) (hG0.gaugedPotential_eq hr)
    (hG0.isModelFraming hI hF hr hf), ← key]
  have hpe : EqOn (gaugedPotential G r.potential)
      (gaugedPotential (joiningField r J G 1) r.potential) HeegaardFloer.strip := fun q hq => by
    simp only [gaugedPotential, gaugedLead, hone hq, fderivWithin_congr hone (hone hq)]
  rw [changeBorder_congr hb.1 hb.2.1 hone (fun q hq => congrArg Ring.inverse (hone hq))]
  exact (hs.congr ha hb' (h.isPotential 1 (right_mem_Icc.2 zero_le_one)) hpe
    ((h.change (right_mem_Icc.2 zero_le_one)).isFraming
      (intertwines_gauged h (right_mem_Icc.2 zero_le_one)) hb1)).symm

end FarFloer.Signs

end
