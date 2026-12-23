/-
Changes of frames at a time at which a representative of a disc is at a crossing.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.FramedReps
import Canon.Lemmas.FloerApplications.Sutured.RepPushforward
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereSum

/-!
# Changes of frames at the ends

At a time at which a representative is at a crossing, in a frame rotated with some speeds, the
frames of the two tori on its edges are joined by frames that are rotated with other speeds.  The
field that carries the one to the other is smooth, and continuous in parameters.  In the gauge one
the sign of a representative is that of its potential.  A diffeomorphism carries representatives,
with the complex structure read in their frames.

## Main definitions

* `FarFloer.Signs.endField`: the field of the change.

## Main results

* `FarFloer.Signs.endField_spec`: its values on the edges, and that it carries `i` to the structure.
* `FarFloer.Signs.gaugeSign_one`: the sign in the gauge one.
* `FarFloer.Signs.frameStructure_pushRep`: the structure in the frame of a carried representative.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open FloerAnalysis FloerAnalysis.Orientation FarFloer.Sutured

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- A vector is made of its real and its imaginary part. -/
theorem re_add_mulI_im (w : Fin d → ℂ) : (fun k => ((w k).re : ℂ)) + Gauge.mulI d
    (fun k => ((w k).im : ℂ)) = w := funext fun k => by
  conv_rhs => rw [← Complex.re_add_im (w k), mul_comm]
  rfl

/-- The shift of the ends is continuous. -/
theorem continuous_shiftEnd (k : ℤ) : Continuous (shiftEnd (d := d) k) := by
  rw [show shiftEnd (d := d) k = fun a => a + shiftEnd k 0 from funext (shiftEnd_eq_add k)]
  fun_prop

/-- A map that carries `i` to `A` is determined by its values at real vectors. -/
theorem apply_of_intertwines {A V : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : A * V = V * Gauge.mulI d)
    {L : (Fin d → ℝ) → Fin d → ℝ}
    (hV : ∀ v : Fin d → ℝ, V (fun k => (v k : ℂ)) = fun k => (L v k : ℂ)) (w : Fin d → ℂ) :
    V w = (fun k => (L (fun k => (w k).re) k : ℂ)) + A fun k => (L (fun k => (w k).im) k : ℂ) := by
  conv_lhs => rw [← re_add_mulI_im w, map_add, hV]
  congr 1
  rw [← hV]
  exact (DFunLike.congr_fun h _).symm

section Gauge

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {F : FramedTori (d := d) Tα Tβ}
  {r : StripRep d X}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The potential in the standard gauge. -/
theorem gaugePotential_one (r : StripRep d X) : gaugePotential r (fun _ => 1) = r.potential := by
  funext p
  simp only [gaugePotential, fderivWithin_fun_const, Ring.inverse_one]
  ext v
  simp

/-- The sign in the standard gauge. -/
theorem gaugeSign_one (sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) (k : ℤ) (f : StripBorder d) :
    gaugeSign sgn F r x y k (fun _ => 1) f =
      sgn (F.angle x) (shiftEnd k (F.angle y)) r.potential f := by
  rw [gaugeSign, gaugePotential_one]
  simp only [Ring.inverse_one]
  rfl

/-- The map that carries the frame at the edge, at a time at which it is rotated with the speeds
`θ`, to the frame `f` rotated with the speeds `θ'`. -/
def endField (r : StripRep d X) (f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (t : ℝ) (θ θ' : Fin d → ℝ)
    (s : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  TR.endRotation θ (-s) * edgeFrame r f 0 (0, t) * TR.endRotation θ' s

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **At a time at which a representative is at a crossing** in a rotated frame the fields of the
edges are joined by one that carries `i` to the structure in the frame. -/
theorem endField_spec {z : X} {t : ℝ} (hinv : ∀ s ∈ Icc (0 : ℝ) 1,
      r.frame (s, t) * r.coframe (s, t) = 1 ∧ r.coframe (s, t) * r.frame (s, t) = 1)
    {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ θ' : Fin d → ℝ}
    (hmap : ∀ s ∈ Icc (0 : ℝ) 1, r.map (s, t) = z)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, t) = A * TR.endRotation θ s)
    {f g : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hθ' : ∀ v, g z v = f z (TR.endRotation θ' 1 v)) :
    endField r f t θ θ' 0 = edgeFrame r f 0 (0, t) ∧
      endField r f t θ θ' 1 = edgeFrame r g 1 (0, t) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        r.frame (s, t) * endField r f t θ θ' s =
          (f z).restrictScalars ℝ * TR.endRotation θ' s ∧
        frameStructure r (s, t) * endField r f t θ θ' s =
          endField r f t θ θ' s * Gauge.mulI d := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcancel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ P Q : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      r.frame (s, t) * P = r.frame (s, t) * Q → P = Q := fun s hs P Q h => by
    have h' := congrArg (r.coframe (s, t) * ·) h
    simpa only [← mul_assoc, (hinv s hs).2, one_mul] using h'
  have hrot : ∀ s, TR.endRotation θ s * TR.endRotation θ (-s) = 1 := fun s =>
    ContinuousLinearMap.ext fun v => by simpa using TR.endRotation_neg_apply θ (-s) v
  have hA : r.frame (0, t) = A := by
    rw [hf 0 h0]
    ext v k
    simp
  have hedge : ∀ c ∈ Icc (0 : ℝ) 1, ∀ f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ),
      r.frame (c, t) * edgeFrame r f c (0, t) = (f z).restrictScalars ℝ := fun c hc f => by
    show r.frame (c, t) * (r.coframe (c, t) * (f (r.map (c, t))).restrictScalars ℝ) = _
    rw [← mul_assoc, (hinv c hc).1, one_mul, hmap c hc]
  have key : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, t) * endField r f t θ θ' s =
      (f z).restrictScalars ℝ * TR.endRotation θ' s := fun s hs => by
    rw [endField, hf s hs, ← mul_assoc, ← mul_assoc, mul_assoc A, hrot, mul_one, ← hA, hedge 0 h0]
  refine ⟨hcancel 0 h0 _ _ ?_, hcancel 1 h1 _ _ ?_, fun s hs => ⟨key s hs, hcancel s hs _ _ ?_⟩⟩
  · rw [key 0 h0, hedge 0 h0]
    ext v k
    simp
  · rw [key 1 h1, hedge 1 h1]
    exact ContinuousLinearMap.ext fun v => (hθ' v).symm
  · rw [← mul_assoc (r.frame _) (endField r f t θ θ' s), key s hs]
    refine ContinuousLinearMap.ext fun v => ?_
    show r.frame (s, t) (frameStructure r (s, t) (endField r f t θ θ' s v)) =
      f z (TR.endRotation θ' s (Complex.I • v))
    rw [TR.endRotation_smul_I, map_smul]
    exact (DFunLike.congr_fun (hinv s hs).1 _).trans
      (congrArg (Complex.I • ·) (DFunLike.congr_fun (key s hs) v))

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The field at an end is smooth. -/
theorem contDiff_endField (f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (t : ℝ) (θ θ' : Fin d → ℝ) :
    ContDiff ℝ ∞ (endField r f t θ θ') :=
  (((TR.contDiff_endRotation θ).comp contDiff_neg).mul contDiff_const).mul
    (TR.contDiff_endRotation θ')

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- It is one where nothing changes. -/
theorem endField_eq_one {f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t : ℝ} (θ : Fin d → ℝ) (s : ℝ)
    (h : edgeFrame r f 0 (0, t) = 1) : endField r f t θ θ s = 1 := by
  rw [endField, h, mul_one]
  exact ContinuousLinearMap.ext fun v => by simpa using TR.endRotation_neg_apply θ s v

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where a representative has the same map and frame it has the same structure in the frame and
the same frames of the edges. -/
theorem frameStructure_eq_of_frame_eq {p p' : ℝ × ℝ} (hp : r.coframe p * r.frame p = 1)
    (hp' : r.frame p' * r.coframe p' = 1) (hm : r.map p = r.map p')
    (h : r.frame p = r.frame p') : frameStructure r p = frameStructure r p' ∧
      ∀ f : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ),
        edgeFrame r f p.1 (0, p.2) = edgeFrame r f p'.1 (0, p'.2) := by
  have hc : r.coframe p = r.coframe p' := left_inv_eq_right_inv hp (h ▸ hp')
  exact ⟨by simp only [frameStructure, hc, h], fun f => by simp only [edgeFrame, hc, hm]⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- In a complex linear frame the complex structure is `i`. -/
theorem lead_complexPath_eq {p : ℝ × ℝ} (hp : r.coframe p * r.frame p = 1)
    (hI : ∀ v, r.frame p (Complex.I • v) = Complex.I • r.frame p v) :
    lead r (complexPath d X) p = Gauge.mulI d := by
  have e : lead r (complexPath d X) p = r.coframe p * (Gauge.mulI d * r.frame p) := rfl
  have e' : Gauge.mulI d * r.frame p = r.frame p * Gauge.mulI d :=
    ContinuousLinearMap.ext fun v => (hI v).symm
  rw [e, e', ← mul_assoc, hp, one_mul]

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  {Ψ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Z}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The complex structure of the image read in the carried frame is the pulled back structure read
in the frame. -/
theorem frameStructure_pushRep {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : Intertwines Ψ J (complexPath d Z)) (r : StripRep d X) :
    frameStructure (pushRep Ψ r) = lead r J := by
  funext p
  refine ContinuousLinearMap.ext fun v => ?_
  have h : diffeoDeriv Ψ (r.map p) (J p.1 (r.map p) (r.frame p v)) =
    Complex.I • diffeoDeriv Ψ (r.map p) (r.frame p v) := hJ p.1 (r.map p) (r.frame p v)
  exact congrArg (r.coframe p) ((congrArg (diffeoDeriv Ψ.symm _) h.symm).trans
    (diffeoDeriv_symm_diffeoDeriv Ψ _ _))

/-- Where the carried representative stands still. -/
theorem IsFramedRep.frame_pushRep {k : ℤ} {R : ℝ} (hrF : IsFramedRep F r x y k R)
    (Ψ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Z) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      (t ≤ -R → (pushRep Ψ r).map (s, t) = Ψ x ∧ (pushRep Ψ r).frame (s, t) =
        diffeoDeriv Ψ x * (F.frameβ x).restrictScalars ℝ * TR.endRotation (F.angle x) s) ∧
      (R ≤ t → (pushRep Ψ r).map (s, t) = Ψ y ∧ (pushRep Ψ r).frame (s, t) =
        diffeoDeriv Ψ y * (F.frameβ y).restrictScalars ℝ *
          TR.endRotation (shiftEnd k (F.angle y)) s) := by
  intro s hs t
  have e : ∀ q f, r.map (s, t) = q → r.frame (s, t) = f →
      (pushRep Ψ r).map (s, t) = Ψ q ∧ (pushRep Ψ r).frame (s, t) = diffeoDeriv Ψ q * f := by
    rintro q f rfl rfl
    exact ⟨rfl, rfl⟩
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨h1, h2⟩ := hrF.left s hs t ht
    rw [mul_assoc]
    exact e _ _ h1 h2
  · obtain ⟨h1, h2⟩ := hrF.right s hs t ht
    rw [mul_assoc]
    exact e _ _ h1 h2

end Gauge

/-- Fields at an end whose frames and speeds depend continuously on a parameter. -/
theorem continuous_endField {Y : ℝ → Type*} [∀ a, TopologicalSpace (Y a)]
    {ρ : ∀ a, StripRep d (Y a)}
    {f : ∀ a, Y a → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t : ℝ} {θ : Fin d → ℝ} {θ' : ℝ → Fin d → ℝ}
    (hf : Continuous fun a => edgeFrame (ρ a) (f a) 0 (0, t)) (hθ' : Continuous θ') :
    Continuous fun q : ℝ × ℝ => endField (ρ q.1) (f q.1) t θ (θ' q.1) q.2 := by
  have hR : ∀ {g : ℝ × ℝ → Fin d → ℝ} {u : ℝ × ℝ → ℝ}, Continuous g → Continuous u →
      Continuous fun q => TR.endRotation (g q) (u q) := fun hg hu =>
    continuous_clm_apply.2 fun w => continuous_pi fun k => by
      simp only [TR.endRotation_apply]
      have := (continuous_apply k).comp hg
      simp only [Function.comp_def] at this
      fun_prop
  exact ((hR continuous_const continuous_snd.neg).mul (hf.comp continuous_fst)).mul
    (hR (hθ'.comp continuous_fst) continuous_snd)

end FarFloer.Signs
