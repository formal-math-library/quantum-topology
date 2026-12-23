/-
The constant triangle at the crossing of three lines of the plane, with a family of structures
that does not settle down along an edge.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.InstantonFloer.RelSignNegRow

/-!
# A rigid triangle in the plane

The lines at the angles `0`, `π/3` and `2π/3` meet at the origin, and a frame that turns between
them with constant speed near each corner makes the operator of the constant triangle a normal
form with the generic ends `-π/3`, `-π/3`, `-2π/3`; so it has framings, of both orientations.  A structure
changed on the edge `s = 1` by a map that kills real vectors gives the same operator on the
admitted unknowns, and if the changes do not settle down no family through it is continuous up
to the corners.

## Main results

* `FarFloer.ContactIndependence.TrianglePlane.exists_opposite_framings`: two framings over the
  constant triangle with opposite orientations.
* `FarFloer.ContactIndependence.TrianglePlane.not_hasUniformStructure`: the changed structure does
  not settle down in any frame.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Complex HeegaardFloer SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation (scalarMul scalarMul_apply scalarMul_inverse scalarMul_comp
  scalarL diagI IsGeneric tangentVectors_line frameInChart_eq_line convergesAtEnd_congr_tail)

noncomputable section

namespace FarFloer.ContactIndependence.TrianglePlane

/-- The linear form that vanishes on the line through the origin at the angle `θ`. -/
def lineForm (θ : ℝ) : (Fin 1 → ℂ) →L[ℝ] ℝ :=
  imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (exp (-(θ * I)))).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0))

/-- The line through the origin at the angle `θ`. -/
def lineAt (θ : ℝ) : Set (Fin 1 → ℂ) :=
  {w | lineForm θ w = 0}

/-- The class of the constant triangle at the origin between the lines at the angles `0`, `π/3`,
`2π/3`. -/
def planeClass :
    TriangleClass (lineAt 0) (lineAt (π / 3)) (lineAt (2 * (π / 3))) (0 : Fin 1 → ℂ) 0 0 :=
  Quot.mk _ ⟨ContinuousMap.const _ 0, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => (lineForm 0).map_zero, fun _ _ _ _ => (lineForm _).map_zero,
    fun _ _ _ _ => (lineForm _).map_zero⟩

/-- The structure `i`, changed at the boundary points of the times `0, 1, 2, …` of the edge
`s = 1` by the imaginary part. -/
def unsettledFamily : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) :=
  open Classical in
  fun z _ => if ∃ n : ℕ, z = stripPoint (1, n) then Gauge.mulI 1 + Gauge.imagPart 1
    else Gauge.mulI 1

/-- The angle of the frame on the edge `s = 0`, in units of `π/3`. -/
def sideAngle (t : ℝ) : ℝ :=
  2 - Real.smoothTransition (1 / 2 - 2 * t)

/-- The cut at the middle corner. -/
def cornerCut (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (2 - 16 * (p.1 ^ 2 + p.2 ^ 2))

/-- The angle of the frame along the constant triangle. -/
def turningAngle (p : ℝ × ℝ) : ℝ :=
  π / 3 *
    (cornerCut p * (2 - (cornerCoordinate p).1) + (1 - cornerCut p) * ((1 - p.1) * sideAngle p.2))

/-- The constant triangle with the turned frame and the potential `S`. -/
def planeRep (S : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : StripRep 1 (Fin 1 → ℂ) :=
  (fun _ => 0, fun p => scalarMul (exp (turningAngle p * I)),
    fun p => scalarMul (exp (turningAngle p * I))⁻¹, S)

theorem stripPoint_injOn : InjOn stripPoint HeegaardFloer.strip := by
  intro p hp q hq h
  have hne : ∀ r ∈ HeegaardFloer.strip, halfPlanePoint r + I ≠ 0 := fun r hr e => by
    have := congrArg im e
    simp at this
    linarith [Signs.halfPlanePoint_im_nonneg hr]
  change -I * (halfPlanePoint p - I) / (halfPlanePoint p + I) =
    -I * (halfPlanePoint q - I) / (halfPlanePoint q + I) at h
  rw [div_eq_div_iff (hne p hp) (hne q hq)] at h
  have e : halfPlanePoint p = halfPlanePoint q := by
    linear_combination h / 2 + (halfPlanePoint p - halfPlanePoint q) * I_mul_I
  rw [← equivRealProd_log_halfPlanePoint hp.1, ← equivRealProd_log_halfPlanePoint hq.1, e]

theorem unsettledFamily_apply (z : ℂ) (x : Fin 1 → ℂ) :
    ((∃ n : ℕ, z = stripPoint (1, n)) →
      (unsettledFamily z x : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) =
        Gauge.mulI 1 + Gauge.imagPart 1) ∧
    ((¬ ∃ n : ℕ, z = stripPoint (1, n)) →
      (unsettledFamily z x : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) = Gauge.mulI 1) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩

theorem one_mem_triangleStrip (t : ℝ) : ((1, t) : ℝ × ℝ) ∈ triangleStrip :=
  ⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, fun h => by simp at h⟩

theorem cornerCut_eq_zero {p : ℝ × ℝ} (hp : (3 / 8 : ℝ) ≤ |p.1| ∨ (3 / 8 : ℝ) ≤ |p.2|) :
    cornerCut p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rcases hp with hp | hp <;> nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg p.1, sq_nonneg p.2])

theorem cornerCut_eq_one {p : ℝ × ℝ} (h1 : |p.1| ≤ 1 / 8) (h2 : |p.2| ≤ 1 / 8) :
    cornerCut p = 1 :=
  Real.smoothTransition.one_of_one_le (by
    nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2])

theorem turningAngle_one (t : ℝ) : turningAngle (1, t) = 0 := by
  simp [turningAngle, cornerCut_eq_zero (p := (1, t)) (Or.inl (by norm_num))]

theorem turningAngle_zero {t : ℝ} :
    (t < 0 → turningAngle (0, t) = π / 3) ∧ (0 < t → turningAngle (0, t) = 2 * (π / 3)) := by
  have hz : halfPlanePoint (0, t) = ((Real.exp (-(Real.pi * t)) : ℝ) : ℂ) := by
    rw [halfPlanePoint_re_im]; simp
  have key : ∀ θ : ℝ, (cornerCoordinate (0, t)).1 = 2 - θ →
      ((1 / 4 : ℝ) ≤ |t| → sideAngle t = θ) → turningAngle (0, t) = π / 3 * θ := by
    intro θ hc hs
    rcases le_or_gt (1 / 4 : ℝ) |t| with h | h
    · simp [turningAngle, hc, hs h]
      ring
    · rw [turningAngle, show cornerCut (0, t) = 1 from Real.smoothTransition.one_of_one_le (by
        nlinarith [sq_abs t, abs_nonneg t]), hc]
      ring
  constructor
  · intro ht
    refine (key 1 ?_ fun h => ?_).trans (mul_one _)
    · have hw : 1 < Real.exp (-(Real.pi * t)) := Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos])
      rw [cornerCoordinate, Signs.fst_equivRealProd_log, hz, ← ofReal_one, ← ofReal_add,
        ← ofReal_sub, ← ofReal_div, arg_ofReal_of_neg
          (div_neg_of_pos_of_neg (by linarith) (by linarith))]
      field_simp
      norm_num
    · rw [abs_of_neg ht] at h
      rw [sideAngle, Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num
  · intro ht
    refine (key 2 ?_ fun h => ?_).trans (mul_comm _ _)
    · have hw : Real.exp (-(Real.pi * t)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
      have hw0 := Real.exp_pos (-(Real.pi * t))
      rw [cornerCoordinate, Signs.fst_equivRealProd_log, hz, ← ofReal_one, ← ofReal_add,
        ← ofReal_sub, ← ofReal_div, arg_ofReal_of_nonneg
          (div_nonneg (by linarith) (by linarith))]
      simp
    · rw [abs_of_pos ht] at h
      rw [sideAngle, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem turningAngle_end {p : ℝ × ℝ} :
    (p.2 ≤ -1 → turningAngle p = π / 3 * (1 - p.1)) ∧
      (1 ≤ p.2 → turningAngle p = 2 * (π / 3) * (1 - p.1)) := by
  constructor <;> intro h <;>
    rw [turningAngle, cornerCut_eq_zero (Or.inr (le_abs.2 (by
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)))), sideAngle]
  · rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 1 / 2 - 2 * p.2 by linarith)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos (show 1 / 2 - 2 * p.2 ≤ (0 : ℝ) by linarith)]
    ring

theorem contDiffOn_turningAngle : ContDiffOn ℝ ∞ turningAngle triangleStrip := by
  have hχ : ContDiff ℝ ∞ cornerCut := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))
  have hside : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - cornerCut p) * ((1 - p.1) * sideAngle p.2) :=
    (contDiff_const.sub hχ).mul ((contDiff_const.sub contDiff_fst).mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul contDiff_snd)))))
  intro p hp
  refine contDiffWithinAt_const.mul (ContDiffWithinAt.add ?_ hside.contDiffWithinAt)
  rcases lt_or_ge p.1 (1 / 2) with hs | hs
  · exact ((hχ.contDiffOn.mul (contDiffOn_const.sub
      (contDiff_fst.comp_contDiffOn Signs.contDiffOn_cornerCoordinate))) p ⟨hp, hs⟩
      ).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ ((isOpen_Iio.preimage continuous_fst).mem_nhds hs))
  · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds
        (show p ∈ Prod.fst ⁻¹' Ioi (3 / 8 : ℝ) from show (3 / 8 : ℝ) < p.1 by linarith))] with q hq
      simp [cornerCut_eq_zero (Or.inl ((le_of_lt (show (3 / 8 : ℝ) < q.1 from hq)).trans
        (le_abs_self _)))]
    · simp [cornerCut_eq_zero
        (Or.inl ((show (3 / 8 : ℝ) ≤ p.1 by linarith).trans (le_abs_self _)))]

theorem image_realVectors (θ : ℝ) :
    scalarMul (exp (θ * I)) '' realVectors 1 = tangentVectors (lineAt θ) (0 : Fin 1 → ℂ) := by
  rw [lineAt, tangentVectors_line _ (lineForm θ).map_zero]
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    show lineForm θ _ = 0
    simp [lineForm, ← mul_assoc, ← exp_add, show (v 0).im = 0 from hv 0]
  · intro hw
    refine ⟨exp (-(θ * I)) • w, fun k => ?_, ?_⟩
    · rw [Subsingleton.elim k 0]
      exact hw
    · rw [scalarMul_apply, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]

theorem diagI_const (e : ℝ) : diagI (fun _ : Fin 1 => e) = scalarMul ((e : ℂ) * I) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp [diagI]

/-- A representative that stands at `z` with a frame turning with the speed `e` beyond some time
has an end there. -/
theorem hasEnd_of_tail {q : StripRep 1 (Fin 1 → ℂ)} {z : Fin 1 → ℂ} {σ : ℤˣ} {R c e : ℝ}
    (hm : ∀ p ∈ HeegaardFloer.strip, R < ((σ : ℤ) : ℝ) * p.2 → q.map p = z)
    (hf : ∀ p ∈ HeegaardFloer.strip, R < ((σ : ℤ) : ℝ) * p.2 →
      q.frame p = scalarMul (exp ((c + e * p.1 : ℝ) * I)))
    (hB : ∀ p ∈ HeegaardFloer.strip, R < ((σ : ℤ) : ℝ) * p.2 →
      q.potential p = diagI fun _ => e) : q.HasEnd z σ := by
  set g : ℝ → ℂ := fun s => exp ((c + e * s : ℝ) * I) with hg
  have hne : ∀ s, g s ≠ 0 := fun s => exp_ne_zero _
  have hself : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (l : ℝ → F),
      ConvergesAtEnd (fun p : ℝ × ℝ => l p.1) l σ := fun l n =>
    ⟨1, one_pos, 0, 0, fun p _ _ => by simp [iteratedFDerivWithin_fun_zero]⟩
  have hgd : ∀ s, HasDerivAt g (g s * (e * I)) s := fun s => by
    have h := ((((hasDerivAt_id s).const_mul e).const_add c).ofReal_comp.mul_const I).cexp
    simpa [hg] using h
  refine ⟨fun s => scalarMul (g s), fun s => scalarMul (g s)⁻¹,
    fun s _ => scalarMul_inverse (hne s), ?_, ⟨0, fun p _ _ => by simp [chartAt_self_eq]⟩,
    ?_, ?_, ?_⟩
  · exact scalarL.contDiff.comp_contDiffOn (((ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))).mul contDiff_const).cexp.contDiffOn)
  · refine convergesAtEnd_congr_tail (hself fun _ => extChartAt 𝓘(ℝ, Fin 1 → ℂ) z z) (R₀ := R)
      fun p hp hR => ?_
    rw [hm p hp hR]
  · rw [frameInChart_eq_line]
    exact convergesAtEnd_congr_tail (hself fun s => scalarMul (g s)) (R₀ := R) hf
  · refine convergesAtEnd_congr_tail (hself fun s => (scalarMul (g s)⁻¹).comp
      (derivWithin (fun s => scalarMul (g s)) (Icc 0 1) s)) (R₀ := R) fun p hp hR => ?_
    have hd : HasDerivAt (fun s => scalarMul (g s)) (scalarMul (g p.1 * (e * I))) p.1 :=
      (scalarL.hasFDerivAt.comp_hasDerivAt p.1 (hgd p.1) :)
    rw [hB p hp hR, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one p.1 hp.1),
      diagI_const, scalarMul_comp, inv_mul_cancel_left₀ (hne _)]

theorem frameStructure_planeRep (S : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) :
    ((∀ n : ℕ, p ≠ (1, (n : ℝ))) →
      frameStructure (planeRep S) unsettledFamily p = Gauge.mulI 1) ∧
    ∀ n : ℕ, p = (1, (n : ℝ)) →
      frameStructure (planeRep S) unsettledFamily p = Gauge.mulI 1 + Gauge.imagPart 1 := by
  refine ⟨fun h => ?_, fun n h => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    show scalarMul (exp (turningAngle p * I))⁻¹
      ((unsettledFamily (stripPoint p) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
        (scalarMul (exp (turningAngle p * I)) v)) = _
    rw [(unsettledFamily_apply _ 0).2 fun ⟨n, hn⟩ =>
      h n (stripPoint_injOn hp (one_mem_triangleStrip n).1 hn)]
    show (exp (turningAngle p * I))⁻¹ • I • exp (turningAngle p * I) • v = I • v
    rw [smul_comm _ I, smul_smul (_⁻¹), inv_mul_cancel₀ (exp_ne_zero _), one_smul]
  · subst h
    refine ContinuousLinearMap.ext fun v => ?_
    show scalarMul (exp (turningAngle ((1 : ℝ), (n : ℝ)) * I))⁻¹
      ((unsettledFamily (stripPoint ((1 : ℝ), (n : ℝ))) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
        (scalarMul (exp (turningAngle (1, n) * I)) v)) = _
    rw [(unsettledFamily_apply _ 0).1 ⟨n, rfl⟩, turningAngle_one]
    simp [scalarMul_apply]
    exact one_smul ℂ _

theorem imagPart_fderivWithin_edge {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : ξ ∈ triangleSections 1) (t : ℝ) :
    Gauge.imagPart 1 (fderivWithin ℝ ξ HeegaardFloer.strip (1, t) (0, 1)) = 0 := by
  have hn : triangleStrip ∈ 𝓝[HeegaardFloer.strip] ((1 : ℝ), t) :=
    inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds (one_mem_triangleStrip t).2)
  have hd : DifferentiableWithinAt ℝ ξ HeegaardFloer.strip (1, t) :=
    ((hξ.1.2.1.differentiableOn (by simp)) _ (one_mem_triangleStrip t)).mono_of_mem_nhdsWithin hn
  have hc : HasDerivWithinAt (fun τ : ℝ => ((1 : ℝ), τ)) (0, 1) univ t :=
    ((hasDerivAt_const t (1 : ℝ)).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have h := ((imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ)
    0)).hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasFDerivWithinAt).comp_hasDerivWithinAt t hc
      (fun τ _ => (one_mem_triangleStrip τ).1)
  replace h := h.congr (f₁ := fun _ => (0 : ℝ)) (fun τ _ => ((hξ.2 τ).2 0).symm)
    ((hξ.2 t).2 0).symm
  have h0 := (hasDerivWithinAt_univ.1 h).unique (hasDerivAt_const t 0)
  refine funext fun k => ?_
  rw [Subsingleton.elim k 0, Gauge.imagPart_apply]
  simpa using h0

theorem isGeneric_first : IsGeneric (d := 1) fun _ => -(π / 3) := fun _ n h => by
  have h' : ((3 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
    push_cast; nlinarith [Real.pi_pos, mul_left_cancel₀ Real.pi_ne_zero
      (show π * (-(1 / 3)) = π * (n : ℝ) by linarith)]
  have := Int.cast_inj.1 h'
  omega

theorem isGeneric_last : IsGeneric (d := 1) fun _ => -(2 * (π / 3)) := fun _ n h => by
  have h' : ((3 * n : ℤ) : ℝ) = ((-2 : ℤ) : ℝ) := by
    push_cast; nlinarith [Real.pi_pos, mul_left_cancel₀ Real.pi_ne_zero
      (show π * (-(2 / 3)) = π * (n : ℝ) by linarith)]
  have := Int.cast_inj.1 h'
  omega

/-- On the admitted unknowns the operator is the normal form. -/
theorem triangleOperator_planeRep (S : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
    {ξ : ℝ × ℝ → Fin 1 → ℂ} (hξ : ξ ∈ triangleSections 1) :
    triangleOperator (planeRep S) unsettledFamily ξ = Signs.triangleModelOperator S ξ := by
  funext p
  by_cases hp : p ∈ triangleStrip
  · simp only [triangleOperator, Signs.triangleModelOperator, if_pos hp]
    show triangleWeight p • (_ + frameStructure (planeRep S) unsettledFamily p _ + S p _) = _
    by_cases hb : ∃ n : ℕ, p = (1, (n : ℝ))
    · obtain ⟨n, rfl⟩ := hb
      rw [(frameStructure_planeRep S hp.1).2 n rfl, add_apply, imagPart_fderivWithin_edge hξ,
        add_zero]
    · rw [(frameStructure_planeRep S hp.1).1 fun n hn => hb ⟨n, hn⟩]
  · simp [triangleOperator, Signs.triangleModelOperator, if_neg hp]

/-- With a static potential of the speeds of the frame the representative lies over the constant
triangle, for any family that is `i` near the middle corner in that frame. -/
theorem isOverTriangle_planeRep {K : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)} {S : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} {R : ℝ}
    (hS : Signs.IsTrianglePotential (fun _ => -(π / 3)) (fun _ => -(π / 3))
      (fun _ => -(2 * (π / 3))) S)
    (hR1 : 1 ≤ R) (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      (t ≤ -R → S (s, t) = diagI fun _ => -(π / 3)) ∧
      (R ≤ t → S (s, t) = diagI fun _ => -(2 * (π / 3))) ∧
      (t ≤ -R → Signs.cornerPotential S (s, t) = diagI fun _ => -(π / 3)))
    (hK : ∀ q ∈ HeegaardFloer.strip, q.2 < 0 →
      frameStructure (planeRep S) K (cornerPoint q) = Gauge.mulI 1) :
    IsOverTriangle (planeRep S) K planeClass := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨⟨_, _, rfl, fun p _ => ?_⟩, fun p _ => scalarMul_inverse (exp_ne_zero _), ?_,
    hS.contDiffOn, fun t => ⟨?_, fun ht => ?_, fun ht => ?_⟩,
    hasEnd_of_tail (R := R) (c := π / 3) (e := -(π / 3)) (fun _ _ _ => rfl) (fun p _ hp => ?_)
      (fun p hps hp => ?_),
    hasEnd_of_tail (R := R) (c := 2 * (π / 3)) (e := -(2 * (π / 3))) (fun _ _ _ => rfl)
      (fun p _ hp => ?_) (fun p hps hp => ?_),
    hasEnd_of_tail (R := max R R₀) (c := 2 * (π / 3)) (e := -(π / 3)) (fun _ _ _ => rfl)
      (fun q hs hq => ?_)
      (fun q hs hq => ?_)⟩
  · simp [planeRep, StripRep.map, diskExtension]
  · intro b hb
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_const, ?_⟩
    simp only [trivializationAt_model_space_apply]
    refine contMDiffWithinAt_iff_contDiffWithinAt.2 (ContDiffWithinAt.smul ?_ contDiffWithinAt_snd)
    exact (((ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_turningAngle.comp contDiffOn_fst
      fun a ha => ha.1)).mul contDiffOn_const).cexp) b hb
  · show scalarMul (exp (turningAngle (1, t) * I)) '' _ = _
    rw [turningAngle_one]; exact image_realVectors 0
  · show scalarMul (exp (turningAngle (0, t) * I)) '' _ = _
    rw [turningAngle_zero.1 ht]; exact image_realVectors _
  · show scalarMul (exp (turningAngle (0, t) * I)) '' _ = _
    rw [turningAngle_zero.2 ht]; exact image_realVectors _
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hp
    show scalarMul (exp (turningAngle p * I)) = _
    rw [turningAngle_end.1 (by linarith)]
    congr 4; ring
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hp
    exact (hR p.1 hps.1 p.2).1 (by linarith)
  · simp only [Units.val_one, Int.cast_one] at hp
    show scalarMul (exp (turningAngle p * I)) = _
    rw [turningAngle_end.2 (by linarith)]
    congr 4; ring
  · simp only [Units.val_one, Int.cast_one] at hp
    exact (hR p.1 hps.1 p.2).2.1 (by linarith)
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    have hn := hR₀ q (by linarith [le_max_right R R₀])
    show scalarMul (exp (turningAngle (cornerPoint q) * I)) = _
    rw [turningAngle, cornerCut_eq_one ((norm_fst_le _).trans hn.le) ((norm_snd_le _).trans hn.le),
      cornerCoordinate_cornerPoint (by linarith [le_max_left R R₀]) hs.1]
    congr 4; ring
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    have hq0 : q.2 < 0 := by linarith [le_max_left R R₀]
    show (scaleBy _ (frameStructure (planeRep S) K (cornerPoint q))).comp
      (S (cornerPoint q)) = _
    rw [hK q hs hq0]
    exact (hR q.1 hs.1 q.2).2.2 (by linarith [le_max_left R R₀])

/-- A framing stays one with an unknown and an equation more. -/
theorem isFraming_pad {r : StripRep 1 (Fin 1 → ℂ)}
    {K : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)} {b : StripBorder 1}
    (hb : b.IsFraming (triangleOperator r K) (triangleSections 1) (triangleTargets 1)
      (triangleForms 1)) :
    Border.IsFraming (⟨b.m + 1, b.n + 1, b.padψ _, b.padQ _, b.padM _ _⟩ : StripBorder 1)
      (triangleOperator r K) (triangleSections 1) (triangleTargets 1) (triangleForms 1) := by
  refine ⟨fun j => hb.padψ_mem (Signs.triangleTargetSubmodule 1).zero_mem _ j, fun i => ?_,
    fun u hu v hv => ?_, fun c u hu => ?_, fun f hf y => hb.existsUnique_pad 1 hf y⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [show (fun u => Border.Q
          (⟨b.m + 1, b.n + 1, b.padψ _, b.padQ _, b.padM _ _⟩ : StripBorder 1) u
          (Fin.castAdd 1 i)) = fun u => b.Q u i from
        funext fun u => Border.padQ_castAdd b 1 u i]
      exact hb.2.1 i
    · exact ⟨(1, 0), 0, ⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, fun h => by simp at h⟩,
        funext fun u => Border.padQ_natAdd b 1 u i⟩
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [Border.Q, Border.padQ_castAdd] using congrFun (hb.2.2.1 u hu v hv) i
    · simp [Border.Q, Border.padQ_natAdd]
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [Border.Q, Border.padQ_castAdd] using congrFun (hb.2.2.2.1 c u hu) i
    · simp [Border.Q, Border.padQ_natAdd]

/-- Over the constant triangle there are framings of both orientations. -/
theorem exists_opposite_framings :
    ∃ (r : StripRep 1 (Fin 1 → ℂ)) (f g : StripBorder 1),
      IsOverTriangle r unsettledFamily planeClass ∧
      f.IsFraming (triangleOperator r unsettledFamily) (triangleSections 1) (triangleTargets 1)
        (triangleForms 1) ∧
      g.IsFraming (triangleOperator r unsettledFamily) (triangleSections 1) (triangleTargets 1)
        (triangleForms 1) ∧
      relSign (triangleOperator r unsettledFamily) (triangleSections 1) (triangleTargets 1)
        (triangleForms 1) f g = -1 := by
  obtain ⟨R, S, hS, hR⟩ := Signs.exists_static_trianglePotential (d := 1) (fun _ => -(π / 3))
    (fun _ => -(π / 3)) (fun _ => -(2 * (π / 3)))
  obtain ⟨b, hb⟩ := Signs.exists_isTriangleFraming isGeneric_first isGeneric_first
    isGeneric_last hS
  have hb' := (Orientation.isFraming_congr (fun u hu => triangleOperator_planeRep S hu) b).2 hb
  have h0 : (0 : ℝ × ℝ → Fin 1 → ℂ) ∈ triangleSections 1 :=
    (Signs.triangleSectionSubmodule 1).zero_mem
  have hT : (0 : ℝ × ℝ → Fin 1 → ℂ) ∈ triangleTargets 1 :=
    (Signs.triangleTargetSubmodule 1).zero_mem
  have hQ : ∀ q ∈ triangleForms 1, (fun u => -q u) ∈ triangleForms 1 := by
    rintro _ ⟨p, ℓ, hp, rfl⟩
    exact ⟨p, -ℓ, hp, rfl⟩
  set b₁ : StripBorder 1 := ⟨b.m + 1, b.n + 1, b.padψ _, b.padQ _, b.padM _ _⟩
  have hb₁ : b₁.IsFraming (triangleOperator (planeRep S) unsettledFamily) (triangleSections 1)
      (triangleTargets 1) (triangleForms 1) := isFraming_pad hb'
  exact ⟨planeRep S, b₁.negRow (Fin.last b.n), b₁, isOverTriangle_planeRep hS hR.1
    (fun s hs t => ⟨(hR.2 s t).1, (hR.2 s t).2.1, (hR.2 s t).2.2 hs⟩) fun q hs hq => by
      obtain ⟨hm, hlt⟩ := Signs.cornerPoint_mem hs hq
      exact (frameStructure_planeRep S hm.1).1 fun n hn => by rw [hn] at hlt; norm_num at hlt,
    hb₁.negRow hQ _, hb₁, relSign_negRow hb₁ hQ h0 hT (funext fun p => by
      simp [triangleOperator, fderivWithin_zero]) _⟩

/-- In no frame over the constant triangle does the changed structure settle down, so no family
through it is continuous up to the corners. -/
theorem not_hasUniformStructure {r : ℝ → StripRep 1 (Fin 1 → ℂ)}
    {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)} (hK : K 0 = unsettledFamily)
    (hr : IsOverTriangle (r 0) (K 0) planeClass) : ¬ HasUniformStructure r K id 1 := by
  intro hu
  obtain ⟨-, hinv, -, -, -, -, ⟨l, l', hll, -, -, -, hfr, -⟩, -⟩ := hr
  rw [frameInChart_eq_line] at hfr
  set A : ℕ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun n => frameStructure (r 0) (K 0) (1, (n : ℝ) / 2)
  obtain ⟨L, hL⟩ : ∃ L, Tendsto A atTop (𝓝 L) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨R, hR⟩ := hu ε hε
    refine ⟨⌈2 * R⌉₊, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    refine hR 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) _ _ ?_ ?_
    · have : 2 * R ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
      simp; linarith
    · have : 2 * R ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      simp; linarith
  have hF : Tendsto (fun t : ℝ => (r 0).frame (1, t)) atTop (𝓝 (l 1)) := by
    obtain ⟨δ, hδ, C, R, hC⟩ := hfr 0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.2 hδ)).2
        tendsto_abs_atTop_atTop)).const_mul C |>.congr' (Eventually.of_forall fun _ => rfl) |>.trans
        (by rw [mul_zero]))
    filter_upwards [eventually_ge_atTop R] with t ht
    simpa [norm_iteratedFDerivWithin_zero] using
      hC (1, t) (one_mem_triangleStrip t).1 (by simpa using ht)
  have key : ∀ (k : ℕ → ℕ) (B : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)), Tendsto k atTop atTop →
      (∀ n x, unsettledFamily (stripPoint (1, (k n : ℝ) / 2)) x = B) →
        ∀ w, B (l 1 w) = l 1 (L w) := by
    intro k B hk hB w
    have hev : ∀ {f : ℕ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} {g : ℕ → Fin 1 → ℂ} {a b},
        Tendsto f atTop (𝓝 a) → Tendsto g atTop (𝓝 b) →
          Tendsto (fun n => f n (g n)) atTop (𝓝 (a b)) := fun hf hg =>
      (isBoundedBilinearMap_apply.continuous.tendsto _).comp (hf.prodMk_nhds hg)
    have hf := hF.comp ((tendsto_natCast_atTop_atTop.comp hk).atTop_div_const (two_pos (α := ℝ)))
    refine tendsto_nhds_unique (hev tendsto_const_nhds (hev hf (tendsto_const_nhds (x := w))))
      ((hev hf (hev (hL.comp hk) (tendsto_const_nhds (x := w)))).congr fun n => ?_)
    show (r 0).frame _ ((r 0).coframe _ ((K 0 (stripPoint ((1 : ℝ), (k n : ℝ) / 2))
      ((r 0).map (1, (k n : ℝ) / 2)) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
        ((r 0).frame _ w))) = B ((r 0).frame (1, (k n : ℝ) / 2) w)
    rw [hK, hB n]
    exact DFunLike.congr_fun (hinv _ (one_mem_triangleStrip ((k n : ℝ) / 2))).1 _
  have he := key (fun n => 2 * n) (Gauge.mulI 1 + Gauge.imagPart 1)
    (tendsto_id.const_mul_atTop' two_pos) fun n x =>
      (unsettledFamily_apply _ x).1 ⟨n, by push_cast; congr 2; ring⟩
  have ho := key (fun n => 2 * n + 1) (Gauge.mulI 1)
    (tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id) fun n x => (unsettledFamily_apply _ x).2 ?_
  · have h := (he (l' 1 fun _ => I)).trans (ho (l' 1 fun _ => I)).symm
    rw [show l 1 (l' 1 fun _ => I) = fun _ => I from
      DFunLike.congr_fun (hll 1 (right_mem_Icc.2 zero_le_one)).1 _] at h
    simpa using congrFun h 0
  · rintro ⟨m, hm⟩
    have := congrArg Prod.snd
      (stripPoint_injOn (one_mem_triangleStrip _).1 (one_mem_triangleStrip _).1 hm)
    push_cast at this
    have h2 : (2 * n + 1 : ℕ) = 2 * m := by exact_mod_cast (by push_cast; linarith : ((2*n+1 : ℕ) : ℝ) = ((2*m : ℕ) : ℝ))
    omega

end FarFloer.ContactIndependence.TrianglePlane

end
