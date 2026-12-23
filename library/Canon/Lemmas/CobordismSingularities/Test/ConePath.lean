import Canon.CobordismProgram.FreeBoundary
import Canon.Lemmas.CobordismProgram.Retract.Cells

/-!
# The straight path from the cone to the half-interval

A curve cell over the intervals of the half-interval is a curve in the plane of the first
coordinate `r` of `ℝ^∞` and the first time, times the other times: with `h = t₀ - 1/2` it is given
by `r = A (T s) (r + h)` for a family `A` of functions and the time `T` of the parameter, framed by
the other coordinate directions and a positive multiple of the velocity `(A', 1 - A')`.  For a
height `h` of a cone the family `(1 - τ) (σ - h σ) + τ σ / 2` joins the cone to the half-interval.

## Main definitions

* `CobordismSingularities.Test.curveGraph I w P c`: the graph of a curve cell.
* `CobordismSingularities.Test.conePathTuple`: the cells of the straight path of a height.

## Main results

* `CobordismSingularities.Test.conePathTuple_one`: the path ends at the half-interval.
* `CobordismSingularities.Test.π₀_mk_coneVertex`: the cone lies in the component of the
  half-interval.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord
open CobordismProgram CobordismProgram.Fold
open CobordismProgram.Retract (Profile)

namespace CobordismSingularities.Test

open scoped ContDiff Topology

noncomputable section

variable {n l l' : ℕ} {k : Fin (n + 1) → ℕ}

/-! ### Curve cells -/

/-- The frame at a point of slope `b`: the coordinate vectors of the times after the first and
the multiple by `c` of the velocity `(b, 1 - b)`. -/
def curveFrame (n : ℕ) (b c : ℝ) : Fin (n + 1) → (Fin 1 → ℝ) × (Fin (n + 1) → ℝ) :=
  Fin.lastCases (c • (fun _ => b, Pi.single 0 (1 - b))) fun i => (0, Pi.single i.succ 1)

/-- The combination of the frame with given coefficients. -/
theorem sum_curveFrame (b c : ℝ) (a : Fin (n + 1) → ℝ) :
    ∑ i, a i • curveFrame n b c i =
      (fun _ => a (Fin.last n) * c * b,
        Fin.cases (a (Fin.last n) * c * (1 - b)) fun j => a j.castSucc) := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · simp [curveFrame, Fin.sum_univ_castSucc, Prod.fst_sum, mul_assoc]
  · induction q using Fin.cases with
    | zero => simp [curveFrame, Fin.sum_univ_castSucc, Prod.snd_sum, Finset.sum_apply, mul_assoc,
        (Fin.succ_ne_zero _).symm]
    | succ j => simp [curveFrame, Fin.sum_univ_castSucc, Prod.snd_sum, Finset.sum_apply,
        Pi.single_apply, Fin.succ_ne_zero]

/-- The frame is independent for a multiple that is not zero. -/
theorem linearIndependent_curveFrame (b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℝ (curveFrame n b c) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [sum_curveFrame] at ha
  have h1 := congrFun (congrArg Prod.fst ha) 0
  have h2 := congrFun (congrArg Prod.snd ha) 0
  simp only [Fin.cases_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h1 h2
  have hl : a (Fin.last n) * c = 0 := by linear_combination h1 + h2
  refine Fin.lastCases ((mul_eq_zero.1 hl).resolve_right hc) fun j => ?_
  simpa using congrFun (congrArg Prod.snd ha) j.succ

variable (I : ∀ i, IntSimplex (k i) l) (w : Fin (l + 1) → ℝ) (P : Profile) (c : ℝ → ℝ)

/-- The manifold of a curve cell. -/
def curveSet : Set (Total 1 (n + 1) l) :=
  {x | x.2 ∈ boxFamily I ∧
    x.1 0 = P.toFun (ExtSimplex.stepTime w x.2.2) (x.1 0 + x.2.1 0 - 1 / 2)}

/-- The graph of a curve cell: over a point of the cell the combinations of its frame. -/
def curveGraph : Set (FrGraph n (n + 1) l) :=
  {z | z.1.1.1 = extendZero 1 (fun _ => z.1.1.1 0) ∧ z.1.1.2 ∈ boxFamily I ∧
    z.1.1.1 0 = P.toFun (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.1 0 + z.1.1.2.1 0 - 1 / 2) ∧
    z.1.2 = extendZeroProd 1 (n + 1) (∑ i, frameCoord z i •
      curveFrame n
        (P.slope (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.1 0 + z.1.1.2.1 0 - 1 / 2))
        (c (ExtSimplex.stepTime w z.1.1.2.2)) i)}

/-- The conditions for a curve cell: it is bounded, it moves in the first time over the intervals
of the first direction, and it rises through the wall between them. -/
structure IsCurve : Prop where
  continuous_speed : Continuous c
  speed_pos : ∀ τ, 0 < c τ
  isBounded : ∃ R, ∀ x ∈ curveSet I w P, |x.1 0| ≤ R
  slope_ne_one : ∀ j, ∀ x ∈ curveSet I w P, (I 0).a j x.2.2 ≤ x.2.1 0 →
    x.2.1 0 ≤ (I 0).b j x.2.2 →
      P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0 + x.2.1 0 - 1 / 2) ≠ 1
  wall : ∀ x ∈ curveSet I w P, x.1 0 = 0 →
    0 < P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0 + x.2.1 0 - 1 / 2) ∧
      ∀ j, (I 0).a j x.2.2 ≤ x.2.1 0 → ¬ x.2.1 0 ≤ (I 0).b j x.2.2

/-- The value of the family over the ambient space. -/
def curveValue (e : Ambient 1 (n + 1) l) : ℝ :=
  P.toFun (Real.smoothTransition (∑ i, e.2.2 i * w i)) (e.1 0 + e.2.1 0 - 1 / 2)

/-- The two equations of a curve cell. -/
def curveEquation (e : Ambient 1 (n + 1) l) : Fin 2 → ℝ :=
  ![e.1 0 - curveValue w P e, (∑ i, e.2.2 i) - 1]

/-- The value is smooth. -/
theorem contDiff_curveValue : ContDiff ℝ ∞ (curveValue (n := n) w P) :=
  P.contDiff.comp ((Real.smoothTransition.contDiff.comp (by fun_prop)).prodMk (by fun_prop))

/-- The equations are smooth. -/
theorem contDiff_curveEquation : ContDiff ℝ ∞ (curveEquation (n := n) w P) := by
  have := contDiff_curveValue (n := n) w P
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun e : Ambient 1 (n + 1) l => e.1 0 - curveValue w P e
    fun_prop
  · show ContDiff ℝ ∞ fun e : Ambient 1 (n + 1) l => (∑ i, e.2.2 i) - 1
    fun_prop

/-- The derivative of the value along the vertical directions. -/
theorem fderiv_curveValue_vertical (x : Total 1 (n + 1) l) (u : Fin 1 → ℝ)
    (t : Fin (n + 1) → ℝ) :
    fderiv ℝ (curveValue w P) x.toAmbient (u, t, 0) =
      P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0 + x.2.1 0 - 1 / 2) * (u 0 + t 0) := by
  refine fderiv_apply_eq_of_hasDerivAt_line
    ((contDiff_curveValue w P).differentiable (by simp) _) ?_
  have hy : HasDerivAt (fun s : ℝ => x.1 0 + x.2.1 0 - 1 / 2 + s * (u 0 + t 0)) (u 0 + t 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u 0 + t 0)).const_add
      (x.1 0 + x.2.1 0 - 1 / 2)
  have h := (P.hasDerivAt (ExtSimplex.stepTime w x.2.2) (x.1 0 + x.2.1 0 - 1 / 2)).comp_of_eq 0
    hy (by simp)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp [curveValue, Total.toAmbient, ExtSimplex.stepTime, ExtSimplex.affine]
  ring_nf

/-- The derivative of the equations. -/
theorem fderiv_curveEquation (x : Total 1 (n + 1) l) (e : Ambient 1 (n + 1) l) :
    fderiv ℝ (curveEquation w P) x.toAmbient e =
      ![e.1 0 - (P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0 + x.2.1 0 - 1 / 2) *
        (e.1 0 + e.2.1 0) + fderiv ℝ (curveValue w P) x.toAmbient (0, 0, e.2.2)),
        ∑ i, e.2.2 i] := by
  have hd : DifferentiableAt ℝ (curveValue w P) x.toAmbient :=
    (contDiff_curveValue (n := n) w P).differentiable (by simp) _
  have hsplit : fderiv ℝ (curveValue w P) x.toAmbient e =
      P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0 + x.2.1 0 - 1 / 2) * (e.1 0 + e.2.1 0) +
        fderiv ℝ (curveValue w P) x.toAmbient (0, 0, e.2.2) := by
    rw [← fderiv_curveValue_vertical w P x e.1 e.2.1, ← map_add]
    congr 1
    simp
  rw [← hsplit]
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_curveEquation w P).differentiable (by simp) _) fun i => ?_
  have hline : HasDerivAt (fun s : ℝ => x.toAmbient + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.toAmbient
  have hv := (coordV 1 (n + 1) l 0).hasFDerivAt.comp_hasDerivAt 0 hline
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hs := (∑ i, coordS 1 (n + 1) l i).hasFDerivAt.comp_hasDerivAt 0 hline
  fin_cases i
  · refine (hv.sub hh).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [curveEquation]
  · simpa [curveEquation, Function.comp_def] using hs.sub_const 1

variable {I w P c}

/-- The derivative of the equations is onto. -/
theorem surjective_fderiv_curveEquation (x : Total 1 (n + 1) l) :
    Function.Surjective (fderiv ℝ (curveEquation w P) x.toAmbient) := by
  intro y
  let e : Fin (l + 1) → ℝ := Pi.single 0 (y 1)
  let a : ℝ := y 0 + fderiv ℝ (curveValue w P) x.toAmbient (0, 0, e)
  refine ⟨(fun _ => a, Pi.single 0 (-a), e), ?_⟩
  rw [fderiv_curveEquation]
  funext i
  fin_cases i <;> simp [e, a]

/-- The equations are a local equation of the cell. -/
theorem isLocalEquation_curveEquation {x : Total 1 (n + 1) l} (hx : x ∈ curveSet I w P) :
    IsLocalEquation (Total.toAmbient '' curveSet I w P) x.toAmbient (curveEquation w P) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 I
  refine ⟨contDiff_curveEquation w P, surjective_fderiv_curveEquation x,
    W, hWo, (hW x).2 hx.1, ?_⟩
  ext e
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine and_congr_left fun he => ⟨?_, fun h => ?_⟩
  · rintro ⟨y, ⟨-, hy⟩, rfl⟩
    funext i
    fin_cases i
    · simpa [curveEquation, curveValue, Total.toAmbient, sub_eq_zero, ExtSimplex.stepTime,
        ExtSimplex.affine] using hy
    · simpa [curveEquation, Total.toAmbient, sub_eq_zero] using y.2.2.2
  · have h0 : e.1 0 - curveValue w P e = 0 := congrFun h 0
    have h1 : (∑ i, e.2.2 i) - 1 = 0 := congrFun h 1
    exact ⟨(e.1, e.2.1, ⟨e.2.2, sub_eq_zero.1 h1⟩),
      ⟨(hW _).1 he, sub_eq_zero.1 h0⟩, rfl⟩

/-- The vertical vectors of a cell. -/
theorem mem_verticalSpace_curveSet {x : Total 1 (n + 1) l} (hx : x ∈ curveSet I w P)
    (u : (Fin 1 → ℝ) × (Fin (n + 1) → ℝ)) :
    u ∈ verticalSpace (curveSet I w P) x ↔
      u.1 0 = P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0 + x.2.1 0 - 1 / 2) *
        (u.1 0 + u.2 0) := by
  change (u.1, u.2, (0 : Fin (l + 1) → ℝ)) ∈
    tangentSpace (Total.toAmbient '' curveSet I w P) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_curveEquation hx) ⟨x, hx, rfl⟩, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_curveEquation]
  have h0 : ((0, 0, 0) : Ambient 1 (n + 1) l) = 0 := rfl
  simp [sub_eq_zero, h0, funext_iff, Fin.forall_fin_two]

/-- The vectors of the frame are vertical. -/
theorem curveFrame_mem {x : Total 1 (n + 1) l} (hx : x ∈ curveSet I w P) (v : ℝ)
    (i : Fin (n + 1)) :
    curveFrame n (P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0 + x.2.1 0 - 1 / 2)) v i ∈
      verticalSpace (curveSet I w P) x := by
  rw [mem_verticalSpace_curveSet hx]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [curveFrame, Fin.lastCases_last, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul]
    ring
  · simp [curveFrame, (Fin.succ_ne_zero j).symm]

/-- The cell is closed over the box. -/
theorem mem_curveSet_of_mem_closure {x : Total 1 (n + 1) l}
    (hx : x ∈ closure (curveSet I w P)) (hbox : x.2 ∈ boxFamily I) : x ∈ curveSet I w P :=
  have hc : IsClosed {y : Total 1 (n + 1) l | y.1 0 = curveValue w P y.toAmbient} :=
    isClosed_eq (by fun_prop) ((contDiff_curveValue w P).continuous.comp (by
      unfold Total.toAmbient
      fun_prop))
  ⟨hbox, hc.closure_subset_iff.2 (fun _ hy => hy.2) hx⟩

/-- The cell is bounded. -/
theorem isBounded_fst_curveSet (h : IsCurve I w P c) :
    Bornology.IsBounded (Prod.fst '' curveSet I w P) := by
  obtain ⟨R, hR⟩ := h.isBounded
  refine isBounded_iff_forall_norm_le.2 ⟨max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_right R 0)).2 fun i => ?_
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  exact (hR x hx).trans (le_max_left R 0)

/-- A curve cell as a simplex of embedded bordisms. -/
def curveSimplex (h : IsCurve I w P c) : PBordSimplex 1 (n + 1) (n + 1) k l where
  I := I
  M := curveSet I w P
  subset_box _ hx := hx.1
  isBounded := isBounded_fst_curveSet h
  isClosed _ hx hbox := mem_curveSet_of_mem_closure hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (isBounded_fst_curveSet h)
      (fun _ hx hbox => mem_curveSet_of_mem_closure hx hbox) hK hKc
  submersion x hx := by
    have hF := isLocalEquation_curveEquation hx
    refine ⟨⟨x, hx, rfl⟩, 2, curveEquation w P, by rw [finrank_ambient]; omega, hF,
      fun e he => hF.simplexProj_mem hx he, fun v hv => ?_⟩
    let d : ℝ := fderiv ℝ (curveValue w P) x.toAmbient (0, 0, v)
    refine ⟨(fun _ => d, Pi.single 0 (-d), v), ?_, rfl⟩
    rw [fderiv_curveEquation]
    funext i
    fin_cases i
    · simp [d]
    · simpa using (mem_simplexDirection _).1 hv
  cut_submersive i j x hx h₁ h₂ := by
    have hF := isLocalEquation_curveEquation hx
    refine ⟨⟨x, hx, rfl⟩, 2, curveEquation w P, by rw [finrank_ambient]; omega, hF,
      fun e he => hF.cutProj_mem hx i he, fun v hv => ?_⟩
    let t : Fin (n + 1) → ℝ := fun q => if hq : i ≤ q then v.1 ⟨q, hq⟩ else 0
    let d : ℝ := fderiv ℝ (curveValue w P) x.toAmbient (0, 0, v.2)
    let b : ℝ := P.slope (ExtSimplex.stepTime w x.2.2) (x.1 0 + x.2.1 0 - 1 / 2)
    have hsum : ∑ q, v.2 q = 0 := (mem_simplexDirection _).1 hv.2
    have ht : ∀ q : {q : Fin (n + 1) // i ≤ q}, t q.1 = v.1 q := fun q => dif_pos q.2
    by_cases hi : i = 0
    · subst hi
      have hb : 1 - b ≠ 0 := sub_ne_zero.2 (Ne.symm (h.slope_ne_one j x hx h₁ h₂))
      refine ⟨((fun _ => (b * t 0 + d) / (1 - b)), t, v.2), ?_, Prod.ext (funext ht) rfl⟩
      rw [fderiv_curveEquation]
      funext q
      fin_cases q
      · show (b * t 0 + d) / (1 - b) - (b * ((b * t 0 + d) / (1 - b) + t 0) + d) = 0
        field_simp
        ring
      · exact hsum
    · refine ⟨((fun _ => d), Function.update t 0 (-d), v.2), ?_,
        Prod.ext (funext fun q => ?_) rfl⟩
      · rw [fderiv_curveEquation]
        funext q
        fin_cases q
        · show d - (b * (d + Function.update t 0 (-d) 0) + d) = 0
          simp
        · exact hsum
      · show Function.update t 0 (-d) q.1 = v.1 q
        rw [Function.update_of_ne, ht]
        intro hq
        exact hi (Fin.le_zero_iff.1 (hq ▸ q.2))

/-- The framed simplex of a curve cell. -/
theorem exists_strSimplex_curve (h : IsCurve I w P c) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) 1 (n + 1) (n + 1) k l,
      σ.I = I ∧ σ.graphInf = curveGraph I w P c := by
  have hcont : Continuous fun x : (curveSimplex h).M =>
      curveFrame n (P.slope (ExtSimplex.stepTime w x.1.2.2) (x.1.1 0 + x.1.2.1 0 - 1 / 2))
        (c (ExtSimplex.stepTime w x.1.2.2)) := by
    have hτ : Continuous fun x : (curveSimplex h).M => ExtSimplex.stepTime w x.1.2.2 :=
      (Real.smoothTransition.continuous.comp (continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp continuous_subtype_val).mul continuous_const))).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    have hσ : Continuous fun x : (curveSimplex h).M => x.1.1 0 + x.1.2.1 0 - 1 / 2 := by fun_prop
    have hb : Continuous fun x : (curveSimplex h).M =>
        P.slope (ExtSimplex.stepTime w x.1.2.2) (x.1.1 0 + x.1.2.1 0 - 1 / 2) :=
      P.continuous_slope.comp (hτ.prodMk hσ)
    refine continuous_pi (Fin.lastCases ?_ fun i => ?_)
    · simp only [curveFrame, Fin.lastCases_last]
      exact (h.continuous_speed.comp hτ).smul ((continuous_pi fun _ => hb).prodMk
        ((continuous_single (A := fun _ : Fin (n + 1) => ℝ) 0).comp (continuous_const.sub hb)))
    · simp only [curveFrame, Fin.lastCases_castSucc]
      exact continuous_const
  obtain ⟨σ, hσ, hG⟩ := exists_strSimplex_frame (curveSimplex h) _ hcont
    (fun x i => curveFrame_mem x.2 _ i)
    fun x => linearIndependent_curveFrame _ (h.speed_pos _).ne'
  refine ⟨σ, by rw [hσ]; rfl, hG.trans ?_⟩
  ext z
  constructor
  · rintro ⟨x, h₁, h₂⟩
    have h0 : z.1.1.1 0 = x.1.1 0 := by rw [h₁]; simp [Total.toInf, extendZero]
    have hs : z.1.1.2 = x.1.2 := by rw [h₁]; rfl
    refine ⟨?_, hs ▸ x.2.1, ?_, ?_⟩
    · rw [h0, h₁]
      exact congrArg (extendZero 1) (funext fun i => by rw [Fin.fin_one_eq_zero i])
    · rw [h0, hs]
      exact x.2.2
    · rw [h0, hs]
      exact h₂
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨(fun _ => z.1.1.1 0, z.1.1.2), h₂, h₃⟩, Prod.ext h₁ rfl, h₄⟩

/-- The first position of a vector of a curve cell. -/
theorem curveGraph_vec_zero {z : FrGraph n (n + 1) l} (hz : z ∈ curveGraph I w P c) :
    z.1.2.1 0 = frameCoord z (Fin.last n) * c (ExtSimplex.stepTime w z.1.1.2.2) *
      P.slope (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.1 0 + z.1.1.2.1 0 - 1 / 2) := by
  rw [hz.2.2.2, sum_curveFrame]
  simp [extendZeroProd, extendZero]

/-- A curve cell meets the wall transversally, also inside the cuts, and is inward framed. -/
theorem isTransverse_curveGraph (h : IsCurve I w P c) :
    GraphInf.IsTransverse I (curveGraph I w P c) ∧
      GraphInf.IsInwardFramed (curveGraph I w P c) := by
  have hmem : ∀ z ∈ curveGraph I w P c, ((fun _ : Fin 1 => z.1.1.1 0), z.1.1.2) ∈ curveSet I w P :=
    fun z hz => ⟨hz.2.1, hz.2.2.1⟩
  have key : ∀ z ∈ curveGraph I w P c, z.1.1.1 0 = 0 → ∃ z' ∈ curveGraph I w P c,
      z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0 ∧ ∀ i : Fin (n + 1), i ≠ 0 → z'.1.2.2 i = 0 := by
    intro z hz h0
    have hw : 0 < P.slope (ExtSimplex.stepTime w z.1.1.2.2)
        (z.1.1.1 0 + z.1.1.2.1 0 - 1 / 2) :=
      (h.wall ((fun _ : Fin 1 => z.1.1.1 0), z.1.1.2) (hmem z hz) h0).1
    let b := P.slope (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.1 0 + z.1.1.2.1 0 - 1 / 2)
    let v := c (ExtSimplex.stepTime w z.1.1.2.2)
    refine ⟨frameTriple z.1.1 (extendZeroProd 1 (n + 1) (curveFrame n b v (Fin.last n)))
      (Fin.last n), ⟨hz.1, hz.2.1, hz.2.2.1, ?_⟩, rfl, ?_, fun i hi => ?_⟩
    · simp [frameTriple, frameCoord, b, v]
    · have hv : (0 : ℝ) < v * b := mul_pos (h.speed_pos _) hw
      simpa [frameTriple, extendZeroProd, extendZero, curveFrame] using hv.ne'
    · simp [frameTriple, extendZeroProd, curveFrame, hi]
  refine ⟨⟨fun z hz h0 => ?_, fun i j z hz h0 h₁ h₂ => ?_⟩, fun z hz h0 => ?_⟩
  · obtain ⟨z', hz', hp, hne, -⟩ := key z hz h0
    exact ⟨z', hz', hp, hne⟩
  · obtain ⟨z', hz', hp, hne, hzero⟩ := key z hz h0
    by_cases hi : i = 0
    · subst hi
      exact absurd h₂
        ((h.wall ((fun _ : Fin 1 => z.1.1.1 0), z.1.1.2) (hmem z hz) h0).2 j h₁)
    · exact ⟨z', hz', hp, hne, fun q hq => hzero q fun hq0 =>
        hi (Fin.le_zero_iff.1 (hq0 ▸ hq))⟩
  · have hw : 0 < c (ExtSimplex.stepTime w z.1.1.2.2) *
        P.slope (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.1 0 + z.1.1.2.1 0 - 1 / 2) :=
      mul_pos (h.speed_pos _)
        (h.wall ((fun _ : Fin 1 => z.1.1.1 0), z.1.1.2) (hmem z hz) h0).1
    rw [curveGraph_vec_zero hz, mul_assoc, sign_mul, sign_pos hw, mul_one]
    rfl

/-- The half of a curve cell as a tuple of one bordism with free boundary. -/
def curveTuple (h : IsCurve I w P c) : StableFrBdryTuple n (n + 1) 1 k l :=
  ⟨⟨(I, fun _ => curveGraph I w P c ∩ GraphInf.halfSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) l),
    ⟨(I, fun _ => curveGraph I w P c), ⟨1, fun _ => exists_strSimplex_curve h⟩,
      Subsingleton.pairwise⟩, rfl, fun _ => (isTransverse_curveGraph h).1, fun _ => rfl⟩,
    fun _ z hz h0 => (isTransverse_curveGraph h).2 z hz.1 h0⟩

/-- Curve cells pull back to curve cells along maps of simplices. -/
theorem curveGraph_preimage_map (f : Fin (l' + 1) → Fin (l + 1)) :
    GraphInf.map f ⁻¹' curveGraph I w P c =
      curveGraph (fun i => (I i).spatial f) (w ∘ f) P c := by
  ext z
  simp only [curveGraph, Set.mem_preimage, Set.mem_ofPred_eq, GraphInf.map, TotalInf.map,
    ExtSimplex.stepTime_map, frameCoord]
  rfl

/-! ### The straight path -/

/-- What the path needs of the height `h` of a cone and its derivative `h'`: the position
`σ - h σ` is bounded and vanishes at `0` alone, the height grows, and strictly where it is not
zero, and at `0` it is zero and slower than the parameter. -/
structure IsConeHeight (h h' : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ h
  continuous_deriv : Continuous h'
  hasDerivAt : ∀ σ, HasDerivAt h (h' σ) σ
  nonneg : ∀ σ, 0 ≤ h' σ
  pos_of_ne_zero : ∀ σ, h σ ≠ 0 → 0 < h' σ
  zero : h 0 = 0
  lt_one : h' 0 < 1
  isBounded : ∃ R, ∀ σ, |σ - h σ| ≤ R
  position : ∀ σ, 0 < σ * (σ - h σ) ∨ σ = 0

variable {h h' : ℝ → ℝ}

/-- The positions of the straight path from the cone to the half-interval. -/
def pathProfile (hh : IsConeHeight h h') : Profile where
  toFun τ σ := (1 - τ) * (σ - h σ) + τ * (σ / 2)
  slope τ σ := (1 - τ) * (1 - h' σ) + τ * (1 / 2)
  contDiff := by
    have := hh.contDiff
    fun_prop
  continuous_slope := by
    have := hh.continuous_deriv
    fun_prop
  hasDerivAt τ σ := (((hasDerivAt_id σ).sub (hh.hasDerivAt σ)).const_mul (1 - τ)).add
    (((hasDerivAt_id σ).div_const 2).const_mul τ)

/-- The intervals of the half-interval over a simplex. -/
def pathIntervals (n l : ℕ) :
    ∀ i : Fin (n + 1), IntSimplex ((arrowIndex n i).len) l :=
  Fin.cases
    (IntSimplex.constPair l 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    fun _ => IntSimplex.unitFamily 0 l

/-- Over the intervals of the first direction the first time is away from `1/2`. -/
theorem ne_half_of_mem_pathIntervals {j : Fin ((arrowIndex n 0).len + 1)} {s : ExtSimplex l}
    {t : ℝ} (h₁ : (pathIntervals n l 0).a j s ≤ t) (h₂ : t ≤ (pathIntervals n l 0).b j s) :
    t ≠ 1 / 2 := by
  rintro rfl
  have key : ∀ i : Fin 2, (![0, 3 / 4] i : ℝ) ≤ 1 / 2 → (1 : ℝ) / 2 ≤ ![1 / 4, 1] i → False :=
    Fin.forall_fin_two.2 ⟨fun _ h => by norm_num at h, fun h _ => by norm_num at h⟩
  exact key j h₁ h₂

/-- The first time of a point of the box is between zero and one. -/
theorem mem_pathBox {q : (Fin (n + 1) → ℝ) × ExtSimplex l}
    (hq : q ∈ boxFamily (pathIntervals n l)) : 0 < q.1 0 ∧ q.1 0 < 1 := by
  have h := hq 0
  exact ⟨h.1, h.2⟩

/-- The cells of the straight path are curve cells. -/
theorem isCurve_path (hh : IsConeHeight h h') (w : Fin (l + 1) → ℝ) :
    IsCurve (pathIntervals n l) w (pathProfile hh) (fun τ => 1 + max τ 0) := by
  have hτ : ∀ s : ExtSimplex l, 0 ≤ ExtSimplex.stepTime w s ∧ ExtSimplex.stepTime w s ≤ 1 :=
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- the first time in terms of the parameter
  have hval : ∀ x ∈ curveSet (pathIntervals n l) w (pathProfile hh), ∀ σ,
      σ = x.1 0 + x.2.1 0 - 1 / 2 →
        x.1 0 = (1 - ExtSimplex.stepTime w x.2.2) * (σ - h σ) +
            ExtSimplex.stepTime w x.2.2 * (σ / 2) ∧
          x.2.1 0 - 1 / 2 = (1 - ExtSimplex.stepTime w x.2.2) * h σ +
            ExtSimplex.stepTime w x.2.2 * (σ / 2) := by
    rintro x ⟨-, hx⟩ σ rfl
    refine ⟨hx, ?_⟩
    change _ = (1 - _) * (_ - h _) + _ * (_ / 2) at hx
    linear_combination -hx
  refine ⟨by fun_prop, fun τ => by positivity, ?_, fun j x hx h₁ h₂ => ?_, fun x hx h0 => ?_⟩
  · obtain ⟨R, hR⟩ := hh.isBounded
    refine ⟨R + (1 / 2 + R), fun x hx => ?_⟩
    obtain ⟨hr, ht⟩ := hval x hx _ rfl
    obtain ⟨h0, h1⟩ := mem_pathBox hx.1
    obtain ⟨τ0, τ1⟩ := hτ x.2.2
    set σ := x.1 0 + x.2.1 0 - 1 / 2 with hσ
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR σ)
    obtain ⟨hRl, hRu⟩ := abs_le.1 (hR σ)
    have hu := mul_le_mul_of_nonneg_left hRu (sub_nonneg.2 τ1)
    have hl := mul_le_mul_of_nonneg_left hRl (sub_nonneg.2 τ1)
    refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  · obtain ⟨-, ht⟩ := hval x hx _ rfl
    obtain ⟨τ0, τ1⟩ := hτ x.2.2
    have hne : x.2.1 0 ≠ 1 / 2 := ne_half_of_mem_pathIntervals h₁ h₂
    set σ := x.1 0 + x.2.1 0 - 1 / 2 with hσ
    show (1 - ExtSimplex.stepTime w x.2.2) * (1 - h' σ) +
      ExtSimplex.stepTime w x.2.2 * (1 / 2) ≠ 1
    intro he
    rcases eq_or_lt_of_le τ0 with hz | hp
    · rw [← hz] at ht he
      have hh0 : h σ ≠ 0 := fun h0 => hne (by rw [h0] at ht; linarith)
      linarith [hh.pos_of_ne_zero σ hh0]
    · nlinarith [mul_nonneg (sub_nonneg.2 τ1) (hh.nonneg σ)]
  · obtain ⟨hr, ht⟩ := hval x hx _ rfl
    obtain ⟨τ0, τ1⟩ := hτ x.2.2
    set σ := x.1 0 + x.2.1 0 - 1 / 2 with hσ
    have hσ0 : σ = 0 := by
      rcases hh.position σ with hp | hp
      · exfalso
        have : x.1 0 * σ = (1 - ExtSimplex.stepTime w x.2.2) * (σ * (σ - h σ)) +
            ExtSimplex.stepTime w x.2.2 * (σ * σ / 2) := by rw [hr]; ring
        rw [h0, zero_mul] at this
        have hne : σ ≠ 0 := fun h' => by simp [h'] at hp
        rcases eq_or_lt_of_le τ0 with hz | hz
        · rw [← hz] at this
          linarith
        · nlinarith [mul_pos hz (mul_self_pos.2 hne), mul_nonneg (sub_nonneg.2 τ1) hp.le]
      · exact hp
    rw [hσ0, hh.zero] at ht
    refine ⟨?_, fun j h₁ h₂ => ne_half_of_mem_pathIntervals h₁ h₂ (by linarith)⟩
    show 0 < (1 - _) * (1 - h' _) + _ * (1 / 2 : ℝ)
    rw [hσ0]
    rcases eq_or_lt_of_le τ0 with hz | hz
    · rw [← hz]
      linarith [hh.lt_one]
    · nlinarith [mul_nonneg (sub_nonneg.2 τ1) (sub_nonneg.2 hh.lt_one.le)]

/-- The cell of the straight path at given weights, with free boundary. -/
def conePathTuple (n : ℕ) (hh : IsConeHeight h h') (w : Fin (l + 1) → ℝ) :
    StableFrBdryTuple n (n + 1) 1 (fun i => (arrowIndex n i).len) l :=
  curveTuple (isCurve_path hh w)

/-- The cone of the height as a cell over the intervals of the half-interval. -/
def coneVertex (n : ℕ) (hh : IsConeHeight h h') :
    (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌ :=
  conePathTuple n hh fun _ => 0

/-- The path follows the changes of parameters. -/
theorem spatial_conePathTuple (hh : IsConeHeight h h') (f : Fin (l' + 1) → Fin (l + 1))
    (w : Fin (l + 1) → ℝ) :
    (conePathTuple n hh w).spatial f = conePathTuple n hh (w ∘ f) := by
  have hI : (fun i => (pathIntervals n l i).spatial f) = pathIntervals n l' :=
    funext fun i => by induction i using Fin.cases <;> rfl
  refine Subtype.ext (Subtype.ext (Prod.ext hI (funext fun _ => ?_)))
  show GraphInf.map f ⁻¹' (curveGraph _ _ _ _ ∩ _) = _
  rw [Set.preimage_inter, curveGraph_preimage_map, hI]
  rfl

/-- The path ends at the half-interval. -/
theorem conePathTuple_one (hh : IsConeHeight h h') :
    conePathTuple n hh (fun _ : Fin (0 + 1) => 1) = halfInterval n := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ => ?_)))
  refine congrArg (· ∩ GraphInf.halfSpace _ _ _ _) ?_
  let g := (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans
    (halfIntervalFrame n).repr.symm.toLinearEquiv
  show curveGraph (pathIntervals n 0) (fun _ => 1) (pathProfile hh) _ =
    (StrSimplex.graphBox (F := EuclideanSpace ℝ (Fin (n + 1)))
      (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (pathIntervals n 0)
      (ContinuousLinearMap.proj 0) (1 / 2) PUnit.unit g).graphInf
  have hg : ∀ u : Fin (n + 1) → ℝ, (g u : EuclideanSpace ℝ (Fin (n + 1))) =
      ∑ i, u i • halfIntervalFrame n i := fun u => by
    show (halfIntervalFrame n).repr.symm (WithLp.toLp 2 u) = _
    rw [← OrthonormalBasis.sum_repr_symm]
  have hglast : ∀ u : Fin (n + 1) → ℝ,
      (g u : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = u 0 := fun u => by
    rw [hg]
    exact sum_halfIntervalFrame_last n u
  have hgcast : ∀ (u : Fin (n + 1) → ℝ) (j : Fin n),
      (g u : EuclideanSpace ℝ (Fin (n + 1))) j.castSucc = u j.succ := fun u j => by
    rw [hg]
    have e : ∀ i, (halfIntervalFrame n i) j.castSucc = if i = j.succ then 1 else 0 := fun i => by
      rw [halfIntervalFrame, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply,
        PiLp.single_apply]
      refine if_congr ?_ rfl rfl
      rw [eq_comm, Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
    simp [e]
  ext z
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    rw [ExtSimplex.stepTime_one] at h₃ h₄
    have hr : z.1.1.1 0 = z.1.1.2.1 0 - 1 / 2 := by
      change _ = (1 - 1) * _ + 1 * (_ / 2) at h₃
      linarith
    let u : (Fin 1 → ℝ) × (Fin (n + 1) → ℝ) :=
      ∑ i, frameCoord z i • curveFrame n ((pathProfile hh).slope 1
        (z.1.1.1 0 + z.1.1.2.1 0 - 1 / 2)) (1 + max 1 0) i
    have hu : u = (fun _ => frameCoord z (Fin.last n),
        Fin.cases (frameCoord z (Fin.last n)) fun j => frameCoord z j.castSucc) := by
      show ∑ i, _ = _
      rw [sum_curveFrame]
      simp only [pathProfile, sub_self, zero_mul, one_mul, zero_add]
      refine Prod.ext (funext fun _ => ?_) (funext fun q => ?_)
      · norm_num
        ring
      · induction q using Fin.cases with
        | zero => simp; norm_num; ring
        | succ j => simp
    let y : Total 1 (n + 1) 0 := ((fun _ => z.1.1.1 0), z.1.1.2)
    have hy : y ∈ (PBordSimplex.graphBox (pathIntervals n 0) (ContinuousLinearMap.proj 0)
        (1 / 2)).M := ⟨h₂, hr⟩
    have hv : u ∈ verticalSpace (PBordSimplex.graphBox (pathIntervals n 0)
        (ContinuousLinearMap.proj 0) (1 / 2)).M y := by
      refine (mem_verticalSpace_graphBox _ _ _ hy _).2 ?_
      rw [hu]
      simp
    refine ⟨⟨(y, u), hy, hv⟩, Prod.ext (Prod.ext (Prod.ext h₁.symm rfl) h₄.symm) ?_⟩
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show (g u.2 : EuclideanSpace ℝ (Fin (n + 1))) = z.2.2
    refine PiLp.ext (Fin.lastCases ?_ fun j => ?_)
    · rw [hglast, hu]
      rfl
    · rw [hgcast, hu]
      rfl
  · rintro ⟨⟨⟨y, u⟩, hy, hu⟩, rfl⟩
    have hu' : u.1 0 = u.2 0 := (mem_verticalSpace_graphBox _ _ _ hy _).1 hu
    have hy' : y.1 0 = y.2.1 0 - 1 / 2 := hy.2
    have e0 : extendZero 1 y.1 0 = y.1 0 := extendZero_one_zero _
    refine ⟨?_, hy.1, ?_, ?_⟩
    · show extendZero 1 y.1 = extendZero 1 fun _ => extendZero 1 y.1 0
      rw [e0]
      exact congrArg _ (funext fun i => by rw [Fin.fin_one_eq_zero i])
    · show extendZero 1 y.1 0 = _
      rw [ExtSimplex.stepTime_one]
      show _ = (1 - 1) * _ + 1 * ((extendZero 1 y.1 0 + y.2.1 0 - 1 / 2) / 2)
      rw [e0]
      linarith
    · show extendZeroProd 1 (n + 1) u = _
      rw [ExtSimplex.stepTime_one, sum_curveFrame]
      refine congrArg _ ?_
      simp only [pathProfile, sub_self, zero_mul, one_mul, zero_add]
      have el : ∀ i, frameCoord (n := n) (d := n + 1) (l := 0)
          ((((extendZero 1 y.1, y.2) : TotalInf (n + 1) 0), extendZeroProd 1 (n + 1) u),
            TotalSpace.mk' _ PUnit.unit (g u.2)) i = (g u.2 : EuclideanSpace ℝ (Fin (n + 1))) i :=
        fun _ => rfl
      refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
      · show u.1 q = _ * (1 + max (1 : ℝ) 0) * (1 / 2)
        erw [el, hglast]
        rw [Fin.fin_one_eq_zero q, hu']
        norm_num
        ring
      · induction q using Fin.cases with
        | zero =>
          show u.2 0 = _ * (1 + max (1 : ℝ) 0) * (1 - 1 / 2)
          erw [el, hglast]
          norm_num
          ring
        | succ j =>
          simp only [Fin.cases_succ]
          exact (hgcast _ j).symm

/-- The edge of the straight path. -/
def conePathEdge (n : ℕ) (hh : IsConeHeight h h') :
    (((freeBoundaryBord n).obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋1⦌ :=
  conePathTuple n hh fun j : Fin (1 + 1) => ((j : ℕ) : ℝ)

/-- **The cone of a height lies in the component of the half-interval.** -/
theorem π₀_mk_coneVertex (hh : IsConeHeight h h') :
    SSet.π₀.mk (coneVertex n hh) = SSet.π₀.mk (halfInterval n) := by
  let X := ((freeBoundaryBord n).obj (1 : ℕ)).obj (op (arrowIndex n))
  have h0 : X.δ 1 (conePathEdge n hh) = coneVertex n hh := by
    refine (spatial_conePathTuple hh (SimplexCategory.δ (1 : Fin 2)).toOrderHom _).trans ?_
    exact congrArg (conePathTuple n hh) (funext fun j => by fin_cases j; exact Nat.cast_zero)
  have h1 : X.δ 0 (conePathEdge n hh) = halfInterval n := by
    refine (spatial_conePathTuple hh (SimplexCategory.δ (0 : Fin 2)).toOrderHom _).trans ?_
    refine (congrArg (conePathTuple n hh) (funext fun j => ?_)).trans (conePathTuple_one hh)
    fin_cases j
    exact Nat.cast_one
  exact SSet.π₀.sound (SSet.Edge.mk (conePathEdge n hh) h0 h1)

/-! ### The height of the standard cone -/

/-- The height that is zero on `[-1, 1]` and beyond `±5/4` is the parameter moved by `1` towards
zero. -/
def bendHeight (σ : ℝ) : ℝ :=
  (σ - 1) * Real.smoothTransition (4 * (σ - 1)) + (σ + 1) * Real.smoothTransition (-4 * (σ + 1))

/-- Half of the height: the smooth bend of `max 0 (σ - 1)`. -/
def bendSide (σ : ℝ) : ℝ := (σ - 1) * Real.smoothTransition (4 * (σ - 1))

/-- The height is the difference of its two halves. -/
theorem bendHeight_eq (σ : ℝ) : bendHeight σ = bendSide σ - bendSide (-σ) := by
  unfold bendHeight bendSide
  rw [show 4 * (-σ - 1) = -4 * (σ + 1) by ring]
  ring

/-- The half is smooth. -/
theorem contDiff_bendSide : ContDiff ℝ ∞ bendSide :=
  (contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

/-- Up to `1` the half is zero. -/
theorem bendSide_of_le {σ : ℝ} (hσ : σ ≤ 1) : bendSide σ = 0 := by
  rw [bendSide, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The half lies between zero and the parameter minus one. -/
theorem bendSide_mem {σ : ℝ} (hσ : 1 ≤ σ) : 0 ≤ bendSide σ ∧ bendSide σ ≤ σ - 1 :=
  ⟨mul_nonneg (by linarith) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one _)⟩

/-- From `5/4` on the half is the parameter minus one. -/
theorem bendSide_of_ge {σ : ℝ} (hσ : 5 / 4 ≤ σ) : bendSide σ = σ - 1 := by
  rw [bendSide, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The derivative of the half. -/
theorem hasDerivAt_bendSide (σ : ℝ) : HasDerivAt bendSide (deriv bendSide σ) σ :=
  (contDiff_bendSide.differentiable (by simp) σ).hasDerivAt

/-- The half grows, and strictly after `1`. -/
theorem deriv_bendSide (σ : ℝ) : 0 ≤ deriv bendSide σ ∧ (1 < σ → 0 < deriv bendSide σ) := by
  have hd : DifferentiableAt ℝ Real.smoothTransition (4 * (σ - 1)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _
  have hin : HasDerivAt (fun s : ℝ => 4 * (s - 1)) 4 σ := by
    simpa using ((hasDerivAt_id σ).sub_const 1).const_mul 4
  have h : deriv bendSide σ = Real.smoothTransition (4 * (σ - 1)) +
      (σ - 1) * (deriv Real.smoothTransition (4 * (σ - 1)) * 4) := by
    refine HasDerivAt.deriv ?_
    refine HasDerivAt.congr_deriv (f' := 1 * Real.smoothTransition (4 * (σ - 1)) +
      (σ - 1) * (deriv Real.smoothTransition (4 * (σ - 1)) * 4)) ?_ (by ring)
    exact ((hasDerivAt_id σ).sub_const 1).mul
      (HasDerivAt.comp (h₂ := Real.smoothTransition) σ hd.hasDerivAt hin)
  have h0 : 0 ≤ deriv Real.smoothTransition (4 * (σ - 1)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  rcases le_or_gt σ 1 with hσ | hσ
  · refine ⟨?_, fun h' => absurd h' (not_lt.2 hσ)⟩
    rcases eq_or_lt_of_le hσ with rfl | hlt
    · rw [h]
      simp [Real.smoothTransition.zero]
    · refine le_of_eq (Eq.symm ?_)
      rw [(Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ)) ?_), deriv_const]
      exact (eventually_le_nhds hlt).mono fun s hs => bendSide_of_le hs
  · have hpos : 0 < Real.smoothTransition (4 * (σ - 1)) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    have := mul_nonneg (sub_nonneg.2 hσ.le) (mul_nonneg h0 (by norm_num : (0 : ℝ) ≤ 4))
    rw [h]
    exact ⟨by linarith, fun _ => by linarith⟩

/-- The derivative of the height. -/
theorem hasDerivAt_bendHeight (σ : ℝ) :
    HasDerivAt bendHeight (deriv bendSide σ + deriv bendSide (-σ)) σ := by
  have h := (hasDerivAt_bendSide σ).sub
    ((hasDerivAt_bendSide (-σ)).comp σ (hasDerivAt_neg σ))
  rw [funext bendHeight_eq]
  refine HasDerivAt.congr_deriv h ?_
  ring

/-- The bent height is the height of a cone. -/
theorem isConeHeight_bendHeight :
    IsConeHeight bendHeight fun σ => deriv bendSide σ + deriv bendSide (-σ) where
  contDiff := by
    rw [funext bendHeight_eq]
    exact contDiff_bendSide.sub (contDiff_bendSide.comp contDiff_neg)
  continuous_deriv :=
    (contDiff_bendSide.continuous_deriv (by simp)).add
      ((contDiff_bendSide.continuous_deriv (by simp)).comp continuous_neg)
  hasDerivAt := hasDerivAt_bendHeight
  nonneg σ := add_nonneg (deriv_bendSide σ).1 (deriv_bendSide (-σ)).1
  pos_of_ne_zero σ hne := by
    rcases le_or_gt σ 1 with h₁ | h₁
    · rcases le_or_gt (-σ) 1 with h₂ | h₂
      · exact absurd (by rw [bendHeight_eq, bendSide_of_le h₁, bendSide_of_le h₂, sub_zero]) hne
      · exact add_pos_of_nonneg_of_pos (deriv_bendSide σ).1 ((deriv_bendSide (-σ)).2 h₂)
    · exact add_pos_of_pos_of_nonneg ((deriv_bendSide σ).2 h₁) (deriv_bendSide (-σ)).1
  zero := by simp [bendHeight_eq]
  lt_one := by
    have h : deriv bendSide 0 = 0 := by
      rw [(Filter.EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℝ))
        ((eventually_le_nhds zero_lt_one).mono fun s hs => bendSide_of_le hs)), deriv_const]
    simp [h]
  isBounded := by
    refine ⟨5 / 4, fun σ => abs_le.2 ?_⟩
    rw [bendHeight_eq]
    rcases le_or_gt σ 1 with h₁ | h₁
    · rcases le_or_gt (-σ) 1 with h₂ | h₂
      · rw [bendSide_of_le h₁, bendSide_of_le h₂]
        constructor <;> linarith
      · obtain ⟨l, u⟩ := bendSide_mem h₂.le
        rw [bendSide_of_le h₁]
        rcases le_or_gt (5 / 4) (-σ) with h | h
        · rw [bendSide_of_ge h]
          constructor <;> linarith
        · constructor <;> linarith
    · obtain ⟨l, u⟩ := bendSide_mem h₁.le
      rw [bendSide_of_le (show -σ ≤ 1 by linarith)]
      rcases le_or_gt (5 / 4) σ with h | h
      · rw [bendSide_of_ge h]
        constructor <;> linarith
      · constructor <;> linarith
  position σ := by
    rw [bendHeight_eq]
    rcases eq_or_ne σ 0 with h0 | h0
    · exact Or.inr h0
    refine Or.inl ?_
    rcases le_or_gt σ 1 with h₁ | h₁
    · rcases le_or_gt (-σ) 1 with h₂ | h₂
      · rw [bendSide_of_le h₁, bendSide_of_le h₂, sub_zero, sub_zero]
        exact mul_self_pos.2 h0
      · rw [bendSide_of_le h₁]
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith [(bendSide_mem h₂.le).2])
    · rw [bendSide_of_le (show -σ ≤ 1 by linarith)]
      exact mul_pos (by linarith) (by linarith [(bendSide_mem h₁.le).2])

end

end CobordismSingularities.Test
