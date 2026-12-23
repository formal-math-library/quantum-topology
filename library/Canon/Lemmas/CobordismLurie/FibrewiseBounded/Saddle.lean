import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Families

/-!
# A family of hyperbolas with one singular member

Over the extended `1`-simplex the equation `v² - t² = s₁ - 2` cuts out a smooth surface in
`ℝ × ℝ × |Δ¹|_e` whose member over `(-1, 2)`, a point outside the standard simplex, is a pair of
crossing lines.  Two intervals that stay clear of the turning points `v = 0` can be chosen, so
that the surface satisfies all conditions on a fibrewise bounded family except one: its projection
to the extended simplex is not submersive at the crossing.

## Main results

* `FamilyExamples.saddle`: the family, over the boxes of `FamilyExamples.saddleBox`.
* `FamilyExamples.not_submersion_saddle`: the projection is not submersive at the crossing.
* `FamilyExamples.saddle_submersion`, `FamilyExamples.saddle_cut_submersive`: it is submersive at
  every other point, and onto the box coordinate over both intervals.
-/

open HigherBord
open scoped ContDiff

namespace CobordismLurie.FamilyExamples

/-- A smooth positive function on the extended `1`-simplex whose square exceeds `|s₁ - 2|`. -/
def saddleReach (s : ExtSimplex 1) : ℝ := (s.1 1 - 2) ^ 2 + 2

/-- The reach is smooth. -/
theorem isSmooth_saddleReach : ExtSimplex.IsSmooth saddleReach :=
  ⟨fun s => (s 1 - 2) ^ 2 + 2, (((contDiff_apply ℝ ℝ 1).sub contDiff_const).pow 2).add
    contDiff_const, fun _ => rfl⟩

/-- The intervals `[-w - 1, -w]` and `[w, w + 1]` at the reach `w`. -/
def saddleBox : ∀ _ : Fin 1, IntSimplex 1 1 := fun _ =>
  { a := ![fun s => -saddleReach s - 1, saddleReach]
    b := ![fun s => -saddleReach s, fun s => saddleReach s + 1]
    smooth_a := fun j => by
      obtain ⟨G, hG, hGs⟩ := isSmooth_saddleReach
      fin_cases j
      · exact ⟨fun s => -G s - 1, hG.neg.sub contDiff_const, fun s => by simp [hGs]⟩
      · exact ⟨G, hG, hGs⟩
    smooth_b := fun j => by
      obtain ⟨G, hG, hGs⟩ := isSmooth_saddleReach
      fin_cases j
      · exact ⟨fun s => -G s, hG.neg, fun s => by simp [hGs]⟩
      · exact ⟨fun s => G s + 1, hG.add contDiff_const, fun s => by simp [hGs]⟩
    lt := fun j s => by fin_cases j <;> simp
    a_mono := fun i j h s => by
      have : 0 < saddleReach s := by unfold saddleReach; positivity
      fin_cases i <;> fin_cases j <;> simp at h ⊢; linarith
    b_mono := fun i j h s => by
      have : 0 < saddleReach s := by unfold saddleReach; positivity
      fin_cases i <;> fin_cases j <;> simp at h ⊢; linarith }

/-- The solutions of `v² - t² = s₁ - 2` over the boxes. -/
def saddle : Set (Total 1 1 1) :=
  {x | x.2 ∈ boxFamily saddleBox ∧ x.1 0 ^ 2 - x.2.1 0 ^ 2 = x.2.2.1 1 - 2}

/-- The point where the member over `(-1, 2)` crosses itself. -/
def saddlePoint : Total 1 1 1 :=
  (0, 0, ⟨![-1, 2], by rw [Fin.sum_univ_two]; norm_num⟩)

/-- The two equations of the surface. -/
def saddleEquation (e : Ambient 1 1 1) : Fin 2 → ℝ :=
  ![e.1 0 ^ 2 - e.2.1 0 ^ 2 - e.2.2 1 + 2, e.2.2 0 + e.2.2 1 - 1]

/-- The equations are smooth. -/
theorem contDiff_saddleEquation : ContDiff ℝ ∞ saddleEquation := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [saddleEquation] <;> fun_prop

/-- The derivative of the equations. -/
theorem fderiv_saddleEquation (x e : Ambient 1 1 1) :
    fderiv ℝ saddleEquation x e =
      ![2 * x.1 0 * e.1 0 - 2 * x.2.1 0 * e.2.1 0 - e.2.2 1, e.2.2 0 + e.2.2 1] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_saddleEquation.differentiable (by simp) x) fun i => ?_
  have hu := ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have ht := ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 0)).const_add (x.2.1 0)
  have h0 := ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 1)).const_add (x.2.2 1)
  fin_cases i
  · simpa [saddleEquation] using (((hu.pow 2).sub (ht.pow 2)).sub h1).add_const 2
  · simpa [saddleEquation] using (h0.add h1).sub_const 1

/-- The crossing is a point of the family. -/
theorem saddlePoint_mem : saddlePoint ∈ saddle := by
  refine ⟨fun i => ?_, by simp [saddlePoint]⟩
  simp [saddlePoint, saddleBox, saddleReach]
  norm_num

/-- The surface is smooth: at each of its points the two equations cut it out regularly. -/
theorem saddle_isLocalEquation {x : Total 1 1 1} (hx : x ∈ saddle) :
    IsLocalEquation (Total.toAmbient '' saddle) x.toAmbient saddleEquation := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 1 saddleBox
  refine ⟨contDiff_saddleEquation, fun y =>
    ⟨(0, 0, ![y 1 + y 0, -y 0]), ?_⟩, W, hWo, (hW x).2 hx.1, ?_⟩
  · rw [fderiv_saddleEquation]
    funext i
    fin_cases i <;> simp
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    refine and_congr_left fun heW => ⟨?_, fun hF => ?_⟩
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩
      have hs := y.2.2.2
      rw [Fin.sum_univ_two] at hs
      funext i
      fin_cases i <;> simp [saddleEquation, Total.toAmbient, hs]; linarith
    · have h0 := congrFun hF 0
      have h1 := congrFun hF 1
      simp [saddleEquation] at h0 h1
      let y : Total 1 1 1 := (e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_two]; linarith⟩)
      exact ⟨y, ⟨(hW y).1 heW, by show e.1 0 ^ 2 - e.2.1 0 ^ 2 = e.2.2 1 - 2; linarith⟩, rfl⟩

/-- At the crossing the projection to the extended simplex is not submersive. -/
theorem not_submersion_saddle :
    ¬ IsSubmersiveOnAt (1 + 1) (Total.toAmbient '' saddle) (simplexProj 1 1 1)
      (simplexDirection 1) saddlePoint.toAmbient := by
  rintro ⟨hmem, c, F, -, hF, -, hT⟩
  obtain ⟨e, he, hpe⟩ := hT ![-1, 1] ((mem_simplexDirection _).2 (by simp [Fin.sum_univ_two]))
  have hker : e ∈ LinearMap.ker
      (fderiv ℝ saddleEquation saddlePoint.toAmbient : Ambient 1 1 1 →ₗ[ℝ] Fin 2 → ℝ) := by
    rw [← tangentSpace_eq_ker (saddle_isLocalEquation saddlePoint_mem) hmem,
      tangentSpace_eq_ker hF hmem]
    simpa using he
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_saddleEquation] at hker
  have h0 := congrFun hker 0
  have h1 : e.2.2 1 = 1 := congrFun hpe 1
  simp [saddlePoint, Total.toAmbient, h1] at h0

/-- Away from the crossing the projection to the extended simplex is submersive. -/
theorem saddle_submersion {x : Total 1 1 1} (hx : x ∈ saddle) (hne : x ≠ saddlePoint) :
    IsSubmersiveOnAt (1 + 1) (Total.toAmbient '' saddle) (simplexProj 1 1 1)
      (simplexDirection 1) x.toAmbient := by
  refine ⟨⟨x, hx, rfl⟩, 2, saddleEquation, by rw [finrank_coords], saddle_isLocalEquation hx,
    fun e he => ?_, fun w hw => ?_⟩
  · rw [fderiv_saddleEquation] at he
    exact (mem_simplexDirection _).2 (by simpa [simplexProj, Fin.sum_univ_two] using congrFun he 1)
  · have hw' : w 0 + w 1 = 0 := by simpa [Fin.sum_univ_two] using (mem_simplexDirection w).1 hw
    rcases eq_or_ne (x.1 0) 0 with hu | hu
    · have ht : x.2.1 0 ≠ 0 := by
        intro ht
        refine hne ?_
        have h1 : x.2.2.1 1 = 2 := by have := hx.2; rw [hu, ht] at this; linarith
        have hs := x.2.2.2
        rw [Fin.sum_univ_two] at hs
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
          (Subtype.ext (funext fun i => ?_)))
        · rw [Fin.fin_one_eq_zero i]; exact hu
        · rw [Fin.fin_one_eq_zero i]; exact ht
        · fin_cases i <;> simp [saddlePoint] <;> linarith
      refine ⟨(0, fun _ => -w 1 / (2 * x.2.1 0), w), ?_, rfl⟩
      rw [fderiv_saddleEquation]
      funext i
      fin_cases i
      · simp [Total.toAmbient]
        field_simp
        ring
      · simpa using hw'
    · refine ⟨(fun _ => w 1 / (2 * x.1 0), 0, w), ?_, rfl⟩
      rw [fderiv_saddleEquation]
      funext i
      fin_cases i
      · simp [Total.toAmbient]
        field_simp
        ring
      · simpa using hw'

/-- Over both intervals the surface is submersed onto the box coordinate and the simplex. -/
theorem saddle_cut_submersive (i : Fin 1) (j : Fin 2) {x : Total 1 1 1} (hx : x ∈ saddle)
    (h1 : (saddleBox i).a j x.2.2 ≤ x.2.1 i) (h2 : x.2.1 i ≤ (saddleBox i).b j x.2.2) :
    IsSubmersiveOnAt (1 + 1) (Total.toAmbient '' saddle) (cutProj 1 1 1 i)
      (Submodule.prod ⊤ (simplexDirection 1)) x.toAmbient := by
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  have hw : saddleReach x.2.2 ^ 2 ≤ x.2.1 0 ^ 2 := by
    have hpos : 0 < saddleReach x.2.2 := by unfold saddleReach; positivity
    fin_cases j <;> simp [saddleBox] at h1 h2 <;> nlinarith
  have hu : x.1 0 ≠ 0 := by
    intro hu
    have := hx.2
    rw [hu] at this
    have hw' : ((x.2.2.1 1 - 2) ^ 2 + 2) ^ 2 ≤ x.2.1 0 ^ 2 := hw
    nlinarith [sq_nonneg (x.2.2.1 1 - 2 + 1), sq_nonneg ((x.2.2.1 1 - 2) ^ 2)]
  refine ⟨⟨x, hx, rfl⟩, 2, saddleEquation, by rw [finrank_coords], saddle_isLocalEquation hx,
    fun e he => ?_, fun w hw => ?_⟩
  · rw [fderiv_saddleEquation] at he
    exact ⟨trivial, (mem_simplexDirection _).2
      (by simpa [cutProj, Fin.sum_univ_two] using congrFun he 1)⟩
  · have hw' : w.2 0 + w.2 1 = 0 := by
      simpa [Fin.sum_univ_two] using (mem_simplexDirection w.2).1 hw.2
    let a : ℝ := w.1 ⟨0, le_rfl⟩
    refine ⟨(fun _ => (w.2 1 + 2 * x.2.1 0 * a) / (2 * x.1 0), fun _ => a, w.2), ?_,
      Prod.ext (funext fun q => ?_) rfl⟩
    · rw [fderiv_saddleEquation]
      funext i
      fin_cases i
      · simp [Total.toAmbient]
        field_simp
        ring
      · simpa using hw'
    · show a = w.1 q
      exact congrArg w.1 (Subtype.ext (Subsingleton.elim _ _))

/-- The equation of the surface cuts out a closed set of `ℝ × ℝ × |Δ¹|_e`. -/
theorem isClosed_saddleLevel :
    IsClosed {y : Total 1 1 1 | y.1 0 ^ 2 - y.2.1 0 ^ 2 = y.2.2.1 1 - 2} :=
  isClosed_eq (((continuous_apply 0).comp continuous_fst).pow 2 |>.sub
    (((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).pow 2))
    (((continuous_apply (1 : Fin 2)).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).sub continuous_const)

/-- The surface is closed in `ℝ` times the boxes. -/
theorem saddle_isClosed (x : Total 1 1 1) (hx : x ∈ closure saddle)
    (hbox : x.2 ∈ boxFamily saddleBox) : x ∈ saddle := by
  refine ⟨hbox, ?_⟩
  exact closure_minimal (fun y hy => hy.2) isClosed_saddleLevel hx

/-- The surface is proper over the boxes. -/
theorem saddle_proper (K : Set ((Fin 1 → ℝ) × ExtSimplex 1)) (hK : K ⊆ boxFamily saddleBox)
    (hKc : IsCompact K) : IsCompact (saddle ∩ Prod.snd ⁻¹' K) := by
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
    (f := fun q : (Fin 1 → ℝ) × ExtSimplex 1 => q.1 0 ^ 2 + q.2.1 1 - 2)
    ((((continuous_apply 0).comp continuous_fst).pow 2).add ((continuous_apply (1 : Fin 2)).comp
      (continuous_subtype_val.comp continuous_snd)) |>.sub continuous_const).continuousOn
  refine ((isCompact_closedBall (0 : Fin 1 → ℝ) (C + 1)).prod hKc).of_isClosed_subset ?_ ?_
  · have h : saddle ∩ Prod.snd ⁻¹' K =
        {y : Total 1 1 1 | y.1 0 ^ 2 - y.2.1 0 ^ 2 = y.2.2.1 1 - 2} ∩ Prod.snd ⁻¹' K := by
      ext y
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hK h.2, h.1⟩, h.2⟩⟩
    rw [h]
    exact isClosed_saddleLevel.inter (hKc.isClosed.preimage continuous_snd)
  · rintro y ⟨⟨-, hy⟩, hyK⟩
    refine ⟨?_, hyK⟩
    have h := (le_abs_self _).trans (hC y.2 hyK)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y.2 hyK)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|y.1 0| - 1), sq_abs (y.1 0)]

/-- Each member of the surface is bounded. -/
theorem saddle_isBounded_fibre (s : ExtSimplex 1) :
    Bornology.IsBounded (Prod.fst '' {x : Total 1 1 1 | x ∈ saddle ∧ x.2.2 = s}) := by
  refine isBounded_iff_forall_norm_le.2 ⟨(saddleReach s + 1) ^ 2 + |s.1 1 - 2| + 1, ?_⟩
  rintro v ⟨x, ⟨⟨hbox, hx⟩, rfl⟩, rfl⟩
  have hb := hbox 0
  simp [saddleBox] at hb
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|x.1 0| - 1), sq_abs (x.1 0), le_abs_self (x.2.2.1 1 - 2)]

end CobordismLurie.FamilyExamples
