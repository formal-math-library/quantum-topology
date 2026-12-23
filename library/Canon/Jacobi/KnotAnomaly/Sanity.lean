/-
Tests for the Bott–Taubes anomaly.
-/
import Canon.Jacobi.KnotAnomaly
import Canon.Lemmas.FurtherTheory.AnomalyParity
import Canon.Lemmas.Jacobi.Invariance.Clauses
import Canon.Lemmas.Jacobi.Invariance.DisconnectedLine
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Jacobi.LineFormValues
import Canon.Lemmas.Jacobi.NamingOrbits
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Perm

/-!
# Tests for `Canon.Jacobi.KnotAnomaly`

* one chord on the lines: the bundle is the sphere of directions and the form its area form;
* its integral is one, and the anomaly begins with the chord;
* configurations out of order or with coinciding points are none, and the bundle of every diagram
  is open in its coordinates;
* each configuration has one representative modulo translations along its line and homotheties;
* the anomaly is the sum over the classes of diagrams, each divided by its automorphisms;
* the form ignores the directions of the edges and changes sign with a vertex orientation, so
  integral times class does not see the orientations; the integrals converge absolutely;
* all lines contribute alike to the integral; it vanishes in even degrees and for diagrams that are
  not connected;
* the value of the form on a diagram with two trivalent vertices and four legs; in even degrees
  the anomaly vanishes.
-/

noncomputable section

namespace Jacobi.KnotAnomalySanity

open Diagram

/-- One chord. -/
def chord : Diagram (Fin 0) (Fin (0 + 2)) where
  pair := Equiv.swap (Sum.inr 0) (Sum.inr 1)
  pair_pair := Equiv.swap_apply_self _ _
  pair_ne := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · fin_cases l <;> simp

/-- Three legs on the line, one of them joined to a trivalent vertex by each slot. -/
def tripod : Diagram (Fin 1) (Fin (1 + 2)) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr 1) *
    Equiv.swap (Sum.inl (0, 2)) (Sum.inr 2)
  pair_pair := by decide
  pair_ne := by decide

/-- Value: the form of one chord is the area form of mass one in spherical coordinates. -/
theorem density_chord (c : (ℝ × ℝ) × (Fin 0 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) :
    chord.anomalyDensity c = Real.sin c.1.1 / (4 * Real.pi) :=
  anomalyDensity_singleChord c

/-- Example: for one chord every direction of the chart is a configuration, and nothing else. -/
theorem mem_domain_chord (c : (ℝ × ℝ) × (Fin 0 → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3))) :
    c ∈ chord.anomalyDomain ↔
      c.1.1 ∈ Set.Ioo 0 Real.pi ∧ c.1.2 ∈ Set.Ioo 0 (2 * Real.pi) := by
  show c ∈ anomalyDomain (m := 0) singleChord ↔ _
  rw [anomalyDomain_singleChord]
  simp [Set.mem_prod]

/-- A polar angle beyond a half turn names no configuration: the sphere is covered once. -/
theorem not_mem_domain_chord_of_pi_lt (v : Fin 0 → ℝ)
    (y : Fin 0 → EuclideanSpace ℝ (Fin 3)) :
    (((4 : ℝ), (1 : ℝ)), v, y) ∉ chord.anomalyDomain := fun h => by
  have h4 : (4 : ℝ) < Real.pi := h.1.1.2
  linarith [Real.pi_lt_four]

/-- Non-example: the azimuth stays below `2π`. -/
theorem not_mem_domain_chord (v : Fin 0 → ℝ) (y : Fin 0 → EuclideanSpace ℝ (Fin 3)) :
    ((1, 7), v, y) ∉ chord.anomalyDomain := fun h => by
  have h2 : (7 : ℝ) < 2 * Real.pi := h.1.2.2
  linarith [Real.pi_lt_d2]

/-- Non-example: an inner leg lies between the first and the last. -/
theorem not_mem_domain_tripod (q : ℝ × ℝ) (y : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    (q, ![2], y) ∉ tripod.anomalyDomain := fun h => by
  have h1 := h.2.1 (show (1 : Fin 3) < 2 by decide)
  simp [lineParameter] at h1

/-- Non-example: a trivalent vertex at the first leg is no configuration. -/
theorem not_mem_domain_collision (q : ℝ × ℝ) (v : Fin 1 → ℝ) :
    (q, v, fun _ => 0) ∉ tripod.anomalyDomain := fun h => by
  have := h.2.2 (show linePosition (q, v, fun _ => 0) (Sum.inl 0) =
    linePosition (q, v, fun _ => 0) (Sum.inr (0 : Fin 3)) by simp [linePosition, lineParameter])
  simp at this

/-- Example: three legs in order and a vertex off the line are a configuration. -/
theorem mem_domain_tripod :
    ((1, 1), ![2⁻¹], fun _ => !₂[0, 0, 5]) ∈ tripod.anomalyDomain := by
  have h0 : lineParameter (![2⁻¹] : Fin 1 → ℝ) (0 : Fin 3) = 0 := rfl
  have h1 : lineParameter (![2⁻¹] : Fin 1 → ℝ) (1 : Fin 3) = 2⁻¹ := by simp [lineParameter]
  have h2 : lineParameter (![2⁻¹] : Fin 1 → ℝ) (2 : Fin 3) = 1 := by simp [lineParameter]
  refine ⟨⟨⟨one_pos, by linarith [Real.pi_gt_three]⟩, one_pos, by linarith [Real.pi_gt_three]⟩,
    ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [h0, h1, h2]
    norm_num
  · have hs : Real.sin 1 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'
    have hc : Real.cos 1 ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).ne'
    intro a b e
    have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) e
    have e2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) e
    rcases a with v | a <;> rcases b with w | b
    · exact congrArg _ (Subsingleton.elim v w)
    all_goals
      first
        | (fin_cases a <;> fin_cases b) | fin_cases a | fin_cases b
    all_goals simp [linePosition, lineDirection, h0, h1, h2, hs, hc] at e0 e2 ⊢

/-- Example: a vertex on the line between two legs is a configuration, only distinctness being
asked of the points. -/
theorem mem_domain_tripod_vertex_on_line :
    ((1, 1), ![2⁻¹], fun _ => (3 / 4 : ℝ) • lineDirection (1, 1)) ∈ tripod.anomalyDomain := by
  have h0 : lineParameter (![2⁻¹] : Fin 1 → ℝ) (0 : Fin 3) = 0 := rfl
  have h1 : lineParameter (![2⁻¹] : Fin 1 → ℝ) (1 : Fin 3) = 2⁻¹ := by simp [lineParameter]
  have h2 : lineParameter (![2⁻¹] : Fin 1 → ℝ) (2 : Fin 3) = 1 := by simp [lineParameter]
  refine ⟨⟨⟨one_pos, by linarith [Real.pi_gt_three]⟩, one_pos, by linarith [Real.pi_gt_three]⟩,
    ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [h0, h1, h2]
    norm_num
  · have hd : lineDirection ((1 : ℝ), (1 : ℝ)) ≠ 0 := fun e => by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) e
      simp [lineDirection] at h0
      nlinarith [Real.sin_sq_add_cos_sq (1 : ℝ), h0]
    have hpos : linePosition ((((1 : ℝ), (1 : ℝ))), (![2⁻¹] : Fin 1 → ℝ),
        fun _ : Fin 1 => (3 / 4 : ℝ) • lineDirection (1, 1)) =
        fun a => Sum.elim (fun _ : Fin 1 => (3 / 4 : ℝ)) (lineParameter (![2⁻¹] : Fin 1 → ℝ)) a •
          lineDirection (1, 1) := by
      funext a
      rcases a with v | l <;> rfl
    intro a b e
    rw [hpos] at e
    have e' := smul_left_injective ℝ hd e
    rcases a with v | a <;> rcases b with w | b
    · exact congrArg _ (Subsingleton.elim v w)
    all_goals
      first
        | (fin_cases a <;> fin_cases b) | fin_cases a | fin_cases b
    all_goals simp [h0, h1, h2] at e' ⊢
    all_goals norm_num at e'

/-- Property: the bundle is open in its coordinates. -/
theorem isOpen_domain {t m : ℕ} (D : Diagram (Fin t) (Fin (m + 2))) :
    IsOpen D.anomalyDomain := by
  have hp : ∀ l : Fin (m + 2), Continuous fun
      c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)) =>
        lineParameter c.2.1 l := by
    intro l
    cases l using Fin.cases with
    | zero => simpa [lineParameter] using continuous_const
    | succ i =>
      cases i using Fin.lastCases with
      | last => simpa [lineParameter] using continuous_const
      | cast j =>
        simp only [lineParameter, Fin.cons_succ, Fin.snoc_castSucc]
        exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  have hd : Continuous fun c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)) =>
      lineDirection c.1 := by
    unfold lineDirection
    fun_prop
  have hx : ∀ a, Continuous fun
      c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)) => linePosition c a := by
    rintro (v | l)
    · exact (continuous_apply v).comp (continuous_snd.comp continuous_snd)
    · exact (hp l).smul hd
  refine ((isOpen_Ioo.prod isOpen_Ioo).preimage continuous_fst).inter (IsOpen.inter ?_ ?_)
  · show IsOpen {c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)) |
      StrictMono (lineParameter c.2.1)}
    simp only [Fin.strictMono_iff_lt_succ, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hp _) (hp _)
  · show IsOpen {c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)) |
      Function.Injective (linePosition c)}
    rw [show {c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)) |
        Function.Injective (linePosition c)} =
        ⋂ (a) (b) (_ : a ≠ b), {c | linePosition c a ≠ linePosition c b} by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h a b hab e => hab (h e), fun h a b e => by
        by_contra hab; exact h a b hab e⟩]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (hx a) (hx b)

/-- **The bundle is that of the configurations modulo translations along the line and positive
homotheties**: distinct points, the legs in their order on the line of a direction of the chart,
have exactly one representative in it. -/
theorem existsUnique_representative {t m : ℕ} (D : Diagram (Fin t) (Fin (m + 2))) {q : ℝ × ℝ}
    (hq : q ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) {s : Fin (m + 2) → ℝ}
    (hs : StrictMono s) {x : Fin t → EuclideanSpace ℝ (Fin 3)}
    (hx : Function.Injective (Sum.elim x fun l => s l • lineDirection q)) :
    ∃! c, c ∈ D.anomalyDomain ∧ c.1 = q ∧ ∃ a b : ℝ, 0 < a ∧ ∀ v, linePosition c v =
      a • Sum.elim x (fun l => s l • lineDirection q) v + b • lineDirection q := by
  have hd : 0 < s (Fin.last (m + 1)) - s 0 := sub_pos.2 (hs Fin.last_pos)
  have hu : lineDirection q ≠ 0 := norm_ne_zero_iff.1 (norm_lineDirection q ▸ one_ne_zero)
  set d := s (Fin.last (m + 1)) - s 0
  have hlast : ∀ v : Fin m → ℝ, lineParameter v (Fin.last (m + 1)) = 1 := fun v => by
    rw [lineParameter, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  have hpar : lineParameter (fun i : Fin m => d⁻¹ * s i.castSucc.succ + -(d⁻¹ * s 0)) =
      fun l => d⁻¹ * s l + -(d⁻¹ * s 0) := by
    funext l
    refine Fin.cases (by simp [lineParameter]) (fun l => ?_) l
    refine Fin.lastCases ?_ (fun l => by simp [lineParameter]) l
    rw [Fin.succ_last, hlast]
    linear_combination -inv_mul_cancel₀ hd.ne'
  have hpos : ∀ v, linePosition (q, fun i : Fin m => d⁻¹ * s i.castSucc.succ + -(d⁻¹ * s 0),
      fun j => d⁻¹ • x j + (-(d⁻¹ * s 0)) • lineDirection q) v =
        d⁻¹ • Sum.elim x (fun l => s l • lineDirection q) v +
          (-(d⁻¹ * s 0)) • lineDirection q := by
    rintro (j | l)
    · rfl
    · simp only [linePosition, Sum.elim_inr, hpar]
      module
  refine ⟨_, ⟨⟨hq, ?_, fun v w h => hx ?_⟩, rfl, _, _, inv_pos.2 hd, hpos⟩, ?_⟩
  · rw [hpar]
    exact fun i j h => by simpa using mul_lt_mul_of_pos_left (hs h) (inv_pos.2 hd)
  · rw [hpos, hpos] at h
    exact smul_right_injective _ (inv_pos.2 hd).ne' (add_right_cancel h)
  · rintro ⟨q', v, y⟩ ⟨-, rfl, a, b, -, h⟩
    have hl : ∀ l, lineParameter v l = a * s l + b := fun l => by
      have := h (Sum.inr l)
      simp only [linePosition, Sum.elim_inr, smul_smul, ← add_smul] at this
      exact smul_left_injective ℝ hu this
    have h₀ : 0 = a * s 0 + b := hl 0
    have h₁ : 1 = a * s (Fin.last (m + 1)) + b := (hlast v).symm.trans (hl _)
    have ha : a = d⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination h₀ - h₁)
    have hb : b = -(d⁻¹ * s 0) := by linear_combination -h₀ - s 0 * ha
    subst ha hb
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => h (Sum.inl j)))
    simpa [lineParameter] using hl i.castSucc.succ

/-- Value: one chord has integral one. -/
theorem integral_chord : chord.anomalyIntegral = 1 :=
  anomalyIntegral_singleChord

/-- Value: the namings are the namings of the vertices and of the slots at each of them. -/
theorem lineNamingCount_eq_card (t : ℕ) :
    lineNamingCount t = Fintype.card (Equiv.Perm (Fin t) × (Fin t → Equiv.Perm (Fin 3))) := by
  simp [lineNamingCount, Fintype.card_perm, Nat.factorial]

/-- Value: two vertices have `72` namings. -/
theorem lineNamingCount_two : lineNamingCount 2 = 72 := by decide

section Properties

open MeasureTheory

variable {t m : ℕ}

/-- Property: the form does not depend on the directions given to the edges. -/
theorem density_eq_directionFormValue (D : Diagram (Fin t) (Fin (m + 2)))
    {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))} (hT : D.IsEdgeDirection T)
    (c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    D.anomalyDensity c = D.directionFormValue T (linePosition c) (lineFrame c) :=
  Invariance.directionFormValue_tails D (Invariance.isEdgeDirection_edgeTails D) hT _ _

/-- Property: the reversed orientation of a trivalent vertex changes the sign of the form. -/
theorem density_reverseVertex (D : Diagram (Fin t) (Fin (m + 2))) (v : Fin t)
    (c : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    (D.reverseVertex v).anomalyDensity c = -D.anomalyDensity c := by
  set g : Equiv.Perm (HalfEdge (Fin t) (Fin (m + 2))) :=
    Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) with hg
  have hv : ∀ h, vertexOf (g h) = vertexOf h := by
    intro h
    rcases eq_or_ne h (Sum.inl (v, 1)) with rfl | h1
    · simp [hg, vertexOf]
    rcases eq_or_ne h (Sum.inl (v, 2)) with rfl | h2
    · simp [hg, vertexOf]
    rw [hg, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hT := Invariance.isEdgeDirection_edgeTails D
  show (D.map g).anomalyDensity c = _
  rw [density_eq_directionFormValue _ (Invariance.isEdgeDirection_map g hT)]
  refine (Invariance.directionFormValue_map (φ := id) hv D _ _ _).trans ?_
  simp only [Function.comp_id]
  refine (Invariance.directionFormValue_perm D hT _ (lineFrame c) g).trans ?_
  rw [hg, Equiv.Perm.sign_swap (by simp)]
  simp [anomalyDensity]

/-- Property: the reversed orientation of a vertex changes the sign of the integral. -/
theorem integral_reverseVertex (D : Diagram (Fin t) (Fin (m + 2))) (v : Fin t) :
    (D.reverseVertex v).anomalyIntegral = -D.anomalyIntegral := by
  simp only [anomalyIntegral, density_reverseVertex, integral_neg]
  rfl

/-- Property: integral times class does not depend on the orientations of the vertices, so the
sum in the anomaly is over diagrams without vertex orientation. -/
theorem integral_smul_class_reverseVertex (D : Diagram (Fin t) (Fin (m + 2))) (v : Fin t) :
    (D.reverseVertex v).anomalyIntegral • (D.reverseVertex v).closedClass ℝ =
      D.anomalyIntegral • D.closedClass ℝ := by
  rw [integral_reverseVertex, Invariance.closedClass_reverseVertex, neg_smul_neg]

/-- Property: for a diagram without small loop, with any number of trivalent vertices, the
integral converges absolutely. -/
theorem integrableOn_density (D : Diagram (Fin t) (Fin (m + 2))) (hD : D.IsLoopFree) :
    IntegrableOn D.anomalyDensity D.anomalyDomain :=
  Invariance.anomaly_clause D hD

/-- Property: every line contributes alike, so the integral is the area of the sphere times the
integral over the configurations on any one line, for one unit of area there. -/
theorem integral_eq_fibre (D : Diagram (Fin t) (Fin (m + 2))) {q : ℝ × ℝ}
    (hq : q ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) :
    D.anomalyIntegral = 4 * Real.pi *
      ((Real.sin q.1)⁻¹ * ∫ p in {p | (q, p) ∈ D.anomalyDomain}, D.anomalyDensity (q, p)) :=
  FurtherTheory.KnotAnomaly.anomalyIntegral_eq_fibre D hq

/-- Property: a diagram with `4 n` vertices has integral zero, by a mirror through the line. -/
theorem integral_eq_zero_of_even_degree (D : Diagram (Fin t) (Fin (m + 2))) (n : ℕ)
    (hn : t + (m + 2) = 2 * (2 * n)) : D.anomalyIntegral = 0 :=
  FurtherTheory.KnotAnomaly.anomalyIntegral_eq_zero_of_even D hn (even_two_mul n)

/-- Property: a diagram that is not connected has integral zero, as one part can move along the
line or grow without any change of the directions. -/
theorem integral_eq_zero_of_not_connected (D : Diagram (Fin t) (Fin (m + 2)))
    (hD : ¬D.Connected) : D.anomalyIntegral = 0 :=
  Invariance.anomalyIntegral_eq_zero_of_not_connected hD

/-- Property: two or more chords give zero, as their directions all are that of the line. -/
theorem density_chords (D : Diagram (Fin 0) (Fin (m + 1 + 2)))
    (c : (ℝ × ℝ) × (Fin (m + 1) → ℝ) × (Fin 0 → EuclideanSpace ℝ (Fin 3)))
    (hc : c ∈ D.anomalyDomain) : D.anomalyDensity c = 0 := by
  set ξ : Fin 0 ⊕ Fin (m + 1 + 2) → Convergence.Space := Pi.single (Sum.inr 1) (lineDirection c.1)
  have hx : lineDirection c.1 ≠ 0 := fun e => by simpa [e] using norm_lineDirection c.1
  have h0 : (0 : Fin (m + 1 + 2)) ≠ 1 := by simp
  have h1 : Fin.last (m + 1 + 1) ≠ (1 : Fin (m + 1 + 2)) := by simp [Fin.ext_iff]
  have hinj : ∀ a b, a ≠ b → lineParameter c.2.1 a ≠ lineParameter c.2.1 b :=
    fun a b hab e => hab (hc.2.1.injective e)
  refine Invariance.anomalyDensity_eq_zero_of_motion D c ξ (fun e => hx ?_)
    (by simp [ξ, h0]) (by simp [ξ, h1]) (fun l => ?_) fun h => ?_
  · simpa [ξ] using congrFun e (Sum.inr 1)
  · refine ⟨if l = 1 then 1 else 0, ?_⟩
    rcases eq_or_ne l 1 with rfl | hl <;> simp [ξ, *]
  · rcases hp : D.pair h with ⟨v, -⟩ | a
    · exact v.elim0
    rcases h with ⟨v, -⟩ | b
    · exact v.elim0
    have hab : a ≠ b := fun e => D.pair_ne (Sum.inr b) (by rw [hp, e])
    refine ⟨((if a = 1 then 1 else 0) - (if b = 1 then 1 else 0)) /
      (lineParameter c.2.1 a - lineParameter c.2.1 b), ?_⟩
    simp only [linePosition, vertexOf, Sum.elim_inr, ← sub_smul, smul_smul]
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 (hinj a b hab))]
    rcases eq_or_ne a 1 with rfl | ha <;> rcases eq_or_ne b 1 with rfl | hb <;> simp [ξ, *]

/-- Property: a trivalent vertex joined to three legs gives zero: the three directions lie in
a plane with the line, so they depend on five parameters only. -/
theorem density_tripods (D : Diagram (Fin 1) (Fin (1 + 2))) (hD : D.IsLoopFree)
    (c : (ℝ × ℝ) × (Fin 1 → ℝ) × (Fin 1 → EuclideanSpace ℝ (Fin 3)))
    (hc : c ∈ D.anomalyDomain) : D.anomalyDensity c = 0 := by
  set x := lineDirection c.1 with hx
  set y := c.2.2 0 with hy
  set u := lineParameter c.2.1 1 with hu
  have hu0 : 0 < u := hc.2.1 (show (0 : Fin 3) < 1 by decide)
  have hu1 : u < 1 := by
    have h := hc.2.1 (show (1 : Fin 3) < 2 by decide)
    rwa [← hu, show lineParameter c.2.1 2 = 1 from rfl] at h
  have hs : Real.sin c.1.1 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hc.1.1.1 hc.1.1.2).ne'
  -- `y = p x + d` with `d` across the line
  set p := y 0 * x 0 + y 1 * x 1 + y 2 * x 2 with hp
  set dθ := lineDirectionTheta c.1 with hdθ
  set dφ := lineDirectionPhi c.1 with hdφ
  set A := y 0 * dθ 0 + y 1 * dθ 1 + y 2 * dθ 2 with hA
  set B := (y 0 * dφ 0 + y 1 * dφ 1 + y 2 * dφ 2) / Real.sin c.1.1 ^ 2 with hB
  have hdec : y = p • x + (A • dθ + B • dφ) := by
    have e1 := Real.sin_sq_add_cos_sq c.1.1
    have e2 := Real.sin_sq_add_cos_sq c.1.2
    have hBs : B * Real.sin c.1.1 = y 1 * Real.cos c.1.2 - y 0 * Real.sin c.1.2 := by
      simp [hB, hdφ, lineDirectionPhi]
      field_simp
      ring
    ext i
    fin_cases i <;>
      simp [hp, hA, hx, hdθ, hdφ, lineDirection, lineDirectionTheta, lineDirectionPhi]
    · linear_combination (-(y 0 * Real.cos c.1.2 ^ 2) -
          y 1 * Real.sin c.1.2 * Real.cos c.1.2) * e1 - y 0 * e2 + Real.sin c.1.2 * hBs
    · linear_combination (-(y 1 * Real.sin c.1.2 ^ 2) -
          y 0 * Real.sin c.1.2 * Real.cos c.1.2) * e1 - y 1 * e2 - Real.cos c.1.2 * hBs
    · linear_combination (-(y 2)) * e1
  clear_value p A B
  have hlegs : ∀ i, ∃ l, D.pair (Sum.inl (0, i)) = Sum.inr l := by
    intro i
    rcases h : D.pair (Sum.inl (0, i)) with ⟨w, j⟩ | l
    · exact absurd (by rw [h, Subsingleton.elim w 0]; rfl) (hD (Sum.inl (0, i)))
    · exact ⟨l, rfl⟩
  choose f hf using hlegs
  have hfb : Function.Bijective f := Finite.injective_iff_bijective.1 fun i j e => by
    have h1 : D.pair (Sum.inl (0, i)) = D.pair (Sum.inl (0, j)) := by rw [hf, hf, e]
    simpa using (Function.LeftInverse.injective D.pair_pair) h1
  rw [anomalyDensity, Convergence.directionFormValue_eq_pairForm D
    (Invariance.isEdgeDirection_edgeTails D)]
  refine mul_eq_zero_of_right _ ?_
  -- the motion of the vertex, of the inner leg and of the line that keeps every direction
  refine Convergence.pairForm_eq_zero_of_radial _ _ _ _ _
    (Sum.elim (fun a => (1 - p) * y a.2) ![A, u * (1 - u), B]) (a := Sum.inr 1)
    (show u * (1 - u) ≠ 0 from mul_ne_zero hu0.ne' (by linarith)) fun h _ => ?_
  set ξ := ∑ b, Sum.elim (fun a => (1 - p) * y a.2) ![A, u * (1 - u), B] b • lineFrame c b
  have hlast : lineParameter c.2.1 2 = 1 := rfl
  have hξy : ξ (Sum.inl 0) = (1 - p) • y := by
    simp [ξ, Fintype.sum_sum_type, Fintype.sum_prod_type, lineFrame, Fin.sum_univ_three]
    ext i; fin_cases i <;> simp
  have hξl : ∀ l, ξ (Sum.inr l) = (if l = 1 then u * (1 - u) else 0) • x +
      lineParameter c.2.1 l • (A • dθ + B • dφ) := by
    intro l
    fin_cases l <;>
      simp [ξ, Fintype.sum_sum_type, Fintype.sum_prod_type, lineFrame, Fin.sum_univ_three,
        ← hx, ← hdθ, ← hdφ, lineParameter] <;>
      module
  have hedge : ∀ l, ∃ r : ℝ, ξ (Sum.inr l) - ξ (Sum.inl 0) =
      r • (linePosition c (Sum.inr l) - linePosition c (Sum.inl 0)) := by
    intro l
    rw [hξy, hξl]
    simp only [linePosition, Sum.elim_inl, Sum.elim_inr, ← hx, ← hy]
    fin_cases l
    · exact ⟨1 - p, by simp [lineParameter]⟩
    · refine ⟨1 - p - u, ?_⟩
      show (if (1 : Fin 3) = 1 then u * (1 - u) else 0) • x + u • (A • dθ + B • dφ) - (1 - p) • y =
        (1 - p - u) • (u • x - y)
      rw [if_pos rfl, hdec]
      module
    · refine ⟨-p, ?_⟩
      show (if (2 : Fin 3) = 1 then u * (1 - u) else 0) • x +
        lineParameter c.2.1 2 • (A • dθ + B • dφ) - (1 - p) • y =
          (-p) • (lineParameter c.2.1 2 • x - y)
      rw [if_neg (by decide), hlast, hdec]
      module
  rcases h with ⟨v, i⟩ | l
  · rw [Subsingleton.elim v 0]
    obtain ⟨r, hr⟩ := hedge (f i)
    exact ⟨r, by simpa [Convergence.edgeVelocity, hf i, vertexOf] using hr⟩
  · obtain ⟨i, rfl⟩ := hfb.2 l
    obtain ⟨r, hr⟩ := hedge (f i)
    have e : D.pair (Sum.inr (f i)) = Sum.inl (0, i) := by rw [← hf i, D.pair_pair]
    refine ⟨r, ?_⟩
    simp only [Convergence.edgeVelocity, e, vertexOf, LinearMap.sub_apply, LinearMap.proj_apply]
    rw [← neg_sub, hr, ← smul_neg, neg_sub]

/-- Property: two trivalent vertices and two legs give zero: two edges are parallel, and their
four half-edges see only the three velocities of one difference. -/
theorem density_bubbles (D : Diagram (Fin 2) (Fin (0 + 2))) (hD : D.IsLoopFree)
    (c : (ℝ × ℝ) × (Fin 0 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 3))) :
    D.anomalyDensity c = 0 := by
  classical
  have hv : ∀ (v w : Fin 2), w ≠ v → w = v + 1 := by decide
  obtain ⟨v, i, j, hij, ⟨a, ha⟩, ⟨b, hb⟩⟩ : ∃ v i j, i ≠ j ∧
      (∃ a, D.pair (Sum.inl (v, i)) = Sum.inl (v + 1, a)) ∧
      ∃ b, D.pair (Sum.inl (v, j)) = Sum.inl (v + 1, b) := by
    by_contra! hno
    have hB : ∀ F : Fin 3 → Bool, (∃ i j, i ≠ j ∧ F i = true ∧ F j = true) ∨
        ∃ i j, i ≠ j ∧ F i = false ∧ F j = false := by decide
    have h2 : ∀ v, ∃ i j, i ≠ j ∧
        (∃ l, D.pair (Sum.inl (v, i)) = Sum.inr l) ∧ ∃ l, D.pair (Sum.inl (v, j)) = Sum.inr l := by
      intro v
      have hslot : ∀ i, (D.pair (Sum.inl (v, i))).isLeft = true →
          ∃ a, D.pair (Sum.inl (v, i)) = Sum.inl (v + 1, a) := fun i hi => by
        obtain ⟨⟨w, a⟩, h⟩ := Sum.isLeft_iff.1 hi
        have : w ≠ v := fun e => hD (Sum.inl (v, i)) (by rw [h, e]; rfl)
        exact ⟨a, by rw [h, hv v w this]⟩
      rcases hB fun i => (D.pair (Sum.inl (v, i))).isLeft with ⟨i, j, hij, hi, hj⟩ |
          ⟨i, j, hij, hi, hj⟩
      · obtain ⟨b, hb⟩ := hslot j hj
        exact absurd hb (hno v i j hij (hslot i hi) b)
      · exact ⟨i, j, hij, Sum.isRight_iff.1 (by simpa using hi),
          Sum.isRight_iff.1 (by simpa using hj)⟩
    choose i j hij hl hl' using h2
    choose l hl using hl
    choose l' hl' using hl'
    have hinj : Function.Injective fun q : Fin 2 × Bool => if q.2 then l q.1 else l' q.1 := by
      rintro ⟨v, q⟩ ⟨w, r⟩ e
      have hp := (Function.LeftInverse.injective D.pair_pair :)
      cases q <;> cases r <;> simp only [Bool.false_eq_true, if_false, if_true] at e
      · have := hp ((hl' v).trans (e ▸ (hl' w).symm))
        simp_all
      · have := hp ((hl' v).trans (e ▸ (hl w).symm))
        simp only [Sum.inl.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, h⟩ := this
        exact absurd h.symm (hij v)
      · have := hp ((hl v).trans (e ▸ (hl' w).symm))
        simp only [Sum.inl.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, h⟩ := this
        exact absurd h (hij v)
      · have := hp ((hl v).trans (e ▸ (hl w).symm))
        simp_all
    simpa using Fintype.card_le_of_injective _ hinj
  rw [anomalyDensity, Convergence.directionFormValue_eq_pairForm D
    (Invariance.isEdgeDirection_edgeTails D)]
  refine mul_eq_zero_of_right _ ?_
  let S : Finset (HalfEdge (Fin 2) (Fin (0 + 2))) :=
    {Sum.inl (v, i), Sum.inl (v, j), Sum.inl (v + 1, a), Sum.inl (v + 1, b)}
  have hvv : v + 1 ≠ v := (by decide : ∀ w : Fin 2, w + 1 ≠ w) v
  have ha' : D.pair (Sum.inl (v + 1, a)) = Sum.inl (v, i) := by rw [← ha, D.pair_pair]
  have hb' : D.pair (Sum.inl (v + 1, b)) = Sum.inl (v, j) := by rw [← hb, D.pair_pair]
  have hab : a ≠ b := fun e =>
    hij (Prod.ext_iff.1 (Sum.inl_injective ((e ▸ ha').symm.trans hb'))).2
  have hcard : Fintype.card {h // h ∈ S} = 4 := by
    rw [Fintype.card_coe]
    simp [S, hij, hvv.symm, hab]
  refine Convergence.pairForm_eq_zero_of_rank (Q := (· ∈ S)) _ _ _ _ _ ?_
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ⊕ Fin (0 + 2) => Convergence.Space)
        (Sum.inl (v + 1))) - LinearMap.proj (Sum.inl v))
    (lt_of_lt_of_eq (b := 4) (by simp)
      (hcard.symm.trans (@Fintype.card_congr _ _ _ (_) (Equiv.refl _))))
    fun h _ hQ z hz => ?_
  · intro h hQ
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQ ⊢
    rcases hQ with rfl | rfl | rfl | rfl <;> simp [ha, hb, ha', hb']
  · simp only [LinearMap.sub_apply, LinearMap.proj_apply, sub_eq_zero] at hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl | rfl <;>
      simp [Convergence.edgeVelocity, ha, hb, ha', hb', vertexOf, hz]

/-- Two trivalent vertices joined by an edge, the first to the legs `0` and `2`, the second to
the legs `1` and `3`. -/
def crossedH : Diagram (Fin 2) (Fin (2 + 2)) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr 2) *
    Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 0)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inr 1) *
    Equiv.swap (Sum.inl (1, 2)) (Sum.inr 3)
  pair_pair := by decide
  pair_ne := by decide

/-- Non-example: two trivalent vertices may not coincide. -/
theorem not_mem_domain_crossedH (q : ℝ × ℝ) (v : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (q, v, fun _ => y) ∉ crossedH.anomalyDomain := fun h => by
  have := h.2.2 (show linePosition (q, v, fun _ => y) (Sum.inl (0 : Fin 2)) =
    linePosition (q, v, fun _ => y) (Sum.inl 1) from rfl)
  simp at this

/-- Non-example: a trivalent vertex may not lie at a leg, even if no edge joins them. -/
theorem not_mem_domain_crossedH_leg (q : ℝ × ℝ) (v : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (q, v, ![v 0 • lineDirection q, y]) ∉ crossedH.anomalyDomain := fun h => by
  have := h.2.2 (show linePosition (q, v, ![v 0 • lineDirection q, y]) (Sum.inl (0 : Fin 2)) =
    linePosition (q, v, ![v 0 • lineDirection q, y]) (Sum.inr (1 : Fin 4)) from rfl)
  simp at this

/-- The half-edges of the crossed `H`. -/
abbrev H₄ : Type := HalfEdge (Fin 2) (Fin (2 + 2))

/-- The configuration at which the crossed `H` is evaluated. -/
def crossedPoint : (ℝ × ℝ) × (Fin 2 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 3)) :=
  ((Real.pi / 2, 0), ![1 / 4, 3 / 4], ![!₂[0, 1, 0], !₂[1, 0, 1]])

/-- The half-edge whose frame vector each half-edge takes. -/
def crossedPerm : Equiv.Perm H₄ :=
  Equiv.swap (Sum.inl (1, 2)) (Sum.inl (1, 0)) * Equiv.swap (Sum.inr 3) (Sum.inl (1, 1)) *
    (Equiv.swap (Sum.inr 0) (Sum.inl (0, 2)) * Equiv.swap (Sum.inl (0, 2)) (Sum.inl (0, 1)))

/-- The velocities of the edges in terms of the coefficients `z` of the frame vectors. -/
def crossedMap : (H₄ → ℝ) →ₗ[ℝ] (H₄ → ℝ) where
  toFun z := Sum.elim
    (fun q => ![![z (Sum.inl (0, 0)), 3 / 4 * z (Sum.inl (0, 1)) + z (Sum.inr 0),
        (z (Sum.inl (1, 2)) - z (Sum.inl (0, 0))) + (z (Sum.inr 3) - z (Sum.inl (0, 2)))],
      ![(z (Sum.inr 3) - z (Sum.inl (0, 2))) + (z (Sum.inl (1, 0)) - z (Sum.inr 0)),
        z (Sum.inr 3) - 1 / 4 * z (Sum.inl (1, 1)), z (Sum.inl (1, 2))]] q.1 q.2)
    ![z (Sum.inr 0),
      (z (Sum.inr 1) - z (Sum.inl (1, 2))) +
        3 / 4 * (1 / 4 * z (Sum.inl (0, 1)) + z (Sum.inl (1, 0))),
      (z (Sum.inr 2) - z (Sum.inl (0, 0))) +
        3 / 4 * (3 / 4 * z (Sum.inl (1, 1)) - z (Sum.inl (0, 2))),
      z (Sum.inr 3) - z (Sum.inl (1, 1))]
  map_add' x y := by
    funext h
    rcases h with ⟨v, i⟩ | l
    · fin_cases v <;> fin_cases i <;> simp <;> ring
    · fin_cases l <;> simp <;> ring
  map_smul' r x := by
    funext h
    rcases h with ⟨v, i⟩ | l
    · fin_cases v <;> fin_cases i <;> simp <;> ring
    · fin_cases l <;> simp <;> ring

/-- The first vector across each edge. -/
def crossedFst : H₄ → Convergence.Space := Sum.elim
  (fun q => ![![!₂[-1, 0, 0], !₂[0, 0, -1], !₂[1, 0, 0]],
    ![0, !₂[0, -1, 0], !₂[-1, 0, 0]]] q.1 q.2) 0

/-- The second vector across each edge. -/
def crossedSnd : H₄ → Convergence.Space := Sum.elim
  (fun q => ![![!₂[0, 0, -1], !₂[1, 0, 0], !₂[0, 0, 1]],
    ![0, !₂[1, 0, 0], !₂[0, -1, 0]]] q.1 q.2) 0

theorem crossedPerm_frame (b : H₄) : lineFrame crossedPoint (crossedPerm b) = Sum.elim
    (fun q => ![![Pi.single (Sum.inl 0) !₂[1, 0, 0],
        Sum.elim 0 fun l => lineParameter crossedPoint.2.1 l • !₂[0, 0, -1],
        Pi.single (Sum.inl 0) !₂[0, 1, 0]],
      ![Pi.single (Sum.inl 1) !₂[0, 0, 1],
        Sum.elim 0 fun l => lineParameter crossedPoint.2.1 l • !₂[0, 1, 0],
        Pi.single (Sum.inl 1) !₂[1, 0, 0]]] q.1 q.2)
    ![Pi.single (Sum.inl 0) !₂[0, 0, 1], Pi.single (Sum.inr 1) !₂[1, 0, 0],
      Pi.single (Sum.inr 2) !₂[1, 0, 0], Pi.single (Sum.inl 1) !₂[0, 1, 0]] b := by
  have hπ : ⇑crossedPerm = Sum.elim
      (fun q => ![![Sum.inl (0, 0), Sum.inr 0, Sum.inl (0, 1)],
        ![Sum.inl (1, 2), Sum.inr 3, Sum.inl (1, 0)]] q.1 q.2)
      ![Sum.inl (0, 2), Sum.inr 1, Sum.inr 2, Sum.inl (1, 1)] := by decide
  have he : ∀ i, (EuclideanSpace.single i 1 : Convergence.Space) =
      ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] i := fun i => by
    ext j; fin_cases i <;> fin_cases j <;> simp
  have hd : lineDirection crossedPoint.1 = !₂[1, 0, 0] := by
    ext j; fin_cases j <;> simp [crossedPoint, lineDirection]
  have hdθ : lineDirectionTheta crossedPoint.1 = !₂[0, 0, -1] := by
    ext j; fin_cases j <;> simp [crossedPoint, lineDirectionTheta]
  have hdφ : lineDirectionPhi crossedPoint.1 = !₂[0, 1, 0] := by
    ext j; fin_cases j <;> simp [crossedPoint, lineDirectionPhi]
  rcases b with ⟨v, i⟩ | l
  · fin_cases v <;> fin_cases i <;> simp [hπ, lineFrame, he, hdθ, hdφ]
  · fin_cases l <;> simp [hπ, lineFrame, he, hd]

theorem crossed_motion (z : H₄ → ℝ) :
    Fintype.linearCombination ℝ (lineFrame crossedPoint ∘ crossedPerm) z = Sum.elim
      ![!₂[z (Sum.inl (0, 0)), z (Sum.inl (0, 2)), z (Sum.inr 0)],
        !₂[z (Sum.inl (1, 2)), z (Sum.inr 3), z (Sum.inl (1, 0))]]
      ![0, !₂[z (Sum.inr 1), 1 / 4 * z (Sum.inl (1, 1)), -(1 / 4 * z (Sum.inl (0, 1)))],
        !₂[z (Sum.inr 2), 3 / 4 * z (Sum.inl (1, 1)), -(3 / 4 * z (Sum.inl (0, 1)))],
        !₂[0, z (Sum.inl (1, 1)), -z (Sum.inl (0, 1))]] := by
  simp only [Fintype.linearCombination_apply, Function.comp_apply, crossedPerm_frame,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Sum.elim_inl,
    Sum.elim_inr, Fin.sum_univ_succ (n := 3), Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val]
  funext v
  rcases v with v | l
  · fin_cases v <;> ext i <;> fin_cases i <;> simp
  · fin_cases l <;> ext i <;> fin_cases i <;>
      simp [crossedPoint, lineParameter] <;> ring

theorem crossed_velocity {h : H₄}
    (hh : h ∈ ({Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2), Sum.inl (1, 1), Sum.inl (1, 2)} :
      Finset H₄)) (z : H₄ → ℝ) : ∃ r : ℝ,
    Convergence.edgeVelocity crossedH h
        (Fintype.linearCombination ℝ (lineFrame crossedPoint ∘ crossedPerm) z) =
      crossedMap z h • crossedFst h + crossedMap z (crossedH.pair h) • crossedSnd h +
        r • (linePosition crossedPoint (vertexOf (crossedH.pair h)) -
          linePosition crossedPoint (vertexOf h)) := by
  have hpair : ∀ i, crossedH.pair (Sum.inl i) = ![![Sum.inr 0, Sum.inr 2, Sum.inl (1, 0)],
      ![Sum.inl (0, 2), Sum.inr 1, Sum.inr 3]] i.1 i.2 := by decide
  have hd : lineDirection (Real.pi / 2, 0) = !₂[1, 0, 0] := by
    ext j; fin_cases j <;> simp [lineDirection]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine ⟨z (Sum.inl (0, 2)), ?_⟩
  on_goal 2 => refine ⟨-(3 / 4 * z (Sum.inl (1, 1)) - z (Sum.inl (0, 2))), ?_⟩
  on_goal 3 => refine ⟨-(z (Sum.inr 3) - z (Sum.inl (0, 2))), ?_⟩
  on_goal 4 => refine ⟨1 / 4 * z (Sum.inl (0, 1)) + z (Sum.inl (1, 0)), ?_⟩
  on_goal 5 => refine ⟨z (Sum.inl (0, 1)) + z (Sum.inl (1, 0)), ?_⟩
  all_goals
    rw [crossed_motion, Convergence.edgeVelocity, LinearMap.sub_apply]
    simp only [LinearMap.proj_apply, hpair, Matrix.cons_val, vertexOf, Sum.elim_inl, Sum.elim_inr]
    ext i
    fin_cases i <;>
      simp [crossedPoint, linePosition, lineParameter, hd, crossedFst, crossedSnd,
        crossedMap] <;>
      ring

theorem det_crossedMap : LinearMap.det crossedMap = -9 / 16 := by
  let e : H₄ ≃ Fin 10 :=
    { toFun := Sum.elim (fun q => ![![0, 5, 6], ![7, 3, 2]] q.1 q.2) ![1, 9, 8, 4]
      invFun := ![Sum.inl (0, 0), Sum.inr 0, Sum.inl (1, 2), Sum.inl (1, 1), Sum.inr 3,
        Sum.inl (0, 1), Sum.inl (0, 2), Sum.inl (1, 0), Sum.inr 2, Sum.inr 1]
      left_inv := by decide
      right_inv := by decide }
  let b := (Pi.basisFun ℝ H₄).reindex e
  rw [← LinearMap.det_toMatrix b]
  set A := LinearMap.toMatrix b b crossedMap with hA
  have hAe : ∀ i j, A i j = crossedMap (Pi.single (e.symm j) 1) (e.symm i) := fun i j => by
    rw [hA, LinearMap.toMatrix_apply]
    simp [b]
  rw [← Matrix.det_updateRow_add_smul_self A (show (3 : Fin 10) ≠ 4 by decide) (-1),
    Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_succ, Matrix.updateRow_apply, hAe, crossedMap, e]
    norm_num
  · intro i j hij
    simp only [OrderDual.toDual_lt_toDual] at hij
    have hz : ∀ h, e h ≤ i → (Pi.single (e.symm j) (1 : ℝ) : H₄ → ℝ) h = 0 := fun h hh =>
      Pi.single_eq_of_ne (fun eq => (hh.trans_lt hij).ne (by simp [eq])) _
    simp only [Matrix.updateRow_apply, hAe, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    generalize e.symm j = s at hz ⊢
    fin_cases i <;> simp (disch := decide) [crossedMap, e, hz]

theorem crossed_offsets (i : Fin 2 × Fin 3) :
    linePosition crossedPoint (vertexOf (crossedH.pair (Sum.inl i))) -
        linePosition crossedPoint (vertexOf (Sum.inl i)) =
      ![![!₂[0, -1, 0], !₂[3 / 4, -1, 0], !₂[1, -1, 1]],
        ![!₂[-1, 1, -1], !₂[-(3 / 4), 0, -1], !₂[0, 0, -1]]] i.1 i.2 := by
  have hpair : crossedH.pair (Sum.inl i) = ![![Sum.inr 0, Sum.inr 2, Sum.inl (1, 0)],
      ![Sum.inl (0, 2), Sum.inr 1, Sum.inr 3]] i.1 i.2 := by revert i; decide
  rw [hpair]
  rcases i with ⟨v, i⟩
  fin_cases v <;> fin_cases i <;> ext j <;> fin_cases j <;>
    simp [crossedPoint, vertexOf, linePosition, lineParameter, lineDirection]
  all_goals norm_num

/-- Value: on the first axis, with inner legs at `1/4`, `3/4` and the vertices at `(0,1,0)`,
`(1,0,1)`, the form of the crossed `H` is `-9/16` times the five solid angle factors: it sees the
turns of the line at every leg and both trivalent frames. -/
theorem density_crossedH :
    crossedH.anomalyDensity ((Real.pi / 2, 0), ![1 / 4, 3 / 4], ![!₂[0, 1, 0], !₂[1, 0, 1]]) =
      -9 / 16 * ((4 / 5) ^ 6 * (Real.sqrt 3 ^ 3)⁻¹ * ((4 * Real.pi) ^ 5)⁻¹) := by
  let T : Finset H₄ :=
    {Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (0, 2), Sum.inl (1, 1), Sum.inl (1, 2)}
  have hT : crossedH.IsEdgeDirection T := by unfold Diagram.IsEdgeDirection; decide
  show crossedH.anomalyDensity crossedPoint = _
  rw [density_eq_directionFormValue crossedH hT,
    Convergence.directionFormValue_eq_det_mul_prod crossedH hT _ _ crossedPerm crossedMap
      crossedFst crossedSnd fun h hh => crossed_velocity hh,
    det_crossedMap]
  have hsign : ((Equiv.Perm.sign crossedPerm : ℤ) : ℝ) = 1 := by simp [crossedPerm]
  rw [hsign, one_mul]
  have hs3 : ∀ v : Convergence.Space, v = !₂[1, -1, 1] ∨ v = !₂[-1, 1, -1] →
      ‖v‖ = Real.sqrt 3 := fun v hv => by
    rw [EuclideanSpace.norm_eq]
    rcases hv with rfl | rfl <;> simp [Fin.sum_univ_three] <;> norm_num
  have hn : ∀ v : Convergence.Space, v = !₂[3 / 4, -1, 0] ∨ v = !₂[-(3 / 4), 0, -1] →
      ‖v‖ = 5 / 4 := fun v hv => by
    rw [EuclideanSpace.norm_eq, show (5 : ℝ) / 4 = Real.sqrt ((5 / 4) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    rcases hv with rfl | rfl <;> simp [Fin.sum_univ_three] <;> norm_num
  have h1 : ∀ v : Convergence.Space, v = !₂[0, -1, 0] ∨ v = !₂[0, 0, -1] →
      ‖v‖ = 1 := fun v hv => by
    rw [EuclideanSpace.norm_eq]
    rcases hv with rfl | rfl <;> simp [Fin.sum_univ_three]
  simp only [T, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Sum.inl.injEq, Prod.mk.injEq, Fin.reduceEq, and_false, false_and, or_self,
    not_false_eq_true, crossed_offsets]
  simp [crossedFst, crossedSnd, Convergence.solidAngleForm_eq, Convergence.tripleDet, hs3, hn, h1]
  field_simp

/-- Property: the source's formula.  The part of the anomaly with `t` trivalent vertices and
`m + 2` legs is the sum, over one diagram `E` of each isomorphism class on the line without small
loop, of `I(E)/#Aut E [E]`, an automorphism fixing the legs. -/
theorem anomalyPart_eq_sum_classes (t m : ℕ) :
    ∃ C : Finset (Diagram (Fin t) (Fin (m + 2))),
      (∀ D : Diagram (Fin t) (Fin (m + 2)), D.IsLoopFree →
        ∃! E, E ∈ C ∧ ∃ e ∈ NamingOrbits.renamings t ⊥, E.map e = D) ∧
      (∀ E ∈ C, E.IsLoopFree) ∧
      anomalyPart ℝ t m = ∑ E ∈ C,
        (Nat.card (NamingOrbits.automorphisms (NamingOrbits.renamings t ⊥) E) : ℝ)⁻¹ •
          (E.anomalyIntegral • E.closedClass ℝ) :=
  NamingOrbits.exists_classes_anomalyPart t m

/-- Property: the term of degree `n` takes every part with `2 n` vertices and at least two legs,
once. -/
theorem component_eq_sum_parts (n : ℕ) :
    GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) n
      (bottTaubesAnomaly ℝ) =
        ∑ p ∈ (Finset.antidiagonal (2 * n)).filter (fun p => 2 ≤ p.2),
          anomalyPart ℝ p.1 (p.2 - 2) := by
  show PowerSeries.coeff n (PowerSeries.mk (bottTaubesAnomalyTerm ℝ)) = _
  rw [PowerSeries.coeff_mk, bottTaubesAnomalyTerm]
  refine Finset.sum_bij' (fun m _ => (2 * n - (m + 2), m + 2)) (fun p _ => p.2 - 2)
    ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_range] at hm
    simp only [Finset.mem_filter, Finset.mem_antidiagonal]
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    simp only [Finset.mem_range]
    omega
  · intro m _
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    ext <;> simp <;> omega
  · intro m _
    simp

end Properties

variable (k : Type*) [Field k] [CharZero k] [Algebra ℝ k]

/-- Value: the anomaly has no term of degree zero. -/
theorem component_zero :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 0
      (bottTaubesAnomaly k) = 0 := by
  show PowerSeries.coeff 0 (PowerSeries.mk (bottTaubesAnomalyTerm k)) = 0
  rw [PowerSeries.coeff_mk, bottTaubesAnomalyTerm_zero]

/-- Value: the term of degree one of the anomaly is the chord, which has on the line no other
automorphism. -/
theorem component_one :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 1
      (bottTaubesAnomaly k) = chord.closedClass k := by
  show PowerSeries.coeff 1 (PowerSeries.mk (bottTaubesAnomalyTerm k)) = _
  rw [PowerSeries.coeff_mk, bottTaubesAnomalyTerm_one]
  rfl

/-- Value: the terms of even degree of the anomaly vanish. -/
theorem component_even (n : ℕ) :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) (2 * n)
      (bottTaubesAnomaly k) = 0 := by
  show PowerSeries.coeff (2 * n) (PowerSeries.mk (bottTaubesAnomalyTerm k)) = 0
  rw [PowerSeries.coeff_mk,
    FurtherTheory.KnotAnomaly.bottTaubesAnomalyTerm_eq_zero_of_even k (even_two_mul n)]

/-- Value: the term of degree two of the anomaly vanishes: two chords, a vertex with three legs
and two vertices with two legs all have integral zero. -/
theorem component_two :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 2
      (bottTaubesAnomaly k) = 0 := by
  show PowerSeries.coeff 2 (PowerSeries.mk (bottTaubesAnomalyTerm k)) = 0
  have hz : ∀ {t m : ℕ}, (∀ D : Diagram (Fin t) (Fin (m + 2)), D.IsLoopFree →
      D.anomalyIntegral = 0) → anomalyPart k t m = 0 := fun h => by
    rw [anomalyPart, finsum_mem_eq_zero_of_forall_eq_zero fun D hD => by
      rw [h D hD, map_zero, zero_smul], smul_zero]
  rw [PowerSeries.coeff_mk, bottTaubesAnomalyTerm]
  simp only [Nat.reduceMul, Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceAdd]
  rw [hz (t := 2) (m := 0) fun D hD => ?_, hz (t := 1) (m := 1) fun D hD => ?_,
    hz (t := 0) (m := 2) fun D _ => ?_]
  · simp
  · exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun c hc =>
      density_chords (m := 1) D c hc
  · exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun c hc =>
      density_tripods D hD c hc
  · exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun c _ => density_bubbles D hD c

end Jacobi.KnotAnomalySanity

end
