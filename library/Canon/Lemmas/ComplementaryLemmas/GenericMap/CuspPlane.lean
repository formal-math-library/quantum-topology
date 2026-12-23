/-
A line of cusps that crosses a fold plane.
-/
import Canon.Lemmas.Geometry.Manifold.CuspNormalForm
import Canon.Lemmas.Geometry.Manifold.SelfCrossingSurface
import Mathlib.Analysis.Convex.PathConnected

/-!
# A line of cusps that crosses a fold plane

The values of the cusp map `(x₀³ + x₀x₁, x₁, x₂)` at its singular points form a surface with a line
of cusps, `y₀ = y₁ = 0`.  Here it is cut by the fold plane `y₀ = y₁ + (y₂ - 1/2)`, which crosses the
line of cusps at the time `y₂ = 1/2`, over the half plane `y₁ > -1/2`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CuspPlane

open GenericMap

/-- The half plane over which the graphic lies. -/
def half : Set (Fin 2 → ℝ) := {q | -(1 / 2) < q 1}

/-- The heights at time `t` of the fold surfaces, over the points with second coordinate `u`: the
plane is `none`, and `some 1` and `some (-1)` are the two surfaces that end at the cusps. -/
def height (t : ℝ) : Option ℤˣ → ℝ → ℝ
  | none, u => u + (t - 1 / 2)
  | some ε, u => -((ε : ℤ) : ℝ) * (2 * √(-u / 3) ^ 3)

/-- The slopes of the fold lines in a time slice. -/
def slope : Option ℤˣ → ℝ → ℝ
  | none, _ => 1
  | some ε, u => ((ε : ℤ) : ℝ) * √(-u / 3)

/-- The speeds of the fold lines. -/
def speed : Option ℤˣ → ℝ
  | none => 1
  | some _ => 0

/-- The second coordinates over which a fold surface lies. -/
def dom : Option ℤˣ → Set ℝ
  | none => Ioi (-(1 / 2))
  | some _ => Ioo (-(1 / 2)) 0

/-- The fold lines of the slice at time `t`. -/
def curve (t : ℝ) (s : Option ℤˣ) : Set (Fin 2 → ℝ) := {q | q 1 ∈ dom s ∧ q 0 = height t s (q 1)}

/-- The three fold surfaces. -/
def sheet (s : Option ℤˣ) : Set (Fin 3 → ℝ) :=
  {y | y 1 ∈ dom s ∧ y 0 = height (y 2) s (y 1) ∧ y 2 ∈ Icc (0 : ℝ) 1}

/-- The line of cusps. -/
def cusps : Set (Fin 3 → ℝ) := {y | y 0 = 0 ∧ y 1 = 0 ∧ y 2 ∈ Icc (0 : ℝ) 1}

/-- The cusp on the plane. -/
def centre : Fin 3 → ℝ := ![0, 0, 1 / 2]

/-- The indices of the folds. -/
def index (s : Option ℤˣ) : ℤˣ := s.getD 1

theorem isOpen_dom (s : Option ℤˣ) : IsOpen (dom s) := by
  cases s
  exacts [isOpen_Ioi, isOpen_Ioo]

theorem convex_dom (s : Option ℤˣ) : Convex ℝ (dom s) := by
  cases s
  exacts [convex_Ioi _, convex_Ioo _ _]

theorem lt_of_mem_dom {s : Option ℤˣ} {u : ℝ} (hu : u ∈ dom s) : -(1 / 2) < u := by
  cases s
  exacts [hu, hu.1]

theorem continuous_height (s : Option ℤˣ) : Continuous fun u : ℝ × ℝ => height u.2 s u.1 := by
  cases s <;> simp only [height] <;> fun_prop

theorem continuous_height_apply (t : ℝ) (s : Option ℤˣ) : Continuous (height t s) :=
  (continuous_height s).comp (continuous_id.prodMk continuous_const)

theorem contDiffAt_height {s : Option ℤˣ} {u : ℝ × ℝ} (hu : u.1 ∈ dom s) :
    ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => height u.2 s u.1) u := by
  cases s with
  | none => exact contDiffAt_fst.add (contDiffAt_snd.sub contDiffAt_const)
  | some ε =>
    have h : -u.1 / 3 ≠ 0 := by
      have := hu.2
      intro h
      linarith
    exact contDiffAt_const.mul (contDiffAt_const.mul
      ((ContDiffAt.sqrt (contDiffAt_fst.neg.div_const 3) h).pow 3))

/-- The differential of the function whose graph is a fold surface. -/
def diff (s : Option ℤˣ) (u : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  slope s u • ContinuousLinearMap.fst ℝ ℝ ℝ + speed s • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem diff_apply (s : Option ℤˣ) (u : ℝ) (v : ℝ × ℝ) :
    diff s u v = slope s u * v.1 + speed s * v.2 := by
  simp [diff]

theorem hasFDerivAt_height {s : Option ℤˣ} {u : ℝ × ℝ} (hu : u.1 ∈ dom s) :
    HasFDerivAt (fun u : ℝ × ℝ => height u.2 s u.1) (diff s u.1) u := by
  cases s with
  | none =>
    simp only [height, diff, slope, speed, one_smul]
    exact hasFDerivAt_fst.add (hasFDerivAt_snd.sub_const _)
  | some ε =>
    have h : 0 < -u.1 / 3 := by
      have := hu.2
      linarith
    have hr := Real.sqrt_pos.2 h
    have hs := ((((hasDerivAt_id u.1).neg.div_const 3).sqrt h.ne').pow 3).const_mul
      (-((ε : ℤ) : ℝ) * 2)
    have e := hs.comp_hasFDerivAt u (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine (e.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    · ext <;> simp [diff, slope, speed]
      field_simp
    · simp [height]
      ring

theorem hasDerivAt_height {s : Option ℤˣ} {t u : ℝ} (hu : u ∈ dom s) :
    HasDerivAt (height t s) (slope s u) u := by
  have h := (hasFDerivAt_height (s := s) (u := (u, t)) hu).comp_hasDerivAt u
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))
  exact h.congr_deriv (by simp [diff_apply])

/-- The fold surfaces `some 1` and `some (-1)` do not meet. -/
theorem eq_of_height_eq {ε ε' : ℤˣ} {t u : ℝ} (hu : u ∈ dom (some ε))
    (h : height t (some ε) u = height t (some ε') u) : ε = ε' := by
  have hr : 0 < 2 * √(-u / 3) ^ 3 := by
    have := hu.2
    have := Real.sqrt_pos.2 (show 0 < -u / 3 by linarith)
    positivity
  have h := mul_right_cancel₀ hr.ne' h
  exact Units.ext (by exact_mod_cast neg_injective h)

/-- Two fold lines that meet have different slopes. -/
theorem slope_ne {s s' : Option ℤˣ} (hs : s ≠ s') {t u : ℝ} (hu : u ∈ dom s) (hu' : u ∈ dom s')
    (h : height t s u = height t s' u) : slope s u ≠ slope s' u := by
  have key (ε : ℤˣ) (hu : u ∈ dom (some ε)) : slope (some ε) u < 1 := by
    have h1 : √(-u / 3) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      have := hu.1
      linarith
    have h0 := Real.sqrt_nonneg (-u / 3)
    simp only [slope]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast <;> linarith
  rcases s with _ | ε <;> rcases s' with _ | ε'
  · exact (hs rfl).elim
  · exact (key ε' hu').ne'
  · exact (key ε hu).ne
  · exact (hs (congrArg some (eq_of_height_eq hu h))).elim

/-- The velocity of a curve inside `c` is tangent to `c`. -/
theorem mem_tangentConeAt {n : ℕ} {c : Set (Fin n → ℝ)} {γ : ℝ → Fin n → ℝ} {w : Fin n → ℝ}
    {D : Set ℝ} {u : ℝ} (hD : D ∈ 𝓝 u) (hγ : HasDerivAt γ w u) (hc : MapsTo γ D c) :
    w ∈ tangentConeAt ℝ c (γ u) := by
  have h1 : (1 : ℝ) ∈ tangentConeAt ℝ D u := by
    rw [tangentConeAt_of_mem_nhds hD]
    exact mem_univ _
  simpa using tangentConeAt_mono hc.image_subset
    (hγ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone h1)

/-- The differential of a function that vanishes on `c` is zero on the tangent directions of `c`. -/
theorem eq_zero_of_mem_tangentConeAt {n : ℕ} {c : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    {f' : (Fin n → ℝ) →L[ℝ] ℝ} {p v : Fin n → ℝ} (hf : HasFDerivAt f f' p) (hp : p ∈ c)
    (h0 : ∀ q ∈ c, f q = 0) (hv : v ∈ tangentConeAt ℝ c p) : f' v = 0 := by
  have h := hf.hasFDerivWithinAt.mapsTo_tangent_cone hv
  have hc : f '' c ⊆ {0} := by
    rintro _ ⟨q, hq, rfl⟩
    exact h0 q hq
  rw [h0 p hp] at h
  have h := tangentConeAt_mono hc h
  exact tangentConeAt_subset_zero
    (fun h => by simpa using accPt_iff_nhds.1 h univ univ_mem) h

/-- The values of the cusp map at its fold points of index `ε` are the surface `some ε`. -/
theorem mem_foldGraphic {ε : ℤˣ} (t : ℝ) {y : Fin 3 → ℝ} (hy : -(1 / 2) < y 1) :
    y ∈ foldGraphic (SingularityType.cusp.normalForm 1) ε ↔
      y 1 ∈ dom (some ε) ∧ y 0 = height t (some ε) (y 1) := by
  have hε := CuspForm.units_sq ε
  rw [CuspForm.normalForm_cusp, CuspForm.foldGraphic_cuspF _ (CuspForm.units_sq 1)]
  simp only [Units.val_one, Int.cast_one, mul_one, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, h0, h1⟩
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    have hr : √(-y 1 / 3) = ((ε : ℤ) : ℝ) * s := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith [sq_nonneg s]) hs.le, h1]
      linear_combination (-s ^ 2) * hε
    refine ⟨⟨hy, by nlinarith [sq_pos_of_ne_zero hs0]⟩, ?_⟩
    simp only [height]
    rw [hr, h0]
    linear_combination (2 * s ^ 3 * (((ε : ℤ) : ℝ) ^ 2 + 1)) * hε
  · rintro ⟨⟨-, h1⟩, h0⟩
    have h1 : 0 < -y 1 / 3 := by linarith
    simp only [height] at h0
    refine ⟨((ε : ℤ) : ℝ) * √(-y 1 / 3), ?_, ?_, ?_⟩
    · rw [← mul_assoc, ← sq, hε, one_mul]
      exact Real.sqrt_pos.2 h1
    · rw [h0]
      linear_combination (2 * ((ε : ℤ) : ℝ) * √(-y 1 / 3) ^ 3) * hε
    · rw [mul_pow, hε, one_mul, Real.sq_sqrt h1.le]
      ring

/-- The values of the cusp map at its singular points are the two surfaces and the cusps. -/
theorem mem_graphic (t : ℝ) {y : Fin 3 → ℝ} (hy : -(1 / 2) < y 1) :
    y ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (SingularityType.cusp.normalForm 1) ↔
      (∃ ε, y 1 ∈ dom (some ε) ∧ y 0 = height t (some ε) (y 1)) ∨ y 0 = 0 ∧ y 1 = 0 := by
  refine Iff.trans ?_ (or_congr_left (exists_congr fun ε => mem_foldGraphic t hy))
  rw [CuspForm.normalForm_cusp, CuspForm.graphic_cuspF _ (CuspForm.units_sq 1)]
  simp only [CuspForm.foldGraphic_cuspF _ (CuspForm.units_sq 1)]
  simp only [Units.val_one, Int.cast_one, mul_one, mem_ofPred_eq]
  constructor
  · rintro ⟨s, h0, h1⟩
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact Or.inl ⟨-1, s, by push_cast; linarith, h0, h1⟩
    · exact Or.inr ⟨by simpa using h0, by simpa using h1⟩
    · exact Or.inl ⟨1, s, by push_cast; linarith, h0, h1⟩
  · rintro (⟨ε, s, -, h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨s, h0, h1⟩
    · exact ⟨0, by simpa using h0, by simpa using h1⟩

/-- The fold surfaces of index `ε` are the folds of index `ε` of the cusp map and the plane. -/
theorem exists_index_iff (ε : ℤˣ) (t : ℝ) {y : Fin 3 → ℝ} (hy : -(1 / 2) < y 1) :
    (∃ s, index s = ε ∧ y 1 ∈ dom s ∧ y 0 = height t s (y 1)) ↔
      y ∈ foldGraphic (SingularityType.cusp.normalForm 1) ε ∨
        ε = 1 ∧ y 0 = height t none (y 1) := by
  rw [mem_foldGraphic t hy, Option.exists, or_comm]
  exact or_congr ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨ε, rfl, h⟩⟩
    ⟨fun h => ⟨h.1.symm, h.2.2⟩, fun h => ⟨h.1.symm, hy, h.2⟩⟩

/-- The graphic consists of the graphic of the cusp map and the plane. -/
theorem exists_iff (t : ℝ) {y : Fin 3 → ℝ} (hy : -(1 / 2) < y 1) :
    (∃ s, y 1 ∈ dom s ∧ y 0 = height t s (y 1)) ∨ y 0 = 0 ∧ y 1 = 0 ↔ y ∈ Manifold.graphic
      𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (SingularityType.cusp.normalForm 1) ∨
        y 0 = height t none (y 1) := by
  rw [mem_graphic t hy, Option.exists,
    show y 1 ∈ dom none ∧ y 0 = height t none (y 1) ↔ _ from and_iff_right hy, or_assoc]
  exact or_comm

/-- Two fold lines that both end at the cusp do not meet, so that no three lines do. -/
theorem isSome_injOn {t u h : ℝ} :
    InjOn Option.isSome {s : Option ℤˣ | u ∈ dom s ∧ h = height t s u} := by
  rintro (_ | ε) hs (_ | ε') hs' e
  · rfl
  · simp at e
  · simp at e
  · exact congrArg some (eq_of_height_eq hs.1 (hs.2.symm.trans hs'.2))

theorem ne_zero_of_mem_curve {t : ℝ} (ht : t ≠ 1 / 2) {s : Option ℤˣ} {q : Fin 2 → ℝ}
    (hq : q ∈ curve t s) : q ≠ 0 := by
  rintro rfl
  obtain ⟨h1, h0⟩ := hq
  cases s with
  | none =>
    have h0 : (0 : ℝ) = 0 + (t - 1 / 2) := h0
    exact ht (by linarith)
  | some ε => exact lt_irrefl _ h1.2

theorem height_zero (t : ℝ) (ε : ℤˣ) : height t (some ε) 0 = 0 := by
  simp [height]

/-- The closure of a fold line, or of a fold surface, adds only cusps. -/
theorem mem_closure_dom {s : Option ℤˣ} {u : ℝ} (hu : u ∈ closure (dom s)) (h : -(1 / 2) < u) :
    u ∈ dom s ∨ s.isSome ∧ u = 0 := by
  cases s with
  | none => exact Or.inl h
  | some ε =>
    have hu : u ∈ closure (Ioo (-(1 / 2) : ℝ) 0) := hu
    rw [closure_Ioo (by norm_num)] at hu
    exact hu.2.lt_or_eq.imp (⟨h, ·⟩) (⟨rfl, ·⟩)

theorem tangent_mem_curve {t : ℝ} {s : Option ℤˣ} {p : Fin 2 → ℝ} (hp : p ∈ curve t s) :
    ![slope s (p 1), 1] ∈ tangentConeAt ℝ (curve t s) p := by
  have hγ : HasDerivAt (fun u => ![height t s u, u]) ![slope s (p 1), 1] (p 1) := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    exacts [hasDerivAt_height hp.1, hasDerivAt_id _]
  have h := mem_tangentConeAt ((isOpen_dom s).mem_nhds hp.1) hγ
    (show MapsTo _ (dom s) (curve t s) from fun u hu => ⟨hu, rfl⟩)
  have e : ![height t s (p 1), p 1] = p := by
    rw [← hp.2]
    ext i
    fin_cases i <;> rfl
  rwa [e] at h

theorem eq_of_mem_tangentConeAt_curve {t : ℝ} {s : Option ℤˣ} {p v : Fin 2 → ℝ}
    (hp : p ∈ curve t s) (hv : v ∈ tangentConeAt ℝ (curve t s) p) : v 0 = slope s (p 1) * v 1 := by
  have hf := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 p).sub
    ((hasDerivAt_height (t := t) hp.1).comp_hasFDerivAt p
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 p))
  have h := eq_zero_of_mem_tangentConeAt hf hp (fun q hq => sub_eq_zero.2 hq.2) hv
  simpa [sub_eq_zero] using h

/-- The slice of the graphic at a time at which the plane does not pass through the cusp. -/
def slice {t : ℝ} (ht : t ≠ 1 / 2) : Graphic2D half where
  Curve := Option ℤˣ
  curve := curve t
  foldIndex := index
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := {0}
  cuspIndex := fun _ => 1
  subset := by
    rintro q ((hq | hq) | hq)
    · obtain ⟨s, hq⟩ := mem_iUnion.1 hq
      exact lt_of_mem_dom hq.1
    · simp at hq
    · rw [Finset.mem_coe, Finset.mem_singleton] at hq
      simp [hq, half]
  isPreconnected := fun s => by
    have h : curve t s = (fun u => ![height t s u, u]) '' dom s := by
      ext q
      refine ⟨fun hq => ⟨q 1, hq.1, ?_⟩, ?_⟩
      · show ![height t s (q 1), q 1] = q
        rw [← hq.2]
        ext i
        fin_cases i <;> rfl
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu, rfl⟩
    rw [h]
    refine (convex_dom s).isPreconnected.image _ (Continuous.continuousOn ?_)
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [continuous_height_apply t s, continuous_id]
  isLocalGraph := fun s p hp => by
    refine ⟨height t s, (contDiffAt_height (u := (p 1, t)) hp.1).comp (p 1)
      (contDiffAt_id.prodMk contDiffAt_const), {q | q 1 ∈ dom s},
      ((isOpen_dom s).preimage (continuous_apply 1)).mem_nhds hp.1, ?_⟩
    ext q
    exact ⟨fun h => ⟨⟨h.1.2, h.2⟩, lt_of_mem_dom h.2⟩, fun h => ⟨⟨h.1.2, h.1.1⟩, h.1.2⟩⟩
  closure_subset := fun s q hq => by
    have hcl : closure (curve t s) ⊆ {q | q 1 ∈ closure (dom s) ∧ q 0 = height t s (q 1)} :=
      closure_minimal (fun q hq => ⟨subset_closure hq.1, hq.2⟩)
        ((isClosed_closure.preimage (continuous_apply 1)).inter
          (isClosed_eq (continuous_apply 0)
            ((continuous_height_apply t s).comp (continuous_apply 1))))
    obtain ⟨h1, h0⟩ := hcl hq.1
    rcases mem_closure_dom h1 hq.2 with hd | ⟨hs, hz⟩
    · exact Or.inl (Or.inl ⟨hd, h0⟩)
    · obtain ⟨ε, rfl⟩ := Option.isSome_iff_exists.1 hs
      rw [hz, height_zero] at h0
      refine Or.inr (Finset.mem_coe.2 (Finset.mem_singleton.2 (funext fun i => ?_)))
      fin_cases i
      exacts [h0, hz]
  disjoint := fun s => by
    rw [Finset.coe_empty, empty_union, Finset.coe_singleton, disjoint_singleton_right]
    exact fun h => ne_zero_of_mem_curve ht h rfl
  disjoint_morse_cusp := by simp
  transverse := fun s s' hs p hp e => by
    have hm := tangent_mem_curve hp.1
    rw [e] at hm
    have hv := eq_of_mem_tangentConeAt_curve hp.2 hm
    exact slope_ne hs hp.1.1 hp.2.1 (hp.1.2.symm.trans hp.2.2) (by simpa using hv)
  no_triple := fun c p hp => by
    have h : Function.Injective fun i => (c i).isSome := fun i j hij =>
      c.injective (isSome_injOn (hp i) (hp j) hij)
    have := Fintype.card_le_of_injective _ h
    simp at this
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => by
    have hp : ![p.1 0, p.1 1, 0] = (0 : Fin 3 → ℝ) := by
      rw [Finset.mem_singleton.1 p.2]
      ext i
      fin_cases i <;> rfl
    have hU : {y : Fin 3 → ℝ | y 0 ≠ height t none (y 1)} ∈ 𝓝 (0 : Fin 3 → ℝ) := by
      refine (isOpen_ne_fun (continuous_apply 0) ((continuous_apply 1).add
        continuous_const)).mem_nhds fun h => ht ?_
      have h : (0 : ℝ) = 0 + (t - 1 / 2) := h
      linarith
    have hid : IsFlagChartAt id (0 : Fin 3 → ℝ) :=
      { contDiffOn := ⟨univ, univ_mem, contDiffOn_id⟩
        hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivAt_id _⟩
        comp_two := fun _ _ h => h
        comp_one := fun _ _ h _ => h
        pos := fun i => by
          rw [fderiv_id]
          simp }
    rw [hp]
    refine ⟨id, hid, rfl, _, hU, ?_, fun ε => ?_⟩
    · ext y
      refine and_congr_left fun hy => and_congr_left fun hU => ?_
      refine Iff.trans (Iff.trans ?_ (exists_iff t hy.1)) (or_iff_left hU)
      constructor
      · rintro ⟨(h | h) | h, -⟩
        · obtain ⟨s, h⟩ := mem_iUnion.1 h
          exact Or.inl ⟨s, h⟩
        · exact (Finset.notMem_empty _ h).elim
        · have h := Finset.mem_singleton.1 h
          exact Or.inr ⟨congrFun h 0, congrFun h 1⟩
      · rintro (⟨s, h⟩ | ⟨h0, h1⟩)
        · exact ⟨Or.inl (Or.inl (mem_iUnion.2 ⟨s, h⟩)), mem_univ _⟩
        · refine ⟨Or.inr (Finset.mem_singleton.2 ?_), mem_univ _⟩
          rw [h0, h1]
          ext i
          fin_cases i <;> rfl
    · ext y
      refine and_congr_left fun hy => and_congr_left fun hU => ?_
      refine Iff.trans (Iff.trans ?_ (exists_index_iff ε t hy.1)) (or_iff_left fun h => hU h.2)
      constructor
      · rintro ⟨h, -⟩
        obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 h
        exact ⟨s, hs, h⟩
      · rintro ⟨s, hs, h⟩
        exact ⟨mem_iUnion₂.2 ⟨s, hs, h⟩, mem_univ _⟩

/-- A local branch of the fold surfaces is one of them. -/
theorem exists_of_isLocalBranchAt {p : Fin 3 → ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt sheet p g) :
    ∃ s, p ∈ sheet s ∧ fderiv ℝ g (p 1, p 2) = diff s (p 1) ∧
      ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → g u = height u.2 s u.1 := by
  obtain ⟨hg, hp0, s, hs, U, hU, hb⟩ := h
  have hgd : DifferentiableAt ℝ g (p 1, p 2) := hg.differentiableAt (by simp)
  have hpt : ∀ c : ℝ × ℝ → ℝ, Tendsto c (𝓝 (p 1, p 2)) (𝓝 (p 0)) →
      Tendsto (fun u : ℝ × ℝ => ![c u, u.1, u.2]) (𝓝 (p 1, p 2)) (𝓝 p) := by
    intro c hc
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    exacts [hc, continuous_fst.tendsto (p 1, p 2), continuous_snd.tendsto (p 1, p 2)]
  have hd : ∀ᶠ u in 𝓝 (p 1, p 2), u.1 ∈ dom s :=
    ((isOpen_dom s).preimage continuous_fst).mem_nhds hs.1
  have hev : ∀ᶠ u in 𝓝 (p 1, p 2), u.2 ∈ Icc (0 : ℝ) 1 → g u = height u.2 s u.1 := by
    have hr := hpt _ ((continuous_height s).tendsto' _ _ hs.2.1.symm)
    filter_upwards [hpt g (hp0 ▸ hgd.continuousAt) hU, hr hU, hd] with u hu hu' hu1 hu2
    exact (hb _ hu _ ⟨⟨hu1, rfl, hu2⟩, hu'⟩ rfl rfl rfl).2.1
  exact ⟨s, hs, SelfCrossing.fderiv_eq_of_slab hs.2.2 hgd
    (hasFDerivAt_height (u := (p 1, p 2)) hs.1) hev, hev⟩

/-- The fold surfaces are local branches at each of their points. -/
theorem isLocalBranchAt {s : Option ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ sheet s) :
    IsLocalBranchAt sheet p fun u => height u.2 s u.1 :=
  ⟨contDiffAt_height hp.1, hp.2.1.symm, s, hp, univ, univ_mem,
    fun _ _ _ hr h1 h2 hq => ⟨h1 ▸ hr.1.1, hq, h2 ▸ hr.1.2.2⟩⟩

/-- Two fold surfaces that meet have different tangent planes. -/
theorem eq_of_slope_eq {s s' : Option ℤˣ} {p : Fin 3 → ℝ} (hs : p ∈ sheet s) (hs' : p ∈ sheet s')
    (h : slope s (p 1) = slope s' (p 1)) : s = s' := by
  by_contra hne
  exact slope_ne hne hs.1 hs'.1 (hs.2.1.symm.trans hs'.2.1) h

/-- Two branches in different tangent planes meet in a line transverse to the time slices. -/
theorem eq_zero_of_tangent {p : Fin 3 → ℝ} {g g' : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt sheet p g) (h' : IsLocalBranchAt sheet p g')
    (hne : fderiv ℝ g (p 1, p 2) ≠ fderiv ℝ g' (p 1, p 2)) {v : Fin 3 → ℝ} (hv : v 2 = 0)
    (h₁ : v 0 = fderiv ℝ g (p 1, p 2) (v 1, v 2))
    (h₂ : v 0 = fderiv ℝ g' (p 1, p 2) (v 1, v 2)) : v = 0 := by
  obtain ⟨s, hs, e, -⟩ := exists_of_isLocalBranchAt h
  obtain ⟨s', hs', e', -⟩ := exists_of_isLocalBranchAt h'
  have hss : slope s (p 1) - slope s' (p 1) ≠ 0 := fun hss =>
    hne (by rw [e, e', eq_of_slope_eq hs hs' (sub_eq_zero.1 hss)])
  rw [e, hv, diff_apply] at h₁
  rw [e', hv, diff_apply] at h₂
  have h1 : v 1 = 0 := (mul_eq_zero.1 (show (slope s (p 1) - slope s' (p 1)) * v 1 = 0 by
    linear_combination h₂ - h₁)).resolve_left hss
  ext i
  fin_cases i
  exacts [by simpa [h1] using h₁, h1, hv]

/-- At most two branches have different tangent planes at a point. -/
theorem not_pairwise {n : ℕ} (hn : 2 < n) {p : Fin 3 → ℝ} {g : Fin n → ℝ × ℝ → ℝ}
    (h : ∀ i, IsLocalBranchAt sheet p (g i)) :
    ¬ Pairwise fun i j => fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2) := by
  intro hg
  choose s hs hd _ using fun i => exists_of_isLocalBranchAt (h i)
  have hinj : Function.Injective fun i => (s i).isSome := fun i j hij => by
    by_contra hne
    have e := isSome_injOn (t := p 2) (u := p 1) (h := p 0) ⟨(hs i).1, (hs i).2.1⟩
      ⟨(hs j).1, (hs j).2.1⟩ hij
    exact hg hne (by rw [hd, hd, e])
  have := Fintype.card_le_of_injective _ hinj
  simp at this
  omega

theorem tangent_mem_sheet {s : Option ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ sheet s) :
    ![slope s (p 1), 1, 0] ∈ tangentConeAt ℝ (sheet s) p := by
  have hγ : HasDerivAt (fun u => ![height (p 2) s u, u, p 2]) ![slope s (p 1), 1, 0] (p 1) := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    exacts [hasDerivAt_height hp.1, hasDerivAt_id _, hasDerivAt_const _ _]
  have h := mem_tangentConeAt ((isOpen_dom s).mem_nhds hp.1) hγ
    (show MapsTo _ (dom s) (sheet s) from fun u hu => ⟨hu, rfl, hp.2.2⟩)
  have e : ![height (p 2) s (p 1), p 1, p 2] = p := by
    rw [← hp.2.1]
    ext i
    fin_cases i <;> rfl
  rwa [e] at h

theorem eq_of_mem_tangentConeAt_sheet {s : Option ℤˣ} {p v : Fin 3 → ℝ} (hp : p ∈ sheet s)
    (hv : v ∈ tangentConeAt ℝ (sheet s) p) : v 0 = slope s (p 1) * v 1 + speed s * v 2 := by
  have ha (i : Fin 3) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) i p
  have hf := (ha 0).sub ((hasFDerivAt_height (u := (p 1, p 2)) hp.1).comp p
    ((ha 1).prodMk (ha 2)))
  have h := eq_zero_of_mem_tangentConeAt hf hp (fun q hq => sub_eq_zero.2 hq.2.1) hv
  simpa [sub_eq_zero, diff_apply] using h

/-- The plane passes through the line of cusps at the time `1/2` only. -/
theorem eq_of_mem_sheet_of_mem_cusps {s : Option ℤˣ} {p : Fin 3 → ℝ} (hs : p ∈ sheet s)
    (hp : p ∈ cusps) : s = none ∧ p = centre := by
  cases s with
  | none =>
    refine ⟨rfl, ?_⟩
    have h : p 0 = p 1 + (p 2 - 1 / 2) := hs.2.1
    rw [hp.1, hp.2.1] at h
    ext i
    fin_cases i
    exacts [hp.1, hp.2.1, show p 2 = 1 / 2 by linarith]
  | some ε => exact (hs.1.2.ne hp.2.1).elim

/-- The translation that takes `p` to `0` is a change of coordinates. -/
theorem isFlagChartAt_sub (p : Fin 3 → ℝ) : IsFlagChartAt (fun y => y - p) p where
  contDiffOn := ⟨univ, univ_mem, (contDiff_id.sub contDiff_const).contDiffOn⟩
  hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, (hasFDerivAt_id p).sub_const p⟩
  comp_two := fun _ _ h => congrArg (· - p 2) h
  comp_one := fun _ _ h _ => congrArg (· - p 1) h
  pos := fun i => by
    rw [fderiv_sub_const, fderiv_fun_id]
    simp

/-- The slice at the times `0` and `1`. -/
def ends (j : Fin 2) : Graphic2D half :=
  slice (t := ((j : ℕ) : ℝ)) (by fin_cases j <;> norm_num)

theorem exists_graph {s : Option ℤˣ} {p : Fin 3 → ℝ} (hp : p ∈ sheet s) :
    ∃ (n : ℕ) (g : Fin n → ℝ × ℝ → ℝ), (∀ i, ContDiffAt ℝ ∞ (g i) (p 1, p 2)) ∧
      (∀ i j, i ≠ j → g i (p 1, p 2) = g j (p 1, p 2) →
        fderiv ℝ (g i) (p 1, p 2) ≠ fderiv ℝ (g j) (p 1, p 2)) ∧
      ∃ U ∈ 𝓝 p, sheet s ∩ U =
        (⋃ i, {q | q 0 = g i (q 1, q 2)}) ∩ U ∩ prism half (Icc 0 1) := by
  refine ⟨1, fun _ u => height u.2 s u.1, fun _ => contDiffAt_height hp.1,
    fun i j h => (h (Subsingleton.elim i j)).elim, {q | q 1 ∈ dom s},
    ((isOpen_dom s).preimage (continuous_apply 1)).mem_nhds hp.1, ?_⟩
  rw [iUnion_const]
  ext q
  exact ⟨fun h => ⟨⟨h.1.2.1, h.2⟩, lt_of_mem_dom h.2, h.1.2.2⟩,
    fun h => ⟨⟨h.1.2, h.1.1, h.2.2⟩, h.1.2⟩⟩

theorem closure_sheet {s : Option ℤˣ} {y : Fin 3 → ℝ} (hy : y ∈ closure (sheet s))
    (h : -(1 / 2) < y 1) : y ∈ sheet s ∪ cusps := by
  have hc (i : Fin 3) : Continuous fun y : Fin 3 → ℝ => y i := continuous_apply i
  have hcl : closure (sheet s) ⊆
      {y | y 1 ∈ closure (dom s) ∧ y 0 = height (y 2) s (y 1) ∧ y 2 ∈ Icc (0 : ℝ) 1} :=
    closure_minimal (fun q hq => ⟨subset_closure hq.1, hq.2⟩)
      ((isClosed_closure.preimage (hc 1)).inter ((isClosed_eq (hc 0)
        ((continuous_height s).comp ((hc 1).prodMk (hc 2)))).inter (isClosed_Icc.preimage (hc 2))))
  obtain ⟨h1, h0, h2⟩ := hcl hy
  rcases mem_closure_dom h1 h with hd | ⟨hs, hz⟩
  · exact Or.inl ⟨hd, h0, h2⟩
  · obtain ⟨ε, rfl⟩ := Option.isSome_iff_exists.1 hs
    rw [hz, height_zero] at h0
    exact Or.inr ⟨h0, hz, h2⟩

theorem isClosed_cusps : IsClosed cusps :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter
    ((isClosed_eq (continuous_apply 1) continuous_const).inter
      (isClosed_Icc.preimage (continuous_apply 2)))

/-- The three fold surfaces and the cusps. -/
def locus : Set (Fin 3 → ℝ) :=
  (⋃ s, sheet s) ∪ (⋃ _ : Unit, cusps) ∪ ((∅ : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))

/-- The part of the graphic over the half plane, in coordinates centred at a cusp. -/
theorem mem_locus_iff {p y : Fin 3 → ℝ} (hp : p ∈ cusps) (hy : y ∈ prism half (Icc 0 1)) :
    y ∈ locus ↔ y - p ∈ Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (SingularityType.cusp.normalForm 1) ∨ y 0 = height (y 2) none (y 1) := by
  have h0 : (y - p) 0 = y 0 := by rw [Pi.sub_apply, hp.1, sub_zero]
  have h1 : (y - p) 1 = y 1 := by rw [Pi.sub_apply, hp.2.1, sub_zero]
  have h := exists_iff (y 2) (y := y - p) (by rw [h1]; exact hy.1)
  rw [h0, h1] at h
  rw [← h, locus]
  simp only [Finset.coe_empty, union_empty, iUnion_const]
  refine or_congr (mem_iUnion.trans (exists_congr fun s => ?_)) ?_
  · exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hy.2⟩⟩
  · exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hy.2⟩⟩

theorem mem_foldLocus_iff {ε : ℤˣ} {p y : Fin 3 → ℝ} (hp : p ∈ cusps)
    (hy : y ∈ prism half (Icc 0 1)) : y ∈ (⋃ (s) (_ : index s = ε), sheet s) ↔
      y - p ∈ foldGraphic (SingularityType.cusp.normalForm 1) ε ∨
        ε = 1 ∧ y 0 = height (y 2) none (y 1) := by
  have h0 : (y - p) 0 = y 0 := by rw [Pi.sub_apply, hp.1, sub_zero]
  have h1 : (y - p) 1 = y 1 := by rw [Pi.sub_apply, hp.2.1, sub_zero]
  have h := exists_index_iff ε (y 2) (y := y - p) (by rw [h1]; exact hy.1)
  rw [h0, h1] at h
  rw [← h, mem_iUnion₂]
  exact exists_congr fun s => ⟨fun ⟨e, h⟩ => ⟨e, h.1, h.2.1⟩, fun ⟨e, h⟩ => ⟨e, h.1, h.2, hy.2⟩⟩

/-- Near a cusp the graphic, without the plane if it passes through the cusp, is that of the cusp
map. -/
theorem arc_model (p : Fin 3 → ℝ) :
    (p ∈ cusps → IsLocalModelAt (prism half (Icc 0 1))
      ((⋃ (s) (_ : p ∉ sheet s), sheet s) ∪ (⋃ _ : Unit, cusps) ∪
        ((∅ : Finset (Fin 3 → ℝ)) : Set _))
      (fun ε => ⋃ (s) (_ : p ∉ sheet s) (_ : index s = ε), sheet s) p
      (SingularityType.cusp.normalForm 1)) ∧
    (p ∈ cusps \ ⋃ s, sheet s → IsLocalModelAt (prism half (Icc 0 1)) locus
      (fun ε => ⋃ (s) (_ : index s = ε), sheet s) p (SingularityType.cusp.normalForm 1)) := by
  have key (hp : p ∈ cusps) (h : p ∉ sheet none) :
      IsLocalModelAt (prism half (Icc 0 1)) locus
        (fun ε => ⋃ (s) (_ : index s = ε), sheet s) p (SingularityType.cusp.normalForm 1) := by
    have hU : {y : Fin 3 → ℝ | y 0 ≠ height (y 2) none (y 1)} ∈ 𝓝 p := by
      refine (isOpen_ne_fun (continuous_apply 0) ((continuous_apply 1).add
        ((continuous_apply 2).sub continuous_const))).mem_nhds fun h' => h ⟨?_, h', hp.2.2⟩
      show -(1 / 2) < p 1
      rw [hp.2.1]
      norm_num
    refine ⟨_, isFlagChartAt_sub p, sub_self p, _, hU, ?_, fun ε => ?_⟩
    · ext y
      refine and_congr_left fun hy => and_congr_left fun hU => ?_
      exact (mem_locus_iff hp hy).trans (or_iff_left hU)
    · ext y
      refine and_congr_left fun hy => and_congr_left fun hU => ?_
      exact (mem_foldLocus_iff hp hy).trans (or_iff_left fun h => hU h.2)
  have hsome (hp : p ∈ cusps) (ε : ℤˣ) : p ∉ sheet (some ε) := fun h => h.1.2.ne hp.2.1
  refine ⟨fun hp => ?_, fun hp => key hp.1 fun h => hp.2 (mem_iUnion.2 ⟨_, h⟩)⟩
  by_cases h : p ∈ sheet none
  · have hne (s : Option ℤˣ) : p ∉ sheet s ↔ ∃ ε, s = some ε := by
      cases s
      · simpa using h
      · simpa using hsome hp _
    refine ⟨_, isFlagChartAt_sub p, sub_self p, univ, univ_mem, ?_, fun ε => ?_⟩
    · ext y
      refine and_congr_left fun hy => and_congr_left fun _ => ?_
      have h0 : (y - p) 0 = y 0 := by rw [Pi.sub_apply, hp.1, sub_zero]
      have h1 : (y - p) 1 = y 1 := by rw [Pi.sub_apply, hp.2.1, sub_zero]
      refine Iff.trans ?_ (mem_graphic (y 2) (y := y - p) (by rw [h1]; exact hy.1)).symm
      simp only [Finset.coe_empty, union_empty, iUnion_const]
      rw [h0, h1]
      refine or_congr (mem_iUnion₂.trans ⟨fun ⟨s, hs, h⟩ => ?_, fun ⟨ε, h1, h0⟩ =>
        ⟨some ε, (hne _).2 ⟨ε, rfl⟩, h1, h0, hy.2⟩⟩)
        ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hy.2⟩⟩
      obtain ⟨ε, rfl⟩ := (hne s).1 hs
      exact ⟨ε, h.1, h.2.1⟩
    · ext y
      refine and_congr_left fun hy => and_congr_left fun _ => ?_
      have h0 : (y - p) 0 = y 0 := by rw [Pi.sub_apply, hp.1, sub_zero]
      have h1 : (y - p) 1 = y 1 := by rw [Pi.sub_apply, hp.2.1, sub_zero]
      refine Iff.trans ?_ (mem_foldGraphic (y 2) (y := y - p) (by rw [h1]; exact hy.1)).symm
      rw [h0, h1]
      refine mem_iUnion₂.trans ⟨fun ⟨s, hs, h⟩ => ?_, fun ⟨h1, h0⟩ =>
        ⟨some ε, (hne _).2 ⟨ε, rfl⟩, mem_iUnion.2 ⟨rfl, h1, h0, hy.2⟩⟩⟩
      obtain ⟨ε', rfl⟩ := (hne s).1 hs
      obtain ⟨e, hy'⟩ := mem_iUnion.1 h
      obtain rfl : ε' = ε := e
      exact ⟨hy'.1, hy'.2.1⟩
  · have e : ∀ s, p ∉ sheet s := fun s => by
      cases s
      exacts [h, hsome hp _]
    simpa [e, locus] using key hp h

/-- The plane crosses the line of cusps. -/
theorem crossed {s : Option ℤˣ} {p : Fin 3 → ℝ} (hs : p ∈ sheet s) (hp : p ∈ cusps) :
    (∃ ψ, IsFlagChartAt ψ p ∧ ψ p = 0 ∧ ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = 0 ∧
      fderiv ℝ g 0 (0, 1) ≠ 0 ∧ (true = true → fderiv ℝ g 0 (1, 0) ≠ 0) ∧ ∃ U ∈ 𝓝 p,
      ψ ⁻¹' {y | y 0 = g (y 1, y 2)} ∩ U ∩ prism half (Icc 0 1) ⊆ sheet s ∧
      locus ∩ U ∩ prism half (Icc 0 1) = ψ ⁻¹' (Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ)
        𝓘(ℝ, Fin 3 → ℝ) (SingularityType.cusp.normalForm 1) ∪ {y | y 0 = g (y 1, y 2)}) ∩ U ∩
          prism half (Icc 0 1) ∧
      ∀ ε, (⋃ (s) (_ : index s = ε), sheet s) ∩ U ∩ prism half (Icc 0 1) =
        ψ ⁻¹' (foldGraphic (SingularityType.cusp.normalForm 1) ε ∪
          {y | ε = index s ∧ y 0 = g (y 1, y 2)}) ∩ U ∩ prism half (Icc 0 1)) ∧
      ¬ tangentConeAt ℝ cusps p ⊆ tangentConeAt ℝ (sheet s) p := by
  obtain ⟨rfl, e⟩ := eq_of_mem_sheet_of_mem_cusps hs hp
  have hpl (y : Fin 3 → ℝ) : (y - p) 0 = (y - p) 1 + (y - p) 2 ↔ y 0 = height (y 2) none (y 1) := by
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hp.1, hp.2.1, sub_zero, sub_zero,
      show p 2 = 1 / 2 from congrFun e 2]
    rfl
  constructor
  · have hg : HasFDerivAt (fun u : ℝ × ℝ => u.1 + u.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
      hasFDerivAt_fst.add hasFDerivAt_snd
    refine ⟨_, isFlagChartAt_sub p, sub_self p, fun u => u.1 + u.2, contDiff_fst.add contDiff_snd,
      by simp, by simp [hg.fderiv], by simp [hg.fderiv], univ, univ_mem, ?_, ?_, fun ε => ?_⟩
    · rintro y ⟨⟨h, -⟩, hy⟩
      exact ⟨hy.1, (hpl y).1 h, hy.2⟩
    · ext y
      refine and_congr_left fun hy => and_congr_left fun _ => ?_
      exact (mem_locus_iff hp hy).trans (or_congr_right (hpl y).symm)
    · ext y
      refine and_congr_left fun hy => and_congr_left fun _ => ?_
      exact (mem_foldLocus_iff hp hy).trans (or_congr_right (and_congr_right fun _ => (hpl y).symm))
  · intro h
    have hγ : HasDerivAt (fun u : ℝ => ![0, 0, u]) ![0, 0, 1] (1 / 2) := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id _]
    have ht := mem_tangentConeAt (Icc_mem_nhds (by norm_num) (by norm_num)) hγ
      (show MapsTo _ (Icc 0 1) cusps from fun u hu => ⟨rfl, rfl, hu⟩)
    rw [show ![0, 0, 1 / 2] = p from e.symm] at ht
    simpa [speed] using eq_of_mem_tangentConeAt_sheet hs (h ht)

/-- The graphic in `ℝ² × I` with the line of cusps that crosses the fold plane. -/
def graphic : Graphic3D half where
  Sheet := Option ℤˣ
  sheet := sheet
  sheetIndex := index
  Arc := Unit
  arc := fun _ => cusps
  arcLabel := fun _ => .inr 1
  point := ∅
  pointLabel := fun p => (Finset.notMem_empty _ p.2).elim
  ends := ends
  subset := by
    rintro y ((hy | hy) | hy)
    · obtain ⟨s, hy⟩ := mem_iUnion.1 hy
      exact ⟨lt_of_mem_dom hy.1, hy.2.2⟩
    · obtain ⟨-, hy⟩ := mem_iUnion.1 hy
      refine ⟨?_, hy.2.2⟩
      show -(1 / 2) < y 1
      rw [hy.2.1]
      norm_num
    · simp at hy
  sheet_isPreconnected := fun s => by
    have h : sheet s = (fun u : ℝ × ℝ => ![height u.2 s u.1, u.1, u.2]) '' dom s ×ˢ Icc 0 1 := by
      ext y
      refine ⟨fun hy => ⟨(y 1, y 2), ⟨hy.1, hy.2.2⟩, ?_⟩, ?_⟩
      · show ![height (y 2) s (y 1), y 1, y 2] = y
        rw [← hy.2.1]
        ext i
        fin_cases i <;> rfl
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu.1, rfl, hu.2⟩
    rw [h]
    refine ((convex_dom s).isPreconnected.prod isPreconnected_Icc).image _
      (Continuous.continuousOn (continuous_pi fun i => ?_))
    fin_cases i
    exacts [continuous_height s, continuous_fst, continuous_snd]
  arc_isPreconnected := fun _ => by
    refine Convex.isPreconnected ?_
    rintro x ⟨hx0, hx1, hx⟩ y ⟨hy0, hy1, hy⟩ a c ha hc hac
    refine ⟨?_, ?_, (convex_Icc (0 : ℝ) 1) hx hy ha hc hac⟩
    · show a * x 0 + c * y 0 = 0
      rw [hx0, hy0, mul_zero, mul_zero, add_zero]
    · show a * x 1 + c * y 1 = 0
      rw [hx1, hy1, mul_zero, mul_zero, add_zero]
  sheet_isLocalGraph := fun s p => by
    have h := @exists_graph s p
    have : p ∈ sheet s \ ⋃ _ : Unit, cusps → _ := fun hp => h hp.1
    assumption
  arc_isLocalGraph := fun _ p _ => by
    refine ⟨fun _ => (0, 0), contDiffAt_const, univ, univ_mem, ?_⟩
    ext q
    simp only [inter_univ, mem_inter_iff, mem_ofPred_eq, Prod.mk.injEq]
    refine ⟨fun h => ⟨⟨h.1, h.2.1⟩, ?_, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
    show -(1 / 2) < q 1
    rw [h.2.1]
    norm_num
  closure_sheet := fun s y hy => by
    rcases closure_sheet hy.1 hy.2.1 with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨(), h⟩))
  closure_arc := fun _ y hy => Or.inl (isClosed_cusps.closure_subset hy.1)
  disjoint_arc := fun a a' h => (h rfl).elim
  disjoint_point := by simp
  transverse := fun s s' h p hp e => by
    have hm := tangent_mem_sheet hp.1
    rw [e] at hm
    have hv := eq_of_mem_tangentConeAt_sheet hp.2 hm
    exact h (eq_of_slope_eq hp.1 hp.2 (by simpa using hv))
  transverse_branch := fun p g g' h h' e => by
    obtain ⟨s, hs, d, hg⟩ := exists_of_isLocalBranchAt h
    obtain ⟨s', hs', d', hg'⟩ := exists_of_isLocalBranchAt h'
    have hd := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) (d.symm.trans (e.trans d'))
    obtain rfl : s = s' := eq_of_slope_eq hs hs' (by simpa [diff_apply] using hd)
    have ht : Tendsto (fun q : Fin 3 → ℝ => (q 1, q 2)) (𝓝 p) (𝓝 (p 1, p 2)) :=
      ((continuous_apply 1).prodMk (continuous_apply 2)).tendsto p
    refine ⟨_, ht.eventually (hg.and hg'), fun q ⟨⟨hq, hq'⟩, hs⟩ => ?_⟩
    obtain ⟨i, hs⟩ := mem_iUnion.1 hs
    rw [hq hs.2.2, hq' hs.2.2]
  transverse_arc := fun s _ p hp => by
    obtain ⟨_, _⟩ := crossed hp.1 hp.2
    assumption
  no_quadruple := fun p g hg => not_pairwise (by norm_num) hg
  finite_events := by
    refine finite_empty.subset ?_
    rintro p ⟨g, g', h, h', hne, v, hv, hv2, h₁, h₂⟩
    exact hv (eq_zero_of_tangent h h' hne hv2 h₁ h₂)
  transverse_triple := fun p g hg h => (not_pairwise (by norm_num) hg h).elim
  nondegenerate_inversion := fun p g g' h h' hne v hv hv2 h₁ h₂ =>
    absurd (eq_zero_of_tangent h h' hne hv2 h₁ h₂) hv
  arc_model := fun _ p => by
    obtain ⟨_, _⟩ := arc_model p
    assumption
  point_model := fun p => (Finset.notMem_empty _ p.2).elim
  point_interior := by simp
  ends_fold := fun j ε => by
    have hj : ((j : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases j <;> simp
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, Graphic2D.foldLocus]
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h.1, h.2.1⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h.1, h.2, hj⟩⟩
  ends_morse := fun j i => by
    ext y
    simp [Graphic2D.morseLocus, ends, slice]
  ends_cusp := fun j i => by
    have hj : ((j : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases j <;> simp
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, Graphic2D.cuspLocus]
    refine ⟨fun ⟨_, hi, h⟩ => ⟨Finset.mem_singleton.2 ?_, Sum.inr_injective hi⟩,
      fun ⟨h, hi⟩ => ⟨(), congrArg Sum.inr hi, ?_, ?_, hj⟩⟩
    · ext i
      fin_cases i
      exacts [h.1, h.2.1]
    · exact congrFun (Finset.mem_singleton.1 h) 0
    · exact congrFun (Finset.mem_singleton.1 h) 1

end ComplementaryLemmas.CuspPlane
