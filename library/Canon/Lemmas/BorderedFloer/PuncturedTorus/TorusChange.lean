import Canon.Lemmas.BorderedFloer.PuncturedTorus.WordCurve
import Canon.Lemmas.GroupTheory.FreeGroup.RankTwoInner

/-!
# Changes of parametrisation acting on curves in the punctured torus

A change of parametrisation carries closed curves to closed curves and free homotopies to free
homotopies.  On holonomies it is an endomorphism of the free group on two generators, the one that
a sheet along the images of the unit segments gives; by Nielsen's theorem it is inner when the
change fixes the lattice.  So the effect on curves, and the type D structure of a collection of
curves, depends only on how the lattice moves.

## Main results

* `BorderedFloer.PuncturedTorus.isFreelyHomotopic_torusChange`
* `BorderedFloer.PuncturedTorus.exists_hom_holonomy_torusChange`
* `BorderedFloer.PuncturedTorus.exists_twistAction_holonomy_torusChange`
* `BorderedFloer.PuncturedTorus.isFreelyHomotopic_torusChange_congr`
* `BorderedFloer.PuncturedTorus.isTypeDOfCurves_congr`
-/

open Set Matrix Knot.GenusOneFibred

noncomputable section

namespace BorderedFloer.PuncturedTorus

variable {H H' : ℝ × ℝ ≃ₜ ℝ × ℝ} {γ γ' : ℝ → ℝ × ℝ}

/-- A change of parametrisation commutes with the lattice translations through its values on the
lattice. -/
theorem torusChange_add (hH : IsTorusChange H) (x : ℝ × ℝ) (q : ℤ × ℤ) :
    H (x + latticePoint q) = H x + H (latticePoint q) := by
  obtain ⟨h0, a, b, c, d, -, h⟩ := hH
  have h' := h 0 q.1 q.2
  rw [zero_add, h0, zero_add] at h'
  rw [h', ← h x q.1 q.2]

/-- A change of parametrisation maps the lattice to itself. -/
theorem exists_torusChange_latticePoint (hH : IsTorusChange H) (q : ℤ × ℤ) :
    ∃ m, H (latticePoint q) = latticePoint m := by
  obtain ⟨h0, a, b, c, d, -, h⟩ := hH
  have h' := h 0 q.1 q.2
  rw [zero_add, h0, zero_add] at h'
  exact ⟨_, h'⟩

/-- The inverse of a change of parametrisation is one. -/
theorem isTorusChange_symm (hH : IsTorusChange H) : IsTorusChange H.symm := by
  obtain ⟨h0, a, b, c, d, hdet, h⟩ := hH
  refine ⟨by rw [Homeomorph.symm_apply_eq, h0], d, -b, -c, a, by linear_combination hdet,
    fun x i j => H.injective ?_⟩
  rw [Homeomorph.apply_symm_apply, h, Homeomorph.apply_symm_apply]
  congr 2
  refine Prod.ext ?_ ?_
  · show i = a * (d * i + -b * j) + b * (-c * i + a * j)
    linear_combination (-i) * hdet
  · show j = c * (d * i + -b * j) + d * (-c * i + a * j)
    linear_combination (-j) * hdet

/-- Changes of parametrisation compose. -/
theorem isTorusChange_comp (hH : IsTorusChange H) (hH' : IsTorusChange H') :
    IsTorusChange (H.trans H') := by
  obtain ⟨h0, a, b, c, d, hdet, h⟩ := hH
  obtain ⟨k0, a', b', c', d', hdet', h'⟩ := hH'
  refine ⟨by simp [h0, k0], a' * a + b' * c, a' * b + b' * d, c' * a + d' * c, c' * b + d' * d,
    by linear_combination (a' * d' - b' * c') * hdet + hdet', fun x i j => ?_⟩
  simp only [Homeomorph.trans_apply, h, h']
  congr 2
  refine Prod.ext ?_ ?_
  · show a' * (a * i + b * j) + b' * (c * i + d * j) = _
    ring
  · show c' * (a * i + b * j) + d' * (c * i + d * j) = _
    ring

/-- A change of parametrisation keeps the punctured plane. -/
theorem torusChange_ne_latticePoint (hH : IsTorusChange H) {x : ℝ × ℝ}
    (hx : ∀ q, x ≠ latticePoint q) (q : ℤ × ℤ) : H x ≠ latticePoint q := fun e => by
  obtain ⟨m, hm⟩ := exists_torusChange_latticePoint (isTorusChange_symm hH) q
  exact hx m (by rw [← hm, ← e, Homeomorph.symm_apply_apply])

/-- A change of parametrisation maps closed curves to closed curves. -/
theorem isClosedCurve_torusChange (hH : IsTorusChange H) (hγ : IsClosedCurve γ) :
    IsClosedCurve fun t => H (γ t) := by
  obtain ⟨hc, ⟨p, hp⟩, ha⟩ := hγ
  obtain ⟨m, hm⟩ := exists_torusChange_latticePoint hH p
  exact ⟨H.continuous.comp hc, ⟨m, fun t => by simp only [hp, torusChange_add hH, hm]⟩,
    fun t => torusChange_ne_latticePoint hH (ha t)⟩

/-- A change of parametrisation preserves free homotopy. -/
theorem isFreelyHomotopic_torusChange (hH : IsTorusChange H) (h : IsFreelyHomotopic γ γ') :
    IsFreelyHomotopic (fun t => H (γ t)) fun t => H (γ' t) := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  obtain ⟨m, hm⟩ := exists_torusChange_latticePoint hH p
  refine ⟨fun u t => H (F u t), m, H.continuous.comp hF, fun u hu => ?_, by simp [h0],
    fun t => by simp only [h1, torusChange_add hH, hm]⟩
  exact (isClosedCurve_torusChange hH
    ⟨hF.comp (continuous_const.prodMk continuous_id), hc u hu⟩).2

/-- The unit segment from the centre of a square along a step, at rest before and after. -/
private def stepPath (p : ℤ × ℤ) (s : Option (Fin 2 × Bool)) (t : ℝ) : ℝ × ℝ :=
  centre p + max 0 (min 1 t) • latticePoint (stepOf s)

/-- The clamp to the unit interval. -/
private theorem continuous_clamp : Continuous fun t : ℝ => max 0 (min 1 t) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- A segment along a step avoids the lattice. -/
private theorem stepPath_ne (p : ℤ × ℤ) (s : Option (Fin 2 × Bool)) (t : ℝ) (q : ℤ × ℤ) :
    stepPath p s t ≠ latticePoint q := by
  obtain ⟨i, hi, hi'⟩ := exists_hull p s
  refine Chart.ne_latticePoint_of_mem_hull (i := i) ?_ q
  have := (Chart.convex_hull i) hi hi' (a := 1 - max 0 (min 1 t)) (b := max 0 (min 1 t))
    (sub_nonneg.2 (max_le zero_le_one (min_le_left _ _))) (le_max_left _ _) (by ring)
  convert this using 1
  rw [centre_add, stepPath]
  module

/-- Two sheets along one map give the same change from one parameter to another. -/
private theorem IsSheet.change_eq {α β : ℝ → ℝ × ℝ} {v w : ℝ → FreeGroup (Fin 2)}
    (hv : IsSheet α v) (hw : IsSheet β w) {q : ℤ × ℤ} (hq : ∀ t, β t = α t + latticePoint q)
    (ha : ∀ t k, α t ≠ latticePoint k) (a b : ℝ) : (v a)⁻¹ * v b = (w a)⁻¹ * w b := by
  have h := hv.mul_inv_eq hw hq ha a b
  calc (v a)⁻¹ * v b = (w a)⁻¹ * (w a * (v a)⁻¹) * v b := by group
    _ = (w a)⁻¹ * w b := by rw [h]; group

/-- A change of parametrisation acts on the change of the sheet along steps by a homomorphism. -/
private theorem exists_hom_stepPath (hH : IsTorusChange H) :
    ∃ φ : FreeGroup (Fin 2) →* FreeGroup (Fin 2), ∀ p s w,
      IsSheet (fun t => H (stepPath p s t)) w → (w 0)⁻¹ * w 1 = φ (letterOf s) := by
  have hcont : ∀ p s, Continuous fun t => H (stepPath p s t) := fun p s =>
    H.continuous.comp (continuous_const.add (continuous_clamp.smul continuous_const))
  have hoff : ∀ p s t q, H (stepPath p s t) ≠ latticePoint q := fun p s t =>
    torusChange_ne_latticePoint hH (stepPath_ne p s t)
  choose v hv using fun i : Fin 2 =>
    exists_isSheet (hcont 0 (some (i, true))) (hoff 0 (some (i, true)))
  refine ⟨FreeGroup.lift fun i => (v i 0)⁻¹ * v i 1, fun p s w hw => ?_⟩
  -- moving the starting square to the origin
  have hmove : ∀ (p' : ℤ × ℤ) (w' : ℝ → FreeGroup (Fin 2)) (g : ℝ → ℝ × ℝ), IsSheet g w' →
      (∀ t, H (stepPath p s t) = g t + H (latticePoint p')) → (∀ t k, g t ≠ latticePoint k) →
      (w' 0)⁻¹ * w' 1 = (w 0)⁻¹ * w 1 := by
    intro p' w' g hw' he hg
    obtain ⟨m, hm⟩ := exists_torusChange_latticePoint hH p'
    exact hw'.change_eq hw (q := m) (fun t => by rw [he, hm]) hg 0 1
  obtain _ | ⟨i, e⟩ := s
  · have hc : IsSheet (fun _ : ℝ => H (stepPath p none 0)) fun _ => w 0 :=
      hw.comp continuous_const
    rw [← hw.change_eq hc (q := 0) (fun t => by simp [stepPath, stepOf]) (hoff p none) 0 1 |>.symm]
    simp [letterOf, ← FreeGroup.one_eq_mk]
  cases e
  · have hrev : IsSheet (fun t => H (stepPath 0 (some (i, true)) (1 - t)))
        fun t => v i (1 - t) :=
      (hv i).comp (continuous_const.sub continuous_id)
    have hstep : stepOf (some (i, false)) = -stepOf (some (i, true)) := by
      fin_cases i <;> rfl
    rw [← hmove (p + stepOf (some (i, false))) _ _ hrev (fun t => ?_) fun t => hoff _ _ _]
    · have : letterOf (some (i, false)) = (FreeGroup.of i)⁻¹ := rfl
      rw [this, _root_.map_inv, FreeGroup.lift_apply_of]
      simp
    · rw [← torusChange_add hH]
      congr 1
      have hcl : max 0 (min 1 (1 - t)) = 1 - max (0 : ℝ) (min 1 t) := by
        rcases le_total t 0 with h | h
        · simp [h, h.trans zero_le_one]
        · rcases le_total t 1 with h' | h'
          · rw [min_eq_right h', max_eq_right h, min_eq_right (by linarith), max_eq_right (by linarith)]
          · simp [h', h]
      simp only [stepPath, hcl, hstep, latticePoint_add, latticePoint_neg]
      rw [show centre (0 : ℤ × ℤ) = centre p + latticePoint (-p) by rw [← centre_add, add_neg_cancel],
        latticePoint_neg]
      module
  · rw [← hmove p _ _ (hv i) (fun t => ?_) fun t => hoff _ _ _]
    · exact (FreeGroup.lift_apply_of).symm
    · rw [← torusChange_add hH]
      congr 1
      rw [stepPath, stepPath, show centre p = centre 0 + latticePoint p by rw [← centre_add, zero_add]]
      abel

/-- A change of parametrisation acts on holonomies through a homomorphism. -/
theorem exists_hom_holonomy_torusChange (hH : IsTorusChange H) :
    ∃ φ : FreeGroup (Fin 2) →* FreeGroup (Fin 2), ∀ γ g, IsClosedCurve γ →
      holonomy γ = ConjClasses.mk g → holonomy (fun t => H (γ t)) = ConjClasses.mk (φ g) := by
  obtain ⟨φ, hφ⟩ := exists_hom_stepPath hH
  refine ⟨φ, fun γ g hγ hg => ?_⟩
  set l := g.toWord.map some ++ [none] with hl_def
  have hl : l ≠ [] := by simp [hl_def]
  have hred : FreeGroup.mk l.reduceOption = g := by
    simp [hl_def, List.reduceOption, List.filterMap_append, FreeGroup.mk_toWord]
  have hc := isClosedCurve_polygon hl
  have hhom : IsFreelyHomotopic γ (polygon l) := (isFreelyHomotopic_iff_holonomy_eq hγ hc).2 (by
    rw [hg, holonomy_polygon hl, hred])
  rw [holonomy_eq_of_isFreelyHomotopic (isFreelyHomotopic_torusChange hH hhom)]
  obtain ⟨w, hw⟩ := exists_isSheet_of_isClosedCurve (isClosedCurve_torusChange hH hc)
  have hN : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_of_ne_nil hl
  have key : ∀ i : ℕ, i ≤ l.length →
      w (i / l.length) = w 0 * φ (FreeGroup.mk (l.take i).reduceOption) := by
    intro i
    induction i with
    | zero => simp [List.reduceOption, ← FreeGroup.one_eq_mk]
    | succ i ih =>
      intro hi
      have hst : stepAt hl (i : ℤ) = l[i] := by
        have e : ((i : ℤ) % (l.length : ℤ)).toNat = i := by
          rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (show i < l.length from hi)),
            Int.toNat_natCast]
        simp [stepAt, e]
      let g : ℝ → ℝ := fun t => ((i : ℝ) + max 0 (min 1 t)) / l.length
      have hg : Continuous g := (continuous_const.add continuous_clamp).div_const _
      have he : (fun t => H (polygon l (g t))) = fun t => H (stepPath (corner l i) l[i] t) := by
        funext t
        have hcl : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        have e : (l.length : ℝ) * g t = i + max 0 (min 1 t) := by
          simp only [g]
          field_simp
        rw [polygon, e, interp_eq (n := (i : ℤ)) (by push_cast; linarith [hcl.1])
          (by push_cast; linarith [hcl.2]), corner_succ hl, hst, centre_add, add_sub_cancel_left,
          stepPath]
        push_cast
        rw [add_sub_cancel_left]
      have hstep := hφ (corner l i) l[i] (fun t => w (g t)) (by
        rw [← he]
        exact hw.comp hg)
      have g0 : g 0 = (i : ℝ) / l.length := by simp [g]
      have g1 : g 1 = ((i + 1 : ℕ) : ℝ) / l.length := by simp [g]
      simp only [g0, g1] at hstep
      rw [inv_mul_eq_iff_eq_mul] at hstep
      rw [hstep, ih (Nat.le_of_succ_le hi), mul_assoc, ← _root_.map_mul, letterOf, FreeGroup.mul_mk,
        List.take_succ_eq_append_getElem hi]
      rcases l[i] <;> simp [List.reduceOption, List.filterMap_append]
  have h1 := key l.length le_rfl
  rw [div_self hN.ne', List.take_length, hred] at h1
  rw [holonomy_eq hw (isClosedCurve_torusChange hH hc), ConjClasses.mk_eq_mk_iff_isConj, h1]
  exact (isConj_iff.2 ⟨w 0, rfl⟩ : IsConj (φ g) _).symm

/-- Freely homotopic closed curves move by the same vector over a period. -/
theorem displacement_eq_of_isFreelyHomotopic (h : IsFreelyHomotopic γ γ') {p p' : ℤ × ℤ}
    (hp : ∀ t, γ (t + 1) = γ t + latticePoint p) (hp' : ∀ t, γ' (t + 1) = γ' t + latticePoint p') :
    p = p' := by
  obtain ⟨F, r, hF, hc, h0, h1⟩ := h
  obtain ⟨q, hq⟩ := exists_displacement hF fun u hu => (hc u hu).1
  have a := hq 0 (left_mem_Icc.2 zero_le_one) 0
  have b := hq 1 (right_mem_Icc.2 zero_le_one) 0
  rw [h0, hp 0] at a
  rw [h1, h1, hp' 0, add_right_comm] at b
  exact (latticePoint_injective (add_left_cancel a)).trans
    (latticePoint_injective (add_left_cancel b)).symm

/-- The abelianisation of the holonomy is the displacement. -/
theorem abelianMap_eq_of_holonomy_eq (hγ : IsClosedCurve γ) {g : FreeGroup (Fin 2)}
    (hg : holonomy γ = ConjClasses.mk g) {p : ℤ × ℤ}
    (hp : ∀ t, γ (t + 1) = γ t + latticePoint p) :
    (abelianMap g).toAdd = ![p.1, p.2] := by
  set l := g.toWord.map some ++ [none] with hl_def
  have hl : l ≠ [] := by simp [hl_def]
  have hred : FreeGroup.mk l.reduceOption = g := by
    simp [hl_def, List.reduceOption, List.filterMap_append, FreeGroup.mk_toWord]
  have hhom : IsFreelyHomotopic γ (polygon l) :=
    (isFreelyHomotopic_iff_holonomy_eq hγ (isClosedCurve_polygon hl)).2
      (by rw [hg, holonomy_polygon hl, hred])
  rw [displacement_eq_of_isFreelyHomotopic hhom hp (polygon_add_one hl), ← hred]
  clear_value l
  clear hl_def hhom hl hred
  induction l with
  | nil => funext r; fin_cases r <;> simp [List.reduceOption, ← FreeGroup.one_eq_mk, totalStep]
  | cons x l ih =>
    have e : FreeGroup.mk (x :: l).reduceOption =
        letterOf x * FreeGroup.mk l.reduceOption := by
      rcases x <;> simp [letterOf, List.reduceOption, FreeGroup.mul_mk]
    rw [e, _root_.map_mul, toAdd_mul, ih]
    rcases x with - | ⟨i, b⟩
    · simp [letterOf, ← FreeGroup.one_eq_mk, totalStep, stepOf]
    · fin_cases i <;> cases b <;> funext r <;> fin_cases r <;>
        simp [letterOf, totalStep, stepOf, abelianMap]

/-- A change of parametrisation acts on holonomies through a product of twists with the matrix by
which it moves the lattice. -/
theorem exists_twistAction_holonomy_torusChange (hH : IsTorusChange H) :
    ∃ u : FreeGroup (Fin 2),
      (∀ p q : ℤ × ℤ, H (latticePoint p) = latticePoint q →
        (twistMatrix u : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![p.1, p.2] = ![q.1, q.2]) ∧
      ∀ γ g, IsClosedCurve γ → holonomy γ = ConjClasses.mk g →
        holonomy (fun t => H (γ t)) = ConjClasses.mk (twistAction u g) := by
  have hH' := isTorusChange_symm hH
  obtain ⟨φ, hφ⟩ := exists_hom_holonomy_torusChange hH
  obtain ⟨ψ, hψ⟩ := exists_hom_holonomy_torusChange hH'
  have inner : ∀ {f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}, (∀ g, IsConj g (f g)) →
      Function.Bijective f := fun {f} hf => by
    obtain ⟨c, hc⟩ := FreeGroup.exists_eq_conj_of_forall_isConj f hf
    rw [show (f : FreeGroup (Fin 2) → FreeGroup (Fin 2)) = MulAut.conj c from funext hc]
    exact MulEquiv.bijective _
  have h₁ : Function.Bijective (ψ.comp φ) := inner fun g => by
    obtain ⟨α, hα, hg⟩ := exists_holonomy_eq (ConjClasses.mk g)
    have := hψ _ _ (isClosedCurve_torusChange hH hα) (hφ α g hα hg)
    simp only [Homeomorph.symm_apply_apply, hg] at this
    exact ConjClasses.mk_eq_mk_iff_isConj.1 this
  have h₂ : Function.Bijective (φ.comp ψ) := inner fun g => by
    obtain ⟨α, hα, hg⟩ := exists_holonomy_eq (ConjClasses.mk g)
    have := hφ _ _ (isClosedCurve_torusChange hH' hα) (hψ α g hα hg)
    simp only [Homeomorph.apply_symm_apply, hg] at this
    exact ConjClasses.mk_eq_mk_iff_isConj.1 this
  have hbij : Function.Bijective φ :=
    ⟨Function.Injective.of_comp h₁.1, Function.Surjective.of_comp h₂.2⟩
  obtain ⟨h0, a, b, c, d, hdet, hlat⟩ := hH
  have hH : IsTorusChange H := ⟨h0, a, b, c, d, hdet, hlat⟩
  obtain ⟨u, hu⟩ := Matrix.SpecialLinearGroup.surjective_of_transvections coe_twistMatrix_zero
    coe_twistMatrix_one ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; linear_combination hdet⟩
  have hM : ∀ p q : ℤ × ℤ, H (latticePoint p) = latticePoint q →
      (twistMatrix u : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![p.1, p.2] = ![q.1, q.2] := fun p q hpq => by
    have h' := hlat 0 p.1 p.2
    rw [zero_add, h0, zero_add] at h'
    obtain rfl := latticePoint_injective (hpq.symm.trans h')
    rw [hu]
    funext r
    fin_cases r <;> simp [Matrix.mulVec, dotProduct]
  obtain ⟨e, he⟩ := FreeGroup.exists_eq_conj_of_abelianMap_eq
    ((twistAction u)⁻¹ * MulEquiv.ofBijective φ hbij) fun g => by
      obtain ⟨α, hα, hg⟩ := exists_holonomy_eq (ConjClasses.mk g)
      obtain ⟨p, hp⟩ := hα.2.1
      obtain ⟨q, hq⟩ := exists_torusChange_latticePoint hH p
      have e₁ := toAdd_abelianMap_twistAction u ((twistAction u)⁻¹ (φ g))
      rw [show twistAction u ((twistAction u)⁻¹ (φ g)) = φ g from
        (twistAction u).apply_symm_apply (φ g), abelianMap_eq_of_holonomy_eq
          (isClosedCurve_torusChange hH hα) (hφ α g hα hg) (p := q)
          fun t => by rw [hp, torusChange_add hH, hq], ← hM p q hq,
        ← abelianMap_eq_of_holonomy_eq hα hg hp] at e₁
      have e₂ := congrArg (fun v => ((twistMatrix u)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 *ᵥ v) e₁
      simp only [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at e₂
      exact (Multiplicative.toAdd.injective e₂).symm
  refine ⟨u, hM, fun γ g hγ hg => ?_⟩
  rw [hφ γ g hγ hg, ConjClasses.mk_eq_mk_iff_isConj]
  refine (isConj_iff.2 ⟨twistAction u e, ?_⟩ : IsConj (twistAction u g) (φ g)).symm
  rw [← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, ← he g]
  exact (twistAction u).apply_symm_apply (φ g)

/-- A change of parametrisation that fixes the lattice does not move free homotopy classes. -/
theorem isFreelyHomotopic_torusChange_self (hH : IsTorusChange H)
    (hfix : ∀ q, H (latticePoint q) = latticePoint q) (hγ : IsClosedCurve γ) :
    IsFreelyHomotopic (fun t => H (γ t)) γ := by
  obtain ⟨u, hu, hhol⟩ := exists_twistAction_holonomy_torusChange hH
  have hM : twistMatrix u = 1 := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have a0 := congrFun (hu (1, 0) (1, 0) (hfix _)) i
    have a1 := congrFun (hu (0, 1) (0, 1) (hfix _)) i
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.mulVec, dotProduct]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (twistAction_mem_zpowers_of_ker hM)
  obtain ⟨g, hg⟩ := ConjClasses.mk_surjective (holonomy γ)
  refine (isFreelyHomotopic_iff_holonomy_eq (isClosedCurve_torusChange hH hγ) hγ).2 ?_
  rw [hhol γ g hγ hg.symm, ← hg, ← hk, ← _root_.map_zpow, ConjClasses.mk_eq_mk_iff_isConj]
  exact (isConj_iff.2 ⟨boundaryWord ^ k, rfl⟩ : IsConj g _).symm

/-- Every matrix of determinant one is that of a linear change of parametrisation. -/
theorem exists_isTorusChange_latticePoint {a b c d : ℤ} (h : a * d - b * c = 1) :
    ∃ L : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange L ∧
      ∀ x, L x = ((a : ℝ) * x.1 + b * x.2, (c : ℝ) * x.1 + d * x.2) := by
  have hr : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
  refine ⟨⟨⟨fun x => ((a : ℝ) * x.1 + b * x.2, (c : ℝ) * x.1 + d * x.2),
    fun x => ((d : ℝ) * x.1 - b * x.2, -(c : ℝ) * x.1 + a * x.2), fun x => ?_, fun x => ?_⟩,
    by fun_prop, by fun_prop⟩, ⟨by simp, a, b, c, d, h, fun x i j => ?_⟩, fun x => rfl⟩
  · ext <;> simp only
    · linear_combination x.1 * hr
    · linear_combination x.2 * hr
  · ext <;> simp only
    · linear_combination x.1 * hr
    · linear_combination x.2 * hr
  · ext <;> simp [latticePoint] <;> ring

/-- **The effect of a change of parametrisation on free homotopy classes depends only on how it
moves the lattice.** -/
theorem isFreelyHomotopic_torusChange_congr (hH : IsTorusChange H) (hH' : IsTorusChange H')
    (h : ∀ q, H (latticePoint q) = H' (latticePoint q)) (hγ : IsClosedCurve γ) :
    IsFreelyHomotopic (fun t => H (γ t)) fun t => H' (γ t) := by
  have := isFreelyHomotopic_torusChange hH' (isFreelyHomotopic_torusChange_self
    (isTorusChange_comp hH (isTorusChange_symm hH')) (fun q => by simp [h]) hγ)
  simpa using this

/-- The type D structure of a collection of curves depends on the parametrisation only through
the way it moves the lattice. -/
theorem isTypeDOfCurves_congr {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} {r : ℕ}
    {C : Fin r → DecoratedCurve} (h : IsTypeDOfCurves N C H) (hH' : IsTorusChange H')
    (e : ∀ q, H (latticePoint q) = H' (latticePoint q)) : IsTypeDOfCurves N C H' := by
  obtain ⟨hH, k, w, N', hw, hrest⟩ := h
  refine ⟨hH', k, w, N', fun c => ⟨(hw c).1, isFreelyHomotopic_trans ?_ (hw c).2⟩, hrest⟩
  refine isFreelyHomotopic_torusChange_congr (isTorusChange_symm hH') (isTorusChange_symm hH)
    (fun q => ?_) (C c).isImmersed.1
  obtain ⟨m, hm⟩ := exists_torusChange_latticePoint (isTorusChange_symm hH) q
  rw [hm, Homeomorph.symm_apply_eq, ← e, ← hm, Homeomorph.apply_symm_apply]

end BorderedFloer.PuncturedTorus
