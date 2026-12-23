/-
The degree on the disc of opposite coordinates and of coordinates twisted along the core.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Balance
import Canon.Bridge.Proofs.CGP.Torsion.Phase.OutDegree

/-!
# Opposite and twisted coordinates on a disc

Outward coordinates turned over through a field tangent to the boundary torus have the degree
one less the degree.  Coordinates radially constant in the turned frame which start along the
axis and against it differ in degree by the degree of the turn.

## Main results

* `Canon.FieldDegree.outClass_congr`: only the values on the disc count.
* `Canon.FieldDegree.HasOutDegree.opposite`: turning over.
* `Canon.FieldDegree.hasOutDegree_add_of_radial`: the twist along the core.
-/

noncomputable section

open Set
open scoped Real

namespace Canon.FieldDegree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {A : C(Circle × E3, E3)}

theorem rot_smul_add (a : Circle) (c d : ℝ) (x y : E3) :
    rot (a, c • x + d • y) = c • rot (a, x) + d • rot (a, y) := by
  simp only [rot, ContinuousMap.coe_mk, map_add, map_smul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, mul_add, mul_smul_comm]
  rw [← map_smul, ← map_smul, ← map_add]
  rfl

/-- Only the values on the disc count. -/
theorem outClass_congr {W W' : C(ℂ, E3)} (h : ∀ z : ℂ, ‖z‖ ≤ 1 → W z = W' z) :
    outClass A W = outClass A W' := by
  have hd : cylinderClass (discFamily A W) circleCycle =
      cylinderClass (discFamily A W') circleCycle :=
    cylinderClass_congr_univ fun a t ht => congrArg (fun v => A (a, v)) (h _ (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, Circle.norm_coe, mul_one]
      exact ht.2))
  have ho : cylinderClass (outLine A W) circleCycle = cylinderClass (outLine A W') circleCycle :=
    cylinderClass_congr_univ fun a t _ => by
      simp [outLine, h _ (Circle.norm_coe a).le]
  rw [outClass, outClass, discClass, discClass, hd, ho, h 0 (by simp)]

/-- The constant turn from the axis to a positive multiple of it is the turn in the frame. -/
theorem arcClass_axis_pos (hA : IsFrame A) {c : ℝ} (hc : 0 < c) :
    arcClass (twisted A) axis (vec c 0) circleCycle = arcClass A axis (vec c 0) circleCycle := by
  let γ : C(ℝ, E3) := ⟨fun t =>
      vec ((1 - (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) +
        (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) * c) 0,
    UnknotTube.splitEquiv.symm.continuous.comp (by fun_prop)⟩
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht h => by
    have h' := (vec_eq_zero.1 h).1
    simp only [projIcc_of_mem _ ht] at h'
    rcases ht.1.eq_or_lt with e | e
    · subst e
      simp at h'
    · nlinarith [mul_pos e hc, ht.2]
  let G : C(Circle × ℝ, E3) := ⟨fun p => A (p.1, γ p.2), by fun_prop⟩
  have h0 : γ 0 = axis := by
    show vec (1 - _ + _ * c) 0 = axis
    simp [axis]
  have h1 : γ 1 = vec c 0 := by
    show vec (1 - _ + _ * c) 0 = _
    simp
  rw [← cylinderClass_eq_arcClass hA (G := G) γ (fun _ _ _ => rfl) hγ h0 h1
      singularBoundary_circleCycle,
    cylinderClass_eq_arcClass (isFrame_twisted hA) (G := G) γ (fun a t _ => by
      show A (a, γ t) = twisted A (a, γ t)
      rw [twisted_apply]
      exact congrArg (fun v => A (a, v))
        ((rot_vec a _ 0).trans (by rw [mul_zero]; rfl)).symm) hγ h0 h1
      singularBoundary_circleCycle]

/-- **The opposite coordinates.**  Outward coordinates `W` of degree `n`, turned over through `K`
in the collar where `σ` falls from one to zero, have the degree `e - n`. -/
theorem HasOutDegree.opposite (hA : IsFrame A) {e : ℤ} (he : HasTurnDegree A e)
    {W W' K : C(ℂ, E3)} {σ : C(ℂ, ℝ)} (hW : ∀ z, W z ≠ 0)
    (hσ : ∀ z : ℂ, ‖z‖ ≤ 1 → σ z ∈ Icc (0 : ℝ) 1)
    (hW' : ∀ z : ℂ, ‖z‖ ≤ 1 → W' z = Real.cos (π * σ z) • W z + Real.sin (π * σ z) • K z)
    (hne : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ m ∈ Icc (σ z) 1,
      Real.cos (π * m) • W z + Real.sin (π * m) • K z ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {k : E3} (hσ1 : ∀ a : Circle, σ a = 0)
    (hW1 : ∀ a : Circle, W a = rot (a, vec 0 κ)) (hK1 : ∀ a : Circle, K a = rot (a, k)) {n : ℤ}
    (h : HasOutDegree A W n) : HasOutDegree A W' (e - n) := by
  have hz : (0 : ℝ) < (κ : ℂ).re := by simpa using hκ
  have hρ : vec 0 (κ : ℂ) ≠ 0 := fun h' => by
    simp [vec_eq_zero, hκ.ne'] at h'
  have hW1' : ∀ a : Circle, W' a = rot (a, vec 0 κ) := fun a => by
    rw [hW' _ (Circle.norm_coe a).le, hσ1, hW1]
    simp
  rw [hasOutDegree_iff hA hz hW1']
  rw [hasOutDegree_iff hA hz hW1] at h
  let c : C(ℝ, ℝ) := ⟨fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ),
    continuous_subtype_val.comp continuous_projIcc⟩
  have hc01 : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by simp [c, projIcc_of_mem _ ht]
  let m : C(ℝ × ℂ, ℝ) := ⟨fun p => max (σ (discRetract p.2)) (1 - c p.1), by fun_prop⟩
  let H : C(ℝ × ℂ, E3) := ⟨fun p => Real.cos (π * m p) • W (discRetract p.2) +
    Real.sin (π * m p) • K (discRetract p.2), by fun_prop⟩
  have hH : ∀ p, H p ≠ 0 := fun p => hne _ (norm_discRetract_le _) _
    ⟨le_max_left _ _, max_le (hσ _ (norm_discRetract_le _)).2
      (by linarith [(hc01 p.1).1])⟩
  let Wn : C(ℂ, E3) := ⟨fun z => -W z, by fun_prop⟩
  have hn := h.neg hA hW (W' := Wn) (fun _ => rfl) hρ he
  refine (show -n + e = e - n by ring) ▸ hn.congr hA hH (fun z hz' => ?_) (fun z hz' => ?_)
    (neg_ne_zero.2 hρ) hρ ?_
  · show Real.cos (π * max (σ (discRetract z)) (1 - c 0)) • W (discRetract z) +
      Real.sin (π * max (σ (discRetract z)) (1 - c 0)) • K (discRetract z) = -W z
    rw [discRetract_of_le hz', hc 0 ⟨le_rfl, zero_le_one⟩, sub_zero,
      max_eq_right (hσ z hz').2]
    simp
  · show Real.cos (π * max (σ (discRetract z)) (1 - c 1)) • W (discRetract z) +
      Real.sin (π * max (σ (discRetract z)) (1 - c 1)) • K (discRetract z) = W' z
    rw [discRetract_of_le hz', hc 1 ⟨zero_le_one, le_rfl⟩, sub_self,
      max_eq_left (hσ z hz').1, hW' z hz']
  · let γ : C(ℝ, E3) := ⟨fun t => Real.cos (π * (1 - c t)) • vec 0 (κ : ℂ) +
      Real.sin (π * (1 - c t)) • k, by fun_prop⟩
    have hγ : ∀ a : Circle, ∀ t : ℝ, H (t, a) = rot (a, γ t) := fun a t => by
      show Real.cos (π * max (σ (discRetract a)) (1 - c t)) • W (discRetract a) +
        Real.sin (π * max (σ (discRetract a)) (1 - c t)) • K (discRetract a) = _
      rw [discRetract_of_le (Circle.norm_coe a).le, hσ1, hW1, hK1,
        max_eq_right (by linarith [(hc01 t).2] : (0 : ℝ) ≤ 1 - c t)]
      exact (rot_smul_add _ _ _ _ _).symm
    refine cylinderClass_eq_arcClass (isFrame_twisted hA) γ
      (fun a t _ => congrArg (fun v => A (a, v)) (hγ a t)) (fun t _ h' => ?_) ?_ ?_
      singularBoundary_circleCycle
    · refine hH (t, ((1 : Circle) : ℂ)) ((hγ 1 t).trans ?_)
      rw [h']
      simp [rot]
    · simp [γ, hc 0 ⟨le_rfl, zero_le_one⟩]
    · simp [γ, hc 1 ⟨zero_le_one, le_rfl⟩]

/-- **The twist along the core.**  Coordinates `W`, `W'` which agree off the disc of radius `c`
and are radially constant on it in the turned frame, starting along the axis and against it, have
degrees that differ by the degree of the turn. -/
theorem hasOutDegree_add_of_radial (hA : IsFrame A) {e : ℤ} (he : HasTurnDegree A e)
    {W W' : C(ℂ, E3)} (hW : ∀ z, W z ≠ 0) (hW' : ∀ z, W' z ≠ 0) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (h : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → W z = W' z) (γ γ' : C(ℝ, E3))
    (hγ : ∀ a : Circle, ∀ t ∈ Icc (0 : ℝ) 1, W ((c : ℂ) * ((t : ℂ) * a)) = rot (a, γ t))
    (hγ' : ∀ a : Circle, ∀ t ∈ Icc (0 : ℝ) 1, W' ((c : ℂ) * ((t : ℂ) * a)) = rot (a, γ' t))
    {p : ℝ} (hp : 0 < p) (h0 : γ 0 = vec p 0) (h0' : γ' 0 = vec (-p) 0)
    {n : ℤ} (hn : HasOutDegree A W n) : HasOutDegree A W' (n + e) := by
  let Wc : C(ℂ, E3) → C(ℂ, E3) := fun V => ⟨fun z => V ((c : ℂ) * z), by fun_prop⟩
  have hz := singularBoundary_circleCycle
  have hT := isFrame_twisted hA
  have hne : ∀ (V : C(ℂ, E3)) (δ : C(ℝ, E3)), (∀ z, V z ≠ 0) →
      (∀ a : Circle, ∀ t ∈ Icc (0 : ℝ) 1, V ((c : ℂ) * ((t : ℂ) * a)) = rot (a, δ t)) →
      ∀ t ∈ Icc (0 : ℝ) 1, δ t ≠ 0 := fun V δ hV hδ t ht h' => hV _ <| by
    rw [hδ 1 t ht, h']
    simp [rot]
  have hq : vec p (0 : ℂ) ≠ 0 := fun h' => hp.ne' (vec_eq_zero.1 h').1
  have hnq : vec (-p) (0 : ℂ) ≠ 0 := fun h' => hp.ne' (neg_eq_zero.1 (vec_eq_zero.1 h').1)
  have h1 := HasDiscDegree.of_radial hA (W := Wc W) γ hγ (hne W γ hW hγ) (n := 0)
    (by rw [h0, arcClass_axis_pos hA hp, sub_self]; exact .zero)
    fun a => by simp [h0, rot_vec]
  have hd : HasDegree (arcClass A axis (vec (-p) 0) circleCycle -
      arcClass (twisted A) axis (vec (-p) 0) circleCycle) e := by
    have hneg : vec (-p) (0 : ℂ) = -vec p 0 := by rw [neg_vec, neg_zero]
    have e1 := negClass_arcClass hA axis_ne_zero hq hz
    have e2 := negClass_arcClass hT axis_ne_zero hq hz
    rw [← hneg] at e1 e2
    rw [← arcClass_trans hA axis_ne_zero neg_axis_ne_zero hnq hz,
      ← arcClass_trans hT axis_ne_zero neg_axis_ne_zero hnq hz, ← e1, ← e2,
      arcClass_axis_pos hA hp, add_sub_add_right_eq_sub]
    exact he
  have h1' := HasDiscDegree.of_radial hA (W := Wc W') γ' hγ' (hne W' γ' hW' hγ') (n := e)
    (by rwa [h0']) fun a => by simp [h0', rot_vec]
  have hrim : γ' 1 = γ 1 := by
    have hn1 : ‖(c : ℂ) * (((1 : ℝ) : ℂ) * ((1 : Circle) : ℂ))‖ = c := by
      simp [abs_of_pos hc]
    have h2 := h _ hn1.ge (hn1.le.trans hc1)
    rw [hγ 1 1 (right_mem_Icc.2 zero_le_one), hγ' 1 1 (right_mem_Icc.2 zero_le_one)] at h2
    simpa [rot] using h2.symm
  have hdisc := discClass_sub_eq_inner hA hW hW' hc hc1 h (Wc := Wc W) (Wc' := Wc W')
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hline : cylinderClass (outLine A W) circleCycle =
      cylinderClass (outLine A W') circleCycle :=
    cylinderClass_congr_univ fun a t _ => by
      simp [outLine, h _ (by rw [Circle.norm_coe]; exact hc1) (Circle.norm_coe a).le]
  unfold HasOutDegree outClass at hn ⊢
  unfold HasDiscDegree at h1 h1'
  rw [hrim] at h1'
  convert hn.add (h1'.sub h1) using 1
  · rw [hline]
    linear_combination (norm := abel) hdisc
  · ring

end Canon.FieldDegree
