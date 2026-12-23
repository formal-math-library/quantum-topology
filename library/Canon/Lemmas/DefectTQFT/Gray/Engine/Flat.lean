/-
Pictures that are flat near the boundary of the cube.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Pictured

/-!
# Flat pictures and axis maps

A picture on the unit cube is flat with margin `δ` when the mark of a point only depends on its
coordinates clamped to `[2 δ, 1 - 2 δ]`. Moving every coordinate increasingly by itself keeps
orientation values, so a flat picture is carried to itself by the map that shrinks the cube onto
its inner cube at the depth `δ`, and its boundary is repeated through the shell outside it.

## Main definitions and results

* `DefectTQFT.IsFlat`, `DefectTQFT.IsFlat.shellMap_eq`.
* `DefectTQFT.exists_axisMap`, `DefectTQFT.keepsMarks_axisMap`.
* `DefectTQFT.exists_shrinkMap`: shrinking onto the inner cube.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u}

/-- The point with every coordinate clamped to `[2 δ, 1 - 2 δ]`. -/
def flatPoint (δ : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => max (2 * δ) (min (1 - 2 * δ) (q i))

/-- On the unit cube the picture only sees the clamped point. -/
def IsFlat {α : Type*} (δ : ℝ) (μ : (Fin 3 → ℝ) → α) : Prop :=
  ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) → μ q = μ (flatPoint δ q)

variable {δ δ' : ℝ} {μ : (Fin 3 → ℝ) → Mark L}

/-- Points with the same clamped point have the same mark. -/
theorem IsFlat.eq_of_flatPoint_eq {α : Type*} {ν : (Fin 3 → ℝ) → α} (h : IsFlat δ ν)
    {p q : Fin 3 → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    (e : flatPoint δ p = flatPoint δ q) : ν p = ν q := by
  rw [h p hp, h q hq, e]

/-- A smaller margin is flat as well. -/
theorem IsFlat.mono {α : Type*} {ν : (Fin 3 → ℝ) → α} (h : IsFlat δ ν) (h0 : 0 ≤ δ')
    (hle : δ' ≤ δ) (h1 : δ ≤ 1 / 4) : IsFlat δ' ν := fun q hq => by
  refine h.eq_of_flatPoint_eq hq (fun i => ⟨le_max_of_le_left (by linarith),
    max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩) (funext fun i => ?_)
  simp only [flatPoint]
  grind

/-- Pushing away from the two ends stays within the same margin. -/
theorem flatPoint_shellCoord {c : ℝ} (hc : c ≤ δ) (h1 : δ ≤ 1 / 4) (x : ℝ) :
    max (2 * δ) (min (1 - 2 * δ) (shellCoord c x)) = max (2 * δ) (min (1 - 2 * δ) x) := by
  have hm := (strictMono_shellCoord c).monotone
  have key : ∀ y ∈ Icc (2 * δ) (1 - 2 * δ), shellCoord c y = y := fun y hy =>
    shellCoord_of_mem ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rcases le_total x (2 * δ) with h | h
  · have h' : shellCoord c x ≤ 2 * δ :=
      (hm h).trans (key _ ⟨le_rfl, by linarith⟩).le
    rw [max_eq_left ((min_le_right _ _).trans h'), max_eq_left ((min_le_right _ _).trans h)]
  rcases le_total (1 - 2 * δ) x with h2 | h2
  · have h' : 1 - 2 * δ ≤ shellCoord c x :=
      (key _ ⟨by linarith, le_rfl⟩).ge.trans (hm h2)
    rw [min_eq_left h', min_eq_left h2]
  · rw [key x ⟨h, h2⟩]

/-- A flat picture shows its boundary through the whole shell. -/
theorem IsFlat.shellMap_eq {α : Type*} {ν : (Fin 3 → ℝ) → α} (h : IsFlat δ ν) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 4) {p : Fin 3 → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    ν (shellMap δ (p, s)) = ν p := by
  have hc := shellPush_mem h0 s
  exact h.eq_of_flatPoint_eq (fun i => ⟨hc.1.trans (shellCoord_mem hc.1 (hc.2.trans h1) (hp i)).1,
    (shellCoord_mem hc.1 (hc.2.trans h1) (hp i)).2.trans (sub_le_self _ hc.1)⟩) hp
    (funext fun i => flatPoint_shellCoord hc.2 h1 (p i))

/-- Increasing piecewise affine bijections of the line, one for each coordinate, give a piecewise
affine homeomorphism of space. -/
theorem exists_axisMap {g : Fin 3 → ℝ → ℝ} (hg : ∀ i, IsPiecewiseAffine (g i))
    (hm : ∀ i, StrictMono (g i)) (hs : ∀ i, Function.Surjective (g i)) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsPiecewiseAffine T ∧ IsPiecewiseAffine T.symm ∧
      ∀ q i, T q i = g i (q i) := by
  have hg' : ∀ i, IsPiecewiseAffine fun z : ℝ × ℝ => g i z.1 :=
    fun i => (hg i).comp IsPiecewiseAffine.fst
  set inv : Fin 3 → ℝ → ℝ := fun i y => fibreInverse (fun z : ℝ × ℝ => g i z.1) (y, 0)
  have hinv : ∀ i, IsPiecewiseAffine (inv i) := fun i =>
    (isPiecewiseAffine_fibreInverse (hg' i) (fun _ => hm i) fun _ => hs i).comp
      (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const 0))
  have hT : IsPiecewiseAffine fun (q : Fin 3 → ℝ) i => g i (q i) :=
    IsPiecewiseAffine.pi fun i => (hg i).comp (IsPiecewiseAffine.id.apply i)
  have hT' : IsPiecewiseAffine fun (q : Fin 3 → ℝ) i => inv i (q i) :=
    IsPiecewiseAffine.pi fun i => (hinv i).comp (IsPiecewiseAffine.id.apply i)
  exact ⟨{ toFun := fun q i => g i (q i)
           invFun := fun q i => inv i (q i)
           left_inv := fun q => funext fun i =>
             fibreInverse_apply (f := fun z : ℝ × ℝ => g i z.1) (fun _ => hm i) (q i) 0
           right_inv := fun q => funext fun i =>
             apply_fibreInverse (f := fun z : ℝ × ℝ => g i z.1) (fun _ => hs i) (q i) 0
           continuous_toFun := hT.continuous
           continuous_invFun := hT'.continuous }, hT, hT', fun _ _ => rfl⟩

/-- Stretching every coordinate by a positive factor keeps the sign of orientation values. -/
theorem Mark.orientValue_scale_pos (m : Mark L) {k : ℕ} {v v' : Fin k → Fin 3 → ℝ}
    {c : Fin 3 → ℝ} (hc : ∀ l, 0 < c l) (hv : ∀ j l, v' j l = c l * v j l)
    (h : m.orientValue (List.ofFn v) ≠ 0) :
    0 < m.orientValue (List.ofFn v) * m.orientValue (List.ofFn v') := by
  have hsq : ∀ {x r : ℝ}, x ≠ 0 → 0 < r → 0 < x * (r * x) := fun hx hr => by
    rw [mul_left_comm]; exact mul_pos hr (mul_self_pos.2 hx)
  rcases k with _ | _ | _ | _ | k
  · cases m <;> simp [Mark.orientValue] at h ⊢
  · cases m with
    | line X σ =>
      simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue, hv] at h ⊢
      rw [mul_left_comm ((σ : ℤ) : ℝ) (c 2)]
      exact hsq h (hc 2)
    | _ => simp [Mark.orientValue] at h
  · cases m with
    | surface x =>
      simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue, hv] at h ⊢
      rw [show ∀ a b a' b' : ℝ, ((x.2 : ℤ) : ℝ) * (c 2 * a * (c 1 * b) - c 1 * a' * (c 2 * b')) =
        c 1 * c 2 * (((x.2 : ℤ) : ℝ) * (a * b - a' * b')) from fun a b a' b' => by ring]
      exact hsq h (mul_pos (hc 1) (hc 2))
    | _ => simp [Mark.orientValue] at h
  · cases m with
    | bulk u =>
      simp only [List.ofFn_succ, List.ofFn_zero, Mark.orientValue] at h ⊢
      have : (Matrix.of ![v' 0, v' (Fin.succ 0), v' (Fin.succ (Fin.succ 0))]).det =
          c 0 * c 1 * c 2 *
            (Matrix.of ![v 0, v (Fin.succ 0), v (Fin.succ (Fin.succ 0))]).det := by
        simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hv]
        ring
      rw [this]
      exact hsq h (mul_pos (mul_pos (hc 0) (hc 1)) (hc 2))
    | _ => simp [Mark.orientValue] at h
  · cases m <;> simp [Mark.orientValue, List.ofFn_succ] at h

/-- An axis map keeps marks that it carries along. -/
theorem keepsMarks_axisMap {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {g : Fin 3 → ℝ → ℝ}
    (hT : IsPiecewiseAffine T) (hT' : IsPiecewiseAffine T.symm) (hTg : ∀ q i, T q i = g i (q i))
    (hm : ∀ i, StrictMono (g i)) {X : Set (Fin 3 → ℝ)} {μ' : (Fin 3 → ℝ) → Mark L}
    (hμ : ∀ v ∈ X, μ' (T v) = μ v) : KeepsMarks T X μ μ' where
  isPiecewiseAffine := hT
  isPiecewiseAffine_symm := hT'
  stratum_eq v hv := by rw [hμ v hv]
  pos := by
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    have hslope : ∀ l, ∃ c : ℝ, 0 < c ∧ ∀ a, g l (q a l) - g l (q 0 l) = c * (q a l - q 0 l) :=
      fun l => exists_slope (hm l) fun w hw => by
        have := congrFun (hq w hw).2.2 l
        simpa [hTg, Finset.sum_apply] using this
    choose c hc hca using hslope
    simp only [markVolume, List.append_nil] at h0 ⊢
    rw [← (hq _ he).2.2, hμ _ (hq _ he).1]
    exact Mark.orientValue_scale_pos _ hc
      (fun j l => by simp only [Pi.sub_apply, hTg]; exact hca l j.succ) h0

/-- The map that shrinks the unit cube onto its inner cube at the depth `δ` along the axes. -/
theorem exists_shrinkMap (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 4) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ),
      (∀ p, (∀ i, p i ∈ Icc (0 : ℝ) 1) → T p = shellMap δ (p, 0)) ∧
      (T '' {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} = {q | ∀ i, q i ∈ Icc δ (1 - δ)}) ∧
      IsPiecewiseAffine T ∧ IsPiecewiseAffine T.symm ∧
      ∀ {μ : (Fin 3 → ℝ) → Mark L}, IsFlat δ μ → ∀ {X : Set (Fin 3 → ℝ)},
        (∀ v ∈ X, ∀ i, v i ∈ Icc (0 : ℝ) 1) → KeepsMarks T X μ μ := by
  set g : ℝ → ℝ := fun x => shellCoord δ (max 0 (min 1 x)) + (x - max 0 (min 1 x)) with hg
  have hcl : IsPiecewiseAffine fun x : ℝ => max 0 (min 1 x) :=
    (IsPiecewiseAffine.const (0 : ℝ)).max
        ((IsPiecewiseAffine.const (1 : ℝ)).min IsPiecewiseAffine.id)
  have hga : IsPiecewiseAffine g := (isPiecewiseAffine_shellCoord.comp
    (hcl.prodMk (IsPiecewiseAffine.const δ))).add (IsPiecewiseAffine.id.sub hcl)
  have hgm : StrictMono g := fun x y hxy => by
    have h2 : x - max 0 (min 1 x) ≤ y - max 0 (min 1 y) := by grind
    rcases (show max 0 (min 1 x) ≤ max 0 (min 1 y) from
      max_le_max le_rfl (min_le_min le_rfl hxy.le)).eq_or_lt with e | e
    · simp only [hg, e]; linarith
    · have := strictMono_shellCoord δ e
      simp only [hg]; linarith
  have hlo : ∀ x ≤ 0, g x = x + δ := fun x hx => by
    simp only [hg, max_eq_left ((min_le_right (1 : ℝ) x).trans hx), shellCoord_zero h0]; ring
  have hhi : ∀ x, 1 ≤ x → g x = x - δ := fun x hx => by
    simp only [hg, min_eq_left hx, max_eq_right zero_le_one, shellCoord_one h0 h1]; ring
  have hgs : Function.Surjective g := fun y => mem_range_of_exists_le_of_exists_ge hga.continuous
    ⟨min 0 (y - δ), by rw [hlo _ (min_le_left _ _)]; linarith [min_le_right 0 (y - δ)]⟩
    ⟨max 1 (y + δ), by rw [hhi _ (le_max_left _ _)]; linarith [le_max_right 1 (y + δ)]⟩
  obtain ⟨T, hT, hT', hTg⟩ := exists_axisMap (g := fun _ => g) (fun _ => hga) (fun _ => hgm)
    fun _ => hgs
  have hTs : ∀ p, (∀ i, p i ∈ Icc (0 : ℝ) 1) → T p = shellMap δ (p, 0) := fun p hp => by
    funext i
    rw [hTg, show shellMap δ (p, 0) i = shellCoord (shellPush δ 0) (p i) from rfl,
      shellPush_of_mem ⟨le_rfl, zero_le_one⟩, sub_zero, mul_one]
    simp [hg, min_eq_right (hp i).2, max_eq_right (hp i).1]
  refine ⟨T, hTs, ?_, hT, hT', fun {μ} hμ {X} hX => keepsMarks_axisMap hT hT' hTg (fun _ => hgm)
    fun v hv => by rw [hTs v (hX v hv), hμ.shellMap_eq h0 h1 (hX v hv)]⟩
  have e0 : g 0 = δ := by rw [hlo 0 le_rfl, zero_add]
  have e1 : g 1 = 1 - δ := by rw [hhi 1 le_rfl]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩ i
    rw [hTg, ← e1, ← e0]
    exact ⟨hgm.monotone (hp i).1, hgm.monotone (hp i).2⟩
  · intro hq
    refine ⟨T.symm q, fun i => ?_, T.apply_symm_apply q⟩
    have e := hTg (T.symm q) i
    rw [T.apply_symm_apply] at e
    have := hq i
    rw [e, ← e1, ← e0] at this
    exact ⟨hgm.le_iff_le.1 this.1, hgm.le_iff_le.1 this.2⟩

end DefectTQFT

end
