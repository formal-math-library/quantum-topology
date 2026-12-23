import Canon.Lemmas.DefectTQFT.Gray.Grid.Margin
import Canon.Lemmas.DefectTQFT.Gray.Blend

/-!
# Comparing frames

A frame turns a slice, a function of a height `u`, of one time for every lane and of a level, into
a drawing in space: the height is an increasing piecewise affine function of the first coordinate,
the times are functions of the last two, the level is one of the last. The lane `l` is the interval
`[2 l, 2 l + 1]` of heights; a slice reads there the time of this lane alone and no time elsewhere.
Two frames whose times and levels differ by increasing reparametrisations, one for each lane,
give drawings that differ by a piecewise affine homeomorphism of space which is triangular in the
height and the last two coordinates.

## Main definitions and results

* `DefectTQFT.IsSlice`.
* `DefectTQFT.exists_laneBlend`: one reparametrisation that is the given one on every lane.
* `DefectTQFT.exists_frameMap`: the homeomorphism between two frames.
* `DefectTQFT.image_box_of_frameMap`: it carries a box with constant walls to a box.
-/

noncomputable section

open Function Set

namespace DefectTQFT

/-- A function of a height, of times indexed by lanes and of a level that reads only the time of
the lane in which the height lies. -/
def IsSlice {α : Type*} (n : ℕ) (G : ℝ → (ℕ → ℝ) → ℝ → α) : Prop :=
  ∀ u w v v', (∀ l ≤ n, u ∈ Icc (2 * (l : ℝ)) (2 * l + 1) → v l = v' l) → G u v w = G u v' w

/-- Monotone functions that agree outside an interval differ at most by the growth over it. -/
theorem abs_sub_le_of_eq_outside {f g : ℝ → ℝ} {y₀ y₁ : ℝ} (hy : y₀ ≤ y₁) (hf : Monotone f)
    (hg : Monotone g) (h₀ : ∀ y ≤ y₀, f y = g y) (h₁ : ∀ y, y₁ ≤ y → f y = g y) (y : ℝ) :
    |f y - g y| ≤ f y₁ - f y₀ := by
  have hK : 0 ≤ f y₁ - f y₀ := sub_nonneg.2 (hf hy)
  rcases le_total y y₀ with h | h
  · rwa [h₀ y h, sub_self, abs_zero]
  rcases le_total y₁ y with h' | h'
  · rwa [h₁ y h', sub_self, abs_zero]
  rw [abs_le]
  constructor <;> linarith [hf h, hf h', hg h, hg h', h₀ y₀ le_rfl, h₁ y₁ le_rfl]

variable {n : ℕ} {y₀ y₁ d₀ d₁ : ℝ} {b : ℕ → ℝ × ℝ → ℝ}

/-- Reparametrisations of the lanes are joined across the gaps. -/
theorem exists_laneBlend (hy : y₀ ≤ y₁) (hb : ∀ l ≤ n, IsPiecewiseAffine (b l))
    (hm : ∀ l ≤ n, ∀ z, StrictMono fun y => b l (y, z))
    (h₀ : ∀ l ≤ n, ∀ z, ∀ y ≤ y₀, b l (y, z) = y + d₀)
    (h₁ : ∀ l ≤ n, ∀ z y, y₁ ≤ y → b l (y, z) = y + d₁) :
    ∃ B : ℝ × ℝ × ℝ → ℝ, IsPiecewiseAffine B ∧ (∀ u z, StrictMono fun y => B (u, y, z)) ∧
      (∀ u z, ∀ y ≤ y₀, B (u, y, z) = y + d₀) ∧ (∀ u z y, y₁ ≤ y → B (u, y, z) = y + d₁) ∧
      (∀ l ≤ n, ∀ u ∈ Icc (2 * (l : ℝ)) (2 * l + 1), ∀ y z, B (u, y, z) = b l (y, z)) ∧
      ∀ y z r, (∀ l ≤ n, b l (y, z) = r) → ∀ u, B (u, y, z) = r := by
  suffices H : ∀ m ≤ n, ∃ B : ℝ × ℝ × ℝ → ℝ, IsPiecewiseAffine B ∧
      (∀ u z, StrictMono fun y => B (u, y, z)) ∧ (∀ u z, ∀ y ≤ y₀, B (u, y, z) = y + d₀) ∧
      (∀ u z y, y₁ ≤ y → B (u, y, z) = y + d₁) ∧
      (∀ l ≤ m, ∀ u ∈ Icc (2 * (l : ℝ)) (2 * l + 1), ∀ y z, B (u, y, z) = b l (y, z)) ∧
      ∀ y z r, (∀ l ≤ n, b l (y, z) = r) → ∀ u, B (u, y, z) = r from H n le_rfl
  intro m hmn
  induction m with
  | zero =>
    exact ⟨fun p => b 0 p.2, (hb 0 hmn).comp IsPiecewiseAffine.snd, fun _ z => hm 0 hmn z,
      fun _ z => h₀ 0 hmn z, fun _ z => h₁ 0 hmn z,
      fun l hl u _ y z => by rw [Nat.le_zero.1 hl], fun y z r h _ => h 0 hmn⟩
  | succ m ih =>
    obtain ⟨B, B1, B2, B3, B4, B5, B6⟩ := ih (Nat.le_of_succ_le hmn)
    set K := y₁ + d₁ - (y₀ + d₀)
    set s : ℝ → ℝ := fun u => u - (2 * m + 1)
    have hK : ∀ u y z, |B (u, y, z) - b (m + 1) (y, z)| ≤ K := fun u y z => by
      have h := abs_sub_le_of_eq_outside hy (B2 u z).monotone (hm _ hmn z).monotone
        (fun y hy => by rw [B3 u z y hy, h₀ _ hmn z y hy])
        (fun y hy => by rw [B4 u z y hy, h₁ _ hmn z y hy]) y
      simpa [B3 u z y₀ le_rfl, B4 u z y₁ le_rfl, K] using h
    have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0 0 0)
    refine ⟨fun p => blend K (s p.1) (B p) (b (m + 1) p.2),
      IsPiecewiseAffine.blend K (IsPiecewiseAffine.fst.sub (IsPiecewiseAffine.const _)) B1
        ((hb _ hmn).comp IsPiecewiseAffine.snd),
      fun u z => blend_strictMono K (s u) (B2 u z) (hm _ hmn z),
      fun u z y hy => by simp [B3 u z y hy, h₀ _ hmn z y hy, blend_self],
      fun u z y hy => by simp [B4 u z y hy, h₁ _ hmn z y hy, blend_self],
      fun l hl u hu y z => ?_, fun y z r h u => by simp [B6 y z r h, h _ hmn, blend_self]⟩
    rcases Nat.le_succ_iff.1 hl with hl | rfl
    · have : (l : ℝ) ≤ m := Nat.cast_le.2 hl
      show blend K (s u) (B (u, y, z)) (b (m + 1) (y, z)) = _
      rw [blend_eq_left ((hK u y z).trans (le_mul_of_one_le_right hK₀
        (by simp only [s]; linarith [hu.2]))), B5 l hl u hu]
    · show blend K (s u) (B (u, y, z)) (b (m + 1) (y, z)) = _
      have : 1 ≤ s u := by
        have := hu.1
        push_cast at this
        simp only [s]
        linarith
      rw [blend, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK₀ (sub_nonpos.2 this))]
      simp

variable {a a' : ℝ × ℝ × ℝ → ℝ} {c : ℝ → ℝ}

/-- Two frames that differ by reparametrisations of the lanes and of the level give drawings that
differ by a homeomorphism of space. -/
theorem exists_frameMap (ha : IsPiecewiseAffine a) (ha' : IsPiecewiseAffine a')
    (hma : ∀ y z, StrictMono fun x => a (x, y, z)) (hma' : ∀ y z, StrictMono fun x => a' (x, y, z))
    (hsa : ∀ y z, Surjective fun x => a (x, y, z)) (hsa' : ∀ y z, Surjective fun x => a' (x, y, z))
    (hc : IsPiecewiseAffine c) (hmc : StrictMono c) (hsc : Surjective c) (hy : y₀ ≤ y₁)
    (hb : ∀ l ≤ n, IsPiecewiseAffine (b l)) (hmb : ∀ l ≤ n, ∀ z, StrictMono fun y => b l (y, z))
    (h₀ : ∀ l ≤ n, ∀ z, ∀ y ≤ y₀, b l (y, z) = y + d₀)
    (h₁ : ∀ l ≤ n, ∀ z y, y₁ ≤ y → b l (y, z) = y + d₁) :
    ∃ (T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (B : ℝ × ℝ × ℝ → ℝ),
      IsPiecewiseAffine T ∧ IsPiecewiseAffine T.symm ∧
      (∀ q, a' (T q 0, T q 1, T q 2) = a (q 0, q 1, q 2) ∧
        T q 1 = B (a (q 0, q 1, q 2), q 1, q 2) ∧ T q 2 = c (q 2)) ∧
      (∀ u z, StrictMono fun y => B (u, y, z)) ∧
      (∀ u z, ∀ y ≤ y₀, B (u, y, z) = y + d₀) ∧ (∀ u z y, y₁ ≤ y → B (u, y, z) = y + d₁) ∧
      (∀ l ≤ n, ∀ u ∈ Icc (2 * (l : ℝ)) (2 * l + 1), ∀ y z, B (u, y, z) = b l (y, z)) ∧
      (∀ y z r, (∀ l ≤ n, b l (y, z) = r) → ∀ u, B (u, y, z) = r) ∧
      ∀ {α : Type*} (G : ℝ → (ℕ → ℝ) → ℝ → α), IsSlice n G →
        ∀ (τ τ' : ℕ → ℝ × ℝ → ℝ) (φ φ' : ℝ → ℝ), (∀ z, φ' (c z) = φ z) →
          (∀ l ≤ n, ∀ y z, τ' l (b l (y, z), c z) = τ l (y, z)) → ∀ q,
          G (a' (T q 0, T q 1, T q 2)) (fun l => τ' l (T q 1, T q 2)) (φ' (T q 2)) =
            G (a (q 0, q 1, q 2)) (fun l => τ l (q 1, q 2)) (φ (q 2)) := by
  obtain ⟨B, B1, B2, B3, B4, B5, B6⟩ := exists_laneBlend hy hb hmb h₀ h₁
  have hsB : ∀ u z, Surjective fun y => B (u, y, z) := fun u z w =>
    mem_range_of_exists_le_of_exists_ge
      (B1.continuous.comp (Continuous.prodMk continuous_const
        (Continuous.prodMk continuous_id continuous_const)))
      ⟨min y₀ (w - d₀), (B3 u z _ (min_le_left _ _)).trans_le
        (by linarith [min_le_right y₀ (w - d₀)])⟩
      ⟨max y₁ (w - d₁), ((by linarith [le_max_right y₁ (w - d₁)] :
        w ≤ max y₁ (w - d₁) + d₁)).trans_eq (B4 u z _ (le_max_left _ _)).symm⟩
  have hco : ∀ i, IsPiecewiseAffine fun p : ℝ × (Fin 3 → ℝ) => p.2 i := fun i =>
    IsPiecewiseAffine.snd.apply i
  obtain ⟨S₀, S01, S02, e₀⟩ := exists_axisHomeomorph (0 : Fin 3)
    (f := fun p => a (p.1, p.2 1, p.2 2))
    (ha.comp (IsPiecewiseAffine.fst.prodMk ((hco 1).prodMk (hco 2)))) (fun q => hma _ _)
    (fun q => hsa _ _) fun s q r => by simp
  obtain ⟨S₀', S01', S02', e₀'⟩ := exists_axisHomeomorph (0 : Fin 3)
    (f := fun p => a' (p.1, p.2 1, p.2 2))
    (ha'.comp (IsPiecewiseAffine.fst.prodMk ((hco 1).prodMk (hco 2)))) (fun q => hma' _ _)
    (fun q => hsa' _ _) fun s q r => by simp
  obtain ⟨S₁, S11, S12, e₁⟩ := exists_axisHomeomorph (1 : Fin 3)
    (f := fun p => B (p.2 0, p.1, p.2 2))
    (B1.comp ((hco 0).prodMk (IsPiecewiseAffine.fst.prodMk (hco 2)))) (fun q => B2 _ _)
    (fun q => hsB _ _) fun s q r => by simp
  obtain ⟨S₂, S21, S22, e₂⟩ := exists_axisHomeomorph (2 : Fin 3)
    (f := fun p : ℝ × (Fin 3 → ℝ) => c p.1) (hc.comp IsPiecewiseAffine.fst) (fun q => hmc)
    (fun q => hsc) fun s q r => rfl
  set U := fun q : Fin 3 → ℝ => S₂ (S₁ (S₀ q))
  let T := ((S₀.trans S₁).trans S₂).trans S₀'.symm
  have hU : ∀ q, U q 0 = a (q 0, q 1, q 2) ∧ U q 1 = B (a (q 0, q 1, q 2), q 1, q 2) ∧
      U q 2 = c (q 2) := fun q => by simp [U, e₀, e₁, e₂]
  have hT : ∀ q, S₀' (T q) = U q := fun q => S₀'.apply_symm_apply _
  have hT' : ∀ q, a' (T q 0, T q 1, T q 2) = a (q 0, q 1, q 2) ∧
      T q 1 = B (a (q 0, q 1, q 2), q 1, q 2) ∧ T q 2 = c (q 2) := fun q => by
    have h := hT q
    rw [e₀'] at h
    obtain ⟨h0, h1, h2⟩ := hU q
    rw [← h] at h0 h1 h2
    simpa using And.intro h0 (And.intro h1 h2)
  refine ⟨T, B, S02'.comp (S21.comp (S11.comp S01)), S02.comp (S12.comp (S22.comp S01')),
    hT', B2, B3, B4, B5, B6, fun G hG τ τ' φ φ' hφ hτ q => ?_⟩
  rw [(hT' q).1, (hT' q).2.2, hφ]
  refine hG _ _ _ _ fun l hl hu => ?_
  show τ' l (T q 1, c (q 2)) = τ l (q 1, q 2)
  rw [(hT' q).2.1, B5 l hl _ hu, hτ l hl]

/-- A map between frames carries a box on whose walls in the first coordinate both heights are
constant to such a box. -/
theorem image_box_of_frameMap (hma : ∀ y z, StrictMono fun x => a (x, y, z))
    (hma' : ∀ y z, StrictMono fun x => a' (x, y, z)) (hmc : StrictMono c)
    {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {B : ℝ × ℝ × ℝ → ℝ}
    (hT : ∀ q, a' (T q 0, T q 1, T q 2) = a (q 0, q 1, q 2) ∧
      T q 1 = B (a (q 0, q 1, q 2), q 1, q 2) ∧ T q 2 = c (q 2))
    (hB : ∀ u z, StrictMono fun y => B (u, y, z)) (hB₀ : ∀ u z, B (u, y₀, z) = y₀ + d₀)
    (hB₁ : ∀ u z, B (u, y₁, z) = y₁ + d₁)
    {x₀ x₁ x₀' x₁' z₀ z₁ U₀ U₁ : ℝ} (hx₀ : ∀ y z, a (x₀, y, z) = U₀ ∧ a' (x₀', y, z) = U₀)
    (hx₁ : ∀ y z, a (x₁, y, z) = U₁ ∧ a' (x₁', y, z) = U₁) :
    T '' Icc ![x₀, y₀, z₀] ![x₁, y₁, z₁] = Icc ![x₀', y₀ + d₀, c z₀] ![x₁', y₁ + d₁, c z₁] := by
  have key : ∀ q, T q ∈ Icc ![x₀', y₀ + d₀, c z₀] ![x₁', y₁ + d₁, c z₁] ↔
      q ∈ Icc ![x₀, y₀, z₀] ![x₁, y₁, z₁] := fun q => by
    have h0 : x₀' ≤ T q 0 ↔ x₀ ≤ q 0 := by
      rw [← (hma' (T q 1) (T q 2)).le_iff_le (a := x₀') (b := T q 0)]
      simp only [(hT q).1, (hx₀ _ _).2]
      rw [← (hx₀ (q 1) (q 2)).1]
      exact (hma _ _).le_iff_le
    have h1 : T q 0 ≤ x₁' ↔ q 0 ≤ x₁ := by
      rw [← (hma' (T q 1) (T q 2)).le_iff_le (a := T q 0) (b := x₁')]
      simp only [(hT q).1, (hx₁ _ _).2]
      rw [← (hx₁ (q 1) (q 2)).1]
      exact (hma _ _).le_iff_le
    have h2 : y₀ + d₀ ≤ T q 1 ↔ y₀ ≤ q 1 := by
      rw [(hT q).2.1, ← hB₀ (a (q 0, q 1, q 2)) (q 2)]
      exact (hB _ _).le_iff_le
    have h3 : T q 1 ≤ y₁ + d₁ ↔ q 1 ≤ y₁ := by
      rw [(hT q).2.1, ← hB₁ (a (q 0, q 1, q 2)) (q 2)]
      exact (hB _ _).le_iff_le
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    show (x₀' ≤ T q 0 ∧ y₀ + d₀ ≤ T q 1 ∧ c z₀ ≤ T q 2) ∧
      (T q 0 ≤ x₁' ∧ T q 1 ≤ y₁ + d₁ ∧ T q 2 ≤ c z₁) ↔ _
    rw [h0, h1, h2, h3, (hT q).2.2, hmc.le_iff_le, hmc.le_iff_le]
    rfl
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (key q).2 hq
  · exact fun hp => ⟨T.symm p, (key _).1 ((T.apply_symm_apply p).symm ▸ hp),
      T.apply_symm_apply p⟩

end DefectTQFT

end
