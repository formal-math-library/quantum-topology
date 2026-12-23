/-
The orientation values of marks are multiplicative.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.PictureChart
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Orientation values of marks

A mark reads a frame by a determinant, so replacing a tuple of points by means of itself
multiplies its value by the determinant of the weights, as long as the mark does not change.
At creases nothing is read off, so a tuple of non-zero value has no crease inside.

## Main results

* `DefectTQFT.markVolume_means`, `DefectTQFT.isVolume_markVolume`.
* `DefectTQFT.IsVolume.ne_crease`: no crease inside a tuple of non-zero value.
* `DefectTQFT.IsSteady`, `DefectTQFT.IsSteady.eq_of_isPreconnected`: marks that are locally
  constant inside strata off the creases are constant on connected pieces without creases.
-/

open Set Matrix Filter Topology

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u}

/-- When the mark and the normal vectors do not change inside the open hull of a tuple, the value
of means of the tuple is the value of the tuple times the determinant of the weights. -/
theorem markVolume_means (μ : (Fin 3 → ℝ) → Mark L) (tl : (Fin 3 → ℝ) → List (Fin 3 → ℝ))
    {k : ℕ} {q : Fin k → Fin 3 → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hconst : ∀ w ∈ stdSimplex ℝ (Fin k), ∀ w' ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) →
      (∀ a, 0 < w' a) →
        μ (∑ a, w a • q a) = μ (∑ a, w' a • q a) ∧ tl (∑ a, w a • q a) = tl (∑ a, w' a • q a))
    (hW : ∀ i, ∑ j, W i j = 1) (hW0 : ∀ i j, 0 < W i j) :
    markVolume μ tl k (fun i => ∑ j, W i j • q j) = W.det * markVolume μ tl k q := by
  rcases k with _ | k
  · simp [markVolume]
  set e : Fin (k + 1) → ℝ := fun _ => ((k : ℝ) + 1)⁻¹
  have he : e ∈ stdSimplex ℝ (Fin (k + 1)) := ⟨fun _ => by positivity, by simp [e]; field_simp⟩
  set e' : Fin (k + 1) → ℝ := ∑ i, e i • W i
  have he' : e' ∈ stdSimplex ℝ (Fin (k + 1)) :=
    (convex_stdSimplex ℝ _).sum_mem (fun i _ => he.1 i) he.2
      fun i _ => ⟨fun j => (hW0 i j).le, hW i⟩
  have he'0 : ∀ a, 0 < e' a := fun a => by
    simp only [e', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_pos (fun i _ => mul_pos (by simp only [e]; positivity) (hW0 i a))
      Finset.univ_nonempty
  obtain ⟨hμ, htl⟩ := hconst e' he' e he he'0 fun _ => by simp only [e]; positivity
  simp only [markVolume]
  rw [show (∑ a, ((k : ℝ) + 1)⁻¹ • ∑ j, W a j • q j) = ∑ a, e' a • q a from
      sum_smul_sum e (fun i => W i) q, hμ, htl]
  exact (μ _).orientValue_means W hW q _

/-- A marked set whose marks and normal vectors are constant inside strata has multiplicative
orientation values. -/
theorem isVolume_markVolume {S : Set (Fin 3 → ℝ)} (μ : (Fin 3 → ℝ) → Mark L)
    (tl : (Fin 3 → ℝ) → List (Fin 3 → ℝ))
    (hconst : ∀ (σ : Σ i, L i) (k : ℕ) (q : Fin k → Fin 3 → ℝ),
      (∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) →
        ∑ a, w a • q a ∈ S ∧ (μ (∑ a, w a • q a)).stratum = σ) →
      ∀ w ∈ stdSimplex ℝ (Fin k), ∀ w' ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) → (∀ a, 0 < w' a) →
        μ (∑ a, w a • q a) = μ (∑ a, w' a • q a) ∧ tl (∑ a, w a • q a) = tl (∑ a, w' a • q a)) :
    IsVolume S (markLabel μ) (markVolume μ tl) := fun σ k q _ hq hW hW0 =>
  markVolume_means μ tl
    (hconst σ k q fun w hw hw0 => ⟨(hq w hw hw0).1, Option.some_inj.1 (hq w hw hw0).2⟩) hW hW0

/-- A mark reads frames like any mark of its stratum that is no crease, up to a factor. -/
theorem Mark.exists_orientValue_eq {m m₀ : Mark L} (h : m.stratum = m₀.stratum)
    (h₀ : ∀ x, m₀ ≠ .crease x) : ∃ c : ℝ, ∀ v, m.orientValue v = c * m₀.orientValue v := by
  cases m₀ with
  | crease x => exact absurd rfl (h₀ x)
  | bulk u =>
    cases m with
    | bulk u' =>
      obtain rfl : u' = u := by simpa [Mark.stratum] using h
      exact ⟨1, fun v => (one_mul _).symm⟩
    | _ => simp [Mark.stratum] at h
  | surface y =>
    have hy : ((y.2 : ℤ) : ℝ) * (y.2 : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    cases m with
    | surface z =>
      refine ⟨((z.2 : ℤ) : ℝ) * (y.2 : ℤ), fun v => ?_⟩
      rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [Mark.orientValue]
      linear_combination -((z.2 : ℤ) : ℝ) * (a 2 * b 1 - a 1 * b 2) * hy
    | crease z =>
      refine ⟨0, fun v => ?_⟩
      rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [Mark.orientValue]
    | _ => simp [Mark.stratum] at h
  | line X τ =>
    have hy : ((τ : ℤ) : ℝ) * (τ : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    cases m with
    | line X' τ' =>
      refine ⟨((τ' : ℤ) : ℝ) * (τ : ℤ), fun v => ?_⟩
      rcases v with _ | ⟨a, _ | ⟨b, v⟩⟩ <;> simp [Mark.orientValue]
      linear_combination -((τ' : ℤ) : ℝ) * a 2 * hy
    | _ => simp [Mark.stratum] at h
  | point P τ =>
    have hy : ((τ : ℤ) : ℝ) * (τ : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    cases m with
    | point P' τ' =>
      refine ⟨((τ' : ℤ) : ℝ) * (τ : ℤ), fun v => ?_⟩
      rcases v with _ | ⟨a, v⟩ <;> simp [Mark.orientValue]
      linear_combination -((τ' : ℤ) : ℝ) * hy
    | _ => simp [Mark.stratum] at h

/-- A crease reads no frame. -/
theorem Mark.orientValue_crease (x : L 2) (v : List (Fin 3 → ℝ)) :
    (Mark.crease x).orientValue v = 0 := by
  rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> rfl

/-- Values that are multiplicative inside the strata of a set are so inside those of a part. -/
theorem IsVolume.mono {S T : Set (Fin 3 → ℝ)} {α : Type*} {lab : (Fin 3 → ℝ) → Option α}
    {vol : ∀ k, (Fin k → Fin 3 → ℝ) → ℝ} (hv : IsVolume T lab vol) (hST : S ⊆ T) :
    IsVolume S lab vol := fun x k q W hq =>
  hv x k q W fun w hw hw0 => ⟨hST (hq w hw hw0).1, (hq w hw hw0).2⟩

/-- A tuple whose value does not vanish has no crease inside its open hull, if values are
multiplicative: some means of it with independent weights have their barycentre there. -/
theorem IsVolume.ne_crease {S : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark L}
    {tl : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (hv : IsVolume S (markLabel μ) (markVolume μ tl))
    {σ : Σ i, L i} {k : ℕ} {q : Fin k → Fin 3 → ℝ}
    (hq : ∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ S ∧ (μ (∑ a, w a • q a)).stratum = σ)
    (hne : markVolume μ tl k q ≠ 0) {w : Fin k → ℝ} (hw : w ∈ stdSimplex ℝ (Fin k))
    (h0 : ∀ a, 0 < w a) (x : L 2) : μ (∑ a, w a • q a) ≠ .crease x := by
  rcases k with _ | k
  · exact absurd rfl hne
  intro hx
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  set ε : ℝ := w a₀ / 2
  have hε : 0 < ε := half_pos (h0 a₀)
  set u : ℝ := ((k : ℝ) + 1)⁻¹
  have hu : u ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hu0 : (k + 1 : ℕ) • u = 1 := by simp [u]; field_simp
  set W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j => w j + ε * ((if i = j then 1 else 0) - u) with hWdef
  have hW : ∀ i, ∑ j, W i j = 1 := fun i => by
    simp [hWdef, Finset.sum_add_distrib, hw.2, ← Finset.mul_sum, Finset.sum_sub_distrib]
    exact Or.inr (by simpa using sub_eq_zero.2 hu0.symm)
  have hW0 : ∀ i j, 0 < W i j := fun i j => by
    have := ha₀ j (Finset.mem_univ j)
    have := mul_le_mul_of_nonneg_left hu hε.le
    have : ε = w a₀ / 2 := rfl
    simp only [hWdef, Matrix.of_apply]
    split_ifs <;> linarith [h0 j, h0 a₀]
  have hdet : W.det ≠ 0 := fun hd => by
    obtain ⟨c, hc, hcW⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
    have hsum : ∑ i, c i = 0 := by
      have := congrArg (fun v : Fin (k + 1) → ℝ => ∑ j, v j) hcW
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Finset.sum_const_zero] at this
      rw [Finset.sum_comm] at this
      simpa [← Finset.mul_sum, hW] using this
    refine hc (funext fun j => ?_)
    have := congrFun hcW j
    simp [Matrix.vecMul, dotProduct, hWdef, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hsum, mul_sub, Finset.sum_sub_distrib] at this
    simpa [hε.ne'] using this
  have hmean : ∑ i, u • ∑ j, W i j • q j = ∑ j, w j • q j := by
    rw [sum_smul_sum (fun _ => u) (fun i => W i) q]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • q j) ?_
    simp [hWdef, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hu0 ⊢
    linear_combination (w j + ε * (-u)) * hu0
  have hz : markVolume μ tl (k + 1) (fun i => ∑ j, W i j • q j) = 0 := by
    simp only [markVolume]
    rw [hmean, hx]
    exact Mark.orientValue_crease _ _
  rw [hv σ (k + 1) q W (fun v hv' hv0 => ⟨(hq v hv' hv0).1, congrArg some (hq v hv' hv0).2⟩) hW hW0]
    at hz
  exact (mul_ne_zero hdet hne) hz

/-- Inside each stratum of `S` the marks are locally constant, except at creases. -/
def IsSteady (S : Set (Fin 3 → ℝ)) (μ : (Fin 3 → ℝ) → Mark L) : Prop :=
  ∀ p ∈ S, (∀ x, μ p ≠ .crease x) → ∀ᶠ q in 𝓝[S] p, (μ q).stratum = (μ p).stratum → μ q = μ p

variable {S : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark L}

/-- Steady marks are constant on a connected part of one stratum without creases. -/
theorem IsSteady.eq_of_isPreconnected (h : IsSteady S μ) {K : Set (Fin 3 → ℝ)}
    (hK : IsPreconnected K) (hKS : K ⊆ S) {σ : Σ i, L i} (hσ : ∀ p ∈ K, (μ p).stratum = σ)
    (hne : ∀ p ∈ K, ∀ x, μ p ≠ .crease x)
    {p q : Fin 3 → ℝ} (hp : p ∈ K) (hq : q ∈ K) : μ p = μ q := by
  have : PreconnectedSpace K := Subtype.preconnectedSpace hK
  refine (IsLocallyConstant.iff_eventually_eq fun x : K => μ x).2 (fun x => ?_)
    |>.apply_eq_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩
  have hc : ∀ᶠ y : K in 𝓝 x, (μ y).stratum = (μ x).stratum → μ y = μ x :=
    (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt,
      Eventually.of_forall fun y => hKS y.2⟩).eventually (h x.1 (hKS x.2) (hne x.1 x.2))
  filter_upwards [hc] with y hy
  exact hy ((hσ y y.2).trans (hσ x x.2).symm)

/-- Steady marks are constant on the open hull of a tuple inside one stratum and free of
creases. -/
theorem IsSteady.eq_of_hull (h : IsSteady S μ) {σ : Σ i, L i} {k : ℕ}
    {q : Fin k → Fin 3 → ℝ}
    (hq : ∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ S ∧ (μ (∑ a, w a • q a)).stratum = σ)
    (hne : ∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) → ∀ x, μ (∑ a, w a • q a) ≠ .crease x)
    {w w' : Fin k → ℝ} (hw : w ∈ stdSimplex ℝ (Fin k)) (hw' : w' ∈ stdSimplex ℝ (Fin k))
    (h0 : ∀ a, 0 < w a) (h0' : ∀ a, 0 < w' a) :
    μ (∑ a, w a • q a) = μ (∑ a, w' a • q a) := by
  set W := {w | w ∈ stdSimplex ℝ (Fin k) ∧ ∀ a, 0 < w a} with hW
  have hc : Convex ℝ W := fun x hx y hy r s hr hs hrs => by
    refine ⟨convex_stdSimplex ℝ _ hx.1 hy.1 hr hs hrs, fun a => ?_⟩
    rcases hr.eq_or_lt with rfl | hr'
    · obtain rfl : s = 1 := by simpa using hrs
      simpa using hy.2 a
    · exact add_pos_of_pos_of_nonneg (mul_pos hr' (hx.2 a)) (mul_nonneg hs (hy.2 a).le)
  refine h.eq_of_isPreconnected (σ := σ) (K := (fun w : Fin k → ℝ => ∑ a, w a • q a) '' W)
    (hc.isPreconnected.image _ (by fun_prop)) ?_ ?_ ?_ ⟨w, ⟨hw, h0⟩, rfl⟩ ⟨w', ⟨hw', h0'⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hq x hx.1 hx.2).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (hq x hx.1 hx.2).2
  · rintro _ ⟨x, hx, rfl⟩
    exact hne x hx.1 hx.2

end DefectTQFT

end
