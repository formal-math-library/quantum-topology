/-
The pair of pants of a handleslide in a normal form with round circles on the real axis.
-/
import Canon.Lemmas.FloerAnalysis.HS.RoundCircle
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Normal form of the pair of pants of a handleslide

A handleslide comes with a smooth chart of a neighbourhood of the standard pair of pants whose
three boundary circles are, in some order, the circle kept, the circle replaced and the new one.
An affine or inverse change of coordinate on the real axis makes the new circle the outer one and
puts the replaced circle to the left of the kept one.

## Main results

* `FloerAnalysis.HS.roundPants`: the pants between three circles with real centres.
* `FloerAnalysis.HS.exists_normal_pants`: the normal form.
-/

noncomputable section

open Set Complex
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

/-- The circle with diameter `[x, y]`. -/
def roundCircle (x y : ℝ) : Set ℂ :=
  {z | roundForm x y z = 0}

/-- The pair of pants inside the circle of diameter `[L, R]` and outside those of diameters
`[x', y']` and `[x, y]`. -/
def roundPants (L x' y' x y R : ℝ) : Set ℂ :=
  {z | roundForm L R z ≤ 0 ∧ 0 ≤ roundForm x' y' z ∧ 0 ≤ roundForm x y z}

/-- The two holes of round pants are interchangeable. -/
theorem roundPants_comm (L x' y' x y R : ℝ) :
    roundPants L x' y' x y R = roundPants L x y x' y' R :=
  Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩

/-- The six orders of three distinct sets. -/
theorem six_cases {α : Type*} {x y z A B C : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : ({x, y, z} : Set α) = {A, B, C}) :
    (C = x ∧ B = y ∧ A = z) ∨ (C = x ∧ B = z ∧ A = y) ∨ (C = y ∧ B = x ∧ A = z) ∨
      (C = y ∧ B = z ∧ A = x) ∨ (C = z ∧ B = x ∧ A = y) ∨ (C = z ∧ B = y ∧ A = x) := by
  have hA : A = x ∨ A = y ∨ A = z := by
    have h0 : A ∈ ({x, y, z} : Set α) := h ▸ Or.inl rfl
    exact h0
  have hB : B = x ∨ B = y ∨ B = z := by
    have h0 : B ∈ ({x, y, z} : Set α) := h ▸ Or.inr (Or.inl rfl)
    exact h0
  have hC : C = x ∨ C = y ∨ C = z := by
    have h0 : C ∈ ({x, y, z} : Set α) := h ▸ Or.inr (Or.inr rfl)
    exact h0
  have hx : x ∈ ({A, B, C} : Set α) := h ▸ Or.inl rfl
  have hy : y ∈ ({A, B, C} : Set α) := h ▸ Or.inr (Or.inl rfl)
  have hz : z ∈ ({A, B, C} : Set α) := h ▸ Or.inr (Or.inr rfl)
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy hz
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    rcases hC with rfl | rfl | rfl <;>
    simp_all [eq_comm]

/-- The image of a set under a change of coordinate that is onto the points of the target. -/
theorem image_setOf_eq {φ ψ : ℂ → ℂ} {W : Set ℂ} {p p' : ℂ → Prop}
    (hp : ∀ z, p z → ψ z ∈ W ∧ φ (ψ z) = z) (hp' : ∀ w, p' w → w ∈ W)
    (h : ∀ w ∈ W, p (φ w) ↔ p' w) : φ '' {w | p' w} = {z | p z} := by
  refine Subset.antisymm (image_subset_iff.2 fun w hw => (h w (hp' w hw)).2 hw) fun z hz => ?_
  obtain ⟨h1, h2⟩ := hp z hz
  exact ⟨ψ z, (h _ h1).1 (by rwa [h2]), h2⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A change of coordinate carries a chart of the pants to a chart of the new pants. -/
theorem exists_pants_of_change {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ))
    {φ : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (hφinj : InjOn φ W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hφd : ∀ w ∈ W, Function.Injective (fderiv ℝ φ w)) {K D : Set ℂ} (hK : K ⊆ W)
    (himg : φ '' K = D) (hD : D ⊆ U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ InjOn (P ∘ φ) V ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P ∘ φ) V ∧
      ∀ ζ ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P ∘ φ) ζ) := by
  refine ⟨W ∩ φ ⁻¹' U, hφ.continuousOn.isOpen_inter_preimage hW hU,
    fun w hw => ⟨hK hw, hD (himg ▸ mem_image_of_mem φ hw)⟩,
    hinj.comp (hφinj.mono inter_subset_left) fun w hw => hw.2,
    hP.comp (hφ.contMDiffOn.mono inter_subset_left) fun w hw => hw.2, fun w hw => ?_⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (φ w) :=
    (hP.contMDiffAt (hU.mem_nhds hw.2)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ w :=
    ((hφ.contDiffAt (hW.mem_nhds hw.1)).differentiableAt (by simp)).mdifferentiableAt
  rw [mfderiv_comp w h1 h2, mfderiv_eq_fderiv]
  exact (hd _ hw.2).comp (hφd w hw.1)

/-- A real translation with a reflection possible, as a change of coordinate. -/
theorem exists_pants_of_affine {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ))
    {k x₀ y₀ x₁ y₁ x₂ y₂ : ℝ} (hk : k ≠ 0)
    (hD : roundPants x₀ x₁ y₁ x₂ y₂ y₀ ⊆ U) :
    ∃ (V : Set ℂ) (Q : ℂ → S), IsOpen V ∧
      roundPants (x₀ / k) (x₁ / k) (y₁ / k) (x₂ / k) (y₂ / k) (y₀ / k) ⊆ V ∧ InjOn Q V ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q V ∧
      (∀ ζ ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q ζ)) ∧
      Q '' roundPants (x₀ / k) (x₁ / k) (y₁ / k) (x₂ / k) (y₂ / k) (y₀ / k) =
        P '' roundPants x₀ x₁ y₁ x₂ y₂ y₀ ∧
      ∀ x y : ℝ, Q '' roundCircle (x / k) (y / k) = P '' roundCircle x y := by
  set φ : ℂ → ℂ := fun w => ((k : ℂ)) * w with hφ
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have hf : ∀ x y w, roundForm x y (φ w) = k ^ 2 * roundForm (x / k) (y / k) w := fun x y w => by
    have h := roundForm_translate k 0 x y hk w
    simpa [hφ] using h
  have hsurj : ∀ z : ℂ, φ (z / k) = z := fun z => mul_div_cancel₀ z hk'
  have himg : φ '' roundPants (x₀ / k) (x₁ / k) (y₁ / k) (x₂ / k) (y₂ / k) (y₀ / k) =
      roundPants x₀ x₁ y₁ x₂ y₂ y₀ := by
    refine image_setOf_eq (ψ := fun z => z / (k : ℂ)) (W := univ)
      (fun z _ => ⟨trivial, hsurj z⟩) (fun w _ => trivial) fun w _ => ?_
    simp only [hf]
    have : 0 < k ^ 2 := by positivity
    simp only [mul_nonpos_iff_pos_imp_nonpos, mul_nonneg_iff_of_pos_left this]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.1 this, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨fun _ => h1, fun _ => this.le⟩, h2, h3⟩
  have hφd : ∀ w ∈ (univ : Set ℂ), Function.Injective (fderiv ℝ φ w) := fun w _ => by
    have hl : fderiv ℝ φ w = (k : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
      rw [show φ = ⇑((k : ℂ) • ContinuousLinearMap.id ℝ ℂ) from funext fun u => by simp [hφ]]
      exact ContinuousLinearMap.fderiv _
    rw [hl]
    exact fun a b h => mul_left_cancel₀ hk' (by simpa using h)
  obtain ⟨V, hV, hKV, hQi, hQ, hQd⟩ := exists_pants_of_change hU hinj hP hd (φ := φ) isOpen_univ
    (fun a _ b _ h => mul_left_cancel₀ hk' h) (by fun_prop) hφd (subset_univ _) himg hD
  · refine ⟨V, P ∘ φ, hV, hKV, hQi, hQ, hQd, by rw [image_comp, himg], fun x y => ?_⟩
    rw [image_comp]
    congr 1
    refine image_setOf_eq (ψ := fun z => z / (k : ℂ)) (W := univ)
      (fun z _ => ⟨trivial, hsurj z⟩) (fun w _ => trivial) fun w _ => ?_
    simp [hf, hk]

/-- A real inversion as a change of coordinate: it exchanges the outer circle with the hole
round its pole. -/
theorem exists_pants_of_inversion {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ))
    {k l x₀ y₀ x₁ y₁ x₂ y₂ : ℝ} (hk : k ≠ 0) (h0 : (x₀ - l) * (y₀ - l) < 0) (h1 : (x₁ - l) * (y₁ - l) < 0)
    (h2 : 0 < (x₂ - l) * (y₂ - l)) (hD : roundPants x₀ x₁ y₁ x₂ y₂ y₀ ⊆ U) :
    ∃ (V : Set ℂ) (Q : ℂ → S), IsOpen V ∧
      roundPants (k / (x₁ - l)) (k / (x₀ - l)) (k / (y₀ - l)) (k / (x₂ - l)) (k / (y₂ - l))
        (k / (y₁ - l)) ⊆ V ∧ InjOn Q V ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q V ∧
      (∀ ζ ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q ζ)) ∧
      Q '' roundPants (k / (x₁ - l)) (k / (x₀ - l)) (k / (y₀ - l)) (k / (x₂ - l)) (k / (y₂ - l))
          (k / (y₁ - l)) = P '' roundPants x₀ x₁ y₁ x₂ y₂ y₀ ∧
      ∀ x y : ℝ, x ≠ l → y ≠ l →
        Q '' roundCircle (k / (x - l)) (k / (y - l)) = P '' roundCircle x y := by
  set φ : ℂ → ℂ := fun w => (l : ℂ) + (k : ℂ) / w with hφ
  set ψ : ℂ → ℂ := fun z => (k : ℂ) / (z - l) with hψ
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have hinv : ∀ z : ℂ, z ≠ (l : ℂ) → ψ z ∈ ({0}ᶜ : Set ℂ) ∧ φ (ψ z) = z := fun z hz => by
    have hz' : z - (l : ℂ) ≠ 0 := sub_ne_zero.2 hz
    refine ⟨div_ne_zero hk' hz', ?_⟩
    simp only [hφ, hψ]
    field_simp
    ring
  have hat : ∀ x y : ℝ, roundForm x y (0 : ℂ) = x * y ∧
      roundForm x y (l : ℂ) = (l - x) * (l - y) :=
    fun x y => ⟨by simp [roundForm], by rw [roundForm_eq]; simp⟩
  have hne : ∀ {x y : ℝ}, (x - l) * (y - l) < 0 → x ≠ l ∧ y ≠ l := fun {x y} h =>
    ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩
  have hK : roundPants (k / (x₁ - l)) (k / (x₀ - l)) (k / (y₀ - l)) (k / (x₂ - l))
      (k / (y₂ - l)) (k / (y₁ - l)) ⊆ ({0}ᶜ : Set ℂ) := by
    rintro w hw (rfl : w = 0)
    have := hw.2.1
    rw [(hat _ _).1, div_mul_div_comm] at this
    exact absurd (div_nonneg_iff.1 this) (by
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · exact absurd h (not_le.2 (mul_self_pos.2 hk)))
  have himg : φ '' roundPants (k / (x₁ - l)) (k / (x₀ - l)) (k / (y₀ - l)) (k / (x₂ - l))
      (k / (y₂ - l)) (k / (y₁ - l)) = roundPants x₀ x₁ y₁ x₂ y₂ y₀ := by
    refine image_setOf_eq (ψ := ψ) (W := {0}ᶜ) (fun z hz => hinv z ?_) (fun w hw => hK hw)
      fun w hw => ?_
    · rintro rfl
      have := hz.2.1
      rw [(hat _ _).2] at this
      nlinarith
    · have hn : 0 < normSq w := normSq_pos.2 hw
      have e0 := roundForm_inversion k l x₀ y₀ (hne h0).1 (hne h0).2 hw
      have e1 := roundForm_inversion k l x₁ y₁ (hne h1).1 (hne h1).2 hw
      have e2 := roundForm_inversion k l x₂ y₂ (fun h => by simp [h] at h2)
        (fun h => by simp [h] at h2) hw
      simp only [hφ]
      constructor
      · rintro ⟨a, b, c⟩
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith
      · rintro ⟨a, b, c⟩
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hφinj : InjOn φ {0}ᶜ := fun a ha b hb h => by
    have h' : (k : ℂ) / a = k / b := add_left_cancel h
    rw [div_eq_mul_inv, div_eq_mul_inv] at h'
    exact inv_injective (mul_left_cancel₀ hk' h')
  have hφc : ContDiffOn ℝ ∞ φ {0}ᶜ := by
    have h : ContDiffOn ℝ ∞ (fun w : ℂ => (k : ℂ) * w⁻¹) {0}ᶜ :=
      contDiffOn_const.mul (contDiffOn_id.inv fun w hw => hw)
    exact ((contDiffOn_const (c := (l : ℂ))).add h).congr fun w _ => by simp [hφ, div_eq_mul_inv]
  have hφd : ∀ w ∈ ({0}ᶜ : Set ℂ), Function.Injective (fderiv ℝ φ w) := fun w hw => by
    have hd' : HasDerivAt φ (-(k : ℂ) / w ^ 2) w :=
      (HasDerivAt.add (hasDerivAt_const w (l : ℂ))
        (HasDerivAt.fun_div (hasDerivAt_const w (k : ℂ)) (hasDerivAt_id' w) hw)).congr_deriv
          (by simp)
    rw [(hd'.hasFDerivAt.restrictScalars ℝ).fderiv]
    intro a b h
    have h' : a * (-(k : ℂ) / w ^ 2) = b * (-(k : ℂ) / w ^ 2) := by simpa using h
    exact mul_right_cancel₀ (div_ne_zero (neg_ne_zero.2 hk') (pow_ne_zero 2 hw)) h'
  obtain ⟨V, hV, hKV, hQi, hQ, hQd⟩ := exists_pants_of_change hU hinj hP hd (φ := φ)
    isOpen_compl_singleton hφinj hφc hφd hK himg hD
  · refine ⟨V, P ∘ φ, hV, hKV, hQi, hQ, hQd, by rw [image_comp, himg], fun x y hx hy => ?_⟩
    rw [image_comp]
    congr 1
    have hxy : (x - l) * (y - l) ≠ 0 := mul_ne_zero (sub_ne_zero.2 hx) (sub_ne_zero.2 hy)
    refine image_setOf_eq (ψ := ψ) (W := {0}ᶜ) (fun z hz => hinv z ?_) ?_ fun w hw => ?_
    · rintro rfl
      rw [(hat _ _).2] at hz
      exact hxy (by linarith)
    · rintro w hw (rfl : w = 0)
      rw [(hat _ _).1, div_mul_div_comm, div_eq_zero_iff] at hw
      exact hw.elim (mul_self_ne_zero.2 hk) hxy
    · have hn : normSq w ≠ 0 := (normSq_pos.2 hw).ne'
      have e := roundForm_inversion k l x y hx hy hw
      simp only [hφ]
      constructor <;> intro h <;> rw [h] at e <;> simp_all

/-- **Normal form.**  The chart of the pair of pants of a handleslide can be changed so that the
new circle `C` is the outer one and the replaced circle `B` lies left of the kept circle `A`. -/
theorem exists_normal_pants {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U)
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) {A B C : Set S}
    (hABC : ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4),
      P '' Metric.sphere 1 (1 / 4)} : Set (Set S)) = {A, B, C}) :
    ∃ (V : Set ℂ) (Q : ℂ → S) (L x' y' x y R : ℝ), L < x' ∧ x' < y' ∧ y' < x ∧ x < y ∧ y < R ∧
      IsOpen V ∧ roundPants L x' y' x y R ⊆ V ∧ InjOn Q V ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q V ∧
      (∀ ζ ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q ζ)) ∧
      Q '' roundPants L x' y' x y R = P '' Manifold3.discWithHoles 2 ∧
      Q '' roundCircle L R = C ∧ Q '' roundCircle x' y' = B ∧ Q '' roundCircle x y = A := by
  have hD : Manifold3.discWithHoles 2 =
      roundPants (-3) (-(1 / 4)) (1 / 4) (3 / 4) (5 / 4) 3 := by
    ext z
    rw [roundPants, mem_ofPred_eq, ← discWithHoles_two_eq]
    simp only [Manifold3.discWithHoles, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by norm_num at h1; exact h1, by simpa using h2 0 (by norm_num),
        by simpa using h2 1 (by norm_num)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by norm_num; exact h1, fun n hn => ?_⟩
      interval_cases n
      · simpa using h2
      · simpa using h3
  rw [hD] at hsub ⊢
  have hc : ∀ x y : ℝ, x ≤ y →
      Metric.sphere (((x + y) / 2 : ℝ) : ℂ) ((y - x) / 2) = roundCircle x y :=
    fun x y h => Set.ext fun z => (roundForm_eq_zero_iff h z).symm
  have c0 : Metric.sphere (0 : ℂ) 3 = roundCircle (-3) 3 := by
    rw [← hc (-3) 3 (by norm_num)]; norm_num
  have c1 : Metric.sphere (0 : ℂ) (1 / 4) = roundCircle (-(1 / 4)) (1 / 4) := by
    rw [← hc (-(1 / 4)) (1 / 4) (by norm_num)]; norm_num
  have c2 : Metric.sphere (1 : ℂ) (1 / 4) = roundCircle (3 / 4) (5 / 4) := by
    rw [← hc (3 / 4) (5 / 4) (by norm_num)]; norm_num
  have hcomm : ∀ x y : ℝ, roundCircle x y = roundCircle y x := fun x y =>
    Set.ext fun z => by simp only [roundCircle, mem_ofPred_eq, roundForm_comm x y]
  rw [c0, c1, c2] at hABC
  -- the three circles are distinct, as their leftmost points are
  have hpt : ∀ x y : ℝ, x ≤ y → roundCircle x y ⊆ roundPants (-3) (-(1 / 4)) (1 / 4) (3 / 4)
      (5 / 4) 3 → ∀ x' y' : ℝ, roundForm x' y' (x : ℂ) ≠ 0 →
      roundCircle x' y' ⊆ roundPants (-3) (-(1 / 4)) (1 / 4) (3 / 4) (5 / 4) 3 →
      P '' roundCircle x y ≠ P '' roundCircle x' y' := by
    intro x y hxy hs x' y' hne hs' h
    have hmem : (x : ℂ) ∈ roundCircle x y := by simp [roundCircle, roundForm_eq]
    have : P x ∈ P '' roundCircle x' y' := h ▸ mem_image_of_mem P hmem
    obtain ⟨z, hz, hzx⟩ := this
    exact hne ((hinj (hsub (hs' hz)) (hsub (hs hmem)) hzx) ▸ hz)
  have s0 : roundCircle (-3) 3 ⊆ roundPants (-3) (-(1 / 4)) (1 / 4) (3 / 4) (5 / 4) 3 := by
    intro z hz
    simp only [roundCircle, mem_ofPred_eq, roundForm_eq] at hz
    simp only [roundPants, mem_ofPred_eq, roundForm_eq]
    refine ⟨hz.le, ?_, ?_⟩ <;> nlinarith [sq_nonneg (z.re - 3), sq_nonneg z.im]
  have s1 : roundCircle (-(1 / 4)) (1 / 4) ⊆
      roundPants (-3) (-(1 / 4)) (1 / 4) (3 / 4) (5 / 4) 3 := by
    intro z hz
    simp only [roundCircle, mem_ofPred_eq, roundForm_eq] at hz
    simp only [roundPants, mem_ofPred_eq, roundForm_eq]
    refine ⟨?_, hz.ge, ?_⟩ <;> nlinarith [sq_nonneg (z.re - 1 / 4), sq_nonneg z.im]
  have s2 : roundCircle (3 / 4) (5 / 4) ⊆
      roundPants (-3) (-(1 / 4)) (1 / 4) (3 / 4) (5 / 4) 3 := by
    intro z hz
    simp only [roundCircle, mem_ofPred_eq, roundForm_eq] at hz
    simp only [roundPants, mem_ofPred_eq, roundForm_eq]
    refine ⟨?_, ?_, hz.ge⟩ <;>
      nlinarith [sq_nonneg (z.re - 3 / 4), sq_nonneg (z.re - 5 / 4), sq_nonneg z.im]
  have n01 := hpt (-3) 3 (by norm_num) s0 (-(1 / 4)) (1 / 4) (by norm_num [roundForm_eq]) s1
  have n02 := hpt (-3) 3 (by norm_num) s0 (3 / 4) (5 / 4) (by norm_num [roundForm_eq]) s2
  have n12 := hpt (-(1 / 4)) (1 / 4) (by norm_num) s1 (3 / 4) (5 / 4)
    (by norm_num [roundForm_eq]) s2
  -- both ends of each diameter may be exchanged
  have hflip : ∀ L x' y' x y R : ℝ,
      roundPants L x' y' x y R = roundPants R x' y' x y L ∧
      roundPants L x' y' x y R = roundPants L y' x' x y R ∧
      roundPants L x' y' x y R = roundPants L x' y' y x R := fun L x' y' x y R => by
    refine ⟨?_, ?_, ?_⟩ <;> ext z <;> simp only [roundPants, mem_ofPred_eq]
    · rw [roundForm_comm L R]
    · rw [roundForm_comm x' y']
    · rw [roundForm_comm x y]
  rcases six_cases n01 n02 n12 hABC with ⟨hC, hB, hA⟩ | ⟨hC, hB, hA⟩ | ⟨hC, hB, hA⟩ |
      ⟨hC, hB, hA⟩ | ⟨hC, hB, hA⟩ | ⟨hC, hB, hA⟩ <;> subst hA hB hC
  · exact ⟨U, P, -3, -(1 / 4), 1 / 4, 3 / 4, 5 / 4, 3, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, hU, hsub, hinj, hP, hd, rfl, rfl, rfl, rfl⟩
  · have hpe : roundPants 3 (5 / 4) (3 / 4) (1 / 4) (-(1 / 4)) (-3) =
        roundPants (-3) (-(1 / 4)) (1 / 4) (3 / 4) (5 / 4) 3 := by
      rw [(hflip _ _ _ _ _ _).1, (hflip _ _ _ _ _ _).2.1, (hflip _ _ _ _ _ _).2.2, roundPants_comm]
    obtain ⟨V, Q, hV, hKV, hQi, hQ, hQd, himg, hcirc⟩ := exists_pants_of_affine hU hinj hP hd
      (k := (-1 : ℝ)) (x₀ := 3) (y₀ := -3) (x₁ := 5 / 4) (y₁ := 3 / 4) (x₂ := 1 / 4)
      (y₂ := -(1 / 4)) (by norm_num) (hpe ▸ hsub)
    refine ⟨V, Q, _, _, _, _, _, _, ?_, ?_, ?_, ?_, ?_, hV, hKV, hQi, hQ, hQd,
      himg.trans (by rw [hpe]), (hcirc _ _).trans (by rw [hcomm]),
      (hcirc _ _).trans (by rw [hcomm]), (hcirc _ _).trans (by rw [hcomm])⟩
    all_goals norm_num
  · have hpe : roundPants (-3) (-(1 / 4)) (1 / 4) (5 / 4) (3 / 4) 3 =
        roundPants (-3) (-(1 / 4)) (1 / 4) (3 / 4) (5 / 4) 3 := by rw [(hflip _ _ _ _ _ _).2.2]
    obtain ⟨V, Q, hV, hKV, hQi, hQ, hQd, himg, hcirc⟩ := exists_pants_of_inversion hU hinj hP hd
      (k := (1 : ℝ)) (l := 0) (x₀ := -3) (y₀ := 3) (x₁ := -(1 / 4)) (y₁ := 1 / 4) (x₂ := 5 / 4)
      (y₂ := 3 / 4) one_ne_zero (by norm_num) (by norm_num) (by norm_num) (hpe ▸ hsub)
    refine ⟨V, Q, _, _, _, _, _, _, ?_, ?_, ?_, ?_, ?_, hV, hKV, hQi, hQ, hQd,
      himg.trans (by rw [hpe]), (hcirc _ _ ?_ ?_).trans rfl, (hcirc _ _ ?_ ?_).trans rfl,
      (hcirc _ _ ?_ ?_).trans (by rw [hcomm])⟩
    all_goals norm_num
  · have hpe : roundPants 3 (1 / 4) (-(1 / 4)) (3 / 4) (5 / 4) (-3) =
        roundPants (-3) (-(1 / 4)) (1 / 4) (3 / 4) (5 / 4) 3 := by
      rw [(hflip _ _ _ _ _ _).1, (hflip _ _ _ _ _ _).2.1]
    obtain ⟨V, Q, hV, hKV, hQi, hQ, hQd, himg, hcirc⟩ := exists_pants_of_inversion hU hinj hP hd
      (k := (-1 : ℝ)) (l := 0) (x₀ := 3) (y₀ := -3) (x₁ := 1 / 4) (y₁ := -(1 / 4)) (x₂ := 3 / 4)
      (y₂ := 5 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hpe ▸ hsub)
    rw [roundPants_comm] at hKV himg
    refine ⟨V, Q, _, _, _, _, _, _, ?_, ?_, ?_, ?_, ?_, hV, hKV, hQi, hQ, hQd,
      himg.trans (by rw [hpe]), (hcirc _ _ ?_ ?_).trans (by rw [hcomm]),
      (hcirc _ _ ?_ ?_).trans rfl, (hcirc _ _ ?_ ?_).trans (by rw [hcomm])⟩
    all_goals norm_num
  · have hpe : roundPants 3 (5 / 4) (3 / 4) (-(1 / 4)) (1 / 4) (-3) =
        roundPants (-3) (-(1 / 4)) (1 / 4) (3 / 4) (5 / 4) 3 := by
      rw [(hflip _ _ _ _ _ _).1, (hflip _ _ _ _ _ _).2.1, roundPants_comm]
    obtain ⟨V, Q, hV, hKV, hQi, hQ, hQd, himg, hcirc⟩ := exists_pants_of_inversion hU hinj hP hd
      (k := (-1 : ℝ)) (l := 1) (x₀ := 3) (y₀ := -3) (x₁ := 5 / 4) (y₁ := 3 / 4) (x₂ := -(1 / 4))
      (y₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hpe ▸ hsub)
    refine ⟨V, Q, _, _, _, _, _, _, ?_, ?_, ?_, ?_, ?_, hV, hKV, hQi, hQ, hQd,
      himg.trans (by rw [hpe]), (hcirc _ _ ?_ ?_).trans (by rw [hcomm]),
      (hcirc _ _ ?_ ?_).trans (by rw [hcomm]), (hcirc _ _ ?_ ?_).trans rfl⟩
    all_goals norm_num
  · have hpe : roundPants (-3) (3 / 4) (5 / 4) (1 / 4) (-(1 / 4)) 3 =
        roundPants (-3) (-(1 / 4)) (1 / 4) (3 / 4) (5 / 4) 3 := by
      rw [(hflip _ _ _ _ _ _).2.2, roundPants_comm]
    obtain ⟨V, Q, hV, hKV, hQi, hQ, hQd, himg, hcirc⟩ := exists_pants_of_inversion hU hinj hP hd
      (k := (1 : ℝ)) (l := 1) (x₀ := -3) (y₀ := 3) (x₁ := 3 / 4) (y₁ := 5 / 4) (x₂ := 1 / 4)
      (y₂ := -(1 / 4)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hpe ▸ hsub)
    rw [roundPants_comm] at hKV himg
    refine ⟨V, Q, _, _, _, _, _, _, ?_, ?_, ?_, ?_, ?_, hV, hKV, hQi, hQ, hQd,
      himg.trans (by rw [hpe]), (hcirc _ _ ?_ ?_).trans rfl,
      (hcirc _ _ ?_ ?_).trans (by rw [hcomm]), (hcirc _ _ ?_ ?_).trans rfl⟩
    all_goals norm_num

end FloerAnalysis.HS
