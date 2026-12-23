/-
Scaled regions of a quadratic slab.
-/
import Canon.Lemmas.Bordism.Torus.SlabCuts
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Scaled regions of a quadratic slab

On Euclidean space let `Q` be homogeneous of degree two and `G` a function greater than `-3` with
compact region `|Q| ≤ 1`, `G ≤ 1`, submersive together with `Q` where `|G| ≤ 1/4`.  The cell of
`(G, Q)` over short intervals round `-9/2, 0` and `-3/4, 3/4` is joined to the cells of
`(c + κ G, τ + a² Q)` over short intervals round `x, c` and `τ - h, τ + h`.

## Main definitions

* `HigherBord.Cuts.two`, `HigherBord.Cuts.three`: two and three values in increasing order.

## Main results

* `HigherBord.StructuredSubset.exists_piZero_mk_cell_scaled_eq`: this path.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

/-- Two values in increasing order. -/
def Cuts.two (x₀ x₁ : ℝ) (h : x₀ ≤ x₁) : Fin (1 + 1) →o ℝ :=
  ⟨![x₀, x₁], Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact h⟩

/-- Three values in increasing order. -/
def Cuts.three (x₀ x₁ x₂ : ℝ) (h : x₀ ≤ x₁) (h' : x₁ ≤ x₂) : Fin (2 + 1) →o ℝ :=
  ⟨![x₀, x₁, x₂], Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i
    exacts [h, h']⟩

@[simp] theorem Cuts.two_zero {x₀ x₁ : ℝ} (h : x₀ ≤ x₁) : Cuts.two x₀ x₁ h 0 = x₀ := rfl

@[simp] theorem Cuts.two_one {x₀ x₁ : ℝ} (h : x₀ ≤ x₁) : Cuts.two x₀ x₁ h 1 = x₁ := rfl

@[simp] theorem Cuts.two_last {x₀ x₁ : ℝ} (h : x₀ ≤ x₁) :
    Cuts.two x₀ x₁ h (Fin.last 1) = x₁ := rfl

/-- A function that is homogeneous of degree two has at every point twice its value as derivative
in the direction of the point. -/
theorem fderiv_apply_self_of_sq_homogeneous {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Q : U → ℝ} (hh : ∀ (a : ℝ) (u : U), Q (a • u) = a ^ 2 * Q u) {u : U}
    (hQ : DifferentiableAt ℝ Q u) : fderiv ℝ Q u u = 2 * Q u := by
  have h1 : HasDerivAt (fun a : ℝ => Q (a • u)) (fderiv ℝ Q u u) 1 := by
    have hl : HasDerivAt (fun a : ℝ => a • u) u 1 := by
      simpa using! (hasDerivAt_id (1 : ℝ)).smul_const u
    exact HasFDerivAt.comp_hasDerivAt (1 : ℝ) (by simpa using! hQ.hasFDerivAt) hl
  have h2 : HasDerivAt (fun a : ℝ => Q (a • u)) (2 * Q u) 1 := by
    simp only [hh]
    simpa using! ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (Q u))
  exact h1.unique h2

/-- Every vector is tangent to the whole space. -/
theorem mem_tangentSpace_univ {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (u v : U) :
    v ∈ tangentSpace (univ : Set U) u :=
  mem_tangentSpace_of_hasDerivAt (γ := fun r : ℝ => u + r • v)
    (by simpa using! ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u) (by simp)
    (Eventually.of_forall fun _ => mem_univ _)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ}

/-- **Scaled regions give one path component.** -/
theorem StructuredSubset.exists_piZero_mk_cell_scaled_eq
    (N : StructuredSubset F E n (EuclideanSpace ℝ (Fin n))) (hN : N.carrier = univ)
    {Q G : EuclideanSpace ℝ (Fin n) → ℝ} (hQ : ContDiff ℝ ∞ Q) (hG : ContDiff ℝ ∞ G)
    (hQh : ∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin n)), Q (a • u) = a ^ 2 * Q u)
    (hGb : ∀ u, -3 < G u) (hR : IsCompact {u | |Q u| ≤ 1 ∧ G u ≤ 1})
    (hsub : ∀ u, |Q u| ≤ 1 → |G u| ≤ 1 / 4 → Surjective ((fderiv ℝ G u).prod (fderiv ℝ Q u)))
    {a κ x c τ h r : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hr : 0 < r) (hrh : r < h)
    (hrκ : r ≤ κ / 4) (hha : h + r ≤ a ^ 2) (hxc : x ≤ c) (hττ : τ - h ≤ τ + h)
    (hκG : ∀ u, |Q u| ≤ 1 → G u ≤ 1 → x + r < c + κ * G u) :
    ∃ (h₀ : N.Fits (pairMap G Q) (Cuts.around (Cuts.two (-9 / 2) 0 (by norm_num))
        (Cuts.two (-3 / 4) (3 / 4) (by norm_num)) (show (0 : ℝ) < 1 / 4 by norm_num)))
      (h₁ : N.Fits (pairMap (fun u => c + κ * G u) fun u => τ + a ^ 2 * Q u)
        (Cuts.around (Cuts.two x c hxc) (Cuts.two (τ - h) (τ + h) hττ) hr)),
      SSet.π₀.mk (N.cell (pairMap G Q) (contDiff_pairMap hG hQ) _ h₀) =
        SSet.π₀.mk (N.cell _ (contDiff_pairMap (contDiff_const.add (contDiff_const.mul hG))
          (contDiff_const.add (contDiff_const.mul hQ))) _ h₁) := by
  set S : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun p u => (1 - p) * G u + p * (c + κ * G u) with hS
  set T : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p u => (1 - p) * Q u + p * (τ + a ^ 2 * Q u) with hT
  -- the conditions along the straight path
  have key : ∀ p ∈ Icc (0 : ℝ) 1, ∀ u,
      S p u ≤ p * c + ((1 - p) * (1 / 4) + p * r) →
      T p u ∈ Icc ((1 - p) * (-3 / 4) + p * (τ - h) - ((1 - p) * (1 / 4) + p * r))
        ((1 - p) * (3 / 4) + p * (τ + h) + ((1 - p) * (1 / 4) + p * r)) →
      (u ∈ {u | |Q u| ≤ 1 ∧ G u ≤ 1}) ∧
      (∀ j, |S p u - ((1 - p) * Cuts.two (-9 / 2) 0 (by norm_num) j +
          p * Cuts.two x c hxc j)| ≤ (1 - p) * (1 / 4) + p * r →
        N.IsJointlySubmersiveAt (S p) (T p) u) ∧
      ∀ j, |T p u - ((1 - p) * Cuts.two (-3 / 4) (3 / 4) (by norm_num) j +
          p * Cuts.two (τ - h) (τ + h) hττ j)| ≤ (1 - p) * (1 / 4) + p * r →
        N.IsSubmersiveAt (T p) u := by
    intro p hp u hsu htu
    have hp1 : 0 ≤ 1 - p := sub_nonneg.2 hp.2
    set α := (1 - p) + p * κ
    set β := (1 - p) + p * a ^ 2
    have hα : 0 < α := by simpa [α] using lerp_lt_lerp hp.1 hp.2 one_pos hκ
    have hβ : 0 < β := by simpa [β] using lerp_lt_lerp hp.1 hp.2 one_pos (pow_pos ha 2)
    have hSα : S p u = α * G u + p * c := by simp only [S, α]; ring
    have hTβ : T p u = β * Q u + p * τ := by simp only [T, β]; ring
    have hrp : (1 - p) * (1 / 4) + p * r ≤ α * (1 / 4) := by
      simp only [α]
      nlinarith [hp.1]
    have hG4 : G u ≤ 1 / 4 := le_of_mul_le_mul_left (by linarith) hα
    have hQ1 : |Q u| ≤ 1 := abs_le.2
      ⟨le_of_mul_le_mul_left (show β * -1 ≤ β * Q u by
          simp only [β] at hTβ ⊢
          nlinarith [htu.1, hp.1]) hβ,
        le_of_mul_le_mul_left (show β * Q u ≤ β * 1 by
          simp only [β] at hTβ ⊢
          nlinarith [htu.2, hp.1]) hβ⟩
    have hG1 : G u ≤ 1 := by linarith
    have hST : ∀ v, fderiv ℝ (S p) u v = α * fderiv ℝ G u v ∧
        fderiv ℝ (T p) u v = β * fderiv ℝ Q u v := fun v => by
      have hG' := ((hG.differentiable (by simp)) u).hasFDerivAt
      have hQ' := ((hQ.differentiable (by simp)) u).hasFDerivAt
      simp only [S, T]
      rw [((hG'.const_mul (1 - p)).fun_add (((hG'.const_mul κ).const_add c).const_mul p)).fderiv,
        ((hQ'.const_mul (1 - p)).fun_add
            (((hQ'.const_mul (a ^ 2)).const_add τ).const_mul p)).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, α, β]
      constructor <;> ring
    have htan : ∀ v, v ∈ tangentSpace N.carrier u := fun v => hN ▸ mem_tangentSpace_univ u v
    refine ⟨⟨hQ1, hG1⟩, fun j hj w => ?_, fun j hj => ?_⟩
    · have hG4' : |G u| ≤ 1 / 4 := by
        obtain ⟨hj₁, hj₂⟩ := abs_le.1 hj
        fin_cases j
        · exfalso
          simp only [Fin.zero_eta, Cuts.two_zero] at hj₂
          have hGm := hκG u hQ1 hG1
          rcases hp.1.eq_or_lt with rfl | hp0
          · simp [S] at hj₂
            linarith [hGb u]
          · simp only [S] at hj₂
            nlinarith [mul_le_mul_of_nonneg_left (hGb u).le hp1, mul_lt_mul_of_pos_left hGm hp0]
        · simp only [Fin.mk_one, Cuts.two_one] at hj₁
          exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith) hα, hG4⟩
      obtain ⟨v, hv⟩ := hsub u hQ1 hG4' (w.1 / α, w.2 / β)
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
      refine ⟨v, htan v, ?_, ?_⟩
      · rw [(hST v).1]
        exact (by rw [show fderiv ℝ G u v = w.1 / α from h₁]; field_simp)
      · rw [(hST v).2]
        exact (by rw [show fderiv ℝ Q u v = w.2 / β from h₂]; field_simp)
    · refine ⟨u, htan u, ?_⟩
      rw [(hST u).2, fderiv_apply_self_of_sq_homogeneous hQh ((hQ.differentiable (by simp)) u)]
      refine mul_ne_zero hβ.ne' (mul_ne_zero two_ne_zero fun h0 => ?_)
      rw [hTβ, h0, mul_zero, zero_add] at hj
      obtain ⟨hj₁, hj₂⟩ := abs_le.1 hj
      rcases hp.1.eq_or_lt with rfl | hp0 <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Cuts.two_zero, Cuts.two_one] at hj₁ hj₂ <;>
        nlinarith
  have hRc : IsCompact {u | |Q u| ≤ 1 ∧ G u ≤ 1} := hR
  have hRN : {u | |Q u| ≤ 1 ∧ G u ≤ 1} ⊆ N.carrier := hN ▸ subset_univ _
  have hS0 : S 0 = G ∧ T 0 = Q := ⟨funext fun u => by simp [S], funext fun u => by simp [T]⟩
  have hS1 : (S 1 = fun u => c + κ * G u) ∧ T 1 = fun u => τ + a ^ 2 * Q u :=
    ⟨funext fun u => by simp [S], funext fun u => by simp [T]⟩
  have e0 := key 0 (left_mem_Icc.2 zero_le_one)
  have e1 := key 1 (right_mem_Icc.2 zero_le_one)
  simp only [hS0, hS1, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add] at e0 e1
  have t0 : N.IsTame G Q (Cuts.two (-9 / 2) 0 (by norm_num))
      (Cuts.two (-3 / 4) (3 / 4) (by norm_num)) (1 / 4) := by
    have hk : ∀ u, u ∈ N.closedBox G Q (Cuts.two (-9 / 2) 0 (by norm_num))
        (Cuts.two (-3 / 4) (3 / 4) (by norm_num)) (1 / 4) → _ := fun u hu =>
      e0 u (by simpa using hu.2.1.2) (by simpa using hu.2.2)
    exact ⟨N.isCompact_setOf_mem_Icc hG.continuous hQ.continuous hRc hRN
      fun u hu h₁ h₂ => (hk u ⟨hu, h₁, h₂⟩).1,
      fun u hu ⟨j, hj⟩ => (hk u hu).2.1 j hj, fun u hu ⟨j, hj⟩ => (hk u hu).2.2 j hj⟩
  have hG' : ContDiff ℝ ∞ fun u => c + κ * G u := contDiff_const.add (contDiff_const.mul hG)
  have hQ' : ContDiff ℝ ∞ fun u => τ + a ^ 2 * Q u := contDiff_const.add (contDiff_const.mul hQ)
  have t1 : N.IsTame (fun u => c + κ * G u) (fun u => τ + a ^ 2 * Q u) (Cuts.two x c hxc)
      (Cuts.two (τ - h) (τ + h) hττ) r := by
    have hk : ∀ u, u ∈ N.closedBox (fun u => c + κ * G u) (fun u => τ + a ^ 2 * Q u)
        (Cuts.two x c hxc) (Cuts.two (τ - h) (τ + h) hττ) r → _ := fun u hu =>
      e1 u (by simpa using hu.2.1.2) (by simpa using hu.2.2)
    exact ⟨N.isCompact_setOf_mem_Icc hG'.continuous hQ'.continuous hRc hRN
      fun u hu h₁ h₂ => (hk u ⟨hu, h₁, h₂⟩).1,
      fun u hu ⟨j, hj⟩ => (hk u hu).2.1 j hj, fun u hu ⟨j, hj⟩ => (hk u hu).2.2 j hj⟩
  refine ⟨t0.fits hG hQ (by norm_num), t1.fits hG' hQ' hr,
    N.piZero_mk_cell_pairMap_eq hG hQ hG' hQ' _ hr _ _ hRc hRN fun p hp u _ hsu htu => ?_⟩
  simp only [Cuts.two_zero, Cuts.two_last, mul_zero, zero_add] at hsu htu
  exact key p hp u hsu.2 htu

end HigherBord
