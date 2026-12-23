/-
The product of the shear-bend parameters of the cusp vectors of a discrete representation.
-/
import Canon.Lemmas.FareySet.Pleating.LiftDataExists
import Canon.Lemmas.FareySet.Pleating.TotalProduct
import Canon.Lemmas.Hyperbolic.CuspMap
import Canon.Lemmas.QuantumTeichmuller.Shadow.ShearFlip

/-!
# The product of the parameters of a cusp map

The normalised parabolic vectors of a discrete representation are developing vectors for the
shear-bend parameters of its cusp map, so on a triangulation without boundary edges the product
of these parameters is one (Bonahon–Liu, Lemma 39).

## Main result

* `FareySet.IdealTriangulation.prod_eq_one_of_cuspVector`.
-/

open Hyperbolic
open FareySet.Developing (hdet)
open scoped MatrixGroups

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}

/-- The normalised cusp vectors are developing for the parameters of the cusp map. -/
theorem isNormalised_of_cuspVector (hin : ∀ i, T.IsInnerEdge i) {W : C → ℂ × ℂ}
    {z : C → OnePoint ℂ}
    (hWr : ∀ g : G, ∃ A : SL(2, ℂ),
      ∀ c, W (g • c) = vecAct A (W c) ∨ W (g • c) = -vecAct A (W c))
    (hsep : ∀ u v, u ≠ v → 1 ≤ ‖hdet (W u) (W v)‖)
    (hfin : ∀ R : ℝ, {c | ‖(W c).1‖ ≤ R ∧ ‖(W c).2‖ ≤ R}.Finite)
    (hpt : ∀ c, ∃ l : ℂ, l ≠ 0 ∧ homogeneousCoord (z c) = l • W c) {x : ι → ℂ}
    (hx : ∀ (i : ι) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
      T.label s(v₂, v₄) = some i → x i = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) :
    IsNormalised T x W := by
  choose l hl hlW using hpt
  have hne : ∀ u v, u ≠ v → hdet (W u) (W v) ≠ 0 := fun u v h e => by
    have := hsep u v h
    rw [e, norm_zero] at this
    linarith
  have hbr : ∀ u v, idealBracket (z u) (z v) = l u * l v * hdet (W u) (W v) := fun u v => by
    simp only [idealBracket, hlW, hdet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hsgn : ∀ g : G, ∃ A : SL(2, ℂ), ∀ c, ∃ s : ℂ, s ^ 2 = 1 ∧ W (g • c) = s • vecAct A (W c) :=
    fun g => by
      obtain ⟨A, hA⟩ := hWr g
      refine ⟨A, fun c => ?_⟩
      rcases hA c with h | h
      · exact ⟨1, one_pow 2, by rw [h, one_smul]⟩
      · exact ⟨-1, by ring, by rw [h, neg_one_smul]⟩
  have hact : ∀ (A : SL(2, ℂ)) (s t : ℂ) (u v : ℂ × ℂ),
      hdet (s • vecAct A u) (t • vecAct A v) = s * t * hdet u v := fun A s t u v => by
    have hA := A.det_coe
    rw [Matrix.det_fin_two] at hA
    simp only [hdet, vecAct, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (s * t * (u.1 * v.2 - u.2 * v.1)) * hA
  refine ⟨⟨fun a b he => hne a b he.ne, fun v₁ v₂ v₃ v₄ i hsq hi => ?_⟩, fun i => ?_, hsep,
    fun g u v => ?_, fun g v a b => ?_, fun R => ?_⟩
  · obtain ⟨-, -, e12, -, e34, -, -⟩ := id hsq
    rw [hx i _ _ _ _ hsq hi, shearBendRatio, hbr, hbr, hbr, hbr]
    have := hne _ _ e12.ne
    have := hne _ _ e34.ne
    have := hl v₁
    have := hl v₂
    have := hl v₃
    have := hl v₄
    field_simp
    ring
  · obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ v₂ v₄ =>
      obtain ⟨v₁, v₃, hsq⟩ := (hin i).exists_isLiftedSquare hs
      obtain ⟨-, -, e12, e23, e34, e41, -⟩ := id hsq
      rw [hx i _ _ _ _ hsq hs, shearBendRatio, hbr, hbr, hbr, hbr]
      simp [hl, hne _ _ e12.ne, hne _ _ e41.ne.symm, hne _ _ e23.ne.symm, hne _ _ e34.ne]
  · obtain ⟨A, hA⟩ := hsgn g
    obtain ⟨s, hs, hu⟩ := hA u
    obtain ⟨t, ht, hv⟩ := hA v
    have : ∀ {s : ℂ}, s ^ 2 = 1 → ‖s‖ = 1 := fun {s} h => by
      have := congrArg norm h
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    rw [hu, hv, hact, norm_mul, norm_mul, this hs, this ht, one_mul, one_mul]
  · obtain ⟨A, hA⟩ := hsgn g
    obtain ⟨s, hs, ev⟩ := hA v
    obtain ⟨t, ht, ea⟩ := hA a
    obtain ⟨w, hw, eb⟩ := hA b
    simp only [PlanarPolygon.chordAt, ev, ea, eb, hact]
    have h : s * t * (s * w) = t * w := by linear_combination (t * w) * hs
    rw [show s * t * hdet (W v) (W a) * (s * w * hdet (W v) (W b)) =
        (s * t * (s * w)) * (hdet (W v) (W a) * hdet (W v) (W b)) by ring, h,
      mul_div_mul_left]
    exact mul_ne_zero (fun e => by simp [e] at ht) fun e => by simp [e] at hw
  · refine (hfin R).subset fun c hc => ?_
    exact norm_prod_le_iff.mp hc

/-- **The product of the parameters of a cusp map is one.** -/
theorem prod_eq_one_of_cuspVector [Fintype ι] (hin : ∀ i, T.IsInnerEdge i) {W : C → ℂ × ℂ}
    {z : C → OnePoint ℂ}
    (hWr : ∀ g : G, ∃ A : SL(2, ℂ),
      ∀ c, W (g • c) = vecAct A (W c) ∨ W (g • c) = -vecAct A (W c))
    (hsep : ∀ u v, u ≠ v → 1 ≤ ‖hdet (W u) (W v)‖)
    (hfin : ∀ R : ℝ, {c | ‖(W c).1‖ ≤ R ∧ ‖(W c).2‖ ≤ R}.Finite)
    (hpt : ∀ c, ∃ l : ℂ, l ≠ 0 ∧ homogeneousCoord (z c) = l • W c) {x : ι → ℂ}
    (hx : ∀ (i : ι) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
      T.label s(v₂, v₄) = some i → x i = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) :
    ∏ i, x i = 1 := by
  obtain ⟨D⟩ := nonempty_liftData T hin
  exact (isNormalised_of_cuspVector hin hWr hsep hfin hpt hx).prod_eq_one D

end IdealTriangulation

end FareySet
