/-
The affine parts of a prism.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Prism
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The cells of a prism

On each cell of the staircase the point of a prism is an affine function of its parameters.  An
affine map that is injective on a convex set has an affine inverse there, so a map that takes one
injective prism to another by the parameters has boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.Tube.exists_affine_leftInverse`.
* `LowDimensionalTopology.Tower.Tube.hasPiecesOn_of_prismPoint`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

/-- An affine map that is injective on a convex set has an affine inverse on it. -/
theorem exists_affine_leftInverse {P E : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup E]
    [Module ℝ E] (A : P →ᵃ[ℝ] E) {C : Set P} (hC : Convex ℝ C) (hA : InjOn A C) :
    ∃ B : E →ᵃ[ℝ] P, ∀ x ∈ C, B (A x) = x := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨AffineMap.const ℝ E 0, fun x hx => hx.elim⟩
  -- the directions of the convex set
  let M : Submodule ℝ P :=
    { carrier := {v | ∃ t : ℝ, ∃ a ∈ C, ∃ b ∈ C, v = t • (a - b)}
      zero_mem' := ⟨0, x₀, hx₀, x₀, hx₀, by simp⟩
      add_mem' := by
        rintro v w ⟨t, a, ha, b, hb, rfl⟩ ⟨u, c, hc, d, hd, rfl⟩
        wlog ht : 0 ≤ t generalizing t a b
        · obtain ⟨r, e, he, f, hf, h⟩ := this (-t) b hb a ha (by linarith)
          exact ⟨r, e, he, f, hf, h ▸ by module⟩
        wlog hu : 0 ≤ u generalizing u c d
        · obtain ⟨r, e, he, f, hf, h⟩ := this (-u) d hd c hc (by linarith)
          exact ⟨r, e, he, f, hf, h ▸ by module⟩
        rcases (add_nonneg ht hu).lt_or_eq with hpos | h0
        · refine ⟨t + u, (t / (t + u)) • a + (u / (t + u)) • c,
            hC ha hc (by positivity) (by positivity) (by field_simp),
            (t / (t + u)) • b + (u / (t + u)) • d,
            hC hb hd (by positivity) (by positivity) (by field_simp), ?_⟩
          simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne']
          module
        · obtain rfl : t = 0 := by linarith
          obtain rfl : u = 0 := by linarith
          exact ⟨0, a, ha, b, hb, by simp⟩
      smul_mem' := by
        rintro r v ⟨t, a, ha, b, hb, rfl⟩
        exact ⟨r * t, a, ha, b, hb, by rw [mul_smul]⟩ }
  have hker : LinearMap.ker (A.linear ∘ₗ M.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext ?_
    obtain ⟨t, a, ha, b, hb, hv'⟩ := v.2
    rcases eq_or_ne t 0 with rfl | ht
    · simpa using hv'
    have h : A.linear (t • (a - b)) = 0 := by
      rw [← hv']
      exact hv
    rw [map_smul, smul_eq_zero, ← vsub_eq_sub a b, AffineMap.linearMap_vsub, vsub_eq_sub,
      sub_eq_zero] at h
    rw [hv', hA ha hb (h.resolve_left ht), sub_self, smul_zero]
    rfl
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨AffineMap.const ℝ E x₀ +
    (M.subtype ∘ₗ g).toAffineMap.comp (AffineMap.id ℝ E - AffineMap.const ℝ E (A x₀)),
    fun x hx => ?_⟩
  have hx' : x - x₀ ∈ M := ⟨1, x, hx, x₀, hx₀, (one_smul ℝ _).symm⟩
  have h : g (A x - A x₀) = ⟨x - x₀, hx'⟩ := by
    rw [← vsub_eq_sub (A x), ← AffineMap.linearMap_vsub, vsub_eq_sub]
    exact LinearMap.congr_fun hg ⟨x - x₀, hx'⟩
  simp [h]

/-- The weight of a corner as a function of the parameters. -/
def weightCoord (a : Fin 3) : (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.proj a ∘ₗ LinearMap.snd ℝ ℝ (Fin 3 → ℝ)

/-- The height left for a corner as a function of the parameters. -/
def restCoord : Fin 3 → (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] ℝ :=
  ![LinearMap.fst ℝ ℝ _ - weightCoord 1 - weightCoord 2, LinearMap.fst ℝ ℝ _ - weightCoord 2,
    LinearMap.fst ℝ ℝ _]

/-- The three branches of an upper share. -/
def shareBranch (a : Fin 3) : Fin 3 → (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] ℝ :=
  ![0, restCoord a, weightCoord a]

/-- A cell: the absent corner and a branch for each corner. -/
def prismCell (z : Fin 3) (κ : Fin 3 → Fin 3) : Set (ℝ × (Fin 3 → ℝ)) :=
  {p | p ∈ Icc (0 : ℝ) 1 ×ˢ {w : Fin 3 → ℝ | (∀ a, 0 ≤ w a) ∧ w 0 + w 1 + w 2 ≤ 1 ∧ w z = 0} ∧
    ∀ a, ![restCoord a p ≤ 0, 0 ≤ restCoord a p ∧ restCoord a p ≤ p.2 a,
      p.2 a ≤ restCoord a p] (κ a)}

/-- A cell consists of parameters. -/
theorem prismCell_subset (z : Fin 3) (κ : Fin 3 → Fin 3) : prismCell z κ ⊆ PrismParam :=
  fun _ hp => ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, z, hp.1.2.2.2⟩

/-- The function of a remaining height is the remaining height. -/
theorem restCoord_apply (a : Fin 3) (p : ℝ × (Fin 3 → ℝ)) : restCoord a p = shareRest p a := by
  fin_cases a <;> simp [restCoord, shareRest, weightCoord]

/-- On a cell each upper share is its branch. -/
theorem upperShare_eq_branch {z : Fin 3} {κ : Fin 3 → Fin 3} {p : ℝ × (Fin 3 → ℝ)}
    (hp : p ∈ prismCell z κ) (a : Fin 3) : upperShare p a = shareBranch a (κ a) p := by
  have h := hp.2 a
  have hw := hp.1.2.1 a
  rw [upperShare]
  generalize κ a = i at h
  fin_cases i <;>
    simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val, restCoord_apply] at h <;>
    simp [shareBranch, restCoord_apply, weightCoord]
  · exact min_eq_right (by rw [max_eq_left h]; exact hw) |>.trans (max_eq_left h)
  · rw [max_eq_right h.1, min_eq_right h.2]
  · exact .inr h

/-- Every parameter lies in a cell. -/
theorem exists_prismCell {p : ℝ × (Fin 3 → ℝ)} (hp : p ∈ PrismParam) :
    ∃ z κ, p ∈ prismCell z κ := by
  obtain ⟨hs, hw, hsum, z, hz⟩ := hp
  have h : ∀ a, ∃ i, ![restCoord a p ≤ 0, 0 ≤ restCoord a p ∧ restCoord a p ≤ p.2 a,
      p.2 a ≤ restCoord a p] i := fun a => by
    by_cases h₁ : restCoord a p ≤ 0
    · exact ⟨0, h₁⟩
    by_cases h₂ : restCoord a p ≤ p.2 a
    · exact ⟨1, (not_le.1 h₁).le, h₂⟩
    · exact ⟨2, (not_le.1 h₂).le⟩
  choose κ hκ using h
  exact ⟨z, κ, ⟨hs, hw, hsum, hz⟩, hκ⟩

/-- The cells are convex. -/
theorem convex_prismCell (z : Fin 3) (κ : Fin 3 → Fin 3) : Convex ℝ (prismCell z κ) := by
  intro p hp p' hp' s t hs ht hst
  refine ⟨⟨convex_Icc (0 : ℝ) 1 hp.1.1 hp'.1.1 hs ht hst, fun a => ?_, ?_, ?_⟩, fun a => ?_⟩
  · have := mul_nonneg hs (hp.1.2.1 a)
    have := mul_nonneg ht (hp'.1.2.1 a)
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · have := mul_le_mul_of_nonneg_left hp.1.2.2.1 hs
    have := mul_le_mul_of_nonneg_left hp'.1.2.2.1 ht
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp.1.2.2.2,
      hp'.1.2.2.2, mul_zero, add_zero]
  · have h := hp.2 a
    have h' := hp'.2 a
    generalize κ a = i at h h' ⊢
    fin_cases i <;>
      simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val, map_add, map_smul,
        Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h h' ⊢
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h, mul_nonpos_of_nonneg_of_nonpos ht h']
    · exact ⟨by nlinarith [mul_nonneg hs h.1, mul_nonneg ht h'.1],
        by nlinarith [mul_le_mul_of_nonneg_left h.2 hs, mul_le_mul_of_nonneg_left h'.2 ht]⟩
    · nlinarith [mul_le_mul_of_nonneg_left h hs, mul_le_mul_of_nonneg_left h' ht]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- On a cell the point of a prism is affine. -/
theorem exists_affine_prismPoint (q d : E) (o o' : Fin 3 → E) (z : Fin 3) (κ : Fin 3 → Fin 3) :
    ∃ A : (ℝ × (Fin 3 → ℝ)) →ᵃ[ℝ] E, EqOn (prismPoint q d o o') A (prismCell z κ) := by
  refine ⟨AffineMap.const ℝ _ q + (LinearMap.toSpanSingleton ℝ E d ∘ₗ LinearMap.fst ℝ ℝ _ +
    ∑ a, (LinearMap.toSpanSingleton ℝ E (o a) ∘ₗ (weightCoord a - shareBranch a (κ a)) +
      LinearMap.toSpanSingleton ℝ E (o' a) ∘ₗ shareBranch a (κ a))).toAffineMap, fun p hp => ?_⟩
  simp [prismPoint, upperShare_eq_branch hp, weightCoord, add_assoc, Finset.sum_add_distrib]

/-- **A map between two prisms that goes by the parameters has boundedly many pieces**, if the
first is injective. -/
theorem hasPiecesOn_of_prismPoint {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {q d : V} {o o' : Fin 3 → V} {q₂ d₂ : W}
    {o₂ o₂' : Fin 3 → W} (hinj : InjOn (prismPoint q d o o') PrismParam) {F : V → W}
    (hF : ∀ p ∈ PrismParam, F (prismPoint q d o o' p) = prismPoint q₂ d₂ o₂ o₂' p) :
    HasPiecesOn 81 F (prismPoint q d o o' '' PrismParam) := by
  have hcard : Fintype.card (Fin 3 × (Fin 3 → Fin 3)) = 81 := by simp
  have h : ∀ c : Fin 3 × (Fin 3 → Fin 3), ∃ T : V →ᵃ[ℝ] W,
      ∀ p ∈ prismCell c.1 c.2, F (prismPoint q d o o' p) = T (prismPoint q d o o' p) := by
    intro c
    obtain ⟨A, hA⟩ := exists_affine_prismPoint q d o o' c.1 c.2
    obtain ⟨A₂, hA₂⟩ := exists_affine_prismPoint q₂ d₂ o₂ o₂' c.1 c.2
    obtain ⟨B, hB⟩ := exists_affine_leftInverse A (convex_prismCell c.1 c.2)
      ((hinj.mono (prismCell_subset _ _)).congr hA)
    exact ⟨A₂.comp B, fun p hp => by
      rw [hF p (prismCell_subset _ _ hp), hA₂ hp, hA hp, AffineMap.comp_apply, hB p hp]⟩
  choose T hT using h
  refine ⟨fun i => T ((Fintype.equivFinOfCardEq hcard).symm i), ?_⟩
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨z, κ, hzκ⟩ := exists_prismCell hp
  exact ⟨Fintype.equivFinOfCardEq hcard (z, κ), by simpa using hT (z, κ) p hzκ⟩

end LowDimensionalTopology.Tower.Tube
