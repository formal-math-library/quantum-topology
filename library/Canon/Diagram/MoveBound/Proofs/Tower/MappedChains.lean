/-
Carrying chains of slides along a map, polygon by polygon.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Refinement

/-!
# Images of chains of slides

Two images of one polygon under a map are images of each other, and the image of an embedded
polygon under an injective map is embedded.  So if every slide has images joined by slides, so has
every chain of slides: where two of them meet, both polygons run through the image of one polygon
with fewer vertices.

## Main results

* `LowDimensionalTopology.Tower.IsImage.between`: two images of a polygon.
* `LowDimensionalTopology.Tower.IsImage.isEmbedded`: images of embedded polygons.
* `LowDimensionalTopology.Tower.exists_slidesWithin_image`: images of chains.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m m₁ m₂ : ℕ} [NeZero m] [NeZero m₁] [NeZero m₂]
  {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
  {X : Fin k × ZMod m₁ → EuclideanSpace ℝ (Fin 3)} {Y : Fin k × ZMod m₂ → EuclideanSpace ℝ (Fin 3)}

/-- An increasing reparametrisation of degree one commutes with all periods. -/
theorem apply_add_int_mul {φ : ℝ → ℝ} {a b : ℝ} (h : ∀ t, φ (t + a) = φ t + b) (t : ℝ) (z : ℤ) :
    φ (t + z * a) = φ t + z * b := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show t + ((n : ℝ) + 1) * a = t + n * a + a by ring, h, ih]
    ring
  | pred n ih =>
    push_cast at ih ⊢
    have h1 := h (t + (-(n : ℝ) - 1) * a)
    rw [show t + (-(n : ℝ) - 1) * a + a = t + -(n : ℝ) * a by ring, ih] at h1
    linarith

/-- An increasing reparametrisation of degree one takes every value. -/
theorem surjective_of_add_period {φ : ℝ → ℝ} {a b : ℝ} (hb : 0 < b) (hc : Continuous φ)
    (ha : 0 < a) (h : ∀ t, φ (t + a) = φ t + b) : Function.Surjective φ := fun y => by
  set z := ⌊(y - φ 0) / b⌋
  have h1 : (z : ℝ) * b ≤ y - φ 0 := (le_div_iff₀ hb).1 (Int.floor_le _)
  have h2 : y - φ 0 < ((z : ℝ) + 1) * b := (div_lt_iff₀ hb).1 (Int.lt_floor_add_one _)
  have e1 := apply_add_int_mul h 0 z
  have e2 := apply_add_int_mul h 0 (z + 1)
  push_cast at e2
  rw [zero_add] at e1 e2
  have hy : y ∈ Icc (φ ((z : ℝ) * a)) (φ (((z : ℝ) + 1) * a)) :=
    ⟨by rw [e1]; linarith, by rw [e2]; linarith⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (z : ℝ) * a ≤ ((z : ℝ) + 1) * a by nlinarith)
    hc.continuousOn hy
  exact ⟨t, ht⟩

omit [NeZero m₂] in
/-- Two images of one polygon are images of each other. -/
theorem IsImage.between (hX : IsImage f v X) (hY : IsImage f v Y) : IsImage id X Y := fun i => by
  obtain ⟨φ, hφc, hφm, hφp, hφ⟩ := hX i
  obtain ⟨ψ, hψc, hψm, hψp, hψ⟩ := hY i
  have hs := surjective_of_add_period (Nat.cast_pos.2 (NeZero.pos m)) hφc
    (Nat.cast_pos.2 (NeZero.pos m₁)) hφp
  let e : ℝ ≃o ℝ := hφm.orderIsoOfSurjective φ hs
  refine ⟨e.symm ∘ ψ, e.symm.continuous.comp hψc, e.symm.strictMono.comp hψm, fun t => ?_,
    fun t => ?_⟩
  · apply hφm.injective
    have he : ∀ y, φ (e.symm y) = y := e.apply_symm_apply
    simp only [Function.comp_apply, he, hφp, hψp]
  · rw [Function.comp_apply, id, hφ, show φ (e.symm (ψ t)) = ψ t from e.apply_symm_apply _, hψ]

omit [NeZero m] [NeZero m₁] in
/-- The image of an embedded polygon under an injective map is embedded. -/
theorem IsImage.isEmbedded (hX : IsImage f v X) (hf : Function.Injective f)
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) : IsEmbedded (cyclicNext (Fin k) m₁) X := by
  choose φ hφc hφm hφp hφ using hX
  rintro ⟨i, a⟩ ⟨i', a'⟩ s hs t ht h
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨j', rfl⟩ := ZMod.intCast_surjective a'
  rw [← polyCurve_intCast_add X i j (Ico_subset_Icc_self hs),
    ← polyCurve_intCast_add X i' j' (Ico_subset_Icc_self ht), hφ, hφ] at h
  obtain ⟨rfl, z, hz⟩ := eq_of_polyCurve_eq hv (hf h)
  rw [← apply_add_int_mul (hφp i)] at hz
  have hst := (hφm i).injective hz
  have hfl := congrArg Int.floor hst
  rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ht, add_zero,
    show (j : ℝ) + s + (z : ℝ) * m₁ = ((j + z * m₁ : ℤ) : ℝ) + s by push_cast; ring,
    Int.floor_intCast_add, Int.floor_eq_zero_iff.2 hs, add_zero] at hfl
  rw [hfl] at hst
  push_cast at hst
  refine ⟨Prod.ext rfl ?_, by linarith⟩
  simp [hfl]

/-- **Images of chains of slides.**  If every slide has images joined by at most `B` slides and,
with fewer vertices, its start has an image, then every chain of slides has images of its ends
joined by a bounded number of slides. -/
theorem exists_slidesWithin_image {S B : ℕ} (hm : m₁ < m₂) (h3 : 3 ≤ m₂)
    (hf : Function.Injective f)
    (hbase : ∀ x y, Slide (cyclicNext (Fin k) m) x y →
      ∃ z : Fin k × ZMod m₁ → EuclideanSpace ℝ (Fin 3), IsImage f x z)
    (hchain : ∀ x y, Slide (cyclicNext (Fin k) m) x y →
      ∃ P Q : Fin k × ZMod m₂ → EuclideanSpace ℝ (Fin 3),
        IsImage f x P ∧ IsImage f y Q ∧ SlidesWithin (cyclicNext (Fin k) m₂) B P Q)
    (u : Fin (S + 1) → Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
    (hu : ∀ j : Fin S, Slide (cyclicNext (Fin k) m) (u j.castSucc) (u j.succ))
    (hself : Slide (cyclicNext (Fin k) m) (u 0) (u 0)) :
    ∃ P Q : Fin k × ZMod m₂ → EuclideanSpace ℝ (Fin 3), IsImage f (u 0) P ∧
      IsImage f (u (Fin.last S)) Q ∧
      SlidesWithin (cyclicNext (Fin k) m₂) (S * (B + (k * m₂ + 2) ^ 4)) P Q := by
  set C := (k * m₂ + 2) ^ 4
  suffices ∀ j : Fin (S + 1), ∃ P Q : Fin k × ZMod m₂ → EuclideanSpace ℝ (Fin 3),
      IsImage f (u 0) P ∧ IsImage f (u j) Q ∧
      SlidesWithin (cyclicNext (Fin k) m₂) ((j : ℕ) * (B + C)) P Q by simpa using this (Fin.last S)
  intro j
  induction j using Fin.induction with
  | zero =>
    obtain ⟨P, -, hP, -, -⟩ := hchain _ _ hself
    exact ⟨P, P, hP, hP, (SlidesWithin.refl _ P).mono (Nat.zero_le _)⟩
  | succ j ih =>
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := ih
    obtain ⟨z, hz⟩ := hbase _ _ (hu j)
    obtain ⟨P', Q', hP', hQ', hPQ'⟩ := hchain _ _ (hu j)
    obtain ⟨a, p, -, hemb⟩ := hu j
    have hx : IsEmbedded (cyclicNext (Fin k) m) (u j.castSucc) := by
      simpa using hemb 0 ⟨le_rfl, zero_le_one⟩
    refine ⟨P, Q', hP, hQ', ((hPQ.trans (exists_slides_of_isImage hm h3 (hz.isEmbedded hf hx)
      (hz.between hQ) (hz.between hP'))).trans hPQ').mono (le_of_eq ?_)⟩
    simp only [Fin.val_castSucc, Fin.val_succ]
    ring

end LowDimensionalTopology.Tower
