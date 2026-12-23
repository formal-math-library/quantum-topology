/-
Motions in succession and motions to a cable compared through permutations.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Operators
import Canon.Lasagna.SphereProduct.Proofs.Shapes.MotionBraids

/-!
# Maps of motions in a cable

Two motions one after the other make one motion, with the composed map.  Two motions of a link to
a cable differ by the map of the permutation between their ends, where braids act through
permutations, and motions with the same ends to equal cables have equal maps.

## Main results

* `Lasagna.Theory.IsMotionMap.exists_concat`: motions one after the other.
* `Lasagna.Theory.IsMotionMap.eq_permMap_comp`: two motions to a cable.
* `Lasagna.Theory.IsMotionMap.sigma_eq`: the map of a motion is unique.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

open Shape

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {σ : Type} [Fintype σ] {cmp : σ → Fin m} {dir : σ → ℝ} {P P' : σ → ℝ → ℂ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {K K' K'' : SphereLink}

omit [Fintype σ] in
/-- The annuli of parallels at rest know only their places. -/
theorem Shape.motionShape_stand (h : IsMotion cmp dir P) (h' : IsMotion cmp dir P') {r x y : ℝ}
    (hr : r < 1) (hxy : ∀ a, P a x = P' a y) :
    motionShape cmp dir P r (fun _ => x) = motionShape cmp dir P' r fun _ => y := by
  rw [motionShape_eq h hr contDiff_const, motionShape_eq h' hr contDiff_const]
  refine iUnion_congr fun a => ?_
  rw [show P a ∘ (fun _ : ℝ => x) = P' a ∘ fun _ : ℝ => y from funext fun _ => hxy a]

section Concat

variable {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- **Motions one after the other.** -/
theorem Theory.IsMotionMap.exists_concat (h : IsMotion cmp dir P) (h' : IsMotion cmp dir P')
    (hjoin : ∀ a, P a 1 = P' a 0)
    (hball : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖P a s‖ < 1 ∧ ‖P' a s‖ < 1)
    (hK : IsPlaced T K cmp (fun a => P a 0) dir) (hK' : IsPlaced T K' cmp (fun a => P a 1) dir)
    (hK'' : IsPlaced T K'' cmp (fun a => P' a 1) dir)
    {e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d} (he : A.IsMotionMap cmp dir P T 0 1 e)
    {e' : (⨁ d, A.space K' d) →ₗ[R] ⨁ d, A.space K'' d}
    (he' : A.IsMotionMap cmp dir P' T 0 1 e') :
    ∃ Q : σ → ℝ → ℂ, IsMotion cmp dir Q ∧ (∀ a, Q a 0 = P a 0 ∧ Q a 1 = P' a 1) ∧
      (∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖Q a s‖ < 1) ∧ A.IsMotionMap cmp dir Q T 0 1 (e' ∘ₗ e) := by
  set g₁ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s) with hg₁
  set g₂ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1) with hg₂
  have d₁ : ContDiff ℝ ∞ g₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have d₂ : ContDiff ℝ ∞ g₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have i₁ : ∀ s, g₁ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have i₂ : ∀ s, g₂ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let Q : σ → ℝ → ℂ := fun a s => P a (g₁ s) + P' a (g₂ s) - P a 1
  have low : ∀ a, ∀ s ≤ (1 / 2 : ℝ), Q a s = P a (g₁ s) := fun a s hs => by
    simp only [Q, hg₂]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), hjoin a, add_sub_cancel_right]
  have high : ∀ a, ∀ s, (1 / 2 : ℝ) ≤ s → Q a s = P' a (g₂ s) := fun a s hs => by
    simp only [Q, hg₁]
    rw [Real.smoothTransition.one_of_one_le (by linarith), add_sub_cancel_left]
  have hQ : IsMotion cmp dir Q := by
    refine ⟨fun a => (((h.contDiff a).comp d₁).add ((h'.contDiff a).comp d₂)).sub contDiff_const,
      h.dir_sq, fun a b s _ hc e => ?_⟩
    rcases le_total s (1 / 2) with hs | hs
    · rw [low a s hs, low b s hs] at e
      exact h.injective a b _ (i₁ s) hc e
    · rw [high a s hs, high b s hs] at e
      exact h'.injective a b _ (i₂ s) hc e
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have v0 : ∀ a, Q a 0 = P a 0 := fun a => by
    rw [low a 0 (by norm_num), hg₁]; simp [Real.smoothTransition.zero]
  have vh : ∀ a, Q a (1 / 2) = P a 1 := fun a => by
    rw [low a (1 / 2) le_rfl, hg₁]; norm_num [Real.smoothTransition.one]
  have v1 : ∀ a, Q a 1 = P' a 1 := fun a => by
    rw [high a 1 (by norm_num), hg₂]; norm_num [Real.smoothTransition.one]
  refine ⟨Q, hQ, fun a => ⟨v0 a, v1 a⟩, fun a s hs => ?_, ?_⟩
  · rcases le_total s (1 / 2) with hs' | hs'
    · rw [low a s hs']; exact (hball a _ (i₁ s)).1
    · rw [high a s hs']; exact (hball a _ (i₂ s)).2
  have c0 : IsPlaced T K cmp (fun a => Q a 0) dir := by simp only [v0]; exact hK
  have ch : IsPlaced T K' cmp (fun a => Q a (1 / 2)) dir := by simp only [vh]; exact hK'
  have c1 : IsPlaced T K'' cmp (fun a => Q a 1) dir := by simp only [v1]; exact hK''
  obtain ⟨u, hu⟩ := A.exists_isMotionMap hQ h0 hh c0 ch
  obtain ⟨w, hw⟩ := A.exists_isMotionMap hQ hh h1 ch c1
  obtain ⟨q, hq⟩ := A.exists_isMotionMap hQ h0 h1 c0 c1
  have eu : u = e := by
    refine Theory.IsMotionMap.eq_reparam h hQ d₁ i₁ h0 hh (fun a s hs => low a s ?_) c0 ch ?_ hu
    · rw [uIcc_of_le (by norm_num)] at hs; exact hs.2
    · rw [show g₁ 0 = 0 by simp [hg₁, Real.smoothTransition.zero],
        show g₁ (1 / 2) = 1 by norm_num [hg₁, Real.smoothTransition.one]]
      exact he
  have ew : w = e' := by
    refine Theory.IsMotionMap.eq_reparam h' hQ d₂ i₂ hh h1 (fun a s hs => high a s ?_) ch c1 ?_ hw
    · rw [uIcc_of_le (by norm_num)] at hs; exact hs.1
    · rw [show g₂ (1 / 2) = 0 by norm_num [hg₂, Real.smoothTransition.zero],
        show g₂ 1 = 1 by norm_num [hg₂, Real.smoothTransition.one]]
      exact he'
  rwa [← eu, ← ew, Theory.IsMotionMap.comp hQ h0 hh h1 c0 ch c1 hu hw hq]

/-- **The map of a motion to a cable is unique**, also for equal cables. -/
theorem Theory.IsMotionMap.sigma_eq (h : IsMotion cmp dir P)
    (hK : IsPlaced T K cmp (fun a => P a 0) dir) {l l' : (Fin m → ℕ) × (Fin m → ℕ)} (hl : l = l')
    (hl' : IsPlaced T (cable T l') cmp (fun a => P a 1) dir)
    {e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space (cable T l) d}
    (he : A.IsMotionMap cmp dir P T 0 1 e)
    {e' : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space (cable T l') d}
    (he' : A.IsMotionMap cmp dir P T 0 1 e') (v : ⨁ d, A.space K d) :
    (⟨l, e v⟩ : Σ q : (Fin m → ℕ) × (Fin m → ℕ), ⨁ d, A.space (cable T q) d) = ⟨l', e' v⟩ := by
  subst hl
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨φ, hφ, -⟩ :=
    exists_isSchedule h2.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  obtain ⟨D, hb, hD⟩ := exists_motionDiagram h h2 hφ hK hl'
  rw [← he _ h2 φ hφ D hb hD, he' _ h2 φ hφ D hb hD]

/-- Parallels at rest have the identity. -/
theorem Theory.IsMotionMap.eq_id_of_const (h : IsMotion cmp dir P) (hP : ∀ a s, P a s = P a 0)
    (hK : IsPlaced T K cmp (fun a => P a 0) dir)
    {e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K d}
    (he : A.IsMotionMap cmp dir P T 0 1 e) : e = LinearMap.id :=
  Theory.IsMotionMap.eq_reparam h h (g := fun _ => 0) contDiff_const (fun _ => by simp) (by simp)
    (by simp) (fun a s _ => hP a s) hK (by simpa only [hP _ 1] using hK)
    (A.isMotionMap_id h (by simp) hK) he

end Concat

variable {F : Type} [Field F] {A : Theory.{0} F 2} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **Two motions to a cable** differ by the map of the permutation between their ends. -/
theorem Theory.IsMotionMap.eq_permMap_comp (hfac : ∀ l, A.FactorsThroughSymmetricGroups T l)
    (h : IsMotion cmp dir P) (h' : IsMotion cmp dir P') (h0 : ∀ a, P a 0 = P' a 0)
    (hball : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖P a s‖ < 1 ∧ ‖P' a s‖ < 1)
    (hK : IsPlaced T K cmp (fun a => P a 0) dir) (f f' : σ ≃ Strand k)
    (hf : ∀ a, ((f a).1 = cmp a ∧ (f a).direction = dir a ∧ P a 1 = (f a).point) ∧
      ((f' a).1 = cmp a ∧ (f' a).direction = dir a ∧ P' a 1 = (f' a).point))
    {π : CablePerm k} (hπ : ∀ a, π.onStrands (f' a) = f a)
    {e e' : (⨁ d, A.space K d) →ₗ[F] ⨁ d, A.space (cable T k) d}
    (he : A.IsMotionMap cmp dir P T 0 1 e) (he' : A.IsMotionMap cmp dir P' T 0 1 e') :
    e = A.permMap (hfac k) π ∘ₗ e' := by
  obtain ⟨b, E, hE, hb, rfl⟩ := A.exists_braid_motionMap h h' h0 hball hK f f' hf he he'
  have hp : b.perm = π := CablePerm.ext_onStrands fun c => by
    obtain ⟨a, rfl⟩ := f'.surjective c
    rw [hb, hπ]
  rw [Theory.totalMap_eq_permMap hfac hE, hp]

end Lasagna

end
