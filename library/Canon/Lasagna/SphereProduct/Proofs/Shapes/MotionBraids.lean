/-
Two motions to a cable differ by a braid.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.LayerDiagrams
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Motions

/-!
# Motions and braids

A motion read along another clock has the same map.  Two motions of one link to a cable, with
places in the open disc, differ by the braid that goes back along the one and forth along the
other, whose permutation compares the two correspondences of the parallels.

## Main results

* `Lasagna.Theory.IsMotionMap.eq_reparam`: another clock.
* `Lasagna.Theory.exists_braid_motionMap`: two motions to a cable differ by a braid.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A bijection of the strands which keeps component and direction is a permutation of the
copies. -/
theorem Strand.exists_cablePerm (f : Strand k ≃ Strand k)
    (hf : ∀ a, (f a).1 = a.1 ∧ (f a).direction = a.direction) :
    ∃ σ : CablePerm k, σ.onStrands = f := by
  have hl : ∀ i x, ∃ y, f ⟨i, .inl x⟩ = ⟨i, .inl y⟩ := fun i x => by
    have h := hf ⟨i, .inl x⟩
    revert h
    rcases f ⟨i, .inl x⟩ with ⟨j, y | y⟩
    · rintro ⟨(rfl : j = i), -⟩
      exact ⟨y, rfl⟩
    · intro h
      norm_num [Strand.direction] at h
  have hr : ∀ i x, ∃ y, f ⟨i, .inr x⟩ = ⟨i, .inr y⟩ := fun i x => by
    have h := hf ⟨i, .inr x⟩
    revert h
    rcases f ⟨i, .inr x⟩ with ⟨j, y | y⟩
    · intro h
      norm_num [Strand.direction] at h
    · rintro ⟨(rfl : j = i), -⟩
      exact ⟨y, rfl⟩
  choose p hp using hl
  choose q hq using hr
  have bp : ∀ i, Bijective (p i) := fun i => Finite.injective_iff_bijective.1 fun x y e => by
    have := f.injective (show f ⟨i, .inl x⟩ = f ⟨i, .inl y⟩ by rw [hp, hp, e])
    exact Sum.inl_injective (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
  have bq : ∀ i, Bijective (q i) := fun i => Finite.injective_iff_bijective.1 fun x y e => by
    have := f.injective (show f ⟨i, .inr x⟩ = f ⟨i, .inr y⟩ by rw [hq, hq, e])
    exact Sum.inr_injective (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
  refine ⟨fun i => (Equiv.ofBijective _ (bp i), Equiv.ofBijective _ (bq i)), Equiv.ext ?_⟩
  rintro ⟨i, x | x⟩
  exacts [(hp i x).symm, (hq i x).symm]

variable {σ : Type} {cmp : σ → Fin m} {dir : σ → ℝ} {P P' : σ → ℝ → ℂ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {K K' : SphereLink}

open Shape

/-- A link made of parallels, its parallels renamed. -/
theorem Shape.IsPlaced.reindex {τ : Type} {cmp' : τ → Fin m} {place : σ → ℂ} {place' : τ → ℂ}
    {dir' : τ → ℝ} (h : IsPlaced T K cmp place dir) (f : τ ≃ σ) (hc : ∀ a, cmp' a = cmp (f a))
    (hp : ∀ a, place' a = place (f a)) (hd : ∀ a, dir' a = dir (f a)) :
    IsPlaced T K cmp' place' dir' := by
  obtain rfl : cmp' = cmp ∘ f := funext hc
  obtain rfl : place' = place ∘ f := funext hp
  obtain rfl : dir' = dir ∘ f := funext hd
  refine ⟨fun a => h.dir_sq _, fun a b hab e => f.injective (h.place_injective _ _ hab e), ?_, ?_⟩
  · rw [h.tangents_eq]
    ext v
    constructor
    · rintro ⟨a, t, c, hc', rfl⟩
      obtain ⟨b, rfl⟩ := f.surjective a
      exact ⟨b, t, c, hc', rfl⟩
    · rintro ⟨a, t, c, hc', rfl⟩
      exact ⟨f a, t, c, hc', rfl⟩
  · rw [h.framing_eq]
    ext v
    constructor
    · rintro ⟨a, t, rfl⟩
      obtain ⟨b, rfl⟩ := f.surjective a
      exact ⟨b, t, rfl⟩
    · rintro ⟨a, t, rfl⟩
      exact ⟨f a, t, rfl⟩

variable {R : Type w} [CommRing R] {N : ℕ}

/-- **A motion read along another clock** has the same map. -/
theorem Theory.IsMotionMap.eq_reparam {A : Theory.{v} R N} [Fintype σ]
    (h : IsMotion cmp dir P) (h' : IsMotion cmp dir P') {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgI : ∀ s, g s ∈ Icc (0 : ℝ) 1) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hP : ∀ a, ∀ s ∈ uIcc x y, P' a s = P a (g s))
    (hK : IsPlaced T K cmp (fun a => P' a x) dir) (hK' : IsPlaced T K' cmp (fun a => P' a y) dir)
    {e e' : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d}
    (he : A.IsMotionMap cmp dir P T (g x) (g y) e) (he' : A.IsMotionMap cmp dir P' T x y e') :
    e' = e := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨φ, hφ, hu⟩ := exists_isSchedule h2.2 hx hy
  obtain ⟨D, hb, hS⟩ := exists_motionDiagram h' h2 hφ hK hK'
  have hgφ : IsSchedule (1 / 2) (g ∘ φ) (g x) (g y) := by
    obtain ⟨δ, hδ, h0, h1⟩ := hφ.exists_margin
    exact ⟨hg.comp hφ.contDiff, fun ρ => hgI _, δ, hδ, fun ρ hρ => congrArg g (h0 ρ hρ),
      fun ρ hρ => congrArg g (h1 ρ hρ)⟩
  rw [← he' _ h2 φ hφ D hb hS]
  refine he _ h2 _ hgφ D hb ?_
  have e : ∀ a, P' a ∘ φ = P a ∘ (g ∘ φ) := fun a => funext fun ρ => hP a _ (hu ρ)
  have : motionShape cmp dir P' (1 / 2) φ = motionShape cmp dir P (1 / 2) (g ∘ φ) := by
    rw [motionShape_eq h' h2.2 hφ.contDiff, motionShape_eq h h2.2 hgφ.contDiff]
    simp only [e]
  exact this ▸ hS

/-- **Two motions to a cable differ by a braid**, whose permutation compares their
correspondences of the parallels. -/
theorem Theory.exists_braid_motionMap (A : Theory.{v} R N) [Fintype σ]
    (h : IsMotion cmp dir P) (h' : IsMotion cmp dir P') (h0 : ∀ a, P a 0 = P' a 0)
    (hball : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ‖P a s‖ < 1 ∧ ‖P' a s‖ < 1)
    (hK : IsPlaced T K cmp (fun a => P a 0) dir) (f f' : σ ≃ Strand k)
    (hf : ∀ a, ((f a).1 = cmp a ∧ (f a).direction = dir a ∧ P a 1 = (f a).point) ∧
      ((f' a).1 = cmp a ∧ (f' a).direction = dir a ∧ P' a 1 = (f' a).point))
    {e e' : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space (cable T k) d}
    (he : A.IsMotionMap cmp dir P T 0 1 e) (he' : A.IsMotionMap cmp dir P' T 0 1 e') :
    ∃ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
      E.IsBraid T b ∧ (∀ a, b.perm.onStrands (f' a) = f a) ∧ A.totalMap E ∘ₗ e' = e := by
  set g₁ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (2 * s) with hg₁
  set g₂ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1) with hg₂
  have d₁ : ContDiff ℝ ∞ g₁ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have d₂ : ContDiff ℝ ∞ g₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have i₁ : ∀ s, g₁ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have i₂ : ∀ s, g₂ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let Q : σ → ℝ → ℂ := fun a s => P' a (g₁ s) + P a (g₂ s) - P a 0
  have low : ∀ a, ∀ s ≤ (1 / 2 : ℝ), Q a s = P' a (g₁ s) := fun a s hs => by
    simp only [Q, hg₂]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_sub_cancel_right]
  have high : ∀ a, ∀ s, (1 / 2 : ℝ) ≤ s → Q a s = P a (g₂ s) := fun a s hs => by
    simp only [Q, hg₁]
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, ← h0 a, add_sub_cancel_left]
  have hQ : IsMotion cmp dir Q := by
    refine ⟨fun a => (((h'.contDiff a).comp d₁).add ((h.contDiff a).comp d₂)).sub contDiff_const,
      h.dir_sq, fun a b s _ hc e => ?_⟩
    rcases le_total s (1 / 2) with hs | hs
    · rw [low a s hs, low b s hs] at e
      exact h'.injective a b _ (i₁ s) hc e
    · rw [high a s hs, high b s hs] at e
      exact h.injective a b _ (i₂ s) hc e
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    norm_num
  have v0 : ∀ a, Q a 0 = P' a 1 := fun a => by
    rw [low a 0 (by norm_num)]; simp [hg₁, Real.smoothTransition.zero]
  have vh : ∀ a, Q a (1 / 2) = P a 0 := fun a => by
    rw [high a (1 / 2) le_rfl, hg₂]; norm_num [Real.smoothTransition.zero]
  have v1 : ∀ a, Q a 1 = P a 1 := fun a => by
    rw [high a 1 (by norm_num), hg₂]; norm_num [Real.smoothTransition.one]
  have c : IsPlaced T (cable T k) cmp (fun a => P a 1) dir :=
    (isPlaced_cable T k).reindex f (fun a => (hf a).1.1.symm) (fun a => (hf a).1.2.2)
      fun a => (hf a).1.2.1.symm
  have c' : IsPlaced T (cable T k) cmp (fun a => P' a 1) dir :=
    (isPlaced_cable T k).reindex f' (fun a => (hf a).2.1.symm) (fun a => (hf a).2.2.2)
      fun a => (hf a).2.2.1.symm
  have cK : IsPlaced T K cmp (fun a => Q a (1 / 2)) dir := by simp only [vh]; exact hK
  have c0 : IsPlaced T (cable T k) cmp (fun a => Q a 0) dir := by simp only [v0]; exact c'
  have c1 : IsPlaced T (cable T k) cmp (fun a => Q a 1) dir := by simp only [v1]; exact c
  have cK' : IsPlaced T K cmp (fun a => P' a 0) dir := by simp only [← h0]; exact hK
  -- back along the one motion
  obtain ⟨back, hback, forth, hforth⟩ : ∃ back, A.IsMotionMap (K := cable T k) (K' := K)
      cmp dir Q T 0 (1 / 2) back ∧ ∃ forth, A.IsMotionMap (K := K) (K' := cable T k)
      cmp dir Q T (1 / 2) 1 forth := by
    obtain ⟨u, hu⟩ := A.exists_isMotionMap hQ hI.1 hI.2.1 c0 cK
    obtain ⟨w, hw⟩ := A.exists_isMotionMap hQ hI.2.1 hI.2.2 cK c1
    exact ⟨u, hu, w, hw⟩
  have eforth : forth = e := by
    refine Theory.IsMotionMap.eq_reparam h hQ d₂ i₂ hI.2.1 hI.2.2 (fun a s hs => high a s ?_)
      cK c1 ?_ hforth
    · rw [uIcc_of_le (by norm_num)] at hs; exact hs.1
    · rw [show g₂ (1 / 2) = 0 by norm_num [hg₂, Real.smoothTransition.zero],
        show g₂ 1 = 1 by norm_num [hg₂, Real.smoothTransition.one]]
      exact he
  have hbe : back ∘ₗ e' = LinearMap.id := by
    obtain ⟨q, hq⟩ := A.exists_isMotionMap h' hI.2.2 hI.1 c' cK'
    have eq : back = q := by
      refine Theory.IsMotionMap.eq_reparam h' hQ d₁ i₁ hI.1 hI.2.1 (fun a s hs => low a s ?_)
        c0 cK ?_ hback
      · rw [uIcc_of_le (by norm_num)] at hs; exact hs.2
      · simpa [hg₁, Real.smoothTransition.zero, Real.smoothTransition.one] using hq
    rw [eq]
    exact Theory.IsMotionMap.comp h' hI.1 hI.2.2 hI.1 cK' c' cK' he' hq (A.isMotionMap_id h' hI.1 cK')
  -- the loop is a braid
  obtain ⟨loop, hloop⟩ := A.exists_isMotionMap hQ hI.1 hI.2.2 c0 c1
  have hcomp := Theory.IsMotionMap.comp hQ hI.1 hI.2.1 hI.2.2 c0 cK c1 hback hforth hloop
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨φ, hφ, -⟩ := exists_isSchedule h2.2 hI.1 hI.2.2
  obtain ⟨E, hb, hS⟩ := exists_motionDiagram hQ h2 hφ c0 c1
  obtain ⟨π, hπ⟩ := Strand.exists_cablePerm (f'.symm.trans f) fun a => by
    have := hf (f'.symm a)
    rw [Equiv.apply_symm_apply] at this
    exact ⟨this.1.1.trans this.2.1.symm, this.1.2.1.trans this.2.2.1.symm⟩
  obtain ⟨p0, p1⟩ := hφ.ends
  let b : CableBraid k :=
    { perm := π
      path := fun a ρ => Q (f'.symm a) (φ ρ)
      isBraidPath := by
        refine ⟨fun a => (hQ.contDiff _).comp hφ.contDiff, fun a => ?_, fun a ρ _ => ?_,
          fun a a' ρ _ hc e => ?_⟩
        · simp only [p0, p1, v0, v1, (hf _).1.2.2, (hf _).2.2.2, Equiv.apply_symm_apply, hπ,
            Equiv.trans_apply, and_self]
        · dsimp only
          rcases le_total (φ ρ) (1 / 2) with hs | hs
          · rw [low _ _ hs]; exact (hball _ _ (i₁ _)).2
          · rw [high _ _ hs]; exact (hball _ _ (i₂ _)).1
        · refine f'.symm.injective (hQ.injective _ _ _ (hφ.mem ρ) ?_ e)
          rw [← (hf (f'.symm a)).2.1, ← (hf (f'.symm a')).2.1]
          simpa using hc }
  have hshape : strands k b.path (Icc (1 / 2) 1) = motionShape cmp dir Q (1 / 2) φ := by
    rw [motionShape_eq hQ h2.2 hφ.contDiff, strands_eq_iUnion,
      ← f'.surjective.iUnion_comp (g := fun a : Strand k =>
        graph a.1 (b.path a) a.direction (Icc (1 / 2) 1))]
    refine iUnion_congr fun a => ?_
    simp only [b, (hf a).2.1, (hf a).2.2.1, Equiv.symm_apply_apply]
    rfl
  refine ⟨b, E, isBraid_of_hasShape T b hb (hshape ▸ hS), fun a => by simp [b, hπ], ?_⟩
  rw [hloop _ h2 φ hφ E hb hS, ← hcomp, LinearMap.comp_assoc, hbe, LinearMap.comp_id, eforth]

end Lasagna

end
