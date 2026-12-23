/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Stage
import Mathlib.Topology.Maps.Basic

/-!
# Motions of a triangulation are isotopies of the page

While the straight triangles stay positive the stages of a triangulation at different depths have
the same identifications and the same boundary, so the page moves from one to the other by an
isotopy fixed on the boundary.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.IsFixedIsotopy`: isotopies fixed on the boundary.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.exists_isotopy_stage`: a motion gives an isotopy.
-/

open Set Function Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Model

variable {n N : ℕ} {w : List (Fin (n - 1) × Bool)} {tri : Fin N → Fin 3 → Vertex n}

/-- An isotopy of the page from the identity that fixes the boundary. -/
structure IsFixedIsotopy (H : C(Icc (0 : ℝ) 1 × page n, page n)) : Prop where
  /-- Every time gives a bijection. -/
  bijective : ∀ t, Bijective fun p => H (t, p)
  /-- It starts at the identity. -/
  apply_zero : ∀ p, H (0, p) = p
  /-- The boundary is fixed. -/
  fixed : ∀ t, ∀ p ∉ innerPage n, H (t, p) = p

/-- The constant isotopy. -/
theorem isFixedIsotopy_snd : IsFixedIsotopy (n := n) ⟨Prod.snd, continuous_snd⟩ :=
  ⟨fun _ => bijective_id, fun _ => rfl, fun _ _ _ => rfl⟩

/-- An isotopy fixed on the boundary keeps the inside. -/
theorem IsFixedIsotopy.mem_innerPage_iff {H : C(Icc (0 : ℝ) 1 × page n, page n)}
    (h : IsFixedIsotopy H) (t : Icc (0 : ℝ) 1) (p : page n) :
    H (t, p) ∈ innerPage n ↔ p ∈ innerPage n := by
  refine ⟨fun hH => by_contra fun hp => hp (h.fixed t p hp ▸ hH), fun hp => by_contra fun hH =>
    hH ?_⟩
  rwa [show H (t, p) = p from (h.bijective t).1 (h.fixed t _ hH)]

/-- The page moved to the time `t`, as a homeomorphism. -/
def IsFixedIsotopy.homeomorph {H : C(Icc (0 : ℝ) 1 × page n, page n)} (h : IsFixedIsotopy H)
    (t : Icc (0 : ℝ) 1) : page n ≃ₜ page n :=
  (H.continuous.comp (f := fun p => (t, p)) (by fun_prop)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (h.bijective t))

theorem IsFixedIsotopy.homeomorph_apply {H : C(Icc (0 : ℝ) 1 × page n, page n)}
    (h : IsFixedIsotopy H) (t : Icc (0 : ℝ) 1) (p : page n) : h.homeomorph t p = H (t, p) :=
  rfl

/-- **A motion of a triangulation between two depths is an isotopy of the page**, which at every
time carries the first stage to the stage at that depth. -/
theorem exists_isotopy_stage {a b : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, Triangulates (centres w s) tri) :
    ∃ H : C(Icc (0 : ℝ) 1 × page n, page n), IsFixedIsotopy H ∧
      ∀ (t : Icc (0 : ℝ) 1) s (hs : s ∈ Icc a b), s = a + t * (b - a) → ∀ i q,
        H (t, stage (h a (left_mem_Icc.2 hab)) i q) = stage (h s hs) i q := by
  set h₀ := h a (left_mem_Icc.2 hab)
  let σ : Icc (0 : ℝ) 1 → ℝ := fun t => a + t * (b - a)
  have hσ : ∀ t, σ t ∈ Icc a b := fun t =>
    ⟨le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.2 hab)), by
      have := mul_le_of_le_one_left (sub_nonneg.2 hab) t.2.2
      simp only [σ]
      linarith⟩
  have ht : ∀ t, Triangulates (centres w (σ t)) tri := fun t => h _ (hσ t)
  -- the parametrised triangles
  let f : C(Icc (0 : ℝ) 1 × Fin N × stdSimplex ℝ (Fin 3), Icc (0 : ℝ) 1 × page n) :=
    ⟨fun x => (x.1, stage h₀ x.2.1 x.2.2), continuous_fst.prodMk
      (((continuous_prod_of_discrete_left (f := fun y : Fin N × stdSimplex ℝ (Fin 3) =>
        stage h₀ y.1 y.2)).2 fun i => (stage h₀ i).continuous).comp continuous_snd)⟩
  let g : C(Icc (0 : ℝ) 1 × Fin N × stdSimplex ℝ (Fin 3), page n) :=
    ⟨fun x => stage (ht x.1) x.2.1 x.2.2, by
      refine Continuous.subtype_mk ?_ _
      have key : Continuous fun y : Fin N × Icc (0 : ℝ) 1 × stdSimplex ℝ (Fin 3) =>
          stagePoint w tri (σ y.2.1) y.1 y.2.2 :=
        (continuous_prod_of_discrete_left (f := fun y : Fin N × Icc (0 : ℝ) 1 ×
          stdSimplex ℝ (Fin 3) => stagePoint w tri (σ y.2.1) y.1 y.2.2)).2 fun i =>
            continuous_stagePoint (c := σ) (by fun_prop) ht i
      exact key.comp (f := fun x : Icc (0 : ℝ) 1 × Fin N × stdSimplex ℝ (Fin 3) =>
        (x.2.1, x.1, x.2.2)) (by fun_prop)⟩
  have hsurj : Surjective f := fun x => by
    obtain ⟨i, q, e⟩ := exists_stage_eq h₀ x.2
    exact ⟨(x.1, i, q), Prod.ext rfl e⟩
  have hq : IsQuotientMap f := f.continuous.isClosedMap.isQuotientMap f.continuous hsurj
  have hfac : FactorsThrough g f := fun x y e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨t, i, q⟩ := x
    obtain ⟨t', j, q'⟩ := y
    obtain rfl : t = t' := e₁
    exact (stage_eq_iff (ht t) i j q q').2 ((stage_eq_iff h₀ i j q q').1 e₂)
  set H := hq.lift g hfac
  have hH : ∀ t i q, H (t, stage h₀ i q) = stage (ht t) i q := fun t i q =>
    DFunLike.congr_fun (hq.lift_comp g hfac) (t, i, q)
  refine ⟨H, ⟨fun t => ⟨fun p p' e => ?_, fun p => ?_⟩, fun p => ?_, fun t p hp => ?_⟩,
    fun t s hs e i q => ?_⟩
  · obtain ⟨i, q, rfl⟩ := exists_stage_eq h₀ p
    obtain ⟨j, q', rfl⟩ := exists_stage_eq h₀ p'
    simp only [hH] at e
    exact (stage_eq_iff h₀ i j q q').2 ((stage_eq_iff (ht t) i j q q').1 e)
  · obtain ⟨i, q, e⟩ := exists_stage_eq (ht t) p
    exact ⟨stage h₀ i q, (hH t i q).trans e⟩
  · obtain ⟨i, q, rfl⟩ := exists_stage_eq h₀ p
    rw [hH]
    exact Subtype.ext (by simp [stage_apply, σ])
  · obtain ⟨i, q, rfl⟩ := exists_stage_eq h₀ p
    rw [hH]
    exact stage_eq_of_isBound _ _ ((isBound_iff_notMem h₀ i q).2 hp)
  · subst e
    exact hH t i q

end DefectTQFT.SurgeryHQFT.OpenBook.Model

end
