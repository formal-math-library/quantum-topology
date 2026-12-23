/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimExchange
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FreeExchange
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Stage
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.FreeFaces
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.InteriorImage

/-!
# Moves that keep the state sum with a functional on the boundary

In a three-manifold the open part of the side of a pattern avoids the boundary: it is the
injective image of an open set of space.  So a pattern with an identity can be exchanged in a
glued oriented system with free faces, and the exchange keeps the free faces and the state sum
with every functional of the values on the boundary.

## Main results

* `FieldTheoryResults.RimSystem.notMem_boundary_of_pattern`: the open part of a side avoids the boundary.
* `FieldTheoryResults.RimSystem.exists_systemSumWith_exchange`: the exchange, all the functionals at once.
* `FieldTheoryResults.RimSystem.hasMove_systemSumWith`: the move.
-/

open Function Set Module StateSum
open scoped Manifold ContDiff

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open ModelBall (point)

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B} {P : Finset (Fin 5)}
  {old : Fin 5 → Fin T.card}

omit [TopologicalSpace W] in
/-- A functional of the values on a set is one of the values on a larger set. -/
theorem IsRimFunctional.mono {B' : Set W} {J I₀ k : Type*} {Φ : (W → J) → (W → I₀) → k}
    (hΦ : IsRimFunctional B Φ) (hB : B ⊆ B') : IsRimFunctional B' Φ :=
  fun _ _ _ _ h h' => hΦ (h.mono hB) (h'.mono hB)

/-- A sum over five vertices with two of them named. -/
theorem sum_eq_add_add_sum_ne {p₀ q₀ : Fin 5} (h : p₀ ≠ q₀) (w : Fin 5 → ℝ) :
    ∑ i, w i = w p₀ + w q₀ + ∑ j : {i // i ≠ p₀ ∧ i ≠ q₀}, w j.1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
    ← Finset.add_sum_erase (Finset.univ.erase p₀) _
      (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ q₀⟩), add_assoc,
    Finset.sum_subtype ((Finset.univ.erase p₀).erase q₀)
      (p := fun i => i ≠ p₀ ∧ i ≠ q₀) (fun i => by simp [and_comm]) w]

/-- **The open part of the side of a pattern avoids the boundary.** -/
theorem notMem_boundary_of_pattern [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
    (hB : B = (𝓡∂ (2 + 1)).boundary W) (hpat : T.IsPattern P old) (hglue : T.IsGlued)
    (hP' : Pᶜ.Nonempty) {p : Fin 5} (hp : p ∈ P) {y : stdSimplex ℝ (Fin 4)}
    (hy : ∀ q ∉ P, 0 < point p y q) : T.cell (old p) y ∉ B := by
  classical
  subst hB
  obtain ⟨G, hG, hown⟩ := hpat.exists_sideMap hglue
  let U : Type := {x : stdSimplex ℝ (Fin 5) // ∃ p ∈ P, x p = 0}
  have hinj : ∀ x x' : U, (∀ q ∉ P, 0 < x'.1 q) → G x = G x' → x = x' := by
    intro x x' hx' e
    obtain ⟨a, ha, u, hu⟩ := ModelBall.exists_point_eq x.2
    obtain ⟨a', ha', e', hu'⟩ := hown x' hx' (old a) u ((hG a ha u x hu.symm).symm.trans e)
    obtain rfl := hpat.injOn ha ha' e'
    exact Subtype.ext (hu.symm.trans hu')
  obtain ⟨q₀, hq₀'⟩ := hP'
  have hq₀ : q₀ ∉ P := Finset.mem_compl.1 hq₀'
  have hne : p ≠ q₀ := fun e => hq₀ (e ▸ hp)
  -- coordinates of space on the open part
  let e : Fin 5 → ℝ := fun i => if i ∈ P then 1 else if i = q₀ then -(P.card : ℝ) else 0
  let A : ({i // i ≠ p ∧ i ≠ q₀} → ℝ) → Fin 5 → ℝ := fun v i =>
    if h : i ≠ p ∧ i ≠ q₀ then v ⟨i, h⟩ else if i = p then 0 else 1 - ∑ j, v j
  let m : ({i // i ≠ p ∧ i ≠ q₀} → ℝ) → ℝ := fun v => P.inf' ⟨p, hp⟩ (A v)
  let x : ({i // i ≠ p ∧ i ≠ q₀} → ℝ) → Fin 5 → ℝ := fun v i => A v i - m v * e i
  have hAp : ∀ v, A v p = 0 := fun v => by simp [A]
  have hAq : ∀ v, A v q₀ = 1 - ∑ j, v j := fun v => by simp [A, hne.symm]
  have hAj : ∀ v (j : {i // i ≠ p ∧ i ≠ q₀}), A v j.1 = v j := fun v j => by simp [A, j.2]
  have hsumA : ∀ v, ∑ i, A v i = 1 := fun v => by
    rw [sum_eq_add_add_sum_ne hne, hAp, hAq, Finset.sum_congr rfl fun j _ => hAj v j]
    ring
  have hsume : ∑ i, e i = 0 := by
    rw [← Finset.sum_add_sum_compl P, Finset.sum_congr rfl fun i hi =>
      show e i = 1 from if_pos hi, Finset.sum_eq_single_of_mem q₀ hq₀' fun i hi hne => by
        simp [e, Finset.mem_compl.1 hi, hne]]
    simp [e, hq₀]
  have hsum : ∀ v, ∑ i, x v i = 1 := fun v => by
    simp [x, Finset.sum_sub_distrib, ← Finset.mul_sum, hsume, hsumA]
  let O : Set ({i // i ≠ p ∧ i ≠ q₀} → ℝ) := {v | ∀ q ∉ P, 0 < x v q}
  have hmem : ∀ v ∈ O, x v ∈ stdSimplex ℝ (Fin 5) := fun v hv => by
    refine ⟨fun i => ?_, hsum v⟩
    by_cases hi : i ∈ P
    · simp only [x, e, if_pos hi, mul_one, sub_nonneg]
      exact Finset.inf'_le (A v) hi
    · exact (hv i hi).le
  have hzero : ∀ v, ∃ a ∈ P, x v a = 0 := fun v => by
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' ⟨p, hp⟩ (A v)
    exact ⟨a, ha, by simp only [x, e, if_pos ha, mul_one, m, he, sub_self]⟩
  have hback : ∀ v (j : {i // i ≠ p ∧ i ≠ q₀}), v j = x v j.1 - x v p * e j.1 := fun v j => by
    have hep : e p = 1 := if_pos hp
    simp only [x, hAj, hAp, hep]
    ring
  -- the point
  let v₀ : {i // i ≠ p ∧ i ≠ q₀} → ℝ := fun j => point p y j.1 - point p y p * e j.1
  have hx₀ : x v₀ = ⇑(point p y) := by
    have hp0 : point p y p = 0 := ModelBall.point_apply_self p y
    have hv₀ : ∀ j, v₀ j = point p y j.1 := fun j => by simp [v₀, hp0]
    have hA₀ : A v₀ = ⇑(point p y) := funext fun i => by
      by_cases hi : i ≠ p ∧ i ≠ q₀
      · simp only [A, dif_pos hi, hv₀]
      rcases or_iff_not_and_not.2 hi with h | h
      · rw [h, hAp, hp0]
      · have hs := (sum_eq_add_add_sum_ne hne ⇑(point p y)).symm.trans (point p y).2.2
        rw [h, hAq, Finset.sum_congr rfl fun j _ => hv₀ j]
        linarith
    have hm : m v₀ = 0 := le_antisymm ((Finset.inf'_le (A v₀) hp).trans (hAp v₀).le)
      (Finset.le_inf' _ _ fun i _ => by rw [hA₀]; exact (point p y).2.1 i)
    exact funext fun i => by simp [x, hA₀, hm]
  have hv₀ : v₀ ∈ O := fun q hq => hx₀ ▸ hy q hq
  have hA : ∀ i, Continuous fun v => A v i := fun i => by
    by_cases hi : i ≠ p ∧ i ≠ q₀
    · simp only [A, dif_pos hi]
      fun_prop
    · simp only [A, dif_neg hi]
      split_ifs <;> fun_prop
  have hxc : ∀ i, Continuous fun v => x v i := fun i => by
    have : Continuous m := Continuous.finset_inf'_apply _ fun a _ => hA a
    exact (hA i).sub (this.mul continuous_const)
  have hO : IsOpen O := by
    simp only [O, ofPred_forall]
    exact isOpen_iInter_of_finite fun q => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (hxc q)
  let lift : O → U := fun v => ⟨⟨x v.1, hmem v.1 v.2⟩, hzero v.1⟩
  have hlift : Continuous lift :=
    ((continuous_pi fun i => (hxc i).comp continuous_subtype_val).subtype_mk _).subtype_mk _
  let f : ({i // i ≠ p ∧ i ≠ q₀} → ℝ) → W := fun v =>
    if h : v ∈ O then G (lift ⟨v, h⟩) else G (lift ⟨v₀, hv₀⟩)
  have hf : ∀ v (h : v ∈ O), f v = G (lift ⟨v, h⟩) := fun v h => dif_pos h
  have hval : f v₀ = T.cell (old p) y :=
    (hf v₀ hv₀).trans (hG p hp y _ (Subtype.ext hx₀))
  rw [← hval]
  refine Orbifold.notMem_boundary_of_injOn ?_ hO ?_ (fun v hv v' hv' h => ?_) hv₀
  · rw [Module.finrank_pi]
    revert hne
    clear * -
    revert p q₀
    decide
  · exact continuousOn_iff_continuous_domRestrict.2
      ((G.continuous.comp hlift).congr fun v => (hf v.1 v.2).symm)
  · rw [hf v hv, hf v' hv'] at h
    have heq : x v = x v' :=
      congrArg (fun z : U => ⇑z.1) (hinj _ _ (fun q hq => hv' q hq) h)
    exact funext fun j => by rw [hback v j, hback v' j, heq]

/-- The open part of an exchange avoids the boundary. -/
theorem image_inner_subset_compl_boundary [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
    (hB : B = (𝓡∂ (2 + 1)).boundary W) {Z : Type} {c : Fin 5 → stdSimplex ℝ (Fin 4) → Z}
    {F : Z → W} {inner : Set Z} {T' : TetraSystem W B} {new : Fin 5 → Fin T'.card}
    {outside : Fin T.card → Fin T'.card}
    (h : IsPatternExchange c F inner T T' P old new outside) (hpat : T.IsPattern P old)
    (hglue : T.IsGlued) (hP' : Pᶜ.Nonempty) : F '' inner ⊆ Bᶜ := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨t, y, e⟩ := T.cell_surjective (F z)
  have ht : t ∈ old '' ↑P := by_contra fun ht => h.off_inner_old z hz t ht y e
  obtain ⟨p, hp, rfl⟩ := ht
  obtain rfl : z = c p y :=
    h.injective_inner z (c p y) hz (e.symm.trans (h.cell_old p hp y))
  rw [← e]
  exact notMem_boundary_of_pattern hB hpat hglue hP' hp ((h.old_mem_inner_iff p hp y).1 hz)

section Moves

variable [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W]
  (o : Manifold.Orientation (𝓡∂ 3) W) {G : Type w'} [Group G] (ρ : PathDegree W G) {k : Type*}
  [Field k] {J I₀ : Type*} [Nonempty J] [Nonempty I₀] {gp gn : TetWeights k J I₀}
  {col : G → Finset J} {st : J → J → J → Finset I₀} {d : J → k} {c₀ : k}
  (hB : B = (𝓡∂ 3).boundary W) (hcol : ∀ g, (col g).Nonempty)

include hB hcol in
/-- **A pattern with an identity is exchanged keeping the free faces and all the sums with
functionals on the boundary.** -/
theorem exists_systemSumWith_exchange (hP : P.Nonempty) (hP' : Pᶜ.Nonempty)
    (hid : IsPatternIdentity gp gn col st d c₀ P) (hpat : T.IsPattern P old) (hT : T.IsGlued)
    (hor : T.IsOriented o) :
    ∃ (T' : TetraSystem W B) (new : Fin 5 → Fin T'.card)
      (outside : Fin T.card → Fin T'.card), T.Exchange T' P old new outside ∧ T'.IsGlued ∧
        T'.IsOriented o ∧ Orbifold.freeFaces T' = Orbifold.freeFaces T ∧
          ∀ Φ, IsRimFunctional B Φ → systemSumWith ρ T' gp gn col st d c₀ Φ =
            systemSumWith ρ T gp gn col st d c₀ Φ := by
  obtain ⟨Z, c, F, inner, T', new, outside, h⟩ := exists_patternExchange_of_notMem hpat
    (fun p hp y hy => notMem_boundary_of_pattern hB hpat hT hP' hp hy) hT hP hP'
  refine ⟨T', new, outside, h.toIsReplacement.exchange, h.isGlued, h.isOriented hpat hor,
    Orbifold.freeFaces_replacement h.toIsReplacement hpat, fun Φ hΦ => ?_⟩
  exact (systemSumWith_exchange (hΦ.mono (Set.subset_compl_comm.1
    (image_inner_subset_compl_boundary hB h hpat hT hP'))) h hT hP hP' hcol hid).symm

include hB hcol in
/-- **A pattern with an identity moves systems keeping the free faces and the sums with all
functionals on the boundary.** -/
theorem hasMove_systemSumWith (hP : P.Nonempty) (hP' : Pᶜ.Nonempty)
    (hid : IsPatternIdentity gp gn col st d c₀ P) (T₀ : TetraSystem W B) :
    HasMove (fun T : TetraSystem W B => T.IsGlued ∧ T.IsOriented o ∧
      Orbifold.freeFaces T = Orbifold.freeFaces T₀ ∧ ∀ Φ, IsRimFunctional B Φ →
        systemSumWith ρ T gp gn col st d c₀ Φ = systemSumWith ρ T₀ gp gn col st d c₀ Φ) P := by
  rintro T old hpat ⟨hT, hor, hfree, hsum⟩
  obtain ⟨T', new, outside, hex, h₁, h₂, h₃, h₄⟩ :=
    exists_systemSumWith_exchange o ρ hB hcol hP hP' hid hpat hT hor
  exact ⟨T', new, outside, hex, h₁, h₂, h₃.trans hfree,
    fun Φ hΦ => (h₄ Φ hΦ).trans (hsum Φ hΦ)⟩

end Moves

end FieldTheoryResults.RimSystem

end
