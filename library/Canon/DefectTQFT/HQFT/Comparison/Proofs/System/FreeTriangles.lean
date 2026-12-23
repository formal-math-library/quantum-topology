/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.ReplaceOriented
import Canon.Lemmas.Bordism.FundamentalCycleRel

/-!
# The boundary of a system at a free triangle

Near an inner point of a free triangle the boundary of the chain of a system is that triangle,
with the sign of its strand.  If the boundary is carried by two disjoint ends, this is read on the
end on which the triangle lies.

## Main results

* `FieldTheoryResults.RimSystem.boundary_chain_sub_single_mem`: the boundary near the triangle.
* `FieldTheoryResults.RimSystem.homologousRel_of_disjoint_ends`: a chain near a point of one end.
* `FieldTheoryResults.RimSystem.homologousRel_of_free_triangle`: the boundary on the end of the triangle.
-/

open Function Set AlgebraicTopology
open DefectTQFT DefectTQFT.TetraSystem

noncomputable section

namespace FieldTheoryResults.RimSystem

/-- The inclusion of a face has coordinate zero at the opposite vertex. -/
private theorem map_succAbove_self_eq_zero (i : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    stdSimplex.map i.succAbove q i = 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun l hl => absurd (Finset.mem_filter.1 hl).2 (Fin.succAbove_ne i l)

variable {W : Type} [TopologicalSpace W]

/-- **The boundary of the chain at a free triangle.**  Near an inner point of the triangle it is
the triangle with its sign. -/
theorem boundary_chain_sub_single_mem {B : Set W} (T : TetraSystem W B)
    {a : Fin T.card × Fin 4} (ha : T.mate a = none) {q : stdSimplex ℝ (Fin 3)}
    (hq : (Finset.univ.filter fun i => stdSimplex.map a.2.succAbove q i = 0).card ≤ 1) :
    singularChainBoundary W 3 T.chain - Finsupp.single (SingularSimplex.ofMap (T.triangle a))
      (if T.outgoing a then (1 : ℤ) else -1) ∈ singularChainsIn W {T.triangle a q}ᶜ 2 := by
  classical
  have huniq : ∀ j : Fin 4, stdSimplex.map a.2.succAbove q j = 0 → j = a.2 := fun j hj =>
    Finset.card_le_one.1 hq j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩) a.2
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, map_succAbove_self_eq_zero _ _⟩)
  rw [boundary_chain, ← Finset.sum_erase_add _ _
    (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩), add_sub_cancel_right]
  refine Submodule.sum_mem _ fun b hb =>
    single_mem_singularChainsIn_of_forall_mem _ (fun w hw => ?_) _
  rw [SingularSimplex.toMap_ofMap] at hw
  rcases T.cell_injective a.1 b.1 _ _ hq (mem_singleton_iff.1 hw).symm with
    ⟨h, h'⟩ | ⟨j, j', hm, hj, -, -⟩
  · refine (Finset.mem_erase.1 hb).1 (Prod.ext h.symm ?_)
    exact huniq b.2 (h' ▸ map_succAbove_self_eq_zero _ _)
  · rw [huniq j hj, ha] at hm
    cases hm

variable {A A' : Type} [TopologicalSpace A] [TopologicalSpace A']

/-- **A chain carried by two disjoint ends, near a point of the first.**  If off the point it is a
multiple of a chain `g` of that end, then `g` is on the end what the chain is there. -/
theorem homologousRel_of_disjoint_ends {j : C(A, W)} (hj : Injective j) {j' : C(A', W)}
    (hdisj : ∀ a b, j a ≠ j' b) {D : singularChain W 2} {y g : singularChain A 2}
    {y' : singularChain A' 2} {c e : ℤ}
    (hD : D = e • singularChainPush 2 j y + singularChainPush 2 j' y') {x : A}
    (hrest : D - c • singularChainPush 2 j g ∈ singularChainsIn W {j x}ᶜ 2) :
    HomologousRel {x}ᶜ (c • g) (e • y) := by
  have hpush : singularChainPush 2 j (e • y - c • g) ∈ singularChainsIn W {j x}ᶜ 2 := by
    have hother : singularChainPush 2 j' y' ∈ singularChainsIn W {j x}ᶜ 2 :=
      singularChainPush_mem_singularChainsIn_of_forall 2 j' (T := {j x}ᶜ)
        (fun b h => hdisj x b (mem_singleton_iff.1 h).symm) _
    convert Submodule.sub_mem _ hrest hother using 1
    rw [hD, map_sub, map_smul, map_smul]
    abel
  refine .of_sub (.of_mem ((mem_singularChainsIn_iff _).2 fun σ hσ q hq => ?_))
  refine (mem_singularChainsIn_iff _).1 hpush (singularSimplexMap 2 j σ) ?_ q ?_
  · rwa [Finsupp.mem_support_iff, singularChainPush, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply (singularSimplexMap_injective 2 hj), ← Finsupp.mem_support_iff]
  · rw [toMap_singularSimplexMap]
    exact congrArg j hq

/-- **A free triangle on one of two disjoint ends.**  If the ends carry the boundary of the chain,
the triangle with its sign is, near its inner points, the part of the boundary on its end. -/
theorem homologousRel_of_free_triangle {B : Set W} (T : TetraSystem W B)
    {a : Fin T.card × Fin 4} (ha : T.mate a = none) {j : C(A, W)} (hj : Injective j)
    {j' : C(A', W)} (hdisj : ∀ a b, j a ≠ j' b) {y : singularChain A 2} {y' : singularChain A' 2}
    {e : ℤ} (hD : singularChainBoundary W 3 T.chain =
      e • singularChainPush 2 j y + singularChainPush 2 j' y')
    {t : C(stdSimplex ℝ (Fin 3), A)} (ht : ∀ w, T.triangle a w = j (t w)) {q : stdSimplex ℝ (Fin 3)}
    (hq : (Finset.univ.filter fun i => stdSimplex.map a.2.succAbove q i = 0).card ≤ 1) :
    HomologousRel {t q}ᶜ
      ((if T.outgoing a then (1 : ℤ) else -1) • Finsupp.single (SingularSimplex.ofMap t) 1)
      (e • y) := by
  refine homologousRel_of_disjoint_ends hj hdisj hD ?_
  rw [singularChainPush_single_ofMap, ← ht q, show j.comp t = T.triangle a from
    ContinuousMap.ext fun w => (ht w).symm, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact boundary_chain_sub_single_mem T ha hq

end FieldTheoryResults.RimSystem

end
