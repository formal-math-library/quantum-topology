import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Equivariant maps on a glued circle bundle

Let a principal circle bundle have continuous sections `s` over a closed set `A` and `t = s · g`
over a closed set `A'` that together cover the base. Continuous functions `a` on `A` and `a' = g a`
on `A'` are the values along the sections of one continuous map from the total space to the complex
plane that commutes with the circle.
-/

open Set MulOpposite Bundle

noncomputable section

namespace ComplementaryLemmas.Clutching

variable {N : Type} [TopologicalSpace N] {P : PrincipalBundle.{0} Circle N} {A A' : Set N}
  {s t : N → P.E}

open Classical in
/-- The coordinate of a point along a section. -/
def sectionCoord (s : N → P.E) (p : P.E) : Circle :=
  if h : ∃ g : Circle, op g • s (P.proj p) = p then h.choose else 1

/-- A point over the domain of a section is moved from the section by its coordinate. -/
theorem sectionCoord_smul (hs : ∀ x ∈ A, P.proj (s x) = x) {p : P.E} (hp : P.proj p ∈ A) :
    op (sectionCoord s p) • s (P.proj p) = p := by
  have h := P.exists_smul_eq (hs _ hp)
  rw [sectionCoord, dif_pos h]
  exact h.choose_spec

/-- The coordinate is determined by the section. -/
theorem sectionCoord_eq (hs : ∀ x ∈ A, P.proj (s x) = x) {p : P.E} (hp : P.proj p ∈ A) {g : Circle}
    (h : op g • s (P.proj p) = p) : sectionCoord s p = g := by
  have h1 := (sectionCoord_smul hs hp).trans h.symm
  have h2 := P.eq_one_of_smul_eq (g := sectionCoord s p * g⁻¹) (p := s (P.proj p))
    (by rw [op_mul, mul_smul, h1, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul])
  exact mul_inv_eq_one.1 h2

/-- The coordinate along a continuous section is continuous. -/
theorem continuousOn_sectionCoord (hs : ∀ x ∈ A, P.proj (s x) = x) (hsc : ContinuousOn s A) :
    ContinuousOn (sectionCoord s) (P.proj ⁻¹' A) := by
  intro p hp
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  have hsp : s (P.proj p) ∈ e.source := e.mem_source.2 ((hs _ hp).symm ▸ hb)
  have h1 : ContinuousWithinAt (fun q => (e (s (P.proj q))).2⁻¹ * (e q).2) (P.proj ⁻¹' A) p := by
    refine ContinuousWithinAt.mul (ContinuousWithinAt.inv ?_) ?_
    · exact (continuous_snd.continuousAt.comp (e.continuousAt hsp)).comp_continuousWithinAt
        (f := fun q => s (P.proj q))
        ((hsc _ hp).comp P.continuous_proj.continuousWithinAt fun q hq => hq)
    · exact (continuous_snd.continuousAt.comp
        (e.continuousAt (e.mem_source.2 hb))).continuousWithinAt
  have h2 (q : P.E) (hq : P.proj q ∈ A) (hqb : P.proj q ∈ e.baseSet) :
      sectionCoord s q = (e (s (P.proj q))).2⁻¹ * (e q).2 := by
    have h := he (s (P.proj q)) (e.mem_source.2 ((hs _ hq).symm ▸ hqb)) (sectionCoord s q)
    rw [sectionCoord_smul hs hq] at h
    rw [h, inv_mul_cancel_left]
  refine h1.congr_of_eventuallyEq ?_ (h2 p hp hb)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((e.open_baseSet.preimage P.continuous_proj).mem_nhds hb)] with q hq hqb using h2 q hq hqb

/-- **Equivariant maps from two sections.** Functions without zeros on the two parts of the base
that are related by the transition function give an equivariant map without zeros. -/
theorem exists_continuous_equivariant (hA : IsClosed A) (hA' : IsClosed A') (hAA : A ∪ A' = univ)
    (hs : ∀ x ∈ A, P.proj (s x) = x) (hsc : ContinuousOn s A) (ht : ∀ x ∈ A', P.proj (t x) = x)
    (htc : ContinuousOn t A') {a a' : N → EuclideanSpace ℂ (Fin 2)} (ha : ContinuousOn a A)
    (ha' : ContinuousOn a' A') (ha0 : ∀ x ∈ A, a x ≠ 0) (ha0' : ∀ x ∈ A', a' x ≠ 0)
    (h : ∀ x ∈ A ∩ A', ∃ g : Circle, t x = op g • s x ∧ a' x = (g : ℂ) • a x) :
    ∃ ψ : P.E → EuclideanSpace ℂ (Fin 2), Continuous ψ ∧
      (∀ (g : Circle) p, ψ (op g • p) = (g : ℂ) • ψ p) ∧ ∀ p, ψ p ≠ 0 := by
  classical
  let ψ (p : P.E) : EuclideanSpace ℂ (Fin 2) := if P.proj p ∈ A then
    (sectionCoord s p : ℂ) • a (P.proj p) else (sectionCoord t p : ℂ) • a' (P.proj p)
  have h1 (p : P.E) (hp : P.proj p ∈ A) : ψ p = (sectionCoord s p : ℂ) • a (P.proj p) := if_pos hp
  have h2 (p : P.E) (hp : P.proj p ∈ A') : ψ p = (sectionCoord t p : ℂ) • a' (P.proj p) := by
    by_cases hpA : P.proj p ∈ A
    · obtain ⟨g, hg, hga⟩ := h _ ⟨hpA, hp⟩
      rw [h1 p hpA, hga, smul_smul, ← Circle.coe_mul, mul_comm, sectionCoord_eq hs hpA]
      rw [op_mul, mul_smul, ← hg, sectionCoord_smul ht hp]
    · exact if_neg hpA
  have hcov (p : P.E) : P.proj p ∈ A ∨ P.proj p ∈ A' := (hAA.symm ▸ mem_univ (P.proj p) :)
  have hm {B : Set N} {r : N → P.E} (hr : ∀ x ∈ B, P.proj (r x) = x) (g : Circle) (p : P.E)
      (hp : P.proj p ∈ B) : sectionCoord r (op g • p) = sectionCoord r p * g :=
    sectionCoord_eq hr ((P.proj_smul _ p).symm ▸ hp)
      (by rw [P.proj_smul, op_mul, mul_smul, sectionCoord_smul hr hp])
  refine ⟨ψ, ?_, fun g p => ?_, fun p => ?_⟩
  · rw [← continuousOn_univ, ← preimage_univ (f := P.proj), ← hAA, preimage_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA.preimage P.continuous_proj)
      (hA'.preimage P.continuous_proj)
    · exact ((continuous_subtype_val.comp_continuousOn (continuousOn_sectionCoord hs hsc)).smul
        (ha.comp P.continuous_proj.continuousOn fun p hp => hp)).congr fun p hp => h1 p hp
    · exact ((continuous_subtype_val.comp_continuousOn (continuousOn_sectionCoord ht htc)).smul
        (ha'.comp P.continuous_proj.continuousOn fun p hp => hp)).congr fun p hp => h2 p hp
  · rcases hcov p with hp | hp
    · rw [h1 p hp, h1 _ ((P.proj_smul _ p).symm ▸ hp), hm hs g p hp, P.proj_smul, Circle.coe_mul,
        mul_comm, mul_smul]
    · rw [h2 p hp, h2 _ ((P.proj_smul _ p).symm ▸ hp), hm ht g p hp, P.proj_smul, Circle.coe_mul,
        mul_comm, mul_smul]
  · rcases hcov p with hp | hp
    · rw [h1 p hp]
      exact smul_ne_zero (Circle.coe_ne_zero _) (ha0 _ hp)
    · rw [h2 p hp]
      exact smul_ne_zero (Circle.coe_ne_zero _) (ha0' _ hp)

end ComplementaryLemmas.Clutching
