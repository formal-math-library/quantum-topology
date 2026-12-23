/-
An isotopy of the plane along a family of diagrams that follows continuously moving crossings.
-/
import Canon.Lemmas.Diagram.FamilyIsotopy

/-!
# Isotopies of the plane that follow the crossings

Along a family of links with regular projection the crossings move continuously.  An isotopy of
the plane that carries the curves of the first diagram to those of the last one, curve by curve,
can be chosen to carry each moving crossing from its first to its last position.

## Main results

* `Diagram.exists_trackedIsotopy_of_family`.
-/

open Set Function Filter Topology
open scoped ContDiff Manifold

namespace Diagram

variable {n : ℕ}

/-- A continuous choice among finitely many points that move continuously and stay different
keeps to one of them. -/
theorem eq_of_continuous_selection {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    {q : ℝ → ι → X} {g : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hq : ∀ c, ContinuousOn (fun v => q v c) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hinj : ∀ v ∈ Icc a b, Injective (q v)) (hmem : ∀ v ∈ Icc a b, g v ∈ range (q v)) {c₀ : ι}
    (h₀ : q a c₀ = g a) : q b c₀ = g b := by
  by_contra hb
  have hcl : ∀ c, IsClosed {v | v ∈ Icc a b ∧ q v c = g v} := fun c => by
    have h := ((hq c).prodMk hg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    exact h
  obtain ⟨v, hv, ⟨-, h⟩, hv'⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := a) (b := b))
    {v | v ∈ Icc a b ∧ q v c₀ = g v} (⋃ c : {c // c ≠ c₀}, {v | v ∈ Icc a b ∧ q v c.1 = g v})
    (hcl c₀) (isClosed_iUnion_of_finite fun c => hcl c.1)
    (fun v hv => by
      obtain ⟨c, hc⟩ := hmem v hv
      by_cases h : c = c₀
      · exact .inl ⟨hv, h ▸ hc⟩
      · exact .inr (mem_iUnion.2 ⟨⟨c, h⟩, hv, hc⟩))
    ⟨a, left_mem_Icc.2 hab, left_mem_Icc.2 hab, h₀⟩
    (by
      obtain ⟨c, hc⟩ := hmem b (right_mem_Icc.2 hab)
      exact ⟨b, right_mem_Icc.2 hab, mem_iUnion.2
        ⟨⟨c, fun h => hb (h ▸ hc)⟩, right_mem_Icc.2 hab, hc⟩⟩)
  obtain ⟨c, -, hc⟩ := mem_iUnion.1 hv'
  exact c.2 (hinj v hv (hc.trans h.symm))

/-- **An isotopy of the plane follows the crossings of a family of diagrams.**  Let `F u` be a
jointly smooth family of links whose vertical projections at the times of `[a, b]` are the
diagrams `D u`, and let the points `q u c` be its crossings, each moving continuously.  Then an
isotopy of the plane carries the curves of `D a`, reparametrised, to those of `D b`, the
overcrossings to the overcrossings and every `q a c` to `q b c`. -/
theorem exists_trackedIsotopy_of_family
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {a b : ℝ} (hab : a ≤ b)
    (D : ℝ → PlaneDiagram n) (hD : ∀ u ∈ Icc a b, (D u).IsProjectionOf (F u)) {ι : Type*}
    [Finite ι] (q : ℝ → ι → EuclideanSpace ℝ (Fin 2))
    (hq : ∀ c, ContinuousOn (fun u => q u c) (Icc a b))
    (hinj : ∀ u ∈ Icc a b, Injective (q u))
    (hcov : ∀ u ∈ Icc a b, ∀ i j s t, D u i s = D u j t → ¬ SameParam i j s t →
      D u i s ∈ range (q u))
    (hmeet : ∀ u ∈ Icc a b, ∀ c, ∃ i j s t, D u i s = D u j t ∧ ¬ SameParam i j s t ∧
      q u c = D u i s) :
    ∃ φ : Fin n → ℝ → ℝ, (∀ i, IsCircleReparam (φ i)) ∧
      Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Sum.elim (fun x : Fin n × ℝ => D a x.1 (φ x.1 x.2)) (q a))
        (Sum.elim (fun x : Fin n × ℝ => D b x.1 x.2) (q b)) ∧
      ∀ i t, (D b).IsOver i t ↔ (D a).IsOver i (φ i t) := by
  let R : ℝ → ℝ → Prop := fun u v => ∃ φ : Fin n → ℝ → ℝ, (∀ i, IsCircleReparam (φ i)) ∧
    Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Sum.elim (fun x : Fin n × ℝ => D u x.1 (φ x.1 x.2)) (q u))
      (Sum.elim (fun x : Fin n × ℝ => D v x.1 x.2) (q v)) ∧
    ∀ i t, (D v).IsOver i t ↔ (D u).IsOver i (φ i t)
  have hsymm : ∀ u v, R u v → R v u := by
    rintro u v ⟨φ, hφ, hiso, hov⟩
    refine ⟨fun i => invFun (φ i), fun i => (hφ i).invFun, ?_, fun i t => ?_⟩
    · have h := hiso.symm.comp_right
        (Sum.map (fun x : Fin n × ℝ => (x.1, invFun (φ x.1) x.2)) id)
      convert h using 1 <;> funext x <;> rcases x with ⟨i, t⟩ | c <;>
        simp [(hφ _).apply_invFun]
    · rw [hov, (hφ i).apply_invFun]
  have htrans : ∀ u v w, R u v → R v w → R u w := by
    rintro u v w ⟨φ, hφ, h1, hov⟩ ⟨φ', hφ', h2, hov'⟩
    refine ⟨fun i => φ i ∘ φ' i, fun i => (hφ i).comp (hφ' i), ?_, fun i t => (hov' i t).trans
      (hov i _)⟩
    have h := h1.comp_right (Sum.map (fun x : Fin n × ℝ => (x.1, φ' x.1 x.2)) id)
    have h' : Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Sum.elim (fun x : Fin n × ℝ => D u x.1 (φ x.1 (φ' x.1 x.2))) (q u))
        (Sum.elim (fun x : Fin n × ℝ => D v x.1 (φ' x.1 x.2)) (q v)) := by
      convert h using 1 <;> funext x <;> rcases x with ⟨i, t⟩ | c <;> rfl
    exact h'.trans h2
  refine isPreconnected_Icc.induction₂ R (fun u₀ hu₀ => ?_) (fun u v w _ _ _ => htrans u v w)
    (fun u v _ _ => hsymm u v) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  filter_upwards [eventually_exists_isotopy_of_family F hF D hD hu₀] with u hu
  obtain ⟨γ, φ, hγ, hγ0, hγ1, hγI, hrep, hφ0, hφc, hconst, hiso, hov⟩ := hu
  refine hsymm u u₀ ⟨φ 1, hrep 1, ?_, hov⟩
  obtain ⟨-, -, ψ, hψ, hψ0, hψ1⟩ := hiso.symm
  refine Knot.SmoothAmbientIsotopic.of_family ψ hψ hψ0 (funext ?_)
  rintro (x | c)
  · exact congrFun hψ1 x
  obtain ⟨i, j, s, t, hst, hne, hc⟩ := hmeet u₀ hu₀ c
  have key : q u c = D u i (φ 1 i s) := by
    have h := eq_of_continuous_selection (q := fun v => q (γ v))
      (g := fun v => D (γ v) i (φ v i s)) zero_le_one
      (fun c => (hq c).comp hγ.continuousOn fun v _ => hγI v)
      (Continuous.continuousOn (by
        refine Continuous.congr (f := fun v => vertProj (F (γ v) i (φ v i s))) ?_
          fun v => ((hD _ (hγI v)).1 i _).symm
        exact contDiff_vertProj.continuous.comp
          ((hF i).continuous.comp (hγ.prodMk (hφc i s)))))
      (fun v _ => hinj _ (hγI v))
      (fun v _ => hcov _ (hγI v) i j _ _ ((hconst v i j s t).2 hst)
        fun h => hne ((sameParam_reparam_iff (hrep v)).1 h))
      (c₀ := c) (by simp only [hγ0, hφ0]; exact hc)
    simpa only [hγ1] using h
  show ψ 1 (q u c) = q u₀ c
  rw [key, hc]
  exact congrFun hψ1 (i, s)

end Diagram
