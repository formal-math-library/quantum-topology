/-
A one-manifold whose ends are finitely many half lines has an even number of ends.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.EndsCompactification
import Canon.Lemmas.FloerAnalysis.HAT.OneManifoldParity

/-!
# The number of ends of a one-manifold

The moduli spaces of triangles of index one, and those of index zero in a family with one
parameter, are one-manifolds without boundary whose ends are half lines: broken configurations,
degenerations of the rectangle and, for a parameter that is constant beyond an interval, the
moduli spaces of the two extreme structures.  So each identity of counts modulo two is the
statement that such a system of half lines has evenly many members.

## Main results

* `FloerAnalysis.GLUB.IsEndSystem.natCast_card_eq_zero`: the number of ends is zero modulo
  two.
* `FloerAnalysis.GLUB.IsEndSystem.natCast_card_add_eq_zero`: the same with the ends in two classes.
* `FloerAnalysis.natCast_card_eq_zero_of_lengths`: the same from neck lengths on disjoint open sets
  and a statement of compactness for sequences.
-/

open Set Filter Topology
open scoped Manifold

noncomputable section

universe u v

namespace FloerAnalysis

variable {M : Type u} [TopologicalSpace M]

/-- A line chart, read with values in the interior of the half line through the exponential. -/
theorem exists_chart_halfLine_pos {p : M}
    (h : ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 1), p ∈ Φ.source ∧ (Φ p).1 0 ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := h
  let g : ℝ → EuclideanHalfSpace 1 := fun t => Manifold.halfLineMk (Real.exp t)
  have hc : ∀ t, Manifold.halfLineCoord (g t) = Real.exp t := fun t =>
    Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos t).le
  have hgc : Continuous g := Manifold.continuous_halfLineMk.comp Real.continuous_exp
  have hgi : Function.Injective g := fun s t hst =>
    Real.exp_injective (by rw [← hc, ← hc, hst])
  have hgo : IsOpenMap g := by
    intro V hV
    have heq : g '' V = Manifold.halfLineCoord ⁻¹' (Real.exp '' V) := by
      ext r
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, (hc t).symm⟩
      · rintro ⟨t, ht, hr⟩
        exact ⟨t, ht, Manifold.halfLine_ext ((hc t).trans hr)⟩
    rw [heq]
    exact (GLUB.isOpen_image_of_injOn_real hV Real.continuous_exp.continuousOn
      Real.exp_injective.injOn).preimage Manifold.continuous_halfLineCoord
  refine ⟨Φ.trans ((IsOpenEmbedding.of_continuous_injective_isOpenMap hgc hgi
    hgo).toOpenPartialHomeomorph g), ⟨hΦ, by simp⟩, ?_⟩
  show Manifold.halfLineCoord (g (Φ p)) ≠ 0
  rw [hc]
  exact (Real.exp_pos _).ne'

/-- The boundary points of a compact topological one-manifold are evenly many. -/
theorem natCast_ncard_boundary_eq_zero {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (hP : TopManifold.IsTopologicalManifold 1 P) :
    ((TopManifold.boundary 1 P).ncard : ZMod 2) = 0 := by
  obtain ⟨-, hT2, hch⟩ := hP
  have := hT2
  have hex : ∀ x : P, ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace 1), x ∈ Φ.source := by
    intro x
    rcases hch x with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, -⟩
    · obtain ⟨Ψ, hΨ, -⟩ := exists_chart_halfLine_pos (p := x)
        ⟨Φ.transHomeomorph ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
          (Homeomorph.funUnique (Fin 1) ℝ)), hΦ⟩
      exact ⟨Ψ, hΨ⟩
    · exact ⟨Φ, hΦ⟩
  choose Φ hΦ using hex
  let : ChartedSpace (EuclideanHalfSpace 1) P :=
    { atlas := range Φ
      chartAt := Φ
      mem_chart_source := hΦ
      chart_mem_atlas := fun x => mem_range_self x }
  rw [TopManifold.boundary_eq_modelBoundary]
  exact ZMod.natCast_eq_zero_iff_even.2 (OneManifold.even_ncard_boundary P)

/-- **Parity from neck lengths.**  In a Hausdorff one-manifold let disjoint open sets carry
continuous injective lengths onto a half line, such that no sequence of growing length converges
and every sequence has a convergent subsequence or one of growing length in some of the sets.
Then the sets are evenly many. -/
theorem natCast_card_eq_zero_of_lengths {ι : Type v} [Finite ι] [T2Space M]
    [SecondCountableTopology M] (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
    {U : ι → Set M} {L : ι → M → ℝ} {T₀ : ℝ} (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hc : ∀ i, ContinuousOn (L i) (U i))
    (hi : ∀ i, InjOn (L i) (U i)) (himg : ∀ i, L i '' U i = Ioi T₀)
    (hleave : ∀ i (x : ℕ → M) (p : M), (∀ n, x n ∈ U i) →
      Tendsto (fun n => L i (x n)) atTop atTop → ¬ Tendsto x atTop (𝓝 p))
    (hseq : ∀ x : ℕ → M, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 p)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ n, x (k n) ∈ U i) ∧
        Tendsto (fun n => L i (x (k n))) atTop atTop) :
    (Nat.card ι : ZMod 2) = 0 := by
  obtain ⟨P, _, j, b, hP, hPm, -, -, hb, hbr, -⟩ :=
    GLUB.exists_compactification_of_lengths hM hU hd hc hi himg hleave hseq
  have := hP
  rw [← Nat.card_range_of_injective hb, hbr, Nat.card_coe_set_eq]
  exact natCast_ncard_boundary_eq_zero hPm

end FloerAnalysis

namespace FloerAnalysis.GLUB.IsEndSystem

variable {M : Type u} [TopologicalSpace M] {ι : Type v} {e : ι → ℝ → M}

open EndsExtension in
/-- **Parity of the ends.**  A Hausdorff one-manifold without boundary with a finite system of
ends has an even number of them. -/
theorem natCast_card_eq_zero (h : IsEndSystem e)
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) [Finite ι] [T2Space M] :
    (Nat.card ι : ZMod 2) = 0 := by
  have := h.compactSpace
  have := h.t2Space hM
  have hex : ∀ x : EndsExtension e,
      ∃ Φ : OpenPartialHomeomorph (EndsExtension e) (EuclideanHalfSpace 1),
        x ∈ Φ.source ∧ ((Φ x).1 0 = 0 ↔ x ∈ range (tip (e := e))) := by
    intro x
    rcases point_or_tip x with ⟨p, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨Φ, hΦ, hne⟩ := exists_chart_halfLine_pos (hM p)
      have : Nonempty M := ⟨p⟩
      refine ⟨((isOpenEmbedding_point (e := e)).toOpenPartialHomeomorph point).symm.trans Φ,
        ⟨⟨p, by simp⟩, ?_⟩, iff_of_false ?_ ?_⟩
      · simpa [isOpenEmbedding_point.toOpenPartialHomeomorph_left_inv] using hΦ
      · simpa [isOpenEmbedding_point.toOpenPartialHomeomorph_left_inv] using hne
      · rintro ⟨j, hj⟩
        exact point_ne_tip p j hj.symm
    · obtain ⟨Φ, hΦ, h0⟩ := h.exists_halfLine_chart hM i
      exact ⟨Φ, hΦ, iff_of_true h0 (mem_range_self i)⟩
  choose Φ hΦ hΦ0 using hex
  let : ChartedSpace (EuclideanHalfSpace 1) (EndsExtension e) :=
    { atlas := range Φ
      chartAt := Φ
      mem_chart_source := hΦ
      chart_mem_atlas := fun x => mem_range_self x }
  have hb : (𝓡∂ 1).boundary (EndsExtension e) = range (tip (e := e)) := by
    ext x
    exact OneManifold.isBoundaryPoint_iff_coord.trans (hΦ0 x)
  exact (OneManifold.natCast_card_eq_zero_of_boundary_equiv
    ((Equiv.setCongr hb).trans (Equiv.ofInjective _ tip_injective).symm)).2

/-- Parity of the ends sorted into two classes: the two numbers agree modulo two. -/
theorem natCast_card_add_eq_zero {κ₁ κ₂ : Type v} [Finite κ₁] [Finite κ₂]
    {e : κ₁ ⊕ κ₂ → ℝ → M} (h : IsEndSystem e)
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) [T2Space M] :
    (Nat.card κ₁ : ZMod 2) + Nat.card κ₂ = 0 := by
  rw [← Nat.cast_add, ← Nat.card_sum]
  exact h.natCast_card_eq_zero hM

end FloerAnalysis.GLUB.IsEndSystem
