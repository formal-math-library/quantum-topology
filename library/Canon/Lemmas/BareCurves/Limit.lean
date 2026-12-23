/-
Taut maps of real branched covers of the sphere have a limit.
-/
import Canon.Lemmas.BareCurves.CoverDegeneration
import Canon.Lemmas.BareCurves.Scales
import Canon.Lemmas.BareCurves.TautLimit

/-!
# Limits of taut maps of real covers

Bounded taut maps of bounded mass on real branched covers of the sphere with a bounded number of
sheets and of branch values have a limit: the covers have one in the scales of their branch values,
which is a degeneration of the surfaces when the branch values resolve the measures.

## Main results

* `BareCurves.exists_isLimit`
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

namespace BareCurves

/-- **Taut maps of real branched covers have a limit.** -/
theorem exists_isLimit {α : Type*} {l : Ultrafilter α} {D : α → Type} [∀ a, TopologicalSpace (D a)]
    [∀ a, ChartedSpace ℂ (D a)] [∀ a, RiemannSurface (D a)] [∀ a, CompactSpace (D a)]
    [∀ a, Nonempty (D a)] {τ : ∀ a, D a → D a} (hτ : ∀ a, IsRealStructure (τ a)) {f : ∀ a, D a → ℂ}
    {P : ∀ a, Finset (D a)} {Z : α → Finset ℂ} {d N : ℕ}
    (hf : ∀ a, IsBranchedCover (f a) (P a) (Z a) d) (hN : ∀ a, (Z a).card ≤ N)
    (hP : ∀ a x, τ a x ∈ P a ↔ x ∈ P a) (hfτ : ∀ a, ∀ x ∉ P a, f a (τ a x) = conj (f a x))
    (hZ : ∀ a, ∀ z ∈ Z a, conj z ∈ Z a) [∀ a, MeasurableSpace (D a)] [∀ a, BorelSpace (D a)]
    {μ : ∀ a, Measure (D a)} [∀ a, IsFiniteMeasure (μ a)] [∀ a, NullSingletonClass (μ a)] {A : ℝ}
    (hμ : ∀ a, (μ a).real univ ≤ A) {V : Type*} [NormedAddCommGroup V] [ProperSpace V] {ħ : ℕ → ℝ}
    {η : ℕ → ℝ → ℝ} {C : ℝ} (hη : ∀ m δ, 0 < δ → 0 < η m δ) {g : ∀ a, D a → V}
    (hg : ∀ a, IsTaut ħ η C (μ a) (g a)) (hgτ : ∀ a x, g a (τ a x) = g a x) {B : ℝ}
    (hB : ∀ a x, ‖g a x‖ ≤ B)
    (hr : ∀ a, IsResolved (ħ (2 * d)) (Z a) ((μ a).map (f a))) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
      (_ : CompactSpace Y) (σ : Y → Y) (Q : Finset Y) (h : Y → V) (ψ : ∀ a, Y → D a),
      IsLimit (l : Filter α) τ g σ Q h ψ := by
  -- two more branch values do no harm
  have hf' (a) : IsBranchedCover (f a) (P a) (Z a ∪ {0, 1}) d :=
    { mdifferentiableAt := (hf a).mdifferentiableAt
      order_neg := (hf a).order_neg
      exists_mem := (hf a).exists_mem
      isLocalDiffeomorphAt := fun x hx h => (hf a).isLocalDiffeomorphAt x hx fun h' =>
        h (Finset.mem_union_left _ h')
      encard_eq := fun w hw => (hf a).encard_eq w fun h => hw (Finset.mem_union_left _ h) }
  have hr' (a) : IsResolved (ħ (2 * d)) (Z a ∪ {0, 1}) ((μ a).map (f a)) := fun c r R h =>
    hr a c r R fun z hz => h z (Finset.mem_union_left _ hz)
  have hZ' (a) : ∀ z ∈ Z a ∪ {0, 1}, conj z ∈ Z a ∪ {0, 1} := fun z hz => by
    obtain hz | hz := Finset.mem_union.1 hz
    · exact Finset.mem_union_left _ (hZ a z hz)
    · refine Finset.mem_union_right _ ?_
      obtain rfl | hz := Finset.mem_insert.1 hz
      · simp
      · simp [Finset.mem_singleton.1 hz]
  obtain ⟨m, s, c, r, E, hs⟩ := exists_isScaling l (Z := fun a => Z a ∪ {0, 1}) (N := N + 2)
    (fun a => (Finset.card_union_le _ _).trans (add_le_add (hN a) Finset.card_le_two))
    (fun a => (Finset.card_pair zero_ne_one).ge.trans (Finset.card_le_card
      Finset.subset_union_right)) hZ'
  obtain ⟨Y, tY, cY, rY, kY, σ, Q, t, φ, ψ, H⟩ := exists_isCoverLimit hs hτ hf' hP hfτ
  have hd : 2 ≤ 2 * d := by
    obtain ⟨a⟩ := nonempty_of_neBot (l : Filter α)
    linarith [(hf a).pos]
  have H' := H.isDegeneration hs hf' hr'
  obtain ⟨h, hh⟩ := H'.exists_isLimit hd hη hμ hg hgτ hB
  exact ⟨Y, tY, cY, rY, kY, σ, Q, h, ψ, hh⟩

end BareCurves
