/-
Signed broken pairs balance at the oriented ends of a one-manifold.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.MapCounts
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds

/-!
# Balanced signed pairs

Let the points of a class of index one form an oriented one-manifold whose ends are the broken
pairs over the class: a disc followed by a point of index zero, or a point of index zero followed
by a disc.  If the half line of a pair of the first kind runs in the direction of the product of
the two signs and that of a pair of the second kind against it, then the signed pairs of the two
kinds have the same sum, which is the identity of Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, p.52, with signs.  Over a class of another
index there are no pairs.

## Main results

* `FloerAnalysis.DiscLevels.finsum_pairs_eq_of_isEndSystem`: balance over a class of index one.
* `FloerAnalysis.DiscLevels.finsum_pairs_eq_of_index_ne`: balance over the other classes.
-/

open scoped Manifold ContDiff
open Set Filter HeegaardFloer FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.DiscLevels

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {T : Type*}
  {J J' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {N : ∀ x y : Gen α β, Cls α β x y → Set T}
  {x v : Gen α β} {χ : Cls α β x v}
  (wA : ∀ a b, Disc α β J a b → ℤ) (wB : ∀ a b, Disc α β J' a b → ℤ)
  (wN : ∀ a b, Point N a b → ℤ)

/-- **Signed pairs balance at oriented ends.**  Let a one-manifold with an orienting family have a
system of ends indexed by the pairs over `χ`, each half line running far out in the direction of
the product of the signs for a disc followed by a point and against it for a point followed by a
disc.  Then the two signed sums are equal. -/
theorem finsum_pairs_eq_of_isEndSystem {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
    {C : Set (Set M × (M → ℝ))} (hC : GLUB.IsOrientingFamily C) {ι : Type*} [Finite ι]
    {e : ι → ℝ → M} (he : GLUB.IsEndSystem e)
    (E : ι ≃ {t : Σ y, Disc α β J x y × Point N y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ⊕
      {t : Σ y, Point N x y × Disc α β J' y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ})
    (hA : ∀ a b t, wA a b t = 1 ∨ wA a b t = -1 ∨ wA a b t = 0)
    (hB : ∀ a b t, wB a b t = 1 ∨ wB a b t = -1 ∨ wB a b t = 0)
    (hN : ∀ a b t, wN a b t = 1 ∨ wN a b t = -1)
    (hend : ∀ i, ∀ᶠ r in atTop, GLUB.IsDirectedAt C (e i)
      (Sum.elim (fun t => wA x t.1.1 t.1.2.1 * wN t.1.1 v t.1.2.2)
        (fun t => -(wN x t.1.1 t.1.2.1 * wB t.1.1 v t.1.2.2)) (E i)) r) :
    ∑ᶠ t : {t : Σ y, Disc α β J x y × Point N y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        wA x t.1.1 t.1.2.1 * wN t.1.1 v t.1.2.2 =
      ∑ᶠ t : {t : Σ y, Point N x y × Disc α β J' y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        wN x t.1.1 t.1.2.1 * wB t.1.1 v t.1.2.2 := by
  classical
  have hsum := he.sum_sign_eq_zero hM hC (fun i => ?_) hend
  · have := Finite.of_equiv _ E
    have := Finite.sum_left (α := {t : Σ y, Disc α β J x y × Point N y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ})
      {t : Σ y, Point N x y × Disc α β J' y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ}
    have := Finite.sum_right {t : Σ y, Disc α β J x y × Point N y v //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ}
      (β := {t : Σ y, Point N x y × Disc α β J' y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ})
    have := Fintype.ofFinite {t : Σ y, Disc α β J x y × Point N y v //
      juxtapose t.2.1.1.1 t.2.2.1.1 = χ}
    have := Fintype.ofFinite {t : Σ y, Point N x y × Disc α β J' y v //
      juxtapose t.2.1.1.1 t.2.2.1.1 = χ}
    rw [finsum_comp_equiv E (f := Sum.elim _ _), finsum_eq_sum_of_fintype,
      Fintype.sum_sum_type] at hsum
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib] at hsum
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hsum)
  · -- a half line with a direction has a direction other than zero
    obtain ⟨r, hr⟩ := (hend i).exists
    obtain ⟨c, hc, hrc⟩ := hC.exists_mem (e i r)
    obtain ⟨δ, hδ, hm⟩ := hr c hc hrc
    have hlt := hm (show r - δ / 2 ∈ Ioo (r - δ) (r + δ) from ⟨by linarith, by linarith⟩)
      (show r ∈ Ioo (r - δ) (r + δ) from ⟨by linarith, by linarith⟩) (by linarith)
    rcases hi : E i with t | t <;> rw [hi] at hlt
    · rcases hA _ _ t.1.2.1 with h | h | h <;> rcases hN _ _ t.1.2.2 with h' | h' <;>
        simp [h, h'] at hlt ⊢
    · rcases hN _ _ t.1.2.1 with h | h <;> rcases hB _ _ t.1.2.2 with h' | h' | h' <;>
        simp [h, h'] at hlt ⊢

/-- Over a class whose index is not one there are no pairs, so both signed sums vanish. -/
theorem finsum_pairs_eq_of_index_ne (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    (hχ : ¬ IsMaslovIndex (range ∘ α) (range ∘ β) χ 1) :
    ∑ᶠ t : {t : Σ y, Disc α β J x y × Point N y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        wA x t.1.1 t.1.2.1 * wN t.1.1 v t.1.2.2 =
      ∑ᶠ t : {t : Σ y, Point N x y × Disc α β J' y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        wN x t.1.1 t.1.2.1 * wB t.1.1 v t.1.2.2 := by
  have : IsEmpty {t : Σ y, Disc α β J x y × Point N y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
    ⟨fun t => hχ (t.2 ▸ (isMaslovIndex_juxtapose hα hβ hαβ x.2 t.1.1.2 v.2 t.1.2.1.1.2
      t.1.2.2.1.2 1).2 rfl)⟩
  have : IsEmpty {t : Σ y, Point N x y × Disc α β J' y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
    ⟨fun t => hχ (t.2 ▸ (isMaslovIndex_juxtapose hα hβ hαβ x.2 t.1.1.2 v.2 t.1.2.1.1.2
      t.1.2.2.1.2 1).2 rfl)⟩
  rw [finsum_of_isEmpty, finsum_of_isEmpty]

end FloerAnalysis.DiscLevels
