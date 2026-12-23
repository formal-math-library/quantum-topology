/-
The largest eigenvalue of a finite connected bipartite graph.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.PerronFrobenius
import Canon.PlanarAlgebra.GraphPlanarAlgebra

/-!
# Perron–Frobenius pairs and the largest eigenvalue

`BipartiteMultigraph.IsPerronFrobenius` singles out the eigenvalue through the positivity of its
eigenvector. For a finite connected graph with an edge this is the same as singling out the largest
eigenvalue of the adjacency matrix: its eigenvectors are the multiples of one positive vector.

## Main results

* `Checks.PerronFrobeniusPair.eq_smul_of_largest`: an eigenvector of the largest eigenvalue is a
  multiple of the positive eigenvector.
* `Checks.PerronFrobeniusPair.isPerronFrobenius_or_neg_iff`: up to sign, Perron–Frobenius pairs are
  the eigenpairs of the largest eigenvalue.
-/

open Matrix

namespace Checks.PerronFrobeniusPair

variable {V : Type*} {G : BipartiteMultigraph V}

/-- The adjacency matrix has entries `≥ 0`. -/
theorem adj_nonneg (i j : V) : 0 ≤ Matrix.of (fun v w => (G.adj v w : ℝ)) i j :=
  Nat.cast_nonneg _

/-- In a connected graph any two vertices are joined through positive entries of the adjacency
matrix. -/
theorem reaches (hconn : G.simpleGraph.Connected) (i j : V) :
    Relation.ReflTransGen (fun a b => 0 < Matrix.of (fun v w => (G.adj v w : ℝ)) a b) i j := by
  refine Relation.ReflTransGen.mono (fun a b h => ?_) i j
    ((G.simpleGraph.reachable_iff_reflTransGen i j).mp (hconn.preconnected i j))
  have h' : G.adj a b ≠ 0 := h
  simpa using Nat.pos_of_ne_zero h'

variable [Fintype V]

/-- An eigenvector of the eigenvalue of a positive eigenvector is a multiple of that positive
eigenvector: the eigenvalue is simple. -/
theorem eq_smul_of_largest (hconn : G.simpleGraph.Connected) {δ : ℝ} {d lam : V → ℝ}
    (h : G.IsPerronFrobenius δ d) (hlam : ∀ v, ∑ w, (G.adj v w : ℝ) * lam w = δ * lam v) :
    ∃ c : ℝ, lam = c • d := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨-, hd, he⟩ := h
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ (fun i => lam i / d i)
    Finset.univ_nonempty
  refine ⟨lam i₁ / d i₁, funext fun j => sub_eq_zero.1 ?_⟩
  refine PlanarEmbedding.eigenvector_apply_eq_zero_of_connected adj_nonneg (reaches hconn)
    (μ := δ) (w := lam - (lam i₁ / d i₁) • d) (fun i => ?_) ?_ (i := i₁) ?_ j
  · have h1 := (le_div_iff₀ (hd i)).1 (hi₁ i (Finset.mem_univ i))
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · have h1 : Matrix.of (fun v w => (G.adj v w : ℝ)) *ᵥ lam = δ • lam := funext hlam
    have h2 : Matrix.of (fun v w => (G.adj v w : ℝ)) *ᵥ d = δ • d := funext he
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h1, h2, smul_sub, smul_comm]
  · simp [div_mul_cancel₀ _ (hd i₁).ne']

/-- For a finite connected graph with an edge the positivity of the eigenvector characterises the
largest eigenvalue: a non-zero vector is, up to its sign, the vector of a Perron–Frobenius pair
exactly when it is an eigenvector and no eigenvalue of the adjacency matrix is larger than its
own. -/
theorem isPerronFrobenius_or_neg_iff (hconn : G.simpleGraph.Connected)
    (hedge : ∃ v w, G.adj v w ≠ 0) {δ : ℝ} {lam : V → ℝ} (hlam : lam ≠ 0) :
    (G.IsPerronFrobenius δ lam ∨ G.IsPerronFrobenius δ (-lam)) ↔
      (∀ v, ∑ w, (G.adj v w : ℝ) * lam w = δ * lam v) ∧
        ∀ (μ : ℝ) (f : V → ℝ), f ≠ 0 → (∀ v, ∑ w, (G.adj v w : ℝ) * f w = μ * f v) → μ ≤ δ := by
  have : Nonempty V := hconn.nonempty
  have key : ∀ {d : V → ℝ}, G.IsPerronFrobenius δ d → ∀ (μ : ℝ) (f : V → ℝ), f ≠ 0 →
      (∀ v, ∑ w, (G.adj v w : ℝ) * f w = μ * f v) → μ ≤ δ := fun h μ f hf hμ =>
    (le_abs_self μ).trans (PlanarEmbedding.abs_eigenvalue_le_of_pos_eigenvector adj_nonneg h.2.1
      (funext h.2.2) hf (funext hμ))
  constructor
  · rintro (h | h)
    · exact ⟨h.2.2, key h⟩
    · refine ⟨fun v => ?_, key h⟩
      have h1 := h.2.2 v
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_inj] at h1
      exact h1
  · rintro ⟨he, hmax⟩
    obtain ⟨δ₀, d, hd, hd'⟩ :=
      PlanarEmbedding.exists_pos_eigenvector_of_connected (A := Matrix.of
        (fun v w => (G.adj v w : ℝ))) adj_nonneg (reaches hconn)
    have hδ : δ = δ₀ := by
      refine le_antisymm ((le_abs_self δ).trans
        (PlanarEmbedding.abs_eigenvalue_le_of_pos_eigenvector adj_nonneg hd hd' hlam
          (funext he))) (hmax δ₀ d (fun h0 => ?_) fun v => congrFun hd' v)
      obtain ⟨v⟩ := ‹Nonempty V›
      exact (hd v).ne' (congrFun h0 v)
    subst hδ
    obtain ⟨v, w, hvw⟩ := hedge
    have hpos : 0 < δ := by
      have h1 : 0 < δ * d v := by
        have h2 := congrFun hd' v
        rw [Pi.smul_apply, smul_eq_mul] at h2
        rw [← h2]
        refine Finset.sum_pos' (fun k _ => mul_nonneg (adj_nonneg v k) (hd k).le)
          ⟨w, Finset.mem_univ w, mul_pos ?_ (hd w)⟩
        simpa using Nat.pos_of_ne_zero hvw
      exact pos_of_mul_pos_left h1 (hd v).le
    have hpf : G.IsPerronFrobenius δ d := ⟨hpos, hd, fun u => congrFun hd' u⟩
    obtain ⟨c, rfl⟩ := eq_smul_of_largest hconn hpf he
    have hc : c ≠ 0 := fun h0 => hlam (by rw [h0, zero_smul])
    rcases lt_or_gt_of_ne hc with hc | hc
    · refine Or.inr ⟨hpos, fun u => ?_, fun u => ?_⟩
      · simpa using mul_neg_of_neg_of_pos hc (hd u)
      · have h1 := he u
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_inj]
        exact h1
    · exact Or.inl ⟨hpos, fun u => mul_pos hc (hd u), he⟩

end Checks.PerronFrobeniusPair
