/-
Spanning the bundle components of normal fibred submanifolds.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Upper.TracesOfSquares

/-!
# Normal bundle components are spanned through their squares

Once every bundle component of a normal fibred submanifold consists of blocks in which the normal
squares inside it are whole lines over proper arcs that avoid the ends of the arcs of the gluing,
each such component is spanned through its squares, and so is a whole manifold that is a bundle.

## Main results

* `SkeinStructure.Guts.exists_spans_component`
* `SkeinStructure.Guts.exists_spans_univ`
* `SkeinStructure.Guts.nonempty_blocks_component`
-/

open Set Topology Metric Manifold3 AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X} {m : ℕ} {D : DiscSystem A m}
  (hblocks : ∀ {C : Set X}, D.IsNormalFibred C → ∀ {l : ℕ} {q : Fin l → C(I × I, X)},
    IsBandFamily A (fun i : Fin 0 => i.elim0) q → (∀ j, IsNormalSquare D (q j)) →
    (∀ j, range (q j) ⊆ interior C) →
    (∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (A ∩ parabolic A) (q j (e, 0)) (q j (e, 1))) →
    ∀ x ∈ intervalBundlePart A C, ∃ b k, ∃ B : Blocks A (connectedComponentIn C x) b k,
      ∀ r, ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)),
        (∀ i, IsProperArc (γ i)) ∧
        Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
        (∀ i t, t = 0 ∨ t = 1 → ∀ j, B.owner j = r → γ i t ≠ B.arc j 0 ∧ γ i t ≠ B.arc j 1) ∧
        B.block r ⁻¹' (⋃ j, range (q j)) = (⋃ i, range (γ i)) ×ˢ univ)

omit [T2Space X] in
/-- Lines over proper arcs that avoid the ends of the gluing arcs miss the lines over these. -/
theorem Blocks.notMem_line_of_arcs {W K : Set X} {b k : ℕ} (B : Blocks A W b k)
    (harcs : ∀ r, ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)),
      (∀ i, IsProperArc (γ i)) ∧
      (∀ i t, t = 0 ∨ t = 1 → ∀ j, B.owner j = r → γ i t ≠ B.arc j 0 ∧ γ i t ≠ B.arc j 1) ∧
      B.block r ⁻¹' K = (⋃ i, range (γ i)) ×ˢ univ)
    (j : Fin k × Bool) (t : I) (ht : t = 0 ∨ t = 1) :
    B.block (B.owner j) (B.arc j t, 0) ∉ K := by
  intro hmem
  obtain ⟨n, γ, hγ, hne, hpre⟩ := harcs (B.owner j)
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 (hpre.subset (show (B.arc j t, (0 : I)) ∈ _ from hmem)).1
  have hu' : u = 0 ∨ u = 1 := ((hγ i).norm_eq_one_iff u).1 (hu ▸ B.norm_arc j t)
  rcases ht with rfl | rfl
  exacts [(hne i u hu' j rfl).1 hu, (hne i u hu' j rfl).2 hu]

include hblocks

/-- **Spanning a component.** -/
theorem exists_spans_component (hX : IsPared A) {C : Set X} (hC : D.IsNormalFibred C) {l : ℕ}
    {q : Fin l → C(I × I, X)} (H : IsBandFamily A (fun i : Fin 0 => i.elim0) q)
    (hn : ∀ j, IsNormalSquare D (q j))
    (hqA : ∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (A ∩ parabolic A) (q j (e, 0)) (q j (e, 1)))
    (hqC : ∀ j, range (q j) ⊆ interior C) (hsep : IsPreconnected (⋃ j, range (q j))ᶜ)
    {x : X} (hx : x ∈ intervalBundlePart A C)
    (hne : connectedComponentIn C x ≠ univ ∨ (l : ℤ) ≠ 1 - eulerCharacteristic X)
    (hpar : eulerCharacteristic ↥(connectedComponentIn C x) < 0 →
      (connectedComponentIn C x ∩ parabolic A).Nonempty) :
    ∃ 𝓔, Spans A (connectedComponentIn C x) 𝓔 ∧
      (∀ j, range (q j) ⊆ connectedComponentIn C x → range (q j) ∈ 𝓔) ∧
      (𝓔.card : ℤ) = -eulerCharacteristic ↥(connectedComponentIn C x) := by
  obtain ⟨b, k, B, hB⟩ := hblocks hC H hn hqC hqA x hx
  exact exists_spans_of_traces hX hC.isFibred hx.1 B H hqC
    (B.notMem_line_of_arcs fun r => let ⟨n, γ, h₁, _, h₃, h₄⟩ := hB r; ⟨n, γ, h₁, h₃, h₄⟩)
    (fun r => let ⟨n, γ, h₁, h₂, _, h₄⟩ := hB r; ⟨n, γ, h₁, h₂, h₄⟩) hsep hne hpar

/-- **Spanning the whole manifold.** -/
theorem exists_spans_univ (hX : IsPared A) (hu : D.IsNormalFibred (univ : Set X)) {l : ℕ}
    {q : Fin l → C(I × I, X)} (H : IsBandFamily A (fun i : Fin 0 => i.elim0) q)
    (hn : ∀ j, IsNormalSquare D (q j))
    (hqA : ∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (A ∩ parabolic A) (q j (e, 0)) (q j (e, 1)))
    (hsep : IsPreconnected (⋃ j, range (q j))ᶜ) (hW : IsIntervalBundlePiece A (univ : Set X))
    (hl : (l : ℤ) = 1 - eulerCharacteristic X) :
    ∃ 𝓔 : Finset (Set X), Spans A univ 𝓔 ∧ (∀ j, range (q j) ∈ 𝓔) ∧ 𝓔.card = l := by
  have := hX.connectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hcu : connectedComponentIn (univ : Set X) x = univ := by
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  have hx : x ∈ intervalBundlePart A (univ : Set X) := ⟨mem_univ _, by rwa [hcu]⟩
  have h := hblocks hu H hn (fun j => by simp) hqA x hx
  rw [hcu] at h
  obtain ⟨b, k, B, hB⟩ := h
  exact exists_spans_univ_of_traces hX B H
    (B.notMem_line_of_arcs fun r => let ⟨n, γ, h₁, _, h₃, h₄⟩ := hB r; ⟨n, γ, h₁, h₃, h₄⟩)
    (fun r => let ⟨n, γ, h₁, h₂, _, h₄⟩ := hB r; ⟨n, γ, h₁, h₂, h₄⟩) hsep hl

/-- A bundle component of a normal fibred submanifold consists of blocks. -/
theorem nonempty_blocks_component {C : Set X} (hC : D.IsNormalFibred C) {x : X}
    (hx : x ∈ intervalBundlePart A C) :
    ∃ b k, Nonempty (Blocks A (connectedComponentIn C x) b k) := by
  obtain ⟨b, k, B, -⟩ := hblocks hC (l := 0) (q := fun j => j.elim0)
    ⟨fun i => i.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim Fin.elim0 Fin.elim0⟩
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) x hx
  exact ⟨b, k, ⟨B⟩⟩

end SkeinStructure.Guts

end
