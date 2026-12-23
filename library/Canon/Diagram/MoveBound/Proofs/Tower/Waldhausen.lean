/-
Effective rigidity of Waldhausen from ladders of cuts.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Balls
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic

/-!
# Two bounded maps to one model give a bounded homeomorphism

One hierarchy of the model is pulled back by both maps.  This gives two ladders of cuts over the
same targets; at the bottom both sides are balls of space, which are straightened and coned, and
the map of the balls descends cut by cut.

## Main results

* `LowDimensionalTopology.Tower.HasCutLadder.exists_homeomorph`: two ladders over one target.
* `LowDimensionalTopology.Tower.exists_pieces_of_waldhausen`: the input of the hyperbolic pieces, from
  straightened balls and ladders.
-/

open Set Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The pieces of a map of balls. -/
theorem ball_pieces_le {L n : ℕ} (hn : n ≤ L) (hL : 10 ≤ L) :
    L * (4 * iteratedExp 30 (L + 30) ^ 4 * ((128 * L + 8) ^ 12 * 3 ^ (n * L ^ 2) * L)) ≤
      iteratedExp 60 (L + 30) := by
  set x := L + 30
  have hx : 0 < x := by omega
  have hLx : L ≤ iteratedExp 30 x := le_trans (by omega) (self_le_iteratedExp 30 x)
  have hc : ∀ c, c ≤ 30 → c ≤ iteratedExp 30 x := fun c hc =>
    le_trans (by omega) (self_le_iteratedExp 30 x)
  have up : ∀ {a j : ℕ}, j ≤ 35 → a ≤ iteratedExp j x → a ≤ iteratedExp 35 x := fun h ha =>
    ha.trans (iteratedExp_le_iteratedExp h le_rfl)
  have h₁ : 4 * iteratedExp 30 x ^ 4 ≤ iteratedExp 35 x :=
    up (by omega) (iteratedExp_mul_le (k := 33) hx
      ((hc 4 (by omega)).trans (iteratedExp_le_iteratedExp (by omega) le_rfl))
      (iteratedExp_pow_le hx le_rfl (hc 4 (by omega))))
  have hlin : 128 * L + 8 ≤ iteratedExp 33 x := by
    refine le_trans ?_ ((two_mul_iteratedExp_le 31 hx).trans
      (iteratedExp_le_iteratedExp (show 32 ≤ 33 by omega) le_rfl))
    have h₀ : L * 128 ≤ iteratedExp 31 x := by
      refine le_trans ?_ (iteratedExp_le_iteratedExp (show 8 ≤ 31 by omega) le_rfl)
      have hs : ∀ k, 2 ^ k * x ≤ iteratedExp k x := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          refine le_trans ?_ (two_mul_iteratedExp_le k hx)
          rw [pow_succ', mul_assoc]
          exact Nat.mul_le_mul_left 2 ih
      exact le_trans (by omega) (hs 8)
    omega
  have h₂ : (128 * L + 8) ^ 12 ≤ iteratedExp 36 x :=
    iteratedExp_pow_le hx hlin
      ((hc 12 (by omega)).trans (iteratedExp_le_iteratedExp (by omega) le_rfl))
  have hexp : n * L ^ 2 ≤ iteratedExp 36 x := by
    have h : L ^ 2 ≤ iteratedExp 34 x :=
      (iteratedExp_pow_le hx hLx (hc 2 (by omega))).trans
        (iteratedExp_le_iteratedExp (by omega) le_rfl)
    exact iteratedExp_mul_le hx
      ((hn.trans hLx).trans (iteratedExp_le_iteratedExp (by omega) le_rfl)) h
  have h₃ : 3 ^ (n * L ^ 2) ≤ iteratedExp 39 x :=
    iteratedExp_pow_le hx ((hc 3 (by omega)).trans (iteratedExp_le_iteratedExp (by omega) le_rfl))
      hexp
  have h₄ : (128 * L + 8) ^ 12 * 3 ^ (n * L ^ 2) ≤ iteratedExp 41 x :=
    iteratedExp_mul_le hx (h₂.trans (iteratedExp_le_iteratedExp (by omega) le_rfl)) h₃
  have h₅ : (128 * L + 8) ^ 12 * 3 ^ (n * L ^ 2) * L ≤ iteratedExp 43 x :=
    iteratedExp_mul_le hx h₄ (hLx.trans (iteratedExp_le_iteratedExp (by omega) le_rfl))
  have h₆ : 4 * iteratedExp 30 x ^ 4 * ((128 * L + 8) ^ 12 * 3 ^ (n * L ^ 2) * L) ≤
      iteratedExp 45 x :=
    iteratedExp_mul_le hx (h₁.trans (iteratedExp_le_iteratedExp (by omega) le_rfl)) h₅
  exact (iteratedExp_mul_le hx (hLx.trans (iteratedExp_le_iteratedExp (by omega) le_rfl)) h₆).trans
    (iteratedExp_le_iteratedExp (by omega) le_rfl)

/-- **Two ladders over one target.**  Straightenings with `K` pieces of the balls give a
homeomorphism compatible with the two maps to the target, with the pieces of the maps of the balls
times `L ^ 2` for every cut. -/
theorem HasCutLadder.exists_homeomorph {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L K : ℕ}
    (hK : ∀ C : Set (EuclideanSpace ℝ (Fin 3)), IsPolyhedronWith L C → IsConnected C →
      (interior C).Nonempty →
      Nonempty (frontier C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
        (c : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))),
        HasPieces K h ∧ h '' frontier C = frontier (convexHull ℝ (range c))) :
    ∀ (e : ℕ) (B : ℕ → Set V) (p : ℕ → V → V) (X X' : Set (EuclideanSpace ℝ (Fin 3)))
      (g g' : EuclideanSpace ℝ (Fin 3) → V), IsClosed X → IsClosed X' →
      HasCutLadder L e B p X g → HasCutLadder L e B p X' g' →
      ∃ G, HasPiecesOn (L ^ (2 * e) *
          (L * (4 * K ^ 4 * ((128 * L + 8) ^ 12 * 3 ^ (Module.finrank ℝ V * L ^ 2) * L)))) G X ∧
        ContinuousOn G X ∧ BijOn G X X' ∧ BijOn G (frontier X) (frontier X') ∧
        EqOn (g' ∘ G) g (frontier X) := by
  intro e
  induction e with
  | zero =>
    intro B p X X' g g' _ _ h h'
    simpa using IsBallsOver.exists_homeomorph hK h h'
  | succ e ih =>
    intro B p X X' g g' hX hX' h h'
    obtain ⟨X₁, g₁, q, hcut, hrest⟩ := h
    obtain ⟨X₁', g₁', q', hcut', hrest'⟩ := h'
    obtain ⟨G, hG, hGc, hGb, hGfr, hGg⟩ := ih _ _ X₁ X₁' g₁ g₁' hcut.isPolyhedronWith.isClosed
      hcut'.isPolyhedronWith.isClosed hrest hrest'
    obtain ⟨f, hf, hrest⟩ := hcut.exists_homeomorph hcut' hG hGc hGb hGfr hGg hX hX'
    exact ⟨f, hf.mono (le_of_eq (by ring)), hrest⟩

/-- **Waldhausen rigidity with bounds**, in the form used for hyperbolic pieces.

`halexander`: a polyhedral ball of space is straightened by a bounded homeomorphism of space.
`hladder`: one hierarchy of the model pulled back by both maps gives two ladders of cuts. -/
theorem exists_pieces_of_waldhausen (D : ℕ → Set (EuclideanSpace ℝ (Fin 3)) → Prop)
    (halexander : ∀ (t : ℕ) (C : Set (EuclideanSpace ℝ (Fin 3))), IsPolyhedronWith t C →
      IsConnected C → (interior C).Nonempty →
      Nonempty (frontier C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
        (c : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))),
        HasPieces (iteratedExp 30 (t + 30)) h ∧ h '' frontier C = frontier (convexHull ℝ (range c)))
    (hladder : ∀ (d t N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (n : ℕ) (Y : Set (Fin n → ℝ))
      (S : Finset (Finset (Fin n → ℝ))) (F F' : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ)
      (c : C(P, Y)) (c' : C(H '' P, Y)) (Ψ : P ≃ₜ Y) (Ψ' : H '' P ≃ₜ Y),
      IsPolyhedronWith t P → IsPolyhedronWith t (H '' P) → IsConnected P →
      Manifold3.IsIrreducible P → TopManifold.IsTopologicalManifold 3 P →
      (∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle)) →
      D d P → n ≤ t → S.card ≤ t → (∀ s ∈ S, s.card ≤ 4) →
      Y = ⋃ s ∈ S, convexHull ℝ (s : Set (Fin n → ℝ)) →
      HasPiecesOn N g (frontier P) → EqOn g H (frontier P) →
      HasPiecesOn N F P → (∀ x : P, F x.1 = (c x).1) → c.Homotopic Ψ →
      InjOn F (frontier P) →
      F '' frontier P = Subtype.val '' (Ψ '' (Subtype.val ⁻¹' frontier P)) →
      HasPiecesOn N F' (H '' P) → (∀ x : H '' P, F' x.1 = (c' x).1) → c'.Homotopic Ψ' →
      InjOn F' (frontier (H '' P)) →
      F' '' frontier (H '' P) = Subtype.val '' (Ψ' '' (Subtype.val ⁻¹' frontier (H '' P))) →
      EqOn (F' ∘ g) F (frontier P) →
      let L := iteratedExp ((d + 2) ^ 16) (t + N + 10)
      ∃ (e m : ℕ) (ι : (Fin n → ℝ) → Fin m → ℝ) (B : ℕ → Set (Fin m → ℝ))
        (p : ℕ → (Fin m → ℝ) → Fin m → ℝ), e ≤ L ∧ m ≤ L ∧ Function.Injective ι ∧
        HasCutLadder L e B p P (ι ∘ F) ∧ HasCutLadder L e B p (H '' P) (ι ∘ F'))
    (d t N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (n : ℕ) (Y : Set (Fin n → ℝ))
    (S : Finset (Finset (Fin n → ℝ))) (F F' : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ)
    (c : C(P, Y)) (c' : C(H '' P, Y)) (Ψ : P ≃ₜ Y) (Ψ' : H '' P ≃ₜ Y)
    (hP : IsPolyhedronWith t P) (hP' : IsPolyhedronWith t (H '' P)) (hc : IsConnected P)
    (hirr : Manifold3.IsIrreducible P) (hman : TopManifold.IsTopologicalManifold 3 P)
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    (hD : D d P) (hn : n ≤ t) (hS : S.card ≤ t) (hS4 : ∀ s ∈ S, s.card ≤ 4)
    (hY : Y = ⋃ s ∈ S, convexHull ℝ (s : Set (Fin n → ℝ)))
    (hg : HasPiecesOn N g (frontier P)) (hgH : EqOn g H (frontier P))
    (hF : HasPiecesOn N F P) (hFc : ∀ x : P, F x.1 = (c x).1) (hFΨ : c.Homotopic Ψ)
    (hFi : InjOn F (frontier P))
    (hFb : F '' frontier P = Subtype.val '' (Ψ '' (Subtype.val ⁻¹' frontier P)))
    (hF' : HasPiecesOn N F' (H '' P)) (hF'c : ∀ x : H '' P, F' x.1 = (c' x).1)
    (hF'Ψ : c'.Homotopic Ψ') (hF'i : InjOn F' (frontier (H '' P)))
    (hF'b : F' '' frontier (H '' P) = Subtype.val '' (Ψ' '' (Subtype.val ⁻¹' frontier (H '' P))))
    (hFF' : EqOn (F' ∘ g) F (frontier P)) :
    ∃ f, HasPiecesOn (iteratedExp ((d + 2) ^ 20) (t + N + 10)) f P ∧ ContinuousOn f P ∧
      BijOn f P (H '' P) ∧ EqOn f g (frontier P) := by
  set x := t + N + 10 with hx
  set j := (d + 2) ^ 16 with hj
  obtain ⟨e, m, ι, B, p, he, hm, hι, hlad, hlad'⟩ := hladder d t N P g H n Y S F F' c c' Ψ Ψ' hP
    hP' hc hirr hman htor hD hn hS hS4 hY hg hgH hF hFc hFΨ hFi hFb hF' hF'c hF'Ψ hF'i hF'b hFF'
  set L := iteratedExp j x
  have hxL : x ≤ L := self_le_iteratedExp _ _
  obtain ⟨f, hf, hfc, hfb, hffr, hfF⟩ := HasCutLadder.exists_homeomorph (halexander L) e B p P
    (H '' P) _ _ hP.isClosed hP'.isClosed hlad hlad'
  refine ⟨f, hf.mono ?_, hfc, hfb, fun z hz => ?_⟩
  · rw [Module.finrank_fin_fun]
    have hpos : 0 < x := by omega
    have hb := ball_pieces_le hm (show 10 ≤ L by omega)
    have h30 : L + 30 ≤ iteratedExp (j + 5) x := by
      have h₁ := two_mul_iteratedExp_le j hpos
      have h₂ : 2 * iteratedExp (j + 1) x ≤ iteratedExp (j + 2) x :=
        two_mul_iteratedExp_le (j + 1) hpos
      have h₃ : iteratedExp (j + 2) x ≤ iteratedExp (j + 5) x :=
        iteratedExp_le_iteratedExp (by omega) le_rfl
      omega
    have hball : iteratedExp 60 (L + 30) ≤ iteratedExp (j + 65) x := by
      rw [show j + 65 = 60 + (j + 5) by ring, iteratedExp_add]
      exact iteratedExp_mono_right _ h30
    have hcuts : L ^ (2 * e) ≤ iteratedExp (j + 64) x := by
      refine (iteratedExp_pow_le (k := j + 1) hpos
        (iteratedExp_le_iteratedExp (by omega) le_rfl)
        ((Nat.mul_le_mul_left 2 he).trans (two_mul_iteratedExp_le j hpos))).trans
        (iteratedExp_le_iteratedExp (by omega) le_rfl)
    refine ((Nat.mul_le_mul hcuts (hb.trans hball)).trans
      (iteratedExp_mul_le hpos (iteratedExp_le_iteratedExp (Nat.le_succ _) le_rfl) le_rfl)).trans
      (iteratedExp_le_iteratedExp ?_ le_rfl)
    have h₁₆ : 2 ^ 16 ≤ j := Nat.pow_le_pow_left (show 2 ≤ d + 2 by omega) 16
    have h₂₀ : 2 ^ 4 * j ≤ (d + 2) ^ 20 := by
      rw [hj, show 20 = 4 + 16 from rfl, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ d + 2 by omega) 4)
    omega
  · refine hF'i (hffr.mapsTo hz) ?_ ((hι (hfF hz)).trans (hFF' hz).symm)
    rw [hgH hz, ← H.image_frontier]
    exact mem_image_of_mem H hz

end LowDimensionalTopology.Tower
