/-
The cut of a target with incompressible boundary.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandTarget
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BoundaryClasses
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.StageDrop

/-!
# The incompressible half of the cut of a target

A bounded surface of a bounded class with no lift on the boundary of a component that is no ball
gives, after a sign subdivision, a cut whose space has fewer stages.

## Main results

* `LowDimensionalTopology.Tower.exists_target_of_incompressible`: the cut from the surface of a class.

This file contains auxiliary lemmas only.
-/

open Set Function Real Topology Diagram NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken.Hierarchy Manifold3 Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The numbers of a listed class fit in three storeys. -/
theorem cramerBound_square_le {n s : ℕ} (hn : n ≤ s) :
    cramerBound ((n + 1) * (n + 1)) 3 ≤ iteratedExp 3 (s + 10) := by
  set x := s + 10 with hx
  have hN : (n + 1) * (n + 1) ≤ 2 ^ (2 * x) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul ((show n + 1 ≤ x by omega).trans Nat.lt_two_pow_self.le)
      ((show n + 1 ≤ x by omega).trans Nat.lt_two_pow_self.le)
  generalize (n + 1) * (n + 1) = N at hN ⊢
  have h1 : cramerBound N 3 ≤ 2 ^ (N * N + 2 * N) := by
    rw [cramerBound, pow_add, pow_mul 2 N N, pow_mul 2 2 N]
    exact Nat.mul_le_mul ((Nat.factorial_le_pow N).trans
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le N)) (le_of_eq (by norm_num))
  have hx4 : 4 * x + 2 ≤ 2 ^ x := by
    have := Nat.lt_two_pow_self (n := s)
    rw [hx, pow_add]
    omega
  have h2 : N * N + 2 * N ≤ 2 ^ (2 ^ x) := by
    have h4 : 4 * (N * N) ≤ 2 ^ (4 * x + 2) := by
      calc 4 * (N * N) ≤ 4 * (2 ^ (2 * x) * 2 ^ (2 * x)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul hN hN)
        _ = 2 ^ (4 * x + 2) := by ring
    have := Nat.le_mul_self N
    exact le_trans (by omega) (h4.trans (Nat.pow_le_pow_right (by norm_num) hx4))
  exact h1.trans ((Nat.pow_le_pow_right (by norm_num) h2).trans (le_of_eq rfl))

/-- **The cut of a target with incompressible boundary.** -/
theorem exists_target_of_incompressible
    (hsurf : ∀ (s : ℕ) (dY : ℕ × List (List ℕ)), IsTetrahedronList dY →
      (tetraList dY).length ≤ s → dY.1 ≤ s →
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY) →
      Manifold3.IsIrreducible (tetrahedraSpace dY) →
      (∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e) →
      DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace dY))) →
      ∀ (z : Fin (dY.1 + 1) → Fin (dY.1 + 1) → ℤ), (∀ u v, |z u v| ≤ iteratedExp 3 (s + 10)) →
      (∀ l ∈ dY.2, ∀ u v w : Fin (dY.1 + 1), (u : ℕ) ∈ l → (v : ℕ) ∈ l → (w : ℕ) ∈ l →
        z u v + z v w = z u w) →
      ∀ G : tetrahedraSpace dY → Circle, Continuous G →
      (∀ l ∈ dY.2, ∀ o : Fin (dY.1 + 1), (o : ℕ) ∈ l → ∀ x : tetrahedraSpace dY,
        (∀ i : Fin (dY.1 + 1), (i : ℕ) ∉ l → x.1 i = 0) →
          G x = Circle.exp (2 * π * ∑ v, x.1 v * z o v)) →
      ∃ (S : Set (tetrahedraSpace dY)) (c : S × ℝ → tetrahedraSpace dY),
        IsBandFamily (iteratedExp 2000 (s + 10)) S c ∧ DiscsRetreat univ S ∧
        TopManifold.IsTopologicalManifold 3 ↥(c '' {p | |p.2| < 1})ᶜ ∧
        (∀ x : S, ∃ w ∈ connectedComponent x,
          (w : tetrahedraSpace dY) ∈ edgeSet (univ : Set (tetrahedraSpace dY))) ∧
        ∃ θ : C(tetrahedraSpace dY, ℝ),
          ∀ x ∈ (c '' {p | |p.2| < 1})ᶜ, G x = Circle.exp (θ x))
    {s j : ℕ} {dY : ℕ × List (List ℕ)}
    (hdY : IsTetrahedronList dY) (hs : (tetraList dY).length ≤ s) (hl : dY.1 ≤ s)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hj : HasStagesLE (tetrahedraSpace dY) j)
    (hinc : DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace dY))))
    (hns : ∃ y ∈ edgeSet (univ : Set (tetrahedraSpace dY)),
      IsEmpty (connectedComponentIn (edgeSet (univ : Set (tetrahedraSpace dY))) y ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    1 ≤ j ∧ ∃ d R V y, IsSubdividedTarget (iteratedExp 2100 (s + 10)) dY d R ∧
      IsTargetCut (iteratedExp 2100 (s + 10)) (2 * (j - 1) + 1) d V y := by
  have := compactSpace_tetrahedraSpace (d := dY)
  obtain ⟨z, G, hzb, hz, hGz, hG, hno⟩ := exists_bounded_listClass hman hirr hemb
  have hzb' : ∀ u v, |z u v| ≤ iteratedExp 3 (s + 10) := fun u v =>
    (hzb u v).trans (Nat.cast_le.2 (cramerBound_square_le hl))
  obtain ⟨S, c, hb, hretS, hmanC, hedge, θ, hθ⟩ :=
    hsurf s dY hdY hs hl hman hirr hemb hinc z hzb' hz G hG hGz
  set C := (c '' {p | |p.2| < 1})ᶜ
  obtain ⟨-, hretC, -⟩ := hb.cut_of_injective hman hirr hretS hedge
  obtain ⟨hj1, hjC⟩ := stages_drop_of_class hman hirr hemb hinc hj hretC hG
    ⟨θ, θ.continuous.continuousOn, fun x hx => (hθ x hx).symm⟩ hno
  refine ⟨hj1 hns, ?_⟩
  -- the surface is not empty
  obtain ⟨w, hw, hwns⟩ := hns
  have hne : S.Nonempty := by
    by_contra hS
    exact hno w hw hwns ⟨θ, θ.continuous.continuousOn,
      fun x _ => (hθ x fun ⟨p, _, _⟩ => hS ⟨p.1, p.1.2⟩).symm⟩
  -- the sizes
  have hsize : iteratedExp 4 (s + iteratedExp 2000 (s + 10) + 10) ≤
      iteratedExp 2100 (s + 10) := by
    have h1 : s + iteratedExp 2000 (s + 10) + 10 ≤ iteratedExp 2001 (s + 10) := by
      have := self_le_iteratedExp 2000 (s + 10)
      have h : 2 * iteratedExp 2000 (s + 10) ≤ iteratedExp 2001 (s + 10) :=
        two_mul_iteratedExp_le 2000 (show 0 < s + 10 by omega)
      omega
    refine (iteratedExp_mono_right 4 h1).trans ?_
    rw [← iteratedExp_add]
    exact iteratedExp_le_iteratedExp (by omega) le_rfl
  obtain ⟨d, R, V, y, hR, hcut⟩ := hb.exists_target hdY hs hl hman hirr hemb hne hretS hedge hmanC
    (k := 2 * (j - 1) + 1) ⟨j - 1, hjC, Or.inl le_rfl⟩
  exact ⟨d, R, V, y, hR.mono hsize, hcut.mono hsize⟩

end LowDimensionalTopology.Tower
