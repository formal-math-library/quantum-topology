/-
Knots with towers are independent modulo the next step of the filtration.
-/
import Canon.Knot.Solvable.Proofs.InfiniteRankQuotient
import Canon.Lemmas.TopologicalTheories.Rank.AssembledForm
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.Combination

/-!
# Independence of knots with towers

Knots `Q j` are given such that every combination of their classes is the class of a knot with a
tower, the copies of one knot with one sign.  If no zero surgery bounds both a tower in which the
copies of some knot have one sign and a solution of the next level, the classes of the `Q j` are
independent modulo that level.

## Main results

* `FarTopology.Rank.solvable_quotient_of_towers`: the infinite rank of the quotient.
-/

open scoped Manifold
open Metric Knot TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank

/-- The knots `Q` have towers of height `n` for their combinations: for every list of copies there
is a knot whose class is their sum and whose zero surgery bounds a tower of chains, one for each
copy, with signs that depend on the index and the kind of the copy only. -/
def HasTowers (n : ℕ) (Q : ℕ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ σ : ℕ × Bool → ℤ, (∀ x, σ x = 1 ∨ σ x = -1) ∧
    ∀ (G : Type) [AddCommGroup G]
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G), IsConcordanceGroup G c →
    ∀ w : List (ℕ × Bool), w ≠ [] →
      ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube L) (M W : Type)
        (_ : TopologicalSpace M) (_ : TopologicalSpace W) (i : C(M, W))
        (z : AlgebraicTopology.singularChain W 4),
        c L = (w.map fun x => bif x.2 then c (Q x.1) else -c (Q x.1)).sum ∧ T.IsZeroFramed ∧
          Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M ∧
          IsTower n (fun x : Fin w.length => basePrime (w.get x).1) (fun x => σ (w.get x)) i z

/-- No path connected space with infinite cyclic first homology bounds a tower of height `n` in
which the copies of some knot have one sign together with a solution of level `n.5`. -/
def TowerObstruction (n : ℕ) : Prop :=
  ∀ (M V W : Type) [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
    (iV : C(M, V)) (iW : C(M, W)) (z : AlgebraicTopology.singularChain W 4) (N : ℕ)
    (j : Fin N → ℕ) (s : Fin N → ℤ), TopManifold.IsSolution (2 * n + 1) iV →
    IsTower n (fun x => basePrime (j x)) s iW z → PathConnectedSpace M →
    (∃ m : M, Nonempty (Abelianization (FundamentalGroup M m) ≃* Multiplicative ℤ)) →
    (∀ x, s x = 1 ∨ s x = -1) →
    ∀ x₀, ¬ ∀ x, j x = j x₀ → s x = s x₀

/-- **The infinite rank of a quotient**, from knots with towers and the obstruction. -/
theorem solvable_quotient_of_towers (n : ℕ)
    {Q : ℕ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hQ : ∀ j, IsSolvable (2 * n) (Q j)) (htowers : HasTowers n Q)
    (hobs : TowerObstruction n) :
    (∀ (m : ℕ) (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      m = 2 * n ∨ m = 2 * n + 1 → Concordant K J → (IsSolvable m K ↔ IsSolvable m J)) ∧
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      IsConcordanceGroup G c ∧ ∃ F F' : AddSubgroup G,
      (F : Set G) = c '' {K | IsSolvable (2 * n) K} ∧
      (F' : Set G) = c '' {K | IsSolvable (2 * n + 1) K} ∧
      F' ≤ F ∧ Cardinal.aleph0 ≤ Module.rank ℤ (F ⧸ F'.addSubgroupOf F) ∧
      ∃ e : (ℕ →₀ ℤ) →+ F ⧸ F'.addSubgroupOf F, Function.Injective e := by
  refine solvable_quotient_of_independent n Q hQ fun G _ c hc K hK l i hi hsum => ?_
  obtain ⟨σ, hσ, hL⟩ := htowers
  obtain ⟨w, hkind, hcount, hwsum⟩ := exists_list_of_finsupp l
  obtain ⟨x₀, hx₀, hxi⟩ : ∃ x₀ ∈ w, (x₀.1 == i) = true := by
    rw [← List.countP_pos_iff, hcount]
    omega
  obtain ⟨L, T, M, W, tM, tW, iW, z, hcL, hT, hM, hW⟩ := hL G c hc w (List.ne_nil_of_mem hx₀)
  rw [hwsum fun j => c (Q j), hsum] at hcL
  obtain ⟨V, tV, iV, hV⟩ :=
    (hK.of_concordant ((hc.eq_iff_concordant K L).1 hcL.symm)).exists_isSolution hT hM
  obtain ⟨k₀, rfl⟩ := List.mem_iff_get.1 hx₀
  have := hM.pathConnectedSpace_of_sphere
  obtain ⟨p⟩ : Nonempty M := PathConnectedSpace.nonempty
  obtain ⟨E⟩ := hM.nonempty_abelianization_mulEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0) p
  refine hobs M V W iV iW z _ (fun x => (w.get x).1) (fun x => σ (w.get x)) hV hW this ⟨p, ⟨E⟩⟩
    (fun x => hσ _) k₀ fun x hx => ?_
  have h := hkind _ (w.get_mem x)
  have h₀ := hkind _ (w.get_mem k₀)
  exact congrArg σ (Prod.ext hx (h.trans (by rw [hx, ← h₀])))

end FarTopology.Rank

end
