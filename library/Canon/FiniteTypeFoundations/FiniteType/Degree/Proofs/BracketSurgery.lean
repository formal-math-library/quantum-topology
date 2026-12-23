/-
Composites with juxtaposed pairs are surgeries along disjoint Y-graphs.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.StandardPair
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketSurgery

/-!
# Brackets with pairs are brackets of surgeries

Cubes of Y-surgeries are carried to sums along the side with the standard pair, so the composites
of a cobordism with `k` juxtaposed pairs form one, and their alternating sum lies in the `k`-th
step of the Y-filtration.

## Main results

* `FiniteTypeFoundations.isYGraphCube_comp_idTensorPair`: the composites form a cube.
* `FiniteTypeFoundations.pairBracket_mem_yFiltration`: brackets lie in their step.
-/

open AlgebraicTopology Set Metric Topology TopManifold Clasper TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

/-- **The sum along the side with the standard pair adds one Y-graph.** -/
theorem IsYGraphCube.tensor_pair {g f k : ℕ} {W : Finset (Fin k) → CobordismClass g f}
    (h : IsYGraphCube W) :
    IsYGraphCube fun p : Finset (Fin (k + 1)) =>
      (W (Finset.univ.filter fun i => i.castSucc ∈ p)).tensor
        (if Fin.last k ∈ p then pairY else pairE).1 := by
  obtain ⟨M, P, U, κ, hM, hY, hd, hR⟩ := h
  obtain ⟨X, hX⟩ := Cobordism.exists_isTensor M capCobordism
  obtain ⟨i, j, hi, hj, hcov, hm, ht₁, ht₂, hb₁, hb₂, hs₁, hs₂⟩ := id hX
  obtain ⟨hiO, hio⟩ := Cobordism.preservesOn_left hi hcov hm ht₁
  obtain ⟨hjO, hjo⟩ := Cobordism.preservesOn_right hj hcov hm ht₂
  let A := P.comp hiO hio
  let B := capPiece.comp hjO hjo
  have hAB : Disjoint (range A.map) (range B.map) := disjoint_left.2 <| by
    rintro _ ⟨a, rfl⟩ ⟨b, e⟩
    obtain ⟨y, z, ha, -⟩ := (hm _ _).1 e.symm
    exact P.map_notMem_range a ⟨_, ha.symm⟩
  let T := A.sum B hAB
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 capPiece.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 T.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨G₀, U₀, σ₀, hG₀, hκ₀⟩ := exists_standardClasper
  let U' : Fin (k + 1) → Set T.space.carrier := Fin.lastCases
    (Sum.inr '' U₀) fun l => Sum.inl '' U l
  let κ' : Fin (k + 1) × (Bool × Fin 3) → ℝ × ℂ → T.space.carrier := fun x =>
    Fin.lastCases (fun c => Sum.inr ∘ standardTube c) (fun l c => Sum.inl ∘ κ (l, c)) x.1 x.2
  refine ⟨X, T, U', κ', ?_, fun l => ?_, ?_, fun p => ?_⟩
  · show Quot.mk _ X = CobordismClass.tensor _ _
    rw [if_neg (Finset.notMem_empty _), ← CobordismClass.tensor_mk hX, hM]
    simp
    rfl
  · induction l using Fin.lastCases with
    | last =>
      simp only [U', κ', Fin.lastCases_last]
      exact (IsYGraphTubes.map (h := ⟨G₀, σ₀, hG₀, hκ₀⟩)) ContMDiff.inr Sum.inr_injective
        (Manifold.Orientation.preserves_inr _ _)
    | cast l =>
      simp only [U', κ', Fin.lastCases_castSucc]
      exact (hY l).map ContMDiff.inl Sum.inl_injective (Manifold.Orientation.preserves_inl _ _)
  · intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact absurd rfl hab
      | cast b =>
        simp only [U', Fin.lastCases_last, Fin.lastCases_castSucc]
        exact disjoint_image_inl_image_inr.symm
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [U', Fin.lastCases_last, Fin.lastCases_castSucc]
        exact disjoint_image_inl_image_inr
      | cast b =>
        simp only [U', Fin.lastCases_castSucc]
        exact (disjoint_image_iff Sum.inl_injective).2 (hd fun e => hab (congrArg Fin.castSucc e))
  let q := (Finset.univ.filter fun i : Fin k => i.castSucc ∈ p : Finset (Fin k))
  obtain ⟨R, hRW, hRs⟩ := hR q
  have offA : ∀ x : q × (Bool × Fin 3), ∀ t ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      (P.map ∘ κ (x.1, x.2)) t ∉ range M.param := fun x t _ => P.map_notMem_range _
  obtain ⟨hp, hp'⟩ := exists_renumbering p (Bool × Fin 3)
  by_cases hl : Fin.last k ∈ p
  · obtain ⟨e, he⟩ := hp' hl
    obtain ⟨X', hX'⟩ := Cobordism.exists_isTensor R pairCobordism
    refine ⟨X', by
      simp only [if_pos hl]; rw [← CobordismClass.tensor_mk hX', hRW]; rfl, ?_⟩
    have := (Cobordism.isSurgeryRelBoundary_tensor hi hj hcov hm ht₁ ht₂ hb₁ hb₂ hs₁ hs₂ hX' hRs
      isSurgeryAlong_pairCobordism offA fun y t _ => capPiece.map_notMem_range _).reindex e
    show IsSurgeryRelBoundary _ _ _
    convert this using 2 with x
    show T.map ∘ κ' ((x.1 : Fin (k + 1)), x.2) = _
    rw [show κ' ((x.1 : Fin (k + 1)), x.2) = κ' _ from congrArg κ' (he x).symm]
    rcases e x with y | b
    · funext t; simp [κ', T, A, Cobordism.InteriorPiece.sum, Cobordism.InteriorPiece.comp]
    · funext t; simp [κ', T, B, Cobordism.InteriorPiece.sum, Cobordism.InteriorPiece.comp]
  · obtain ⟨e, he⟩ := hp hl
    obtain ⟨X', hX'⟩ := Cobordism.exists_isTensor R capCobordism
    refine ⟨X', by
      simp only [if_neg hl]; rw [← CobordismClass.tensor_mk hX', hRW]; rfl, ?_⟩
    have := (Cobordism.isSurgeryRelBoundary_tensor hi hj hcov hm ht₁ ht₂ hb₁ hb₂ hs₁ hs₂ hX' hRs
      (isSurgeryRelBoundary_self_of_isEmpty (Empty.elim : Empty → ℝ × ℂ → capCobordism.carrier) _)
      offA fun y => y.elim).reindex e
    show IsSurgeryRelBoundary _ _ _
    convert this using 2 with x
    show T.map ∘ κ' ((x.1 : Fin (k + 1)), x.2) = _
    rw [show κ' ((x.1 : Fin (k + 1)), x.2) = κ' _ from congrArg κ' (he x).symm]
    rcases e x with y | ⟨⟨⟩⟩
    funext t; simp [κ', T, A, Cobordism.InteriorPiece.sum, Cobordism.InteriorPiece.comp]

/-- The juxtaposed pairs form a cube. -/
theorem isYGraphCube_idTensorPair (f : ℕ) :
    ∀ k, IsYGraphCube fun p => (idTensorPair pairE pairY f k p).1
  | 0 => isYGraphCube_zero _
  | k + 1 => (isYGraphCube_idTensorPair f k).tensor_pair

/-- **The composites with juxtaposed pairs form a cube.** -/
theorem isYGraphCube_comp_idTensorPair {g f k : ℕ} (R : LagrangianClass g (f + 3 * k)) :
    IsYGraphCube fun p => (LagrangianClass.comp R (idTensorPair pairE pairY f k p)).1 :=
  (isYGraphCube_idTensorPair f k).comp_left R.1

/-- **Brackets with the standard pair lie in their step of the Y-filtration.** -/
theorem pairBracket_mem_yFiltration {g f k : ℕ} (M₀ : LagrangianClass g f)
    (R : LagrangianClass g (f + 3 * k))
    (h : ∀ p, LagrangianClass.comp R (idTensorPair pairE pairY f k p) ∈ yGraphClass M₀) :
    pairBracket pairE pairY M₀ R ∈ yFiltration M₀ k := by
  cases k with
  | zero => trivial
  | succ n =>
  refine Submodule.subset_span ?_
  obtain ⟨M, P, U, κ, hM, hY, hd, hR⟩ := isYGraphCube_comp_idTensorPair R
  choose G σ hG hκ using hY
  choose R' hR'W hR'S using hR
  refine ⟨⟨_, h ∅⟩, M, hM, P, G, U, fun i x => κ (i, σ i x), R', fun p => ⟨_, h p⟩,
    fun i => ⟨hG i, hκ i⟩, hd, fun p => ⟨hR'W p, ?_⟩,
    pairBracket_eq pairE pairY M₀ R (fun p => ⟨_, h p⟩) fun _ => rfl⟩
  exact IsSurgeryRelBoundary.reindex
    ((Equiv.sigmaCongrRight fun i : p => σ i).trans (Equiv.sigmaEquivProd p (Bool × Fin 3)))
    (hR'S p)

end FiniteTypeFoundations

end
