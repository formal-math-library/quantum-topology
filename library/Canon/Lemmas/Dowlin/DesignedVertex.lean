/-
The homology over the states of the cube of the designed grid.
-/
import Canon.Lemmas.Dowlin.DesignedBase
import Canon.Lemmas.Dowlin.DesignedModel
import Canon.Lemmas.Dowlin.DesignedRelations
import Canon.Lemmas.Dowlin.Family.PairsInto
import Canon.Lemmas.Dowlin.GridConeDegree
import Canon.Lemmas.Dowlin.TurnedAbsorb
import Canon.Lemmas.Grid.RectSymmetry

/-!
# The vertices of the cube of a designed grid

Block by block, the piece of the resolution of the designed family at a state has a model: a grid
with the blocks still to come, the processed ones absorbed where the state takes the orientation
and deleted where it does not, extended by the pairs of the deleted ones
(`Grid.BraidGrid.nonempty_vertexModel`).  When no block is left this is the weighted complex of a
crossingless grid, whose homology is the algebra of the circles of the state, and the degree of a
generator is half the number of circles less the height, up to one constant
(`Grid.BraidGrid.exists_cyclic_gen`).

## Main results

* `Grid.BraidGrid.nonempty_vertexModel`, `Grid.BraidGrid.exists_cyclic_gen`.
-/

open Finset Function MvPolynomial Dowlin

attribute [local instance] MvPolynomial.invertibleTwo

namespace Dowlin.BlockGrid

variable {σ : Type} {n k m : ℕ}

/-- The family of a grid is its negative twisted by the signs of the permutations. -/
theorem negFamily_twist_sign_push {A : Type} [CommRing A] [Invertible (2 : A)] (G : BlockGrid A n k)
    (S : Grid.SignAssignment n) {e : Fin k → Fin m} (he : Injective e)
    (hu : ∀ x : Equiv.Perm (Fin n), ((Equiv.Perm.sign x : ℤ) : A) * (Equiv.Perm.sign x : ℤ) = 1) :
    (((G.family S).push e he).twist (fun x => ((Equiv.Perm.sign x : ℤ) : A)) hu).negFamily =
      (G.family S).push e he := by
  refine Family.eq_of_data (fun c x y => ?_) rfl rfl fun i x => rfl
  simp only [Family.negFamily, Family.twist, Family.push, BlockGrid.family, Matrix.neg_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Grid.weightedMatrix,
    Grid.rectMatrix_apply, map_sum, mul_sum, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun r hr => ?_
  by_cases hy : r.tgt = y
  · obtain rfl := (mem_filter.1 hr).2
    subst hy
    rw [if_pos rfl, r.sign_tgt]
    rcases Int.units_eq_one_or (Equiv.Perm.sign r.src) with h | h <;> simp [h]
  · simp [hy]

variable {G : BlockGrid (MvPolynomial σ ℚ) n k} {o : Fin k → Bool} {d : Fin n × Fin n → ℕ}
  {g : (Fin k → Bool) → Equiv.Perm (Fin n) → ℤ} {E : ℤ}

namespace IsGradedTurned

variable (h : G.IsGradedTurned o d g E)

include h

/-- A constant can be added to the grading. -/
theorem add_const (a : ℤ) : G.IsGradedTurned o d (fun c x => g c x + a) (E + 2 * a) :=
  ⟨h.turned, h.orient, h.homogeneous, fun c x => by have := h.grading c x; linarith⟩

end IsGradedTurned

end Dowlin.BlockGrid

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (hm : 0 < m) (S : SignAssignment (size w))

/-- A model of the piece of the resolution of the designed family at the first `k` bits `v`: a
graded turned grid with the other blocks, extended by the pairs of the deleted ones. -/
structure VertexModel (k r : ℕ) (hr : k + r = w.length) (v : Fin k → Bool) where
  /-- The size of the grid. -/
  n : ℕ
  /-- The grid. -/
  G : BlockGrid (MvPolynomial (Fin (size w)) ℚ) n r
  /-- Its sign assignment. -/
  sign : SignAssignment n
  /-- Its degrees. -/
  d : Fin n × Fin n → ℕ
  /-- Its grading. -/
  g : (Fin r → Bool) → Equiv.Perm (Fin n) → ℤ
  /-- The constant of the grading. -/
  E : ℤ
  /-- The deleted blocks. -/
  ts : List (Fin w.length)
  /-- The merged columns. -/
  col : Fin (size w) → Fin n
  /-- The merged rows. -/
  row : Fin (size w) → Fin n
  /-- The grid is graded turned. -/
  turned : G.IsGradedTurned (orientedChoice w ∘ restBlock w hr) d g E
  /-- With the other blocks oriented it is a merged grid. -/
  merged : IsMergedVertex w ts (G.halfWeight (orientedChoice w ∘ restBlock w hr)) d col row
  /-- The points of the other blocks. -/
  point : ∀ i, G.point i = (col (colE w (restBlock w hr i)), row (rowN w (restBlock w hr i)))
  /-- The pairs of the other blocks. -/
  pair_eq : ∀ i, G.blockDefect i = defectForm w (restBlock w hr i) ∧
    G.blockTotal i = totalForm w (restBlock w hr i)
  /-- The deleted blocks are those of the first `k` whose bit is not that of the crossing. -/
  mem_ts : ∀ t, t ∈ ts ↔ ∃ h : (t : ℕ) < k, v ⟨t, h⟩ = !sgn w t
  /-- There are at most `k` of them. -/
  length_le : ts.length ≤ k
  /-- The model maps into the piece. -/
  into : Family.PairsInto
    (((blockGrid w ℚ hm).family S).pieceFamily ⅟2 (sgn w) k (by grind) v)
    (Family.pieceGrading (familyGrading w) (sgn w) k (by omega)) (vertexPairs w ts)
    ((G.family sign).push (restBlock w hr) (restBlock_injective w hr))
    fun c => g (c ∘ restBlock w hr)
  /-- The constant, normalised. -/
  offset : 8 * E - markOffset d + 8 * ∑ i, (if v i then 1 else 0 : ℤ) =
    8 * -(markGrading (choiceDegree w (orientedChoice w)) 1 % 2) -
      markOffset (diagram w (oriented w)).markDegree +
      8 * ∑ i : Fin k, (if sgn w (Fin.castLE (by omega) i) then 1 else 0 : ℤ)

/-- **Before any block the designed grid is the model.** -/
theorem nonempty_vertexModel_zero {r : ℕ} (hr : 0 + r = w.length) (v : Fin 0 → Bool) :
    Nonempty (VertexModel w hm S 0 r hr v) := by
  obtain rfl : r = w.length := by grind
  have he : restBlock w hr = id := funext fun i => Fin.ext (Nat.zero_add _)
  have hbase := isGradedTurned_blockGrid w hm
  have hpush : ((blockGrid w ℚ hm).family S).push (restBlock w hr) (restBlock_injective w hr) =
      (blockGrid w ℚ hm).family S := by
    refine Family.eq_of_data (fun c x y => ?_) rfl ?_ fun i x => ?_
    · simp [Family.push, he]
    · funext i b
      simp only [Family.push, he]
      exact congrFun (injective_id.extend_apply _ _ i) b
    · simp only [Family.push, he]
      exact congrFun (injective_id.extend_apply _ _ i) x
  obtain ⟨E, hE⟩ := Family.exists_isGraded_equivalence_zero (κ := (⅟2 : MvPolynomial (Fin (size w)) ℚ))
    (sgn w) (isGraded_family w hm S) v
  refine ⟨⟨size w, blockGrid w ℚ hm, S, (diagram w (oriented w)).markDegree, familyGrading w,
    -(markGrading (choiceDegree w (orientedChoice w)) 1 % 2),
    [], id, id, ?_, ?_, fun i => ?_, fun i => ?_, fun t => ?_, le_rfl, ?_, ?_⟩⟩
  · rw [he]; exact hbase
  · rw [he]
    have hW : (blockGrid w ℚ hm).halfWeight (orientedChoice w) =
        (diagram w (oriented w)).markWeight ℚ := by
      have h := weightAt_blockGrid w ℚ hm (oriented w)
      have hc : (fun t => sgn w t ^^ oriented w t) = orientedChoice w :=
        funext fun t => by cases hs : sgn w t <;> simp [oriented, hs]
      rw [hc] at h
      simp only [funext_iff] at hc
      simp only [hc] at h
      exact h
    rw [comp_id, hW]
    exact isMergedVertex_nil w
  · rw [he]; rfl
  · rw [he]
    exact ⟨blockDefect_blockGrid w hm i, blockTotal_blockGrid w hm i⟩
  · simp
  · show ∃ _, _
    rw [hpush, he]
    exact ⟨E, hE⟩
  · simp

variable {w hm S}

/-- **One more block.** -/
theorem VertexModel.nonempty_succ {k r : ℕ} {hr : k + (r + 1) = w.length}
    {v : Fin (k + 1) → Bool}
    (M : VertexModel w hm S k (r + 1) hr (v ∘ Fin.castSucc)) :
    Nonempty (VertexModel w hm S (k + 1) r (by omega) v) := by
  obtain ⟨n, G, sign, d, g, E, ts, col, row, hT, hM, hpt, hpair, hts, hlen, hinto, hoff⟩ := M
  have hk : k + 1 ≤ w.length := by omega
  have he := restBlock_injective w hr
  have he' := restBlock_comp_succAbove w hr
  have h0 : restBlock w hr 0 = ⟨k, hk⟩ := Fin.ext (by simp [restBlock])
  have hκ := isTotalDegree_invOf_two w
  have ho : (orientedChoice w ∘ restBlock w hr) 0 = !sgn w ⟨k, hk⟩ := by
    rw [comp_apply, h0]
  have hmem : ∀ b, v (Fin.last k) = b → (∀ t : Fin w.length,
      (∃ h : (t : ℕ) < k + 1, v ⟨t, h⟩ = !sgn w t) ↔
        (t ∈ ts ∨ t = ⟨k, hk⟩ ∧ b = !sgn w ⟨k, hk⟩)) := by
    intro b hb t
    rw [hts]
    constructor
    · rintro ⟨h, hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · exact Or.inl ⟨h', hv⟩
      · obtain rfl : t = ⟨k, hk⟩ := Fin.ext h'
        exact Or.inr ⟨rfl, hb ▸ hv⟩
    · rintro (⟨h, hv⟩ | ⟨rfl, hv⟩)
      · exact ⟨by grind, hv⟩
      · exact ⟨Nat.lt_succ_self k, by rw [← hv, ← hb]; rfl⟩
  by_cases hv : v (Fin.last k) = sgn w ⟨k, hk⟩
  · -- the oriented smoothing: absorb the block
    refine ⟨⟨n, G.absorb 0 ((orientedChoice w ∘ restBlock w hr) 0), sign, d,
      fun c => g ((0 : Fin (r + 1)).insertNth ((orientedChoice w ∘ restBlock w hr) 0) c), E, ts,
      col, row, ?_, ?_, fun i => ?_, fun i => ?_, fun t => ?_, by grind, ?_, ?_⟩⟩
    · rw [← he', ← comp_assoc]
      exact hT.absorb 0
    · rw [← he', ← comp_assoc, G.halfWeight_absorb 0]
      exact hM
    · rw [← he']
      exact hpt _
    · rw [← he']
      obtain ⟨h1, h2, h3, h4⟩ := G.lines_absorb 0 ((orientedChoice w ∘ restBlock w hr) 0) i
      have h := hpair ((0 : Fin (r + 1)).succAbove i)
      simp only [BlockGrid.blockDefect, BlockGrid.blockTotal, h1, h2, h3, h4] at h ⊢
      exact h
    · rw [hmem _ hv t]
      simp
    · have h := hinto.succ_evalAt hk hκ (v := v) hv
      rw [← ho, ← h0] at h
      rw [G.evalAt_push_family (e := restBlock w hr) (he := he)] at h
      convert h using 2
      · exact he'.symm
      · funext c
        congr 1
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.insertNth_apply_same, comp_apply, update_self]
        · have hne : restBlock w hr i.succ ≠ restBlock w hr 0 := he.ne (Fin.succ_ne_zero i)
          rw [show (i.succ : Fin (r + 1)) = (0 : Fin (r + 1)).succAbove i by simp,
            Fin.insertNth_apply_succAbove]
          simp [update_of_ne hne, ← he']
    · have hs : (Fin.castLE hk (Fin.last k)) = (⟨k, hk⟩ : Fin w.length) := rfl
      simp only [Fin.sum_univ_castSucc, hs, hv]
      simp only [comp_apply] at hoff
      have hsum : ∑ i : Fin k, (if sgn w (Fin.castLE hk i.castSucc) then 1 else 0 : ℤ) =
          ∑ i : Fin k, (if sgn w (Fin.castLE (Nat.le_of_succ_le hk) i) then 1 else 0 : ℤ) := rfl
      rw [hsum]
      linear_combination hoff
  · -- the other smoothing: delete the block
    have hv' : v (Fin.last k) = !sgn w ⟨k, hk⟩ := by
      revert hv
      cases v (Fin.last k) <;> cases sgn w ⟨k, hk⟩ <;> simp
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := G.two_le; grind⟩
    have hn : 2 ≤ n := by
      have := hM.add_length
      have hN : w.length + 2 ≤ size w := by
        have : w.length * 1 ≤ w.length * (m + 2) := Nat.mul_le_mul_left _ (by grind)
        simp only [size]
        omega
      grind
    obtain ⟨h1, h2⟩ := hT.turned.interior 0
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq.2 (fun e => h1.ne' (by rw [e]; rfl) :
      (G.point 0).1 ≠ 0)
    obtain ⟨b, hb⟩ := Fin.exists_succ_eq.2 (fun e => h2.ne' (by rw [e]; rfl) :
      (G.point 0).2 ≠ 0)
    have hj : G.point 0 = (a.succ, b.succ) := by rw [ha, hb]
    have hp := hpt 0
    rw [hj, h0, Prod.mk.injEq] at hp
    have hnot : (⟨k, hk⟩ : Fin w.length) ∉ ts := fun h => by
      obtain ⟨h', -⟩ := (hts _).1 h
      exact lt_irrefl k h'
    obtain ⟨hdef, htot⟩ := hpair 0
    rw [h0] at hdef htot
    -- the sign of the shift at a positive crossing
    obtain ⟨sh, hsh⟩ : ∃ sh : ℤ, sh = if sgn w ⟨k, hk⟩ then 0 else -1 := ⟨_, rfl⟩
    obtain ⟨T, E', hE'⟩ := (hT.add_const sh).exists_equivalence_cone_isGraded hj hn sign he
    have hnext : ∃ E₁ : ℤ, E₁ = E + 2 * sh - offBlockCount a b d := ⟨_, rfl⟩
    obtain ⟨E₁, hE₁⟩ := hnext
    refine ⟨⟨n, G.delete hj hT.turned.interior hn, T, mergeDegree a b d,
      BlockGrid.deleteGrading (fun c x => g c x + sh) a b 0, E₁, ⟨k, hk⟩ :: ts,
      a.predAbove ∘ col, b.predAbove ∘ row, ?_, ?_, fun i => ?_, fun i => ?_, fun t => ?_,
      by simp only [List.length_cons]; grind, ?_, ?_⟩⟩
    · rw [← he', ← comp_assoc, hE₁]
      exact (hT.add_const sh).delete hj hn
    · rw [← he', ← comp_assoc]
      show IsMergedVertex w _ ((G.delete hj hT.turned.interior hn).weightAt _ _ _ _) _ _ _
      have h := BlockGrid.weightAt_delete_halfSlope hj hT.turned.interior hn
        (orientedChoice w ∘ restBlock w hr)
      simp only [comp_apply] at h ⊢
      rw [h]
      exact hM.delete hnot hp.1.symm hp.2.symm
    · rw [← he']
      show mergePoint a b (G.point _) = _
      rw [hpt]
      rfl
    · rw [← he']
      obtain ⟨l1, l2, l3, l4⟩ := BlockGrid.lines_delete hj hT.turned.interior hn i
      have h := hpair ((0 : Fin (r + 1)).succAbove i)
      simp only [BlockGrid.blockDefect, BlockGrid.blockTotal, l1, l2, l3, l4] at h ⊢
      exact h
    · rw [hmem _ hv' t, List.mem_cons]
      tauto
    · have hX : ∀ x : MvPolynomial (Fin (size w)) ℚ, x.IsHomogeneous 1 →
          IsTotalDegree 1 (C x : MvPolynomial (Fin w.length) (MvPolynomial (Fin (size w)) ℚ)) :=
        fun x hx => (IsTotalDegree.C_of_isHomogeneous hx).of_eq Nat.cast_one
      have hf : IsTotalDegree 1 (C (defectForm w ⟨k, hk⟩) :
          MvPolynomial (Fin w.length) (MvPolynomial (Fin (size w)) ℚ)) :=
        hX _ ((((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).sub (isHomogeneous_X _ _)).sub
          (isHomogeneous_X _ _))
      have hf' : IsTotalDegree 1 (C (totalForm w ⟨k, hk⟩) :
          MvPolynomial (Fin w.length) (MvPolynomial (Fin (size w)) ℚ)) :=
        hX _ ((((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).add (isHomogeneous_X _ _)).add
          (isHomogeneous_X _ _))
      show Family.PairsInto _ _ ((_, _, (1 : ℤ)) :: vertexPairs w ts) _ _
      refine ⟨hf, hf'.of_eq (by norm_num), ?_⟩
      revert hE'
      revert E'
      rw [hdef, htot, h0]
      intro E' hE'
      cases hs : sgn w ⟨k, hk⟩
      · -- a positive crossing: the negative of the cone
        rw [hs] at hv'
        have h := hinto.succ_negFamily_cone hk hκ (v := v) hs hv'
        let u : Equiv.Perm (Fin n) → MvPolynomial (Fin (size w)) ℚ :=
          fun x => ((Equiv.Perm.sign x : ℤ) : MvPolynomial (Fin (size w)) ℚ)
        have hu : ∀ x, u x * u x = 1 := fun x => by
          simp [u, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        have hd : ∀ x : Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n), IsTotalDegree 0
            (C (Sum.elim u (fun y => -u y) x) :
              MvPolynomial (Fin w.length) (MvPolynomial (Fin (size w)) ℚ)) := by
          rintro (x | x) <;> rcases Int.units_eq_one_or (Equiv.Perm.sign x) with h | h <;>
            simp only [Sum.elim_inl, Sum.elim_inr, u, h, Units.val_one, Units.val_neg,
              Int.cast_one, Int.cast_neg, map_neg, map_one, neg_neg]
          exacts [IsTotalDegree.one, IsTotalDegree.one.neg, IsTotalDegree.one.neg,
            IsTotalDegree.one]
        have hE'' := (hE'.twist (Family.sumSign_mul_self hu) Family.halfSign_mul_self hd
          Family.Equivalence.IsGraded.isTotalDegree_halfSign).negFamily
        revert hE''
        generalize (E'.twist _ (Family.sumSign_mul_self hu) _ Family.halfSign_mul_self).negFamily
          = E''
        revert E''
        rw [Family.negFamily_twist_pair _ _ _ hu, BlockGrid.negFamily_twist_sign_push]
        intro E'' hE''
        have hg : (fun c x => Family.coneGrading (fun c => g (c ∘ restBlock w hr)) ⟨k, hk⟩ c x - 1) =
            Family.coneGrading (fun c x => g (c ∘ restBlock w hr) x + sh) ⟨k, hk⟩ := by
          funext c x
          have hsh' : sh = -1 := by simp [hsh, hs]
          rcases x with x | x <;> simp [Family.coneGrading, hsh'] <;> ring
        rw [hg] at h
        have hcomp := Family.PairsInto.comp hE'' h
        convert hcomp using 2
        · congr 1
          exact he'.symm
        · rename_i c
          rw [← he']
          funext x
          rcases x with x | x <;> simp

      · rw [hs] at hv'
        have h := hinto.succ_cone hk hκ (v := v) hs hv'
        have hsh0 : sh = 0 := by simp [hsh, hs]
        subst hsh0
        simp only [add_zero] at hE' ⊢
        have hcomp := Family.PairsInto.comp hE' h
        convert hcomp using 2
        · congr 1
          exact he'.symm
        · rename_i c
          rw [← he']
          funext x
          rcases x with x | x <;> simp

    · have hs : (Fin.castLE hk (Fin.last k)) = (⟨k, hk⟩ : Fin w.length) := rfl
      have hoffset := hT.offset_delete hj
      have hsum : ∑ i : Fin k, (if sgn w (Fin.castLE hk i.castSucc) then 1 else 0 : ℤ) =
          ∑ i : Fin k, (if sgn w (Fin.castLE (Nat.le_of_succ_le hk) i) then 1 else 0 : ℤ) := rfl
      simp only [Fin.sum_univ_castSucc, hs, hv', hE₁, hsh]
      simp only [comp_apply] at hoff
      rw [hsum]
      cases sgn w ⟨k, hk⟩ <;> simp only [Bool.not_false, Bool.not_true, if_true, if_false,
        Bool.false_eq_true] <;> linarith

variable (w hm S)

/-- **Every piece has a model.** -/
theorem nonempty_vertexModel : ∀ (k r : ℕ) (hr : k + r = w.length) (v : Fin k → Bool),
    Nonempty (VertexModel w hm S k r hr v)
  | 0, _, hr, v => nonempty_vertexModel_zero w hm S hr v
  | k + 1, r, _, v =>
    let ⟨M⟩ := nonempty_vertexModel k (r + 1) (by omega) (v ∘ Fin.castSucc)
    M.nonempty_succ

/-- **The homology over a state**: the algebra of its circles, with a generator of degree half the
circles less the height, up to one constant for all states. -/
theorem exists_cyclic_gen :
    ∃ (shift : ℤ) (gen : ∀ s, {x // designedVertex w x = s} → MvPolynomial (Fin (size w)) ℚ),
      (∀ s, LinearMap.IsCyclicHomology
        (Matrix.vecMulLinear ((designedMatrix w hm S).submatrix
          (Subtype.val : {x // designedVertex w x = s} → _) Subtype.val))
        ⊥ ((squareIdeal ℚ ((Braid.closureDiagram (flipWord w)).Circle s)).comap
          ((rename ((Braid.closureDiagram (flipWord w)).circleOf s)).comp
            (arcsMap w (flipWord w)))) (gen s)) ∧
      ∀ (s : (Braid.closureDiagram (flipWord w)).State) (x : {x // designedVertex w x = s})
        (e : Fin (size w) →₀ ℕ), coeff e (gen s x) ≠ 0 →
        2 * (Family.totalGrading (familyGrading w) (sgn w) x.1 - ∑ i, (e i : ℤ)) +
            (univ.filter fun c => s c = true).card =
          Fintype.card ((Braid.closureDiagram (flipWord w)).Circle s) + shift := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℤ, C₀ =
      (8 * -(markGrading (choiceDegree w (orientedChoice w)) 1 % 2) -
        markOffset (diagram w (oriented w)).markDegree +
        8 * ∑ i : Fin w.length, (if sgn w i then 1 else 0 : ℤ) - 16) / 8 := ⟨_, rfl⟩
  have key : ∀ s : (Braid.closureDiagram (flipWord w)).State,
      ∃ z : {x // designedVertex w x = s} → MvPolynomial (Fin (size w)) ℚ,
        LinearMap.IsCyclicHomology (Matrix.vecMulLinear ((designedMatrix w hm S).submatrix
          (Subtype.val : {x // designedVertex w x = s} → _) Subtype.val))
        ⊥ ((squareIdeal ℚ ((Braid.closureDiagram (flipWord w)).Circle s)).comap
          ((rename ((Braid.closureDiagram (flipWord w)).circleOf s)).comp
            (arcsMap w (flipWord w)))) z ∧
        ∀ (x : {x // designedVertex w x = s}) (e : Fin (size w) →₀ ℕ), coeff e (z x) ≠ 0 →
          2 * (Family.totalGrading (familyGrading w) (sgn w) x.1 - ∑ i, (e i : ℤ)) +
              (univ.filter fun c => s c = true).card =
            Fintype.card ((Braid.closureDiagram (flipWord w)).Circle s) + C₀ := by
    intro s
    let v : Fin w.length → Bool := fun t => s (t.cast (length_flipWord w).symm)
    obtain ⟨⟨n, G, sign, d, g, E, ts, col, row, hT, hM, -, -, hts, -, hinto, hoff⟩⟩ :=
      nonempty_vertexModel w hm S w.length 0 (Nat.add_zero _) v
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := G.two_le; grind⟩
    rw [G.halfWeight_zero] at hM
    have hts' : ∀ t, t ∈ ts ↔ smoothingChoice w (flipWord w) (length_flipWord w) s t = false := by
      intro t
      rw [hts]
      have hget : ((flipWord w).get (t.cast (length_flipWord w).symm)).2 = !sgn w t := by
        simp [sgn]
      simp only [smoothingChoice, hget, bne_eq_false_iff_eq, v]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨t.isLt, h.symm⟩⟩
    obtain ⟨e, he, hH⟩ := hM.exists_hasPairsHomology (v := flipWord w) (length_flipWord w)
      (pos_flipWord w) s hts' sign E
    have hH' := hasPairsHomology_weightedMatrix hH
    have hW : (((G.family sign).push (restBlock w (Nat.add_zero w.length))
        (restBlock_injective w _)).mat (sgn w)).map constantCoeff =
        weightedMatrix sign G.weight := by
      rw [Family.map_constantCoeff_push]
      show (weightedMatrix sign (G.familyWeight _)).map _ = _
      rw [weightedMatrix_map]
      congr 1
      funext p
      simp [BlockGrid.familyWeight, BlockGrid.weightAt]
    obtain ⟨z, hz, hdeg⟩ := hinto.exists_gen (c := sgn w) (A := 0) (e := e) (by
      rw [hW]
      convert hH' using 3
      rename_i x
      rw [add_zero, hT.grading]
      have hc' : sgn w ∘ restBlock w (Nat.add_zero w.length) =
          orientedChoice w ∘ restBlock w (Nat.add_zero w.length) := funext fun i => i.elim0
      rw [hc', hT.orient])
    have hiff : ∀ x : (Fin w.length → Fin 3) × Equiv.Perm (Fin (size w)),
        designedVertex w x = s ↔ Family.cubeVertex (sgn w) w.length le_rfl x = v := by
      intro x
      constructor
      · intro h
        funext t
        exact congrFun h (t.cast (length_flipWord w).symm)
      · intro h
        funext c
        exact congrFun h (c.cast (length_flipWord w))
    let φ := Equiv.subtypeEquivRight hiff
    refine ⟨z ∘ φ, ?_, fun x a ha => ?_⟩
    · have hmat : (designedMatrix w hm S).submatrix
          (Subtype.val : {x // designedVertex w x = s} → _) Subtype.val =
          Matrix.submatrix (((((blockGrid w ℚ hm).family S).pieceFamily ⅟2 (sgn w) w.length le_rfl
            v).mat (sgn w)).map constantCoeff) φ φ := by
        rw [← Family.total_submatrix_piece]
        rfl
      rw [hmat]
      exact isCyclicHomology_submatrix φ hz
    · have h := hdeg (φ x) a ha
      have hgr : Family.pieceGrading (familyGrading w) (sgn w) w.length le_rfl (sgn w) (φ x) =
          Family.totalGrading (familyGrading w) (sgn w) x.1 := by
        simp [Family.pieceGrading, Family.resGrading, Family.totalGrading, φ]
      rw [hgr, add_zero] at h
      have hcard : ((univ.filter fun c => s c = true).card : ℤ) =
          ∑ i, (if v i then 1 else 0 : ℤ) := by
        rw [Finset.sum_boole]
        norm_cast
        refine Finset.card_equiv (finCongr (length_flipWord w)) fun c => ?_
        simp only [mem_filter, mem_univ, true_and, v]
        rfl
      simp only [Fin.castLE_rfl, id] at hoff
      rw [hC₀, hcard]
      grind
  choose z hz using key
  exact ⟨C₀, z, fun s => (hz s).1, fun s => (hz s).2⟩

end Grid.BraidGrid
