/-
The sums of states for the colourings of a graph-like element.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeStateSum
import Canon.Bridge.Proofs.GilmerMasbaum.TreeGraphVector

/-!
# The colourings of a graph-like element

A graph-like element uses one loop coloured `1`, and the colouring with half the sticks on the
loops.  For the first the only state below the holes is a cup at the hole of the loop, so the sum
of the states is the vector of that loop; for the second it is the vector of the coloured tree.
Both colourings stay below the level, where the idempotents exist.

## Main results

* `Canon.BHMVPlanar.sum_smul_rowVector_rootState_single`;
* `Canon.BHMVPlanar.sum_smul_rowVector_rootState_halfStick`;
* `WRT.isUnit_chebyshevS_single`, `WRT.isUnit_chebyshevS_halfStickColouring`.
-/

noncomputable section

open Finset
open Canon.TL (truncatedCG)

namespace WRT

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g m : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- A small colouring stays below the level. -/
theorem add_two_le_of_mem_lollipopColourings (hG : IsClosedLollipopShape G loop) {p : ℕ}
    {σ : Fin nE → ℕ}
    (hσ : σ ∈ lollipopColourings G loop p) (e : Fin nE) : σ e + 2 ≤ p := by
  classical
  by_cases he : e ∈ Set.range loop
  · obtain ⟨i, rfl⟩ := he
    obtain ⟨c, -, -, hc⟩ := hσ.1 i
    omega
  · have h3 : (G.halfEdges (G.ends e false)).card = 3 := by
      rcases hG.2.2 with ⟨rfl, -, rfl⟩ | ⟨-, h3⟩
      · exact absurd ⟨0, Subsingleton.elim _ _⟩ he
      · exact h3 _
    have hmem : (e, false) ∈ G.halfEdges (G.ends e false) := mem_filter.2 ⟨mem_univ _, rfl⟩
    obtain ⟨b, hb, c, hc, hbc⟩ : ∃ b ∈ (G.halfEdges (G.ends e false)).erase (e, false),
        ∃ c ∈ (G.halfEdges (G.ends e false)).erase (e, false), b ≠ c :=
      one_lt_card.1 (by rw [card_erase_of_mem hmem, h3]; norm_num)
    obtain ⟨hbne, hb⟩ := mem_erase.1 hb
    obtain ⟨hcne, hc⟩ := mem_erase.1 hc
    exact (hσ.2.2 _ h3 _ hmem _ hb _ hc hbne.symm hbc hcne).1

/-- The colours of one loop coloured `1` have Jones–Wenzl idempotents. -/
theorem isUnit_chebyshevS_single (δ : ℂ) (i : Fin g) (e : Fin nE) (j : ℕ)
    (hj : j < Pi.single (M := fun _ => ℕ) (loop i) 1 e) :
    IsUnit ((Polynomial.Chebyshev.S ℂ j).eval δ) := by
  classical
  obtain rfl : j = 0 := by
    rw [Pi.single_apply] at hj
    split_ifs at hj <;> omega
  simp

variable {A : ℂˣ}

/-- The colours of the colouring with half the sticks on the loops have Jones–Wenzl
idempotents. -/
theorem isUnit_chebyshevS_halfStickColouring (hG : IsClosedLollipopShape G loop) (hm : 1 ≤ m)
    (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {σ : Fin nE → ℕ}
    (hσ : σ ∈ lollipopColourings G loop (2 * m + 1)) (e : Fin nE) (j : ℕ)
    (hj : j < halfStickColouring G loop σ e) :
    IsUnit ((Polynomial.Chebyshev.S ℂ j).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  obtain ⟨-, -, hu, -⟩ := Canon.BHMVPlanar.qInt_chebyshevS_gramMatrix_ne_zero hm hord
    (δ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (by ring)
  have := add_two_le_of_mem_lollipopColourings hG (halfStickColouring_mem hG hσ) e
  exact isUnit_iff_ne_zero.2 (hu j hj0 (by omega))

end WRT

namespace Canon

variable {nE g : ℕ}

/-- In a tree coloured `0` but for one loop coloured `1`, with no diagrams on the edges, each leaf
of that loop is a cup. -/
theorem EdgeTree.bodyWith_single {K : Type*} [Field K] {δ : K} {loop : Fin g → Fin nE}
    (hinj : Function.Injective loop) (i : Fin g) {σ : Fin nE → ℕ}
    (hσ : σ = Pi.single (loop i) 1) : ∀ T : EdgeTree nE g, (∀ e ∈ T.edges, σ e = 0) →
    bodyWith δ loop σ (fun _ => 1) T = (TL.stableStrands δ).cup ^ T.leaves.count i
  | .leaf h t, h0 => by
    rw [bodyWith, one_mul, EdgeTree.forkState, h0 h.1 (List.mem_singleton_self _), leaves,
      List.count_singleton, hσ]
    by_cases ht : t = i
    · subst ht
      simp [StrandShift.arcCup_succ]
    · simp [ht, Pi.single_eq_of_ne (hinj.ne ht)]
  | .node h l r, h0 => by
    have hl : ∀ e ∈ l.edges, σ e = 0 := fun e he =>
      h0 e (List.mem_cons_of_mem _ (List.mem_append_left _ he))
    have hr : ∀ e ∈ r.edges, σ e = 0 := fun e he =>
      h0 e (List.mem_cons_of_mem _ (List.mem_append_right _ he))
    rw [bodyWith, bodyWith_single hinj i hσ l hl, bodyWith_single hinj i hσ r hr,
      EdgeTree.forkState, hl _ l.label_mem_edges, hr _ r.label_mem_edges,
      h0 h.1 List.mem_cons_self, leaves, List.count_append, pow_add]
    simp

namespace BHMVPlanar

variable {nV : ℕ} {A : ℂˣ} {δ : ℂ}

/-- **One loop coloured `1`.**  The sum of the states is the vector of that loop. -/
theorem sum_smul_rowVector_rootState_single (hδA : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
    (hδ0 : δ ≠ 0) {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}
    {slot : Fin nE → Bool → Fin 3} (hI : LollipopIncidence ends loop slot)
    {L R : EdgeTree nE g} (hL : L.Hangs ends loop slot) (hR : R.Hangs ends loop slot)
    (hLR : R.label = (L.label.1, !L.label.2)) (π : Fin g ≃ Fin g) (i : Fin g) {σ : Fin nE → ℕ}
    (hσ : σ = Pi.single (loop i) 1) :
    ∑ D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e),
        (∏ e, (TemperleyLiebB.TL.basis ℂ δ (σ e)).repr
          (TemperleyLiebB.jonesWenzl ℂ δ (σ e)) (D e)) •
        rowVector A hδ0 (fun t => σ (loop (π t))) (EdgeTree.rootState δ loop σ D L R) =
      loopVector A hδ0 (π.symm i) := by
  classical
  have hδq : δ = -qInt (A ^ 2) 2 := hδA.trans (neg_qInt_sq_two A)
  have hΔ : ∀ e, ∀ j, j < σ e → IsUnit ((Polynomial.Chebyshev.S ℂ j).eval δ) := fun e j hj =>
    WRT.isUnit_chebyshevS_single δ i e j (hσ ▸ hj)
  have hle : ∀ e, σ e ≤ 1 := fun e => by
    rw [hσ, Pi.single_apply]
    split_ifs <;> omega
  have h0 : ∀ T : EdgeTree nE g, T.Hangs ends loop slot → ∀ e ∈ T.edges, σ e = 0 :=
    fun T hT e he => by
      rw [hσ]
      exact Pi.single_eq_of_ne
        (fun h => LollipopIncidence.notMem_of_mem_edges hT he ⟨i, h.symm⟩) 1
  rw [← sum_congr rfl fun D _ => map_smul (rowVector A hδ0 fun t => σ (loop (π t)))
      (∏ e, (TemperleyLiebB.TL.basis ℂ δ (σ e)).repr
        (TemperleyLiebB.jonesWenzl ℂ δ (σ e)) (D e)) (EdgeTree.rootState δ loop σ D L R),
    ← map_sum, EdgeTree.sum_smul_rootState L R
      (EdgeTree.count_bodyEdges_eq_one hI hL hR hLR) _ _
      fun e => TemperleyLiebB.sum_repr_jonesWenzl (hΔ e),
    show TL.reflectLin δ (σ L.label.1) (TL.jonesWenzl δ (σ L.label.1)).asHom =
        (TL.jonesWenzl δ (σ L.label.1)).asHom from
      (TL.isJonesWenzl_jonesWenzl
        fun j _ hj => hΔ L.label.1 j hj).isInternalClasp.reflectLin_eq]
  simp only [← TL.projection_stableStrands (A ^ 2) hδq]
  have hP : ∀ e, (TL.stableStrands δ).projection (A ^ 2) (σ e) = 1 := fun e => by
    obtain h | h : σ e = 0 ∨ σ e = 1 := by have := hle e; omega
    all_goals simp [h]
  have hcount : L.leaves.count i + R.leaves.count i = 1 := by
    rw [← List.count_append]
    exact List.count_eq_one_of_mem (hI.leaves_nodup hL hR hLR) (hI.mem_leaves hL hR hLR i)
  simp only [hP, EdgeTree.bodyWith_single hI.loop_injective i hσ L (h0 L hL),
    EdgeTree.bodyWith_single hI.loop_injective i hσ R (h0 R hR),
    h0 L hL _ L.label_mem_edges, StrandShift.sh_zero, StrandShift.arcCup_zero,
    StrandShift.projection_zero, mul_one,
    ← pow_add, hcount, pow_one]
  rw [loopVector]
  congr 2
  funext t
  rw [hσ, Pi.single_apply, Pi.single_apply]
  simp only [hI.loop_injective.eq_iff, ← Equiv.eq_symm_apply]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {m : ℕ}
  {G : _root_.Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- **Half the sticks on the loops.**  The sum of the states is the vector of the coloured
tree. -/
theorem sum_smul_rowVector_rootState_halfStick (hm : 1 ≤ m)
    (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)
    (hG : WRT.IsClosedLollipopShape G loop) {slot : Fin nE → Bool → Fin 3}
    (hI : LollipopIncidence G.ends loop slot) {L R : EdgeTree nE g}
    (hL : L.Hangs G.ends loop slot) (hR : R.Hangs G.ends loop slot)
    (hLR : R.label = (L.label.1, !L.label.2)) (π : Fin g ≃ Fin g)
    (hπ : L.leaves ++ R.leaves = List.ofFn π)
    (E : WRT.lollipopColourings G loop (2 * m + 1) ≃
      TreeColouring (Bracketing.node L.shape R.shape) m g)
    (hE : ∀ σ : WRT.lollipopColourings G loop (2 * m + 1),
      (∀ t : Fin g, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t))) ∧
      (E σ).1.2 = .node 0 (L.colour σ.1) (R.colour σ.1) ∧
      ∀ t : Fin g, (E σ).1.2.leafColour t = WRT.stickColour G loop σ.1 (π t))
    (σ : WRT.lollipopColourings G loop (2 * m + 1)) {c : Fin nE → ℕ}
    (hc : c = WRT.halfStickColouring G loop σ.1) :
    ∑ D : ∀ e, TemperleyLiebB.Diagram (c e) (c e),
        (∏ e, (TemperleyLiebB.TL.basis ℂ δ (c e)).repr
          (TemperleyLiebB.jonesWenzl ℂ δ (c e)) (D e)) •
        rowVector A hδ0 (fun t => c (loop (π t))) (EdgeTree.rootState δ loop c D L R) =
      treeVector A hδ0 (E σ).halfLoops (E σ).1.2 := by
  classical
  let τ : WRT.lollipopColourings G loop (2 * m + 1) :=
    ⟨c, hc ▸ WRT.halfStickColouring_mem hG σ.2⟩
  obtain ⟨hloops, htree, hleaf⟩ := hE σ
  have htree' : (E σ).1.2 = .node 0 (L.colour c) (R.colour c) := by
    rw [htree, hc, LollipopIncidence.colour_halfStickColouring σ.1 hL,
      LollipopIncidence.colour_halfStickColouring σ.1 hR]
  have ha : ∀ t, ((E σ).halfLoops t : ℕ) = c (loop (π t)) := fun t => by
    rw [hc, WRT.halfStickColouring_loop hG, ← hleaf t]
    rfl
  obtain ⟨hloopτ, hτ, -⟩ := hE τ
  have haτ : (E σ).halfLoops = (E τ).1.1 :=
    funext fun t => Fin.ext ((ha t).trans (hloopτ t).symm)
  have hmem := (Bracketing.mem_colourings.1 (E τ).2.1).2.2.1
  rw [hτ] at hmem
  simp only [← ha]
  rw [htree']
  refine sum_smul_rowVector_rootState hm hord hδ hδ0 hI hL hR hLR π hπ c _ ha hmem fun t => ?_
  have := (E τ).2.2 t t.isLt
  rw [hτ, ← haτ, loopsExt, dif_pos t.isLt] at this
  exact this

end BHMVPlanar

end Canon

end
