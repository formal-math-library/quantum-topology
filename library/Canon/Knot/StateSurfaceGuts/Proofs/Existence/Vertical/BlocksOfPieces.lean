/-
Blocks from the regions and the strips of a bundle piece.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Parabolic
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Strips
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Orient
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Reindex
import Canon.Lemmas.SkeinStructure.Guts.Arcs.SquareChart
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Traces
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Blocks from regions and strips

A piece is cut by the discs into regions, each a product of a disc with the interval, and into
strips times the thickness of the slabs.  Read in the coordinate across the strip and the height in
the slab a strip is a block too, and it is glued to the regions along its two ends on the sides of
its disc.  The lines of the piece in the parabolic part are the marked ones, and further chords in
the strips and vertical squares in the regions are whole lines over proper arcs.

## Main results

* `SkeinStructure.Guts.exists_preBlocks_of_pieces`
* `SkeinStructure.Guts.exists_blocks_of_pieces`
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The block of a strip: across the strip and the height in the slab make the disc. -/
def stripBlock (D : DiscSystem P m) (i : Fin m) (G : C(I × I, closedBall (0 : ℂ) 1))
    (ψ : I × I ≃ₜ closedBall (0 : ℂ) 1) : C(closedBall (0 : ℂ) 1 × I, X) :=
  ⟨fun q => D.slab i (G ((ψ.symm q.1).1, q.2), 2 * ((ψ.symm q.1).2 : ℝ) - 1),
    (D.isOpenEmbedding_slab i).continuous.comp (by fun_prop)⟩

/-- The block of a strip in its coordinates. -/
theorem stripBlock_apply (i : Fin m) (G : C(I × I, closedBall (0 : ℂ) 1))
    (ψ : I × I ≃ₜ closedBall (0 : ℂ) 1) (a t u : I) :
    stripBlock D i G ψ (ψ (a, t), u) = D.slab i (G (a, u), 2 * (t : ℝ) - 1) := by
  simp [stripBlock]

/-- A height in the closed middle of a slab is at most two. -/
theorem abs_two_mul_sub_one_le (t : I) : |2 * (t : ℝ) - 1| ≤ 2 :=
  abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The two sides are within height two. -/
theorem abs_height_le_two (b : Bool) : |DiscSystem.height b| ≤ 2 := by
  cases b <;> norm_num [DiscSystem.height]

/-- A turned height is an end exactly when the height is one. -/
theorem turnHeight_ne {f : Bool} {u : I} (h0 : u ≠ 0) (h1 : u ≠ 1) :
    turnHeight f u ≠ 0 ∧ turnHeight f u ≠ 1 := by
  cases f
  · exact ⟨h0, h1⟩
  · exact ⟨fun h => h1 (unitInterval.symm_eq_zero.1 h), fun h => h0 (unitInterval.symm_eq_one.1 h)⟩

variable {C R W : Set X}

/-- A side of a strip: a chord of the frontier or a gap. -/
def IsStripSide (K : Chords D (frontier C ∪ R)) (i : Fin m) (G : C(I × I, closedBall (0 : ℂ) 1))
    (e : I) : Prop :=
  (∃ k, K.disc k = i ∧ D.slab i (K.chord k 0, 0) ∈ frontier C ∧
    ((∀ u, G (e, u) = K.chord k u) ∨ ∀ u, G (e, u) = K.chord k (unitInterval.symm u))) ∨
  ∃ j, (∀ u, G (e, u) = D.gapArc i j u) ∨
    ∀ u, G (e, u) = D.gapArc i j (unitInterval.symm u)

namespace Chords

variable (K : Chords D (frontier C ∪ R)) (hR : IsClosed R) (hCR : Disjoint (frontier C) R)
  {i : Fin m} {G : C(I × I, closedBall (0 : ℂ) 1)} {e : I} (hside : IsStripSide K i G e)

include hR hCR hside in
/-- A side of a strip is in the frontier or in the parabolic part. -/
theorem slab_mem_of_side (u : I) {t : ℝ} (ht : |t| ≤ 2) :
    D.slab i (G (e, u), t) ∈ frontier C ∪ parabolic P := by
  rcases hside with ⟨k, rfl, hk, h⟩ | ⟨j, h⟩
  · have key : ∀ v, D.slab (K.disc k) (K.chord k v, t) ∈ frontier C := fun v =>
      (K.slab_chord_mem_frontier_iff hR hCR ⟨k, rfl⟩ v ht).2 hk
    rcases h with h | h <;> rw [h] <;> exact Or.inl (key _)
  · rcases h with h | h <;> rw [h] <;> exact Or.inr (DiscSystem.slab_gapArc_mem i j _ t).1

include hR hCR hside in
/-- A side of a strip misses the other chords. -/
theorem slab_notMem_of_side {u : I} (hu0 : u ≠ 0) (hu1 : u ≠ 1) {t : ℝ} (ht : |t| ≤ 2) :
    D.slab i (G (e, u), t) ∉ R := by
  intro hmem
  rcases hside with ⟨k, rfl, hk, h⟩ | ⟨j, h⟩
  · refine disjoint_left.1 hCR ?_ hmem
    rcases h with h | h <;> rw [h] <;>
      exact (K.slab_chord_mem_frontier_iff hR hCR ⟨k, rfl⟩ _ ht).2 hk
  · obtain ⟨w, hw0, hw1, hG⟩ : ∃ w : I, w ≠ 0 ∧ w ≠ 1 ∧ G (e, u) = D.gapArc i j w := by
      rcases h with h | h
      · exact ⟨u, hu0, hu1, h u⟩
      · exact ⟨_, fun e' => hu1 (unitInterval.symm_eq_zero.1 e'),
          fun e' => hu0 (unitInterval.symm_eq_one.1 e'), h u⟩
    obtain ⟨k, rfl, v, hv⟩ := (K.slab_mem_iff i _ t ht).1 (Or.inr hmem)
    rw [← hv] at hG
    have hP := DiscSystem.slab_gapArc_mem (D := D) (K.disc k) j w t
    rw [← hG] at hP
    have hn : ‖(K.chord k v : ℂ)‖ = 1 := by rw [hG]; exact Circle.norm_coe _
    exact (hP.2.1 ((D.slab_mem_iff _ _).2
      ⟨hn, (K.im_pos k v ((K.norm_chord k v).1 hn)).le⟩)).elim hw0 hw1

include hR hCR in
/-- **The further chords in a strip** are whole lines over upright segments of its block. -/
theorem exists_arcs_stripBlock (hGi : Function.Injective G)
    (hGf : ∀ p, D.slab i (G p, 0) ∈ frontier C → p.1 = 0 ∨ p.1 = 1)
    (hGc : ∀ k, K.disc k = i → (range (K.chord k) ∩ range G).Nonempty →
      D.slab i (K.chord k 0, 0) ∉ frontier C →
      ∃ a : I, a ≠ 0 ∧ a ≠ 1 ∧ range (K.chord k) = range fun u => G (a, u))
    (ψ : I × I ≃ₜ closedBall (0 : ℂ) 1)
    (hψn : ∀ p, ‖(ψ p : ℂ)‖ = 1 ↔ (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1) :
    ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)), (∀ l, IsProperArc (γ l)) ∧
      Pairwise (fun l l' => Disjoint (range (γ l)) (range (γ l'))) ∧
      (∀ l t, ∀ e t' : I, e = 0 ∨ e = 1 → γ l t ≠ ψ (e, t')) ∧
      stripBlock D i G ψ ⁻¹' R = (⋃ l, range (γ l)) ×ˢ univ := by
  classical
  let A : Set I := {a | a ≠ 0 ∧ a ≠ 1 ∧
    ∃ k, K.disc k = i ∧ range (K.chord k) = range fun u => G (a, u)}
  have hA : A.Finite := by
    refine (finite_iUnion fun k =>
      (Subsingleton.finite (s := {a : I | range (K.chord k) = range fun u => G (a, u)})
        ?_)).subset fun a ha => mem_iUnion.2 ⟨_, ha.2.2.choose_spec.2⟩
    intro a (ha : range (K.chord k) = _) a' (ha' : range (K.chord k) = _)
    obtain ⟨u, hu⟩ := (ha.symm.trans ha').subset (mem_range_self (0 : I))
    exact (congrArg Prod.fst (hGi hu)).symm
  have : Fintype A := hA.fintype
  let γ : Fin (Fintype.card A) → C(I, closedBall (0 : ℂ) 1) := fun l =>
    ⟨fun t => ψ ((((Fintype.equivFin A).symm l) : I), t), by fun_prop⟩
  refine ⟨_, γ, fun l => ⟨?_, fun t => ?_⟩, fun l l' hll => ?_, fun l t e t' he h => ?_, ?_⟩
  · exact (γ l).continuous.isClosedEmbedding (fun t t' h =>
      congrArg Prod.snd (ψ.injective h)) |>.isEmbedding
  · obtain ⟨h0, h1, -⟩ := ((Fintype.equivFin A).symm l).2
    refine (hψn _).trans ⟨?_, fun h => Or.inr h⟩
    rintro ((h | h) | h)
    exacts [absurd h h0, absurd h h1, h]
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨t', h⟩
    exact hll ((Fintype.equivFin A).symm.injective
      (Subtype.ext (congrArg Prod.fst (ψ.injective h)).symm))
  · obtain ⟨h0, h1, -⟩ := ((Fintype.equivFin A).symm l).2
    have := congrArg Prod.fst (ψ.injective h)
    simp only at this
    rcases he with rfl | rfl
    exacts [h0 this, h1 this]
  · ext ⟨z, u⟩
    obtain ⟨⟨a, t⟩, rfl⟩ := ψ.surjective z
    have habs := abs_two_mul_sub_one_le t
    simp only [mem_preimage, mem_prod, mem_univ, and_true, mem_iUnion, mem_range, γ,
      ContinuousMap.coe_mk, ψ.injective.eq_iff, Prod.mk.injEq, stripBlock_apply]
    constructor
    · intro hmem
      obtain ⟨k, hk, hv⟩ := (K.slab_mem_iff _ _ _ habs).1 (Or.inr hmem)
      obtain ⟨v, hv'⟩ := id hv
      have hnf : D.slab i (K.chord k 0, 0) ∉ frontier C := fun hf =>
        disjoint_left.1 hCR (hv' ▸ (K.slab_chord_mem_frontier_iff hR hCR ⟨k, hk⟩ v habs).2 hf) hmem
      obtain ⟨a', h0, h1, ha'⟩ := hGc k hk ⟨_, hv, mem_range_self _⟩ hnf
      obtain ⟨u', hu'⟩ := ha'.subset hv
      obtain rfl : a' = a := congrArg Prod.fst (hGi hu')
      exact ⟨Fintype.equivFin A ⟨a', h0, h1, k, hk, ha'⟩, t, by simp, rfl⟩
    · rintro ⟨l, t', ha, rfl⟩
      obtain ⟨h0, h1, k, hk, hr⟩ := ((Fintype.equivFin A).symm l).2
      rw [ha] at h0 h1 hr
      refine ((K.slab_mem_iff _ _ _ habs).2
        ⟨k, hk, hr.symm.subset (mem_range_self u)⟩).resolve_left fun hf => ?_
      rcases hGf (a, u) ((K.slab_mem_frontier_iff hR hCR (by norm_num)).2
        ((K.slab_mem_frontier_iff hR hCR habs).1 hf)) with h | h
      exacts [h0 h, h1 h]

end Chords

section Pieces

variable {ρ N : ℕ} (di : Fin N → Fin m) (G : Fin N → C(I × I, closedBall (0 : ℂ) 1))
  (ψ : I × I ≃ₜ closedBall (0 : ℂ) 1) (g : Fin ρ → C(closedBall (0 : ℂ) 1 × I, X))
  (reg : Fin N → Bool → Fin ρ) (θ θ' : Fin N → Bool → ℝ) (f : Fin N → Bool → Bool)

/-- The blocks of the regions and of the strips. -/
def pieceBlock (D : DiscSystem P m) : Fin ρ ⊕ Fin N → C(closedBall (0 : ℂ) 1 × I, X) :=
  Sum.elim g fun s => stripBlock D (di s) (G s) ψ

/-- The block of an arc: a strip has the first arc of a pair, a region the second. -/
def pieceOwner : (Fin N × Bool) × Bool → Fin ρ ⊕ Fin N :=
  fun j => bif j.2 then .inl (reg j.1.1 j.1.2) else .inr j.1.1

/-- The first angle of an arc: on a strip that of the bottom or the top of the square. -/
def pieceFirst : (Fin N × Bool) × Bool → ℝ :=
  fun j => bif j.2 then θ j.1.1 j.1.2 else bif j.1.2 then 3 * π / 2 else 0

/-- The last angle of an arc. -/
def pieceLast : (Fin N × Bool) × Bool → ℝ :=
  fun j => bif j.2 then θ' j.1.1 j.1.2 else bif j.1.2 then π else π / 2

variable {di G ψ g reg θ θ' f}

variable (hψ0 : ∀ a, ψ (a, 0) = rimArc 0 (π / 2) a)
  (hψ1 : ∀ a, ψ (a, 1) = rimArc (3 * π / 2) π a)

include hψ0 hψ1 in
/-- A point on an arc of a strip. -/
theorem rimArc_piece_false (s : Fin N) (b : Bool) (a : I) :
    rimArc (pieceFirst θ ((s, b), false)) (pieceLast θ' ((s, b), false)) a =
      ψ (a, if b then 1 else 0) := by
  cases b <;> simp [pieceFirst, pieceLast, hψ0, hψ1]

/-- The end of a strip on a side. -/
theorem stripBlock_end (s : Fin N) (b : Bool) (a u : I) :
    stripBlock D (di s) (G s) ψ (ψ (a, if b then 1 else 0), u) = D.side (di s) b (G s (a, u)) := by
  rw [stripBlock_apply]
  cases b <;> norm_num [DiscSystem.side, DiscSystem.height]

variable (hGi : ∀ s, Function.Injective (G s))
  (hGd : Pairwise fun s s' => di s = di s' → Disjoint (range (G s)) (range (G s')))

include hGi hGd in
/-- A point of the slabs over the strips has one strip and one place in it. -/
theorem eq_of_slab_strip_eq {s s' : Fin N} {p p' : I × I} {t t' : ℝ}
    (h : D.slab (di s) (G s p, t) = D.slab (di s') (G s' p', t')) : s = s' ∧ p = p' ∧ t = t' := by
  have he : di s = di s' := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint_range hne) (mem_range_self _) ⟨_, h.symm⟩
  rw [← he] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((D.isOpenEmbedding_slab _).injective h)
  obtain rfl : s = s' := by
    by_contra hne
    exact disjoint_left.1 (hGd hne he) (mem_range_self p) ⟨p', h1.symm⟩
  exact ⟨rfl, hGi s h1, h2⟩

variable (hgi : ∀ r, Function.Injective (g r))
  (hgd : Pairwise fun r r' => Disjoint (range (g r)) (range (g r')))
  (hgcut : ∀ r p, g r p ∈ D.cut)
  (hend : ∀ s b a u, g (reg s b) (rimArc (θ s b) (θ' s b) a, u) =
    D.side (di s) b (G s (a, turnHeight (f s b) u)))

include hgi hgd in
/-- A point of the regions has one region and one place in it. -/
theorem eq_of_region_eq {r r' : Fin ρ} {p p' : closedBall (0 : ℂ) 1 × I}
    (h : g r p = g r' p') : r = r' ∧ p = p' := by
  obtain rfl : r = r' := by
    by_contra hne
    exact disjoint_left.1 (hgd hne) (mem_range_self p) ⟨p', h.symm⟩
  exact ⟨rfl, hgi r h⟩

include hend in
/-- The end of a strip in the region beside it. -/
theorem region_end (s : Fin N) (b : Bool) (a u : I) :
    g (reg s b) (rimArc (θ s b) (θ' s b) a, turnHeight (f s b) u) =
      D.side (di s) b (G s (a, u)) := by
  rw [hend, turnHeight_turnHeight]

include hψ0 hψ1 hend in
/-- The pairs are glued. -/
theorem piece_glue (J : (Fin N × Bool) × Bool) (t u : I) :
    pieceBlock di G ψ g D (pieceOwner reg J) (rimArc (pieceFirst θ J) (pieceLast θ' J) t, u) =
      pieceBlock di G ψ g D (pieceOwner reg (J.1, !J.2))
        (rimArc (pieceFirst θ (J.1, !J.2)) (pieceLast θ' (J.1, !J.2)) t,
          turnHeight (f J.1.1 J.1.2) u) := by
  obtain ⟨⟨s, b⟩, _ | _⟩ := J
  · rw [rimArc_piece_false hψ0 hψ1]
    exact (stripBlock_end s b t u).trans (region_end hend s b t u).symm
  · simp only [Bool.not_true]
    rw [rimArc_piece_false hψ0 hψ1]
    exact (hend s b t u).trans (stripBlock_end s b t _).symm

include hψ0 hψ1 hGi hGd hend in
/-- The arcs on one block do not meet. -/
theorem piece_disjoint_arcs {J J' : (Fin N × Bool) × Bool} (hne : J ≠ J')
    (ho : pieceOwner reg J = pieceOwner reg J') :
    Disjoint (range (rimArc (pieceFirst θ J) (pieceLast θ' J)))
      (range (rimArc (pieceFirst θ J') (pieceLast θ' J'))) := by
  obtain ⟨⟨s, b⟩, o⟩ := J
  obtain ⟨⟨s', b'⟩, o'⟩ := J'
  refine disjoint_left.2 ?_
  rintro _ ⟨a, rfl⟩ ⟨a', ha⟩
  cases o <;> cases o'
  · obtain rfl : s = s' := by simpa [pieceOwner] using ho
    rw [rimArc_piece_false hψ0 hψ1, rimArc_piece_false hψ0 hψ1] at ha
    have := (Prod.ext_iff.1 (ψ.injective ha)).2
    cases b <;> cases b' <;> simp_all
  · simp [pieceOwner] at ho
  · simp [pieceOwner] at ho
  · have ho' : reg s b = reg s' b' := by simpa [pieceOwner] using ho
    have h : g (reg s b) (rimArc (θ s b) (θ' s b) a, 0) =
        g (reg s' b') (rimArc (θ s' b') (θ' s' b') a', 0) := by
      rw [ho']; exact congrArg (fun z => g (reg s' b') (z, (0 : I))) ha.symm
    rw [hend, hend] at h
    obtain ⟨rfl, -, hb⟩ := eq_of_slab_strip_eq hGi hGd h
    cases b <;> cases b' <;> first | exact hne rfl | norm_num [DiscSystem.height] at hb

include hgi hgd hgcut hend in
/-- A region meets the block of a strip in an end of the strip only. -/
theorem exists_end_of_region_eq {r : Fin ρ} {s : Fin N} {p q : closedBall (0 : ℂ) 1 × I}
    (h : g r p = stripBlock D (di s) (G s) ψ q) :
    ∃ b a, r = reg s b ∧ p.1 = rimArc (θ s b) (θ' s b) a ∧
      q.1 = ψ (a, if b then 1 else 0) ∧ p.2 = turnHeight (f s b) q.2 := by
  obtain ⟨⟨a, t⟩, hq⟩ := ψ.surjective q.1
  rw [show q = (ψ (a, t), q.2) from Prod.ext hq.symm rfl, stripBlock_apply] at h
  have hcut : D.slab (di s) (G s (a, q.2), 2 * (t : ℝ) - 1) ∈ D.cut := h ▸ hgcut r p
  rw [DiscSystem.slab_mem_cut_iff, mem_Ioo, not_and_or, not_lt, not_lt] at hcut
  obtain ⟨b, ht, hb⟩ : ∃ b : Bool, t = (if b then 1 else 0) ∧
      2 * (t : ℝ) - 1 = DiscSystem.height b := by
    rcases hcut with hc | hc
    · have ht : (t : ℝ) = 0 := by linarith [t.2.1]
      exact ⟨false, Subtype.ext ht, by simp [DiscSystem.height, ht]⟩
    · have ht : (t : ℝ) = 1 := by linarith [t.2.2]
      exact ⟨true, Subtype.ext ht, by norm_num [DiscSystem.height, ht]⟩
  rw [hb] at h
  obtain ⟨hr, hp⟩ := eq_of_region_eq hgi hgd (h.trans (region_end hend s b a q.2).symm)
  exact ⟨b, a, hr, congrArg Prod.fst hp, by rw [← hq, ht], congrArg Prod.snd hp⟩

include hψ0 hψ1 hGi hGd hgi hgd hgcut hend in
/-- Only the gluing identifies points. -/
theorem piece_eq (r r' : Fin ρ ⊕ Fin N) (p p' : closedBall (0 : ℂ) 1 × I)
    (h : pieceBlock di G ψ g D r p = pieceBlock di G ψ g D r' p') : (r = r' ∧ p = p') ∨
      ∃ (J : (Fin N × Bool) × Bool) (t : I), r = pieceOwner reg J ∧
        p.1 = rimArc (pieceFirst θ J) (pieceLast θ' J) t ∧ r' = pieceOwner reg (J.1, !J.2) ∧
        p'.1 = rimArc (pieceFirst θ (J.1, !J.2)) (pieceLast θ' (J.1, !J.2)) t ∧
        p'.2 = turnHeight (f J.1.1 J.1.2) p.2 := by
  rcases r with r | s <;> rcases r' with r' | s'
  · obtain ⟨rfl, rfl⟩ := eq_of_region_eq hgi hgd h
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨b, a, hr, hp, hq, hu⟩ := exists_end_of_region_eq hgi hgd hgcut hend h
    refine Or.inr ⟨((s', b), true), a, congrArg Sum.inl hr, hp, rfl,
      hq.trans (rimArc_piece_false hψ0 hψ1 s' b a).symm, ?_⟩
    rw [hu, turnHeight_turnHeight]
  · obtain ⟨b, a, hr, hp, hq, hu⟩ := exists_end_of_region_eq hgi hgd hgcut hend h.symm
    exact Or.inr ⟨((s, b), false), a, rfl, hq.trans (rimArc_piece_false hψ0 hψ1 s b a).symm,
      congrArg Sum.inl hr, hp, hu⟩
  · obtain ⟨⟨a, t⟩, hq⟩ := ψ.surjective p.1
    obtain ⟨⟨a', t'⟩, hq'⟩ := ψ.surjective p'.1
    have hp : p = (ψ (a, t), p.2) := Prod.ext hq.symm rfl
    have hp' : p' = (ψ (a', t'), p'.2) := Prod.ext hq'.symm rfl
    simp only [pieceBlock, Sum.elim_inr] at h
    rw [hp, hp', stripBlock_apply, stripBlock_apply] at h
    obtain ⟨rfl, hau, ht⟩ := eq_of_slab_strip_eq hGi hGd h
    obtain ⟨rfl, hu⟩ := Prod.ext_iff.1 hau
    obtain rfl : t = t' := Subtype.ext (by linarith)
    exact Or.inl ⟨rfl, by rw [hp, hp', show p.2 = p'.2 from hu]⟩

include hψ0 hψ1 hend in
/-- The inner lines of the arcs are off the boundary at their middles. -/
theorem piece_inner_notMem (hGn : ∀ s p, ‖(G s p : ℂ)‖ = 1 →
      (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1)
    (J : (Fin N × Bool) × Bool) {t u : I} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    pieceBlock di G ψ g D (pieceOwner reg J) (rimArc (pieceFirst θ J) (pieceLast θ' J) t, u) ∉
      TopManifold.boundary 3 X := by
  obtain ⟨⟨s, b⟩, o⟩ := J
  have key : ∀ v, v ≠ 0 → v ≠ 1 → D.side (di s) b (G s (t, v)) ∉ TopManifold.boundary 3 X := by
    intro v hv0 hv1 hmem
    rcases hGn s (t, v) ((D.slab_mem_boundary_iff _ _).1 hmem) with (h | h) | h | h
    exacts [ht0 h, ht1 h, hv0 h, hv1 h]
  cases o
  · rw [rimArc_piece_false hψ0 hψ1]
    exact fun h => key u hu0 hu1
      ((stripBlock_end (D := D) (di := di) (G := G) (ψ := ψ) s b t u) ▸ h)
  · exact fun h => key _ (turnHeight_ne hu0 hu1).1 (turnHeight_ne hu0 hu1).2 ((hend s b t u) ▸ h)

variable (K : Chords D (frontier C ∪ R)) (hR : IsClosed R) (hCR : Disjoint (frontier C) R)
  (hGf : ∀ s p, D.slab (di s) (G s p, 0) ∈ frontier C → p.1 = 0 ∨ p.1 = 1)
  (hGs : ∀ s (e : I), e = 0 ∨ e = 1 → IsStripSide K (di s) (G s) e)
  (hψn : ∀ p, ‖(ψ p : ℂ)‖ = 1 ↔ (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1)

include hψ0 hψ1 hend hR hCR hGf hψn K in
/-- The frontier is on free lines only. -/
theorem piece_frontier (hgin : ∀ r p, ‖(p.1 : ℂ)‖ < 1 → g r p ∉ frontier C)
    (r : Fin ρ ⊕ Fin N) (z : closedBall (0 : ℂ) 1) (u : I)
    (h : pieceBlock di G ψ g D r (z, u) ∈ frontier C) :
    ‖(z : ℂ)‖ = 1 ∧ ∀ J, pieceOwner reg J = r →
      ∀ t, rimArc (pieceFirst θ J) (pieceLast θ' J) t = z → t = 0 ∨ t = 1 := by
  rcases r with r | s
  · refine ⟨(mem_closedBall_zero_iff.1 z.2).eq_or_lt.resolve_right fun hz =>
      hgin r (z, u) hz h, ?_⟩
    rintro ⟨⟨s, b⟩, _ | _⟩ hJ t rfl
    · simp [pieceOwner] at hJ
    · obtain rfl : reg s b = r := by simpa [pieceOwner] using hJ
      have h' : D.side (di s) b (G s (t, turnHeight (f s b) u)) ∈ frontier C := hend s b t u ▸ h
      exact hGf s (t, turnHeight (f s b) u) ((K.slab_mem_frontier_iff hR hCR (by norm_num)).2
        ((K.slab_mem_frontier_iff hR hCR (abs_height_le_two b)).1 h'))
  · obtain ⟨⟨a, t⟩, rfl⟩ := ψ.surjective z
    simp only [pieceBlock, Sum.elim_inr, stripBlock_apply] at h
    have ha : a = 0 ∨ a = 1 := hGf s (a, u) ((K.slab_mem_frontier_iff hR hCR (by norm_num)).2
      ((K.slab_mem_frontier_iff hR hCR (abs_two_mul_sub_one_le t)).1 h))
    refine ⟨(hψn _).2 (Or.inl ha), ?_⟩
    rintro ⟨⟨s', b⟩, _ | _⟩ hJ t' ht'
    · rw [rimArc_piece_false hψ0 hψ1] at ht'
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (ψ.injective ht')
      exact ha
    · simp [pieceOwner] at hJ

include hψ0 hψ1 hgi hgd hend hR hCR hGs hψn in
/-- A free line is in the frontier or in the parabolic part. -/
theorem piece_free (hgrim : ∀ r (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      (∀ u, g r (z, u) ∈ frontier C) ∨ (∀ u, g r (z, u) ∈ parabolic P) ∨
        ∃ s b, ∃ a : I, a ≠ 0 ∧ a ≠ 1 ∧ g r (z, 0) ∈ range fun u => D.side (di s) b (G s (a, u)))
    (r : Fin ρ ⊕ Fin N) (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1)
    (hz' : ∀ J, pieceOwner reg J = r →
      ∀ t, rimArc (pieceFirst θ J) (pieceLast θ' J) t = z → t = 0 ∨ t = 1) (u : I) :
    pieceBlock di G ψ g D r (z, u) ∈ frontier C ∪ parabolic P := by
  rcases r with r | s
  · rcases hgrim r z hz with h | h | ⟨s, b, a, h0, h1, v, hv⟩
    · exact Or.inl (h u)
    · exact Or.inr (h u)
    · obtain ⟨hr, hp⟩ := eq_of_region_eq hgi hgd (hv.symm.trans (region_end hend s b a v).symm)
      exact ((hz' ((s, b), true) (by simp [pieceOwner, hr]) a
        (congrArg Prod.fst hp).symm).elim h0 h1).elim
  · obtain ⟨⟨a, t⟩, rfl⟩ := ψ.surjective z
    have ha : a = 0 ∨ a = 1 := by
      rcases (hψn _).1 hz with h | h | h <;> simp only at h
      · exact h
      · exact hz' ((s, false), false) rfl a (by rw [rimArc_piece_false hψ0 hψ1, h]; rfl)
      · exact hz' ((s, true), false) rfl a (by rw [rimArc_piece_false hψ0 hψ1, h]; rfl)
    simp only [pieceBlock, Sum.elim_inr, stripBlock_apply]
    exact K.slab_mem_of_side hR hCR (hGs s a ha) _ (abs_two_mul_sub_one_le t)

include hψ0 hψ1 hend hR hCR hGi hGf hGs hψn in
/-- The further chords and the squares in the regions are whole lines. -/
theorem piece_arcs
    (hGc : ∀ s k, K.disc k = di s → (range (K.chord k) ∩ range (G s)).Nonempty →
      D.slab (di s) (K.chord k 0, 0) ∉ frontier C →
      ∃ a : I, a ≠ 0 ∧ a ≠ 1 ∧ range (K.chord k) = range fun u => G s (a, u))
    (hgR : ∀ r, ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)), (∀ i, IsProperArc (γ i)) ∧
      Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
      g r ⁻¹' R = (⋃ i, range (γ i)) ×ˢ univ)
    (r : Fin ρ ⊕ Fin N) :
    ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)), (∀ i, IsProperArc (γ i)) ∧
      Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
      (∀ i t, ∀ J, pieceOwner reg J = r →
        γ i t ≠ rimArc (pieceFirst θ J) (pieceLast θ' J) 0 ∧
        γ i t ≠ rimArc (pieceFirst θ J) (pieceLast θ' J) 1) ∧
      pieceBlock di G ψ g D r ⁻¹' R = (⋃ i, range (γ i)) ×ˢ univ := by
  rcases r with r | s
  · obtain ⟨n, γ, hγ, hγd, hpre⟩ := hgR r
    refine ⟨n, γ, hγ, hγd, fun i t J hJ => ?_, hpre⟩
    obtain ⟨⟨s, b⟩, _ | _⟩ := J
    · simp [pieceOwner] at hJ
    obtain rfl : reg s b = r := by simpa [pieceOwner] using hJ
    let mid : I := ⟨1 / 2, by norm_num⟩
    have hmid : mid ≠ 0 ∧ mid ≠ 1 := ⟨fun h => by simpa [mid] using congrArg Subtype.val h,
      fun h => by simpa [mid] using congrArg Subtype.val h⟩
    have key : ∀ e : I, e = 0 ∨ e = 1 → γ i t ≠ rimArc (θ s b) (θ' s b) e := by
      intro e he h
      have hmem : g (reg s b) (γ i t, mid) ∈ R := (hpre.symm.subset
        (show (γ i t, mid) ∈ (⋃ i, range (γ i)) ×ˢ univ from
          ⟨mem_iUnion.2 ⟨i, mem_range_self t⟩, mem_univ _⟩) :)
      rw [h, hend] at hmem
      exact K.slab_notMem_of_side hR hCR (hGs s e he) (turnHeight_ne hmid.1 hmid.2).1
        (turnHeight_ne hmid.1 hmid.2).2 (abs_height_le_two b) hmem
    exact ⟨key 0 (Or.inl rfl), key 1 (Or.inr rfl)⟩
  · obtain ⟨n, γ, hγ, hγd, hγe, hpre⟩ :=
      K.exists_arcs_stripBlock hR hCR (hGi s) (hGf s) (hGc s) ψ hψn
    refine ⟨n, γ, hγ, hγd, fun i t J hJ => ?_, hpre⟩
    obtain ⟨⟨s', b⟩, _ | _⟩ := J
    · obtain rfl : s' = s := by simpa [pieceOwner] using hJ
      rw [rimArc_piece_false hψ0 hψ1, rimArc_piece_false hψ0 hψ1]
      exact ⟨hγe i t 0 _ (Or.inl rfl), hγe i t 1 _ (Or.inr rfl)⟩
    · simp [pieceOwner] at hJ

end Pieces

/-- **Blocks from regions and strips**, up to orientation. -/
theorem exists_preBlocks_of_pieces (hpb : parabolic P ⊆ TopManifold.boundary 3 X)
    (hR : IsClosed R) (hCR : Disjoint (frontier C) R) (hCP : Disjoint (frontier C) (parabolic P))
    (K : Chords D (frontier C ∪ R)) (hWC : W ⊆ C)
    (hint : ∀ y ∈ W, y ∈ interior C → y ∈ interior W)
    (hWslab : ∀ i v (t : ℝ), |t| ≤ 1 → (D.slab i (v, t) ∈ W ↔ D.slab i (v, 0) ∈ W))
    {N : ℕ} (di : Fin N → Fin m) (G : Fin N → C(I × I, closedBall (0 : ℂ) 1))
    (hGi : ∀ s, Function.Injective (G s))
    (hGd : Pairwise fun s s' => di s = di s' → Disjoint (range (G s)) (range (G s')))
    (hGW : ∀ i v, D.slab i (v, 0) ∈ W ↔ ∃ s, di s = i ∧ v ∈ range (G s))
    (hGe : ∀ s p, G s p ∈ D.edges (di s) ↔ p.2 = 0 ∨ p.2 = 1)
    (hGn : ∀ s p, ‖(G s p : ℂ)‖ = 1 → (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1)
    (hGf : ∀ s p, D.slab (di s) (G s p, 0) ∈ frontier C → p.1 = 0 ∨ p.1 = 1)
    (hGs : ∀ s (e : I), e = 0 ∨ e = 1 → IsStripSide K (di s) (G s) e)
    (hGc : ∀ s k, K.disc k = di s → (range (K.chord k) ∩ range (G s)).Nonempty →
      D.slab (di s) (K.chord k 0, 0) ∉ frontier C →
      ∃ a : I, a ≠ 0 ∧ a ≠ 1 ∧ range (K.chord k) = range fun u => G s (a, u))
    {ρ : ℕ} (g : Fin ρ → C(closedBall (0 : ℂ) 1 × I, X)) (hgi : ∀ r, Function.Injective (g r))
    (hgd : Pairwise fun r r' => Disjoint (range (g r)) (range (g r')))
    (hgW : ⋃ r, range (g r) = W ∩ D.cut) (hgP : ∀ r p, g r p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hgin : ∀ r p, ‖(p.1 : ℂ)‖ < 1 → g r p ∉ frontier C)
    (hgrim : ∀ r (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      (∀ u, g r (z, u) ∈ frontier C) ∨ (∀ u, g r (z, u) ∈ parabolic P) ∨
        ∃ s b, ∃ a : I, a ≠ 0 ∧ a ≠ 1 ∧ g r (z, 0) ∈ range fun u => D.side (di s) b (G s (a, u)))
    (hgside : ∀ s b, ∃ r θ θ', ∃ f : Bool, θ ≠ θ' ∧ |θ' - θ| < 2 * π ∧
      ∀ a u, g r (rimArc θ θ' a, u) = D.side (di s) b (G s (a, turnHeight f u)))
    (hgR : ∀ r, ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)), (∀ i, IsProperArc (γ i)) ∧
      Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
      g r ⁻¹' R = (⋃ i, range (γ i)) ×ˢ univ) :
    ∃ b k, ∃ B : PreBlocks P W b k, ∀ r, ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)),
      (∀ i, IsProperArc (γ i)) ∧
      Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
      (∀ i t, ∀ j, B.owner j = r →
        γ i t ≠ rimArc (B.first j) (B.last j) 0 ∧ γ i t ≠ rimArc (B.first j) (B.last j) 1) ∧
      B.block r ⁻¹' R = (⋃ i, range (γ i)) ×ˢ univ := by
  classical
  obtain ⟨ψ, hψ0, hψ1, hψn⟩ := exists_squareChart_rimArc
  choose reg θ θ' f hθ hθ' hend using hgside
  have hgcut : ∀ r p, g r p ∈ W ∩ D.cut := fun r p =>
    hgW.subset (mem_iUnion.2 ⟨r, mem_range_self p⟩)
  set blk := pieceBlock di G ψ g D with hblk
  have hblkW : ∀ r p, blk r p ∈ W := by
    rintro (r | s) ⟨z, u⟩
    · exact (hgcut r _).1
    · obtain ⟨⟨a, t⟩, rfl⟩ := ψ.surjective z
      simp only [hblk, pieceBlock, Sum.elim_inr, stripBlock_apply]
      exact (hWslab _ _ _ (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)).2
        ((hGW _ _).2 ⟨s, rfl, mem_range_self _⟩)
  have hinC : ∀ r z u, blk r (z, u) ∉ frontier C → blk r (z, u) ∈ interior W := fun r z u h =>
    hint _ (hblkW r _) (by
      by_contra hn
      exact h ⟨subset_closure (hWC (hblkW r _)), hn⟩)
  let mid : I := ⟨1 / 2, by norm_num⟩
  have hmid : mid ≠ 0 ∧ mid ≠ 1 := ⟨fun h => by simpa [mid] using congrArg Subtype.val h,
    fun h => by simpa [mid] using congrArg Subtype.val h⟩
  -- a marked point is off the inside of the arcs
  have hmarked : ∀ r z, blk r (z, mid) ∈ parabolic P → ∀ J, pieceOwner reg J = r →
      ∀ t, rimArc (pieceFirst θ J) (pieceLast θ' J) t = z → t = 0 ∨ t = 1 := by
    intro r z hp J hJ t ht
    by_contra! h
    refine piece_inner_notMem hψ0 hψ1 hend hGn J h.1 h.2 hmid.1 hmid.2 (hpb ?_)
    rw [hJ, ht]
    exact hp
  -- a free line is in one of the two parts as a whole
  have hline : ∀ r (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      (∀ J, pieceOwner reg J = r →
        ∀ t, rimArc (pieceFirst θ J) (pieceLast θ' J) t = z → t = 0 ∨ t = 1) →
      ∀ u, (blk r (z, mid) ∈ parabolic P → blk r (z, u) ∈ parabolic P) ∧
        (blk r (z, mid) ∉ parabolic P → blk r (z, u) ∈ frontier C) := by
    intro r z hz hz' u
    have hL : IsPreconnected (range fun v => blk r (z, v)) :=
      isPreconnected_range ((blk r).continuous.comp (Continuous.prodMk_right z))
    have hsub : (range fun v => blk r (z, v)) ⊆ frontier C ∪ parabolic P := range_subset_iff.2
      (piece_free hψ0 hψ1 hgi hgd hend K hR hCR hGs hψn hgrim r z hz hz')
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hL (frontier C) (parabolic P)
      isClosed_frontier isClosed_closure hsub (by rw [hCP.inter_eq, inter_empty]) with h | h
    · exact ⟨fun hp => absurd hp (disjoint_left.1 hCP (h ⟨mid, rfl⟩)), fun _ => h ⟨u, rfl⟩⟩
    · exact ⟨fun _ => h ⟨u, rfl⟩, fun hp => absurd (h ⟨mid, rfl⟩) hp⟩
  have hU : ⋃ r, range (blk r) = W := by
    refine Subset.antisymm (iUnion_subset fun r => range_subset_iff.2 (hblkW r)) fun y hy => ?_
    by_cases hcut : y ∈ D.cut
    · obtain ⟨r, hr⟩ := mem_iUnion.1 (hgW.symm.subset ⟨hy, hcut⟩)
      exact mem_iUnion.2 ⟨.inl r, hr⟩
    · simp only [DiscSystem.cut, mem_ofPred_eq, not_forall, not_not] at hcut
      obtain ⟨i, ⟨v, t⟩, ht, rfl⟩ := hcut
      obtain ⟨s, rfl, ⟨a, u⟩, rfl⟩ :=
        (hGW i v).1 ((hWslab i v t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)).1 hy)
      refine mem_iUnion.2 ⟨.inr s, (ψ (a, ⟨(t + 1) / 2,
        ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩), u), ?_⟩
      simp only [hblk, pieceBlock, Sum.elim_inr, stripBlock_apply]
      ring_nf
  have hP : ∀ r p, blk r p ∈ P ↔ p.2 = 0 ∨ p.2 = 1 := by
    rintro (r | s) ⟨z, u⟩
    · exact hgP r _
    · obtain ⟨⟨a, t⟩, rfl⟩ := ψ.surjective z
      simp only [hblk, pieceBlock, Sum.elim_inr, stripBlock_apply]
      exact (D.slab_mem_iff _ _).trans (hGe s (a, u))
  have hne : ∀ J : (Fin N × Bool) × Bool, pieceFirst θ J ≠ pieceLast θ' J := by
    rintro ⟨⟨s, b⟩, _ | _⟩
    · cases b <;> simp only [pieceFirst, pieceLast, cond_false, cond_true] <;> intro h <;>
        linarith [Real.pi_pos]
    · exact hθ s b
  have hlt : ∀ J : (Fin N × Bool) × Bool, |pieceLast θ' J - pieceFirst θ J| < 2 * π := by
    rintro ⟨⟨s, b⟩, _ | _⟩
    · cases b <;> simp only [pieceFirst, pieceLast, cond_false, cond_true] <;> rw [abs_lt] <;>
        constructor <;> linarith [Real.pi_pos]
    · exact hθ' s b
  obtain ⟨b, k, B, e, e', hB, hown, hang⟩ := exists_preBlocks_of_fintype blk (pieceOwner reg)
    (pieceFirst θ) (pieceLast θ') (fun J => f J.1 J.2) hne hlt
    (fun J J' => piece_disjoint_arcs hψ0 hψ1 hGi hGd hend)
    (piece_glue hψ0 hψ1 hend)
    (piece_eq hψ0 hψ1 hGi hGd hgi hgd (fun r p => (hgcut r p).2) hend) hU hP
    (fun r => {z | ‖(z : ℂ)‖ = 1 ∧ blk r (z, mid) ∈ parabolic P})
    (fun r z hz => ⟨hz.1, hmarked r z hz.2⟩)
    (fun r => (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_closure.preimage ((blk r).continuous.comp (Continuous.prodMk_left mid))))
    (fun r z u h => hinC r z u fun hf => by
      obtain ⟨hn, hJ⟩ := piece_frontier hψ0 hψ1 hend K hR hCR hGf hψn hgin r z u hf
      rcases h with h | ⟨J, t, hJr, h0, h1, ht⟩
      · exact h.ne hn
      · exact (hJ J hJr t ht).elim h0 h1)
    (fun r z hz u =>
      have hu := (hline r z hz.1 (hmarked r z hz.2) u).1 hz.2
      ⟨hinC r z u fun hf => disjoint_left.1 hCP hf hu, hpb hu⟩)
    (fun r z hz hz' hm u hu =>
      ((hline r z hz hz' u).2 fun hp => hm ⟨hz, hp⟩).2 (interior_mono hWC hu))
  refine ⟨b, k, B, fun r => ?_⟩
  obtain ⟨n, γ, h1, h2, h3, h4⟩ :=
    piece_arcs hψ0 hψ1 hGi hend K hR hCR hGf hGs hψn hGc hgR (e r)
  refine ⟨n, γ, h1, h2, fun i t j hj => ?_, by rw [hB]; exact h4⟩
  rw [(hang j).1, (hang j).2]
  exact h3 i t (e' j.1, j.2) (by rw [← hown, hj])

/-- **Blocks from the pieces.**  In an oriented pared manifold the products in the balls and the
strips in the slabs of a component of a submanifold are blocks, glued along the ends of the strips,
in which the further chords are whole lines over proper arcs that avoid the ends of the arcs of the
gluing. -/
theorem exists_blocks_of_pieces {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ}
    {D : DiscSystem P m} (hX : IsPared P) (hor : Canon.IsOrientableManifold 3 X) {C R : Set X}
    (hR : IsClosed R) (hRC : R ⊆ interior C) (hFA : Disjoint (frontier C) (parabolic P))
    (hprod : ∀ i z (t : ℝ), |t| ≤ 2 → (D.slab i (z, t) ∈ C ↔ D.slab i (z, 0) ∈ C))
    (K : Chords D (frontier C ∪ R)) {x : X}
    {N : ℕ} (di : Fin N → Fin m) (G : Fin N → C(I × I, closedBall (0 : ℂ) 1))
    (hGi : ∀ s, Function.Injective (G s))
    (hGd : Pairwise fun s s' => di s = di s' → Disjoint (range (G s)) (range (G s')))
    (hGW : ∀ i v, D.slab i (v, 0) ∈ connectedComponentIn C x ↔ ∃ s, di s = i ∧ v ∈ range (G s))
    (hGe : ∀ s p, G s p ∈ D.edges (di s) ↔ p.2 = 0 ∨ p.2 = 1)
    (hGn : ∀ s p, ‖(G s p : ℂ)‖ = 1 → (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1)
    (hGf : ∀ s p, D.slab (di s) (G s p, 0) ∈ frontier C → p.1 = 0 ∨ p.1 = 1)
    (hGs : ∀ s (e : I), e = 0 ∨ e = 1 → IsStripSide K (di s) (G s) e)
    (hGc : ∀ s k, K.disc k = di s → (range (K.chord k) ∩ range (G s)).Nonempty →
      D.slab (di s) (K.chord k 0, 0) ∉ frontier C →
      ∃ a : I, a ≠ 0 ∧ a ≠ 1 ∧ range (K.chord k) = range fun u => G s (a, u))
    {ρ : ℕ} (g : Fin ρ → C(closedBall (0 : ℂ) 1 × I, X)) (hgi : ∀ r, Function.Injective (g r))
    (hgd : Pairwise fun r r' => Disjoint (range (g r)) (range (g r')))
    (hgW : ⋃ r, range (g r) = connectedComponentIn C x ∩ D.cut)
    (hgP : ∀ r p, g r p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hgin : ∀ r p, ‖(p.1 : ℂ)‖ < 1 → g r p ∉ frontier C)
    (hgrim : ∀ r (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      (∀ u, g r (z, u) ∈ frontier C) ∨ (∀ u, g r (z, u) ∈ parabolic P) ∨
        ∃ s b, ∃ a : I, a ≠ 0 ∧ a ≠ 1 ∧ g r (z, 0) ∈ range fun u => D.side (di s) b (G s (a, u)))
    (hgside : ∀ s b, ∃ r θ θ', ∃ f : Bool, θ ≠ θ' ∧ |θ' - θ| < 2 * π ∧
      ∀ a u, g r (rimArc θ θ' a, u) = D.side (di s) b (G s (a, turnHeight f u)))
    (hgR : ∀ r, ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)), (∀ i, IsProperArc (γ i)) ∧
      Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
      g r ⁻¹' R = (⋃ i, range (γ i)) ×ˢ univ) :
    ∃ b k, ∃ B : Blocks P (connectedComponentIn C x) b k, ∀ r,
      ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)), (∀ i, IsProperArc (γ i)) ∧
        Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
        (∀ i t, t = 0 ∨ t = 1 → ∀ j, B.owner j = r → γ i t ≠ B.arc j 0 ∧ γ i t ≠ B.arc j 1) ∧
        B.block r ⁻¹' R = (⋃ i, range (γ i)) ×ˢ univ := by
  have := hX.t2Space
  have := hX.connectedSpace
  have := TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hX.isManifold
  have hpb : parabolic P ⊆ TopManifold.boundary 3 X := closure_minimal sdiff_subset
    (TopManifold.isClosed_boundary_of_forall_exists_chart fun v =>
      hX.isManifold.exists_halfSpace_chart v)
  have hint : ∀ y ∈ connectedComponentIn C x, y ∈ interior C →
      y ∈ interior (connectedComponentIn C x) := fun y hy hyC =>
    interior_maximal (connectedComponentIn_eq hy ▸ connectedComponentIn_mono y interior_subset)
      isOpen_interior.connectedComponentIn (mem_connectedComponentIn hyC)
  have hslab : ∀ i v (t : ℝ), |t| ≤ 1 →
      (D.slab i (v, t) ∈ connectedComponentIn C x ↔
        D.slab i (v, 0) ∈ connectedComponentIn C x) := by
    intro i v t ht
    have hL : IsPreconnected ((fun τ => D.slab i (v, τ)) '' uIcc 0 t) :=
      isPreconnected_uIcc.image _
        ((D.isOpenEmbedding_slab i).continuous.comp (Continuous.prodMk_right v)).continuousOn
    have habs : ∀ τ ∈ uIcc 0 t, |τ| ≤ 2 := fun τ hτ => by
      have := abs_sub_left_of_mem_uIcc hτ
      simp only [sub_zero] at this
      linarith
    have key : ∀ τ₁ ∈ uIcc 0 t, D.slab i (v, τ₁) ∈ connectedComponentIn C x →
        ∀ τ₂ ∈ uIcc 0 t, D.slab i (v, τ₂) ∈ connectedComponentIn C x := by
      intro τ₁ h₁ hmem τ₂ h₂
      rw [connectedComponentIn_eq hmem]
      refine hL.subset_connectedComponentIn (mem_image_of_mem _ h₁) ?_ (mem_image_of_mem _ h₂)
      rintro _ ⟨τ, hτ, rfl⟩
      exact (hprod i v τ (habs τ hτ)).2 ((hprod i v τ₁ (habs τ₁ h₁)).1
        (connectedComponentIn_subset _ _ hmem))
    exact ⟨fun h => key t right_mem_uIcc h 0 left_mem_uIcc,
      fun h => key 0 left_mem_uIcc h t right_mem_uIcc⟩
  obtain ⟨b, k, A, hA⟩ := exists_preBlocks_of_pieces hpb hR
    (disjoint_left.2 fun y hy hyR => hy.2 (hRC hyR)) hFA K (connectedComponentIn_subset _ _) hint
    hslab di G hGi hGd hGW hGe hGn hGf hGs hGc g hgi hgd hgW hgP hgin hgrim hgside hgR
  obtain ⟨o⟩ := Export.nonempty_orientation_of_isOrientableManifold hor
  obtain ⟨B, c, hblock, hown, -, -, harc⟩ := A.exists_blocks hX.isManifold o
  refine ⟨b, k, B, fun r => ?_⟩
  obtain ⟨n, γ, hγ, hγd, hγe, hpre⟩ := hA r
  let γ' : Fin n → C(I, closedBall (0 : ℂ) 1) := fun i =>
    ⟨fun t => turnDisc (c r) (γ i t), (turnDisc (c r)).continuous.comp (γ i).continuous⟩
  refine ⟨n, γ', fun i => ⟨(turnDisc (c r)).isEmbedding.comp (hγ i).isEmbedding, fun t => by
    simpa [γ'] using (hγ i).norm_eq_one_iff t⟩, fun i i' h => ?_, fun i t _ j hj => ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨t', ht⟩
    exact disjoint_left.1 (hγd h) (mem_range_self t) ⟨t', (turnDisc (c r)).injective ht⟩
  · rw [hown] at hj
    have key : ∀ e, γ i t ≠ rimArc (A.first j) (A.last j) e → γ' i t ≠ B.arc j e := by
      intro e hne h
      refine hne ?_
      rw [← harc j e, hj, ← h]
      simp [γ']
    exact ⟨key 0 (hγe i t j hj).1, key 1 (hγe i t j hj).2⟩
  · ext ⟨z, u⟩
    rw [mem_preimage, hblock]
    refine (Set.ext_iff.1 hpre (turnDisc (c r) z, u)).trans ?_
    simp only [mem_prod, mem_univ, and_true, mem_iUnion, mem_range, γ', ContinuousMap.coe_mk]
    refine exists_congr fun i => exists_congr fun t => ?_
    constructor
    · intro h; rw [h, turnDisc_turnDisc]
    · intro h; rw [← h, turnDisc_turnDisc]

end SkeinStructure.Guts

end
