/-
The components of the realisation round three edges or more are solid tori.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.RotatedCylinder
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.TubeReflection
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.TubeSegments
import Canon.Lemmas.Combinatorics.InvolutionPotential

/-!
# The solid tori of the realisation

Round three edges or more the segments follow one another in a cycle, which is not reflected, and
make a tube that repeats after a symmetry of the polygon.  An oriented manifold allows only a
rotation, so the component is a Seifert fibred piece, whose fibres are made of the lines.

## Main results

* `SkeinStructure.Guts.DiscSystem.isSeifertPiece_component`: the component of a piece of three
  edges or more.
-/

open Set Metric Topology
open scoped unitInterval ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- **A component round three edges or more is a Seifert fibred piece.** -/
theorem isSeifertPiece_component (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) {M : Mating D} {W : WallFamily M} (B : Blocks W)
    (hfr : frontier (D.realisation B.block) = (⋃ q : D.gaps, range fun a => W.wall q (a, 0)) ∪
      ⋃ q : D.gaps, D.slab q.1.1.1 '' (range (D.gapPoint q 0) ×ˢ Icc (-1) 1))
    {a : D.Slabs ⊕ D.regions} (ha : 3 ≤ D.pieceCard a) {x : X} (hx : x ∈ D.piece B.block a) :
    Manifold3.IsSeifertPiece P (connectedComponentIn (D.realisation B.block) x) := by
  have := hX.t2Space
  have := finite_pieceIndex (D := D)
  obtain ⟨π, hπ, hne, hfaces, huniq⟩ := exists_pairing hX hD
  obtain ⟨F, A, hFc, hA, hglue, hran, hsep, hkeep⟩ :=
    exists_segments hX hD B hfr hπ hne (fun s => (hfaces s).1) huniq
  -- a state whose segment holds the point
  obtain ⟨s₀, hxs, has⟩ : ∃ s₀ : D.State, x ∈ range (F s₀) ∧
      Sum.elim (fun v => v.1 = (s₀.1.1.1, s₀.1.2)) (fun Φ => D.stateFaces s₀ = Φ.1) a := by
    rcases a with ⟨⟨i, V⟩, hV⟩ | ⟨Φ, ⟨i, b⟩, V, hV, rfl⟩
    · refine ⟨⟨((i, true), V), hV, ha⟩, ?_, rfl⟩
      rw [hran]
      exact Or.inl hx
    · have h3 : 3 ≤ V.ncard := by
        rw [← ncard_cellFaces (b := b) hD hV.1]
        exact ha
      refine ⟨⟨((i, b), V), hV, h3⟩, ?_, rfl⟩
      rw [hran]
      exact Or.inr hx
  let step : Equiv.Perm D.State := hπ.toPerm.trans (involutive_flipState.1).toPerm
  have hstep : ∀ s, step s = flipState (π s) := fun _ => rfl
  let s : ℤ → D.State := fun j => (step ^ j) s₀
  have hs : ∀ j, s (j + 1) = flipState (π (s j)) := fun j => by
    show (step ^ (j + 1)) s₀ = _
    rw [zpow_add_one, (Commute.self_zpow step j).symm.eq, Equiv.Perm.mul_apply, hstep]
  have hπne : ∀ e, π e ≠ e := fun e he => hne e (congrArg (fun e : D.State => e.1.1) he)
  have hflip : ∀ j l, s l ≠ flipState (s j) := fun j l e => by
    refine Function.Involutive.zpow_trans_apply_ne hπ involutive_flipState.1 hπne
      involutive_flipState.2 (l - j) (s j) (Eq.trans ?_ e)
    show (step ^ (l - j)) ((step ^ j) s₀) = _
    rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
  -- the period
  set k := Function.minimalPeriod step s₀
  have hk : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts
    (step.injective.mem_periodicPts s₀)
  have hper : ∀ j, s (j + k) = s j := fun j => by
    show (step ^ (j + k)) s₀ = (step ^ j) s₀
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow,
      (Function.isPeriodicPt_minimalPeriod step s₀).eq]
  set n := s₀.1.2.ncard
  have hn : 0 < n := by
    have := s₀.2.2
    omega
  have hcard : ∀ j, (s j).1.2.ncard = n := fun j => by
    induction j using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hs]; exact (hfaces _).2.trans ih
    | pred i ih =>
      have h1 := hs (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h1
      rw [h1] at ih
      exact (hfaces _).2.symm.trans ih
  obtain ⟨G, h, hGmem, hc, hperh, hinj, hrange, hsat⟩ := exists_tube_of_chain hk
    (fun j => A (s j)) (fun j => by rw [hper]) (fun j => F (s j)) (fun j => hFc _)
    (fun j => by rw [hper]) (fun j z => by rw [hglue, hs]) (fun j j' hj hj' z z' u u' hu hu' e => by
      rcases hsep _ _ _ _ _ _ hu hu' e with ⟨h1, h2, h3⟩ | h1 | h1
      · refine ⟨(Function.iterate_injOn_Iio_minimalPeriod hj hj' ?_), h2, h3⟩
        simpa [s, ← Equiv.Perm.coe_pow] using h1.symm
      · exact absurd h1 (hflip _ _)
      · refine absurd ?_ (hflip j' (j + 1))
        rw [hs, h1])
  -- the symmetry of a period is a rotation
  set ω := Complex.exp (2 * Real.pi / n * Complex.I)
  have hω : ∀ l : ℕ, ω ^ l = Complex.exp (2 * Real.pi * l / n * Complex.I) := fun l => by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  obtain ⟨N, hN⟩ := exists_rotation_or_reflection (ω := ω) hn (by
    rw [hω, mul_div_assoc, div_self (Nat.cast_ne_zero.2 hn.ne'), mul_one]
    exact Complex.exp_two_pi_mul_I)
  obtain ⟨r, b, hG⟩ := (hN G).1 (hGmem N fun j => (hN _).2 <| by
    obtain ⟨l, b, hl⟩ := hA (s j)
    exact ⟨l, b, fun z => by rw [hl, hcard, hω]⟩)
  cases b with
  | true =>
    have hη : ((Real.pi * r / n : ℝ) : ℂ) * Complex.I = Real.pi * r / n * Complex.I := by
      push_cast
      rfl
    refine (false_of_reflection hP.1 hP.2.2.1 hc (η := Complex.exp (Real.pi * r / n * Complex.I))
      (by rw [← hη]; exact Complex.norm_exp_ofReal_mul_I _) (fun w => ?_) hperh hinj).elim
    rw [hG, hω, sq, ← Complex.exp_add, cond_true]
    congr 2
    ring
  | false =>
    -- the tube fills the component
    have hcomp : connectedComponentIn (D.realisation B.block) x = range h := by
      refine Subset.antisymm ?_ ?_
      · rw [← iUnion_piece B.block]
        let J : Set (D.Slabs ⊕ D.regions) := {c | ∃ j, Sum.elim
          (fun v : D.Slabs => v.1 = ((s j).1.1.1, (s j).1.2))
          (fun Φ : D.regions => D.stateFaces (s j) = Φ.1) c}
        have hJ : ∀ c ∈ J, D.piece B.block c ⊆ range h := by
          rintro (v | Φ) ⟨j, hj⟩ <;> rw [hrange] <;> refine subset_trans ?_ (subset_iUnion _ j) <;>
            rw [hran]
          · simp only [Sum.elim_inl] at hj
            show D.slabPiece v.1.1 v.1.2 ⊆ _
            rw [hj]
            exact subset_union_left
          · simp only [Sum.elim_inr] at hj
            show B.block Φ.1 ⊆ _
            rw [← hj]
            exact subset_union_right
        refine (connectedComponentIn_subset_biUnion_of_disjoint
          (fun c => (isClosed_piece hX B c).1) (J := J) ?_ (show a ∈ J from ⟨0, has⟩) hx).trans (iUnion₂_subset hJ)
        rintro c ⟨j, hj⟩ c' hc'
        refine disjoint_left.2 fun y hy hy' => hc' ?_
        rcases c with v | Φ <;> rcases c' with v' | Φ' <;> simp only [Sum.elim_inl, Sum.elim_inr] at hj
        · obtain ⟨h1, h2⟩ := slabPiece_inj hX hD v.2 v'.2 hy hy'
          exact ⟨j, (Prod.ext h1 h2 : v'.1 = v.1).trans hj⟩
        · obtain ⟨⟨i, V⟩, hV⟩ := v
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
          obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := hy
          obtain ⟨c, -, hcf⟩ := exists_height_of_mem_block hX hD B Φ'.2 hV hz ht hy'
          rcases Bool.eq_or_eq_not c (s j).1.1.2 with rfl | rfl
          · exact ⟨j, hcf⟩
          · refine ⟨j - 1, ?_⟩
            show D.stateFaces (s (j - 1)) = Φ'.1
            have h1 := hs (j - 1)
            rw [sub_add_cancel] at h1
            rw [← (hfaces (s (j - 1))).1, show π (s (j - 1)) = flipState (s j) by
              rw [h1, involutive_flipState.1]]
            exact hcf
        · obtain ⟨⟨i, V⟩, hV⟩ := v'
          obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := hy'
          obtain ⟨c, -, hcf⟩ := exists_height_of_mem_block hX hD B Φ.2 hV hz ht hy
          have h3 : 3 ≤ V.ncard := by
            rw [← ncard_cellFaces (b := c) hD hV.1, hcf, ← hj]
            show 3 ≤ (D.cellFaces _ _).ncard
            rw [ncard_cellFaces hD (s j).2.1.1]
            exact (s j).2.2
          rcases huniq (s j) ⟨((i, c), V), hV, h3⟩ (hcf.trans hj.symm) with h1 | h1
          · exact ⟨j, congrArg (fun e : D.State => (e.1.1.1, e.1.2)) h1⟩
          · refine ⟨j + 1, ?_⟩
            rw [hs]
            exact congrArg (fun e : D.State => (e.1.1.1, e.1.2)) h1
        · refine ⟨j, hj.trans (by_contra fun hne => ?_)⟩
          exact disjoint_left.1 (B.disjoint_block Φ.2 Φ'.2 hne) hy hy'
      · have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
          Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
        refine (isPreconnected_range hc).subset_connectedComponentIn ?_ ?_
        · rw [hrange]
          exact mem_iUnion.2 ⟨0, hxs⟩
        · rw [hrange]
          refine iUnion_subset fun j => ?_
          rw [hran]
          refine union_subset (fun y hy => ?_) fun y hy => ?_
          · rw [← iUnion_piece B.block]
            exact mem_iUnion.2 ⟨Sum.inl ⟨((s j).1.1.1, (s j).1.2), (s j).2.1⟩, hy⟩
          · rw [← iUnion_piece B.block]
            exact mem_iUnion.2 ⟨Sum.inr ⟨_, (s j).1.1, (s j).1.2, (s j).2.1, rfl⟩, hy⟩
    set C := connectedComponentIn (D.realisation B.block) x with hC
    have hmem : ∀ p, h p ∈ C := fun p => hcomp ▸ mem_range_self p
    obtain ⟨S, hS⟩ := Manifold3.exists_seifertFibration_of_rotation (W := ↥C) (k := n) r
      (fun p => ⟨h p, hmem p⟩) (hc.subtype_mk _)
      (fun ⟨y, hy⟩ => by
        obtain ⟨p, hp⟩ := hcomp.subset hy
        exact ⟨p, Subtype.ext hp⟩)
      (fun z z' t hzz => Subtype.ext ((hperh z t).trans (congrArg (fun w => h (w, t))
        (Subtype.ext (by
          show G z = _
          rw [hG, hω, cond_false, hzz])))))
      (fun p hp q hq e => hinj hp hq (congrArg Subtype.val e))
    have hfrC : frontier C = C ∩ frontier (D.realisation B.block) := by
      rw [hC, ← iUnion_piece B.block]
      exact frontier_connectedComponentIn_of_iUnion (fun c => (isClosed_piece hX B c).1)
        (fun c => (isClosed_piece hX B c).2) x
    refine ⟨S, fun y y' hyy => ?_⟩
    obtain ⟨z, t, t', rfl, rfl⟩ := (hS y y').1 hyy
    have key : ∀ T : Set X, (∀ s z u, F s (z, u) ∈ T ↔ F s (z, 0) ∈ T) →
        h (z, t) ∈ T → h (z, t') ∈ T := fun T hT hm =>
      (hsat T (fun j => hT (s j)) z t').2 ((hsat T (fun j => hT (s j)) z t).1 hm)
    refine ⟨key P fun s z u => (hkeep s z u).1, fun hm => ?_,
      key _ fun s z u => (hkeep s z u).2.1⟩
    rw [hfrC] at hm ⊢
    exact ⟨hmem _, key _ (fun s z u => (hkeep s z u).2.2) hm.2⟩

end SkeinStructure.Guts.DiscSystem

end
