/-
The bound for two like parallels for every tube.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.CircleSide
import Canon.Lasagna.SphereProduct.Proofs.CapCup.LikeModel
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ThinCobordism
import Canon.Lasagna.SphereProduct.Proofs.CapCup.TurnedFlips
import Canon.Lasagna.SphereProduct.Proofs.LikePair.DiscSide
import Canon.Lasagna.SphereProduct.Proofs.LikePair.SaddleSide
import Canon.Lasagna.SphereProduct.Proofs.LikePair.ThinMirror
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Flipped

/-!
# The bound for two like parallels

In a narrow model tube whose discs are turned, two like parallels of one component cross twice.  One
saddle merges them at one of the crossings, and another saddle opens between them, one reversed, a
thin circle.  On the homology of the cable the first saddle does not see the exchange of the two,
and what it kills comes through the second one.  So the part on which the exchange is `-1` is no
bigger than the homology of the other parallels.

## Main results

* `Lasagna.Theory.IsKhRTwo.hasLikeBound`: the bound, for every tube.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Module
open Lasagna Lasagna.CableBraid

noncomputable section

namespace StatementNotions.LikePair

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {W : Winding m} {j : Fin m} {η σ γ ε b d a : ℝ} {q : Fin m → ℕ}

/-- The angle can be chosen so that the crossing at `b` is positive. -/
theorem exists_isFree_neg (hW : W.IsWindows η σ γ) (j : Fin m) :
    ∃ b d a, IsFree W j η b d a ∧ a * W.turns j < 0 := by
  obtain ⟨b, d, h⟩ := exists_isFree hW j
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne (Int.cast_ne_zero.2 (W.turns_ne j) : (W.turns j : ℝ) ≠ 0) with hj | hj
  · exact ⟨b, d, Real.pi / 8, h _ (by positivity) (by
      rw [abs_of_pos (by positivity)]
      linarith), mul_neg_of_pos_of_neg (by positivity) hj⟩
  · exact ⟨b, d, -(Real.pi / 8), h _ (by simp) (by
      rw [abs_neg, abs_of_pos (by positivity)]
      linarith), mul_neg_of_neg_of_pos (by linarith) hj⟩

variable {L : Knot.Link (𝓡 3) E3 m} {T : Knot.Tube L}

/-- **The cable with one parallel reversed** is the mirror image of the record with one component
reversed. -/
theorem exists_reversedStrand {X : DrawnRecord}
    {e : Fin X.frame.n ≃ Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ))}
    (hX : ∀ i t, X.link.mirror i t = T (e i).1 (t, (e i).point))
    (s : Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ))) :
    ∃ K : SphereLink, Shape.IsPlaced T.toSphere K Sigma.fst Strand.point
        (fun a => if a = s then -1 else 1) ∧
      IsFramedMirror K (X.flipRecord fun i => decide (e i = s)).link := by
  obtain ⟨K, hK⟩ := Shape.exists_isPlaced T.toSphere
    (Sigma.fst : Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ)) → Fin m) Strand.point
    (fun a => if a = s then -1 else 1) (fun a => by split_ifs <;> norm_num)
    fun _ _ => Strand.point_injective
  have h : ∀ (i : Fin X.frame.n) (t : ℝ), X.link.mirror i (Knot.Link.flip (decide (e i = s)) t) =
      T (e i).1 ((if e i = s then -1 else 1) * t, (e i).point) := fun i t => by
    rw [hX]
    by_cases h : e i = s
    · rw [if_pos h, decide_eq_true h, Knot.Link.flip_true, neg_one_mul]
    · rw [if_neg h, decide_eq_false h, Knot.Link.flip_false, one_mul]
  exact ⟨K, hK, hK.isFramedMirror e h⟩

/-- **The bound in a tube with turned discs.** -/
theorem IsFree.finrank_eigenspace_permMap_le {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) (h : IsFree W j η b d a) (ha : a * W.turns j < 0) (hW : W.IsWindows η σ γ)
    (hN : Strings.IsNarrow W ε σ γ 1) {L₀ : Knot.Link (𝓡 3) E3 m} {T₀ : Knot.Tube L₀}
    (hT₀ : ∀ i p, T₀ i p = W.tubePoint ε i p) (hT : IsTurned W ε j b d a fun i => T i)
    (hq : q j = 2) {π : CablePerm ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ))}
    (hπ : π.onStrands = Equiv.swap ⟨j, .inl ⟨0, by simp [hq]⟩⟩ ⟨j, .inl ⟨1, by simp [hq]⟩⟩) :
    finrank k (End.eigenspace
        (A.permMap (hA.factorsThroughSymmetricGroups T.toSphere (q, 0)) π) (-1)) ≤
      finrank k (⨁ p, A.space (cable T.toSphere (Function.update q j 0, 0)) p) := by
  obtain ⟨X, e, hX⟩ := h.exists_cableRecord hW hN hT hq
  have hK : IsFramedMirror (cable T.toSphere (q, 0)) X.link :=
    (Shape.isPlaced_cable T.toSphere (q, 0)).isFramedMirror e fun i t => by
      rw [hX i t, direction_eq_one, one_mul]
  obtain ⟨K', hK', hK'X⟩ := exists_reversedStrand hX ⟨j, .inl ⟨0, by simp [hq]⟩⟩
  -- the size of the saddles
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨s₀, hs₀, hbump⟩ := exists_bump_eq_zero (κ := 2 * d) (by linarith [h.pos])
  obtain ⟨s, hval, hs, hs1⟩ := ((h.eventually_exists_khMap_eq hW hN ha hT hq hX (fun _ => rfl)
    so).and (Ioo_mem_nhdsGT hs₀.1)).exists
  have hb := hbump s ⟨hs, hs1⟩ b
  have hs2 : s < 1 / 2 := hs1.trans hs₀.2
  have hs3 : s < 1 := by linarith
  have h0 := h.bump_sub_eq_zero hb
  -- the first saddle
  obtain ⟨ρ, hρ, hsq, hadd⟩ := exists_root hs hs3 h.pos h.lt_pi h.ne_zero h.abs_lt h0
  obtain ⟨Y, eY, hY⟩ := h.exists_mergedRecord (q := q) hW hN hT hs hs2 hb hρ hadd hsq
  obtain ⟨S₁, hS₁, J, E₁, hJ, hE₁, hE₁π⟩ := exists_saddleSide (fun K => hA.ignoresFraming K)
    (hA.factorsThroughSymmetricGroups T.toSphere) hq hπ hs hs3 h.pos h.lt_pi h.ne_zero h.abs_lt h0
    hρ hsq hadd hK (Y := Y.link) (fun i => by
      rcases h : eY i with ⟨⟨l, x | x⟩, hx⟩ | u
      · exact .inl ⟨l, hx, x, x.2, fun t => by rw [hY, h]; rfl⟩
      · exact x.elim0
      · exact .inr fun t => by rw [hY, h]; rfl)
    (fun i hi x hx => ⟨eY.symm (.inl ⟨⟨i, .inl ⟨x, hx⟩⟩, hi⟩), fun t => by
      rw [hY, eY.apply_symm_apply]; rfl⟩)
    ⟨eY.symm (.inr ()), fun t => by rw [hY, eY.apply_symm_apply]; rfl⟩
  -- the second saddle
  have hpair := isBandPair_cable hq hK' fun _ => rfl
  obtain ⟨Z, hZ⟩ := exists_isThinCircle T.toSphere j (b := b) (c := 7 / 12) (r := 1 / 12) hs hs3
    (by norm_num) hpair.notMem
  obtain ⟨V, eV, hV⟩ := h.exists_thinRecord (q := q) hW hN hT hs hs3 hb
  have hZV : IsFramedMirror Z V.link := hZ.isFramedMirror hs hs3 hpair.notMem eV hV
  obtain ⟨S₂, E₂, hE₂, hS₂, hin, hout, hray⟩ :=
    hZ.exists_isShellOf hs hs2 (by norm_num) hpair hZV hK'X
  -- the isomorphism
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hA
  obtain ⟨Θ, hΘ, hex⟩ := exists_cableFlip hA so hx
    (fun a t _ hs c => hT.segment_ne hN.pos.ne' h.abs_lt hT₀ a t hs c) hK hK'X hK'
  have hray₀ : ∀ t ∈ Icc (1 / 2 : ℝ) 1, t • (T.toSphere j (b + Real.pi, (copyRadius 0 : ℂ)) :
      EuclideanSpace ℝ (Fin 4)) ∈ E₂.surface.carrier := fun t ht => by
    rw [show copyRadius 0 = 7 / 12 + -(1 / 12) by norm_num [copyRadius]]
    exact hray _ (by norm_num) t ht
  have hr : (1 / 12 : ℝ) ≠ 0 := by norm_num
  refine finrank_eigenspace_permMap_le_of_disc hA hx
    (fun l => hA.factorsThroughSymmetricGroups T.toSphere l) (a := ⟨j, .inl ⟨0, by simp [hq]⟩⟩)
    (b := ⟨j, .inl ⟨1, by simp [hq]⟩⟩) (by simp) rfl rfl (fun c => by rw [hπ]) hE₁π Θ
    (hΘ ⟨j, .inl ⟨0, by simp [hq]⟩⟩ (b + Real.pi))
    (hex Y V J Z S₁ S₂ E₁ E₂ hJ hZV hE₁ hE₂ (hval hρ hadd hsq hY hV hS₁ fun x t _ => hS₂ x t))
    (r := 1 / 2) (by norm_num) hE₂.1 hin hout hray₀
    (hpair.notMem _) isOpen_univ
    (contMDiff_discChart T.toSphere j (b := b) (c := 7 / 12) (r := 1 / 12) hs hs3).contMDiffOn
    (discChart_injective T.toSphere j hs hs3 hr).injOn
    (fun p _ => mfderiv_discChart_injective T.toSphere j hs hs3 hr p)
    (fun _ _ => mem_univ _) (σ := 1) (one_mul 1) ?_ ?_ ?_
  · simpa only [one_mul] using hZ.isPlanarLevel
  · rintro p hp ⟨v, -, rfl⟩
    exact hpair.notMem _ hp
  · rw [image_univ]
    exact hZ.mem_iff

end StatementNotions.LikePair

namespace Lasagna

open StatementNotions.LikePair

/-- **The bound for two like parallels** holds for every tube. -/
theorem Theory.IsKhRTwo.hasLikeBound {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (T : Knot.Tube L) : HasLikeBound (hA.factorsThroughSymmetricGroups T) := by
  refine hasLikeBound_of_model (fun T => hA.factorsThroughSymmetricGroups T)
    (fun W hemb hgen q j hq π hπ => ?_) T
  obtain ⟨η, σ, γ, -, hW⟩ := Winding.exists_isWindows hgen hemb one_pos
  obtain ⟨b, d, a, h, ha⟩ := exists_isFree_neg hW j
  obtain ⟨ε₀, hε₀, hN⟩ := StatementNotions.Strings.exists_isNarrow W hW.bound_pos hW.gap_pos 1
  refine ⟨turn b d a, contDiff_const.add (contDiff_const.mul (contDiff_tilt b d)), fun θ => by
    simp only [turn, periodic_tilt b d θ], ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε T₀ hT₀ L' T hT hT'
  exact h.finrank_eigenspace_permMap_le hA ha hW (hN ε hε) hT₀
    ⟨fun t z hz => (hT t z hz).trans (hT₀ _ _), fun i hi p => (hT' i hi p).trans (hT₀ i p)⟩ hq hπ

end Lasagna

end
