/-
Discs on the circles of the corners of all caps of a storey.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Plan
import Canon.Lemmas.DiscEmbedding.Good.TrimmedCaps
import Canon.Lemmas.DiscEmbedding.Grope.StoreyReplace
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RoomDiscs

/-!
# Discs on the corners of the caps

Let the caps of a storey lie in a connected open set in which they are negligible, have null
double loops and dual tori, each off the other caps.  The caps are trimmed to one family, given
rows with boxes in a given open set, and the circles of its corners bound discs crossing only
themselves off the caps and the filled corners, negligible there and with dual tori.

## Main results

* `DiscEmbedding.IsStorey.exists_capDiscs`: the discs.
-/

open Set Metric Function Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  [IsManifold J 1 M] [SecondCountableTopology M] [LocallyPathConnectedSpace M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}
  {X S : Set M} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {κ : Type u}
  {C : κ → ℂ × ℂ → M} {n : ℕ}

/-- **Discs on the circles of the corners of all caps in a room.**  The caps scaled by `c` form one
family with rows; its discs and filled corners carry discs on the gathered circles, of any small
width. -/
theorem IsStorey.exists_capDiscs (h : IsStorey J X C n P S)
    (hC : ∀ k, IsTube J circlePeriods (C k)) (hdim : finrank ℝ EM = 4) (hX : IsClosed X)
    (hor : ∀ d ∈ P, d.2.PreservesOrientation ν o)
    (hWc : IsPathConnected ((J.interior M \ X) \ storeyBody P S)) {U B : Set M} (hU : IsOpen U)
    (hUc : IsPathConnected U) (hUW : U ⊆ (J.interior M \ X) \ storeyBody P S)
    (hball : ∀ d ∈ P, ∀ i x, ‖x‖ < 1 → d.2.toFun i (x, 0) ∈ U)
    (hneg : IsNegligible U (⋃ d ∈ P, d.2.support))
    (hnegW : IsNegligible ((J.interior M \ X) \ storeyBody P S) (⋃ d ∈ P, d.2.support))
    (hnull : ∀ d ∈ P, d.2.HasNullDoubleLoops U)
    (hDT : ∀ d ∈ P, ∃ T : DualTori J Uᶜ d.2, ∀ e ∈ P, e ≠ d → ∀ i p, T.torus i p ∉ e.2.support)
    (hB : IsOpen B) (hBcaps : (⋃ d ∈ P, d.2.support) ⊆ B) :
    ∃ (N : ℕ) (g : Fin N ≃ P) (c : ℝ) (E : PlumbedDiscs J M (Σ a, (g a).1.1)) (A : Set M)
      (Q : E.CornerPlan),
      0 < c ∧ c < 1 ∧ (∀ a i p, E.toFun ⟨a, i⟩ p = (g a).1.2.toFun i (c • p)) ∧
      (∀ a, E.radius ≤ (g a).1.2.radius / c) ∧
      (∀ z, z ∈ E.pairs ↔ ∃ a, ∃ w ∈ (g a).1.2.pairs,
        z = ((⟨a, w.1.1⟩, c⁻¹ • w.1.2), (⟨a, w.2.1⟩, c⁻¹ • w.2.2))) ∧
      (∀ a, ∀ w ∈ (g a).1.2.pairs, E.sign ((⟨a, w.1.1⟩, c⁻¹ • w.1.2), (⟨a, w.2.1⟩, c⁻¹ • w.2.2)) =
        (g a).1.2.sign w) ∧
      IsCompact A ∧ A ∪ E.support = ⋃ d ∈ P, d.2.support ∧
      (∀ a i x, c ≤ ‖x‖ → ‖x‖ ≤ 1 → (g a).1.2.toFun i (x, 0) ∈ A) ∧
      E.PreservesOrientation ν o ∧
      (∀ V, E.HasNullDoubleLoops V ↔ ∀ d ∈ P, d.2.HasNullDoubleLoops V) ∧
      (∀ i x, ‖x‖ = 1 → E.toFun i (x, 0) ∈ A) ∧ (∀ i x, ‖x‖ < 1 → E.toFun i (x, 0) ∈ U \ A) ∧
      IsPathConnected (U \ A) ∧ IsPathConnected (((J.interior M \ X) \ storeyBody P S) \ A) ∧
      Q.BoxesIn (B ∩ (U \ A)) ∧ Q.fins ⊆ B ∩ (U \ A) ∧
      ∀ η₁ > 0, ∃ (η : ℝ) (D : PlumbedDiscs J M E.pairs) (j : E.pairs → ℤ),
      0 < η ∧ η ≤ η₁ ∧ 4 * η ≤ Q.scale ∧
      (∀ pq ∈ E.pairs, IsTube J circlePeriods (Q.circle η pq)) ∧
      (∀ k, j k = 0 ∨ j k = 1 ∨ j k = -1) ∧ (∀ uv ∈ D.pairs, uv.1.1 = uv.2.1) ∧
      D.AttachedTo ((U \ A)ᶜ ∪ (E.support ∪ Q.fins)) ∧ D.PreservesOrientation ν o ∧
      (∀ k : E.pairs, D.HasCollar k (Q.turnedCircle η (j k) k.1)) ∧
      (∀ (k : E.pairs) (s : ℝ), D.toFun k (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), 0) =
        Q.loop k.1 ((cornerGather s : ℂ), 0)) ∧
      IsNegligible ((U \ A) \ (E.support ∪ Q.fins)) D.support ∧
      Nonempty (DualTori J ((U \ A)ᶜ ∪ (E.support ∪ Q.fins)) D) := by
  obtain ⟨hGc, hPfin, hcaps, -⟩ := h.storeyBody_spec hC
  set W := (J.interior M \ X) \ storeyBody P S
  have hW : IsOpen W := ((J.isOpen_interior (n := ∞) (by simp)).sdiff hX).sdiff hGc
  have hWJ : W ⊆ J.interior M := sdiff_subset.trans sdiff_subset
  have hrim : ∀ d ∈ P, ∀ i x, ‖x‖ = 1 → d.2.toFun i (x, 0) ∉ W := fun d hd i x hx hxW =>
    hxW.2 (h.rim_mem_storeyBody hC hd hx)
  obtain ⟨N, g, c, E, A, hc0, hc1, hEf, hEr, hEp, hEs, hcol, hEo, hEn, hA, -, hAE, hEself,
      hErim, hEball, hc, hWAc, hnegE, -, -⟩ :=
    h.exists_trimmedCaps hdim hPfin hW hWJ hWc hU hUW hUc hrim hball hneg hnegW
  have hEU : ∀ pq ∈ E.pairs, E.toFun pq.1.1 (pq.1.2, 0) ∈ B ∩ (U \ A) := fun pq hpq => by
    have hx : ‖pq.1.2‖ < 1 := by linarith [(E.norm_pairs pq hpq).1, E.radius_pos]
    exact ⟨hBcaps (hAE.subset (Or.inr (mem_iUnion.2
      ⟨_, _, mem_closedBall_zero_iff.2 hx.le, rfl⟩))), hEball _ _ hx⟩
  obtain ⟨Q, hQ⟩ := E.exists_cornerPlan (hEself fun d hd => (hcaps d hd).1.1)
    (hB.inter (hU.sdiff hA.isClosed)) hEU
  have hfins : Q.fins ⊆ B ∩ (U \ A) := iUnion₂_subset fun _ hpq =>
    PlumbedDiscs.CornerPlan.BoxesIn.fin_subset (Q := Q) hQ hpq
  have := hPfin.to_subtype
  have : ∀ a, Finite (g a).1.1 := fun a => h.finite_cap _ (g a).2
  have hEor : E.PreservesOrientation ν o := hEo ν o hor
  refine ⟨N, g, c, E, A, Q, hc0, hc1, hEf, hEr, hEp, hEs, hA, hAE, hcol, hEor, hEn, hErim,
    hEball, hc, hWAc, hQ, hfins, fun η₁ hη₁ => ?_⟩
  obtain ⟨η, hη, hη1, hηQ, htube, D, j, hj, hDself, hatt, hDor, hDcol, hDneg, hDT'⟩ :=
    Q.exists_roomDiscs hdim hEor hU (hUW.trans hWJ) hA.isClosed hc hErim hEball
      (fun p hp => (hfins hp).2) hnegE (by rw [hAE]; exact hneg) ((hEn U).2 hnull)
      (η₁ := η₁) (hη₁ := hη₁) fun k => by
      obtain ⟨a, i⟩ := k
      obtain ⟨T, hT⟩ := hDT _ (g a).2
      refine ⟨(g a).1.1, h.finite_cap _ (g a).2, (g a).1.2, i, c,
        ⋃ e : {e : P // e.1 ≠ (g a).1}, e.1.1.2.support, T, hc0, hc1.le,
        fun x _ => by rw [hEf, Prod.smul_mk, smul_zero], fun y hy => ?_,
        fun x hx hx' => hcol a i x hx hx'.le, hAE.symm ▸ subset_biUnion_of_mem (u := fun d =>
          d.2.support) (g a).2, isClosed_iUnion_of_finite fun e => ?_, ?_, fun x hx => ⟨hball _
          (g a).2 i x hx, fun hm => ?_⟩, fun z w _ hm => ?_⟩
      · obtain ⟨w, hw, hy⟩ := hy
        have hz := (hEp _).2 ⟨a, w, hw, rfl⟩
        rcases hy with hy | hy
        · exact ⟨c⁻¹ • y, ⟨_, hz, Or.inl (by rw [hy])⟩, (smul_inv_smul₀ hc0.ne' y).symm⟩
        · exact ⟨c⁻¹ • y, ⟨_, hz, Or.inr (by rw [hy])⟩, (smul_inv_smul₀ hc0.ne' y).symm⟩
      · have := h.finite_cap _ e.1.2
        exact e.1.1.2.isClosed_support
      · rw [hAE]
        intro y hy
        obtain ⟨d, hd, hy⟩ := mem_iUnion₂.1 hy
        by_cases hda : d = (g a).1
        · exact Or.inl (hda ▸ hy)
        · exact Or.inr (mem_iUnion.2 ⟨⟨⟨d, hd⟩, hda⟩, hy⟩)
      · obtain ⟨e, hm⟩ := mem_iUnion.1 hm
        obtain ⟨l, y, hy, he⟩ := mem_iUnion.1 hm
        rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with hlt | heq
        · exact disjoint_left.1 (h.caps_disjoint _ e.1.2 _ (g a).2 e.2)
            (mem_iUnion.2 ⟨l, y, mem_ball_zero_iff.2 hlt, rfl⟩)
            (mem_iUnion.2 ⟨i, x, mem_ball_zero_iff.2 hx, he.symm⟩)
        · exact hrim _ e.1.2 l y heq ((show e.1.1.2.toFun l (y, 0) = _ from he).symm ▸
            hUW (hball _ (g a).2 i x hx))
      · obtain ⟨e, hm⟩ := mem_iUnion.1 hm
        exact hT _ e.1.2 e.2 i _ hm
  refine ⟨η, D, j, hη, hη1, hηQ, htube, hj, hDself, hatt, hDor, hDcol, fun k s => ?_, hDneg,
    hDT'⟩
  obtain ⟨δ, hδ, hcirc⟩ := hDcol k
  have h0 := hcirc s 0 0 (by simpa using hδ) (by simpa using hδ)
  rw [sub_zero, Complex.ofReal_one, one_mul] at h0
  rw [h0, ← Q.gatheredCircle_line η s, show (⟨s, (0 : ℂ).re⟩ : ℂ) = (s : ℂ) from rfl,
    show (⟨0, (0 : ℂ).im⟩ : ℂ) = 0 from rfl]
  exact Q.turnedCircle_line η _ s

end DiscEmbedding
