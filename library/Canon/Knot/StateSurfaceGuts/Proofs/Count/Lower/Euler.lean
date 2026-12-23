/-
The Euler characteristic of a spanned bundle part.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Lower.Pieces
import Canon.Lemmas.Manifold.CircleProdPair
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.SkeinStructure.Guts.FrontierAnnuli
import Mathlib.Analysis.Convex.Contractible

/-!
# Prisms less squares

The bundle part less the middles of the squares retracts onto the pieces and meets the union of
the neighbourhoods in two halves of each.  So its Euler characteristic is the number of prisms
less the number of squares, as solid tori have none.

## Main results

* `SkeinStructure.Guts.eulerCharacteristic_eq_of_pieces`.
-/

open Set Topology Metric Manifold3 AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] {P B : Set X}

/-- An embedded contractible space has the homology of a point. -/
theorem isHomologyFinite_range_of_contractible {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] [ContractibleSpace Z] {c : Z → Y} (hc : IsEmbedding c) :
    IsHomologyFinite ↥(range c) 1 ∧ eulerCharacteristic ↥(range c) = 1 := by
  have := hc.toHomeomorph.symm.contractibleSpace
  exact ⟨isHomologyFinite_of_contractibleSpace, by
    rw [eulerCharacteristic_eq_sum_range 1 fun n hn =>
      bettiNumber_of_contractibleSpace (by omega) _, Finset.sum_range_one,
      bettiNumber_zero_of_pathConnectedSpace]
    simp⟩

/-- A prism has Euler characteristic one, a solid torus none. -/
theorem isHomologyFinite_piece {W : Set X}
    (h : IsPrism P W ∨ Nonempty (W ≃ₜ closedBall (0 : ℂ) 1 × Circle)) :
    IsHomologyFinite ↥W 3 ∧
      (IsPrism P W → eulerCharacteristic ↥W = 1) ∧
      (¬ IsPrism P W → eulerCharacteristic ↥W = 0) := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  by_cases hp : IsPrism P W
  · obtain ⟨g, hg, rfl, -⟩ := id hp
    exact ⟨(isHomologyFinite_range_of_contractible hg).1.mono (by omega),
      fun _ => (isHomologyFinite_range_of_contractible hg).2, fun h => absurd hp h⟩
  · obtain ⟨ψ⟩ := h.resolve_left hp
    obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
      (isHomologyFinite_of_contractibleSpace (X := closedBall (0 : ℂ) 1))
    let φ := ψ.trans (Homeomorph.prodComm _ _)
    exact ⟨h1.of_homeomorph φ.symm, fun h => absurd h hp,
      fun _ => (eulerCharacteristic_eq_of_homeomorph φ).trans h2⟩

/-- Finitely many disjoint open copies of a contractible space count as points. -/
theorem exists_isHomologyFinite_iUnion_range {Y Z α : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] [ContractibleSpace Z] [Fintype α] {c : α → Z → Y}
    (hc : ∀ a, IsOpenEmbedding (c a))
    (hd : Pairwise (Function.onFun Disjoint fun a => range (c a))) :
    ∃ N, IsHomologyFinite ↥(⋃ a, range (c a)) N ∧
      eulerCharacteristic ↥(⋃ a, range (c a)) = Fintype.card α := by
  obtain ⟨N, -, f, hχ⟩ := exists_isHomologyFinite_of_parts (fun a => range (c a))
    (fun a => (hc a).isOpen_range) hd Finset.univ
    fun a _ => (isHomologyFinite_range_of_contractible (hc a).isEmbedding).1
  rw [show (⋃ i ∈ (Finset.univ : Finset α), range (c i)) = ⋃ a, range (c a) by simp] at f hχ
  refine ⟨N, f, hχ.trans ?_⟩
  rw [Finset.sum_congr rfl fun a _ =>
    (isHomologyFinite_range_of_contractible (hc a).isEmbedding).2]
  simp

/-- The height seen from the side `b` of a slab, one at zero and positive. -/
def sideHeight (b : Bool) (t : ℝ) : ℝ :=
  (bif b then 1 else -1) * (1 - turnSqueeze 1 t)

/-- The height is an open embedding. -/
theorem isOpenEmbedding_sideHeight (b : Bool) : IsOpenEmbedding (sideHeight b) :=
  ((Homeomorph.mulLeft₀ (bif b then (1 : ℝ) else -1) (by cases b <;> simp)).isOpenEmbedding.comp
    (Homeomorph.subLeft (1 : ℝ)).isOpenEmbedding).comp (isOpenEmbedding_turnSqueeze one_ne_zero)

/-- The height keeps its sign, is below two, and is at least one for the lower half. -/
theorem sideHeight_spec (b : Bool) (t : ℝ) :
    0 < (bif b then 1 else -1) * sideHeight b t ∧ |sideHeight b t| < 2 ∧
      (1 ≤ |sideHeight b t| ↔ t ≤ 0) ∧ sideHeight b 0 = (bif b then 1 else -1) := by
  obtain ⟨h1, h2, h3⟩ := turnSqueeze_spec (Or.inl (rfl : (1 : ℝ) = 1)) one_pos t
  rw [one_mul, one_mul] at h2
  rw [one_mul] at h1 h3
  obtain ⟨ha, hb⟩ := abs_lt.1 h1
  cases b <;> simp only [sideHeight, cond_true, cond_false, neg_mul, one_mul, abs_neg, neg_neg,
    abs_of_pos (show 0 < 1 - turnSqueeze 1 t by linarith), h3] <;>
    refine ⟨by linarith, by linarith, ?_, by ring⟩ <;>
    rw [← h2] <;> constructor <;> intro h <;> linarith

/-- Every height below two of the right sign is seen from a side. -/
theorem exists_sideHeight_eq (b : Bool) {u : ℝ} (hu : |u| < 2)
    (hb : 0 < (bif b then 1 else -1) * u) : ∃ t, sideHeight b t = u := by
  have hv : |1 - (bif b then 1 else -1) * u| < 1 := by
    rw [abs_lt]
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    cases b <;> simp only [cond_true, cond_false] at hb ⊢ <;> constructor <;> linarith
  refine ⟨Homeomorph.unitBall.symm ⟨_, mem_ball_zero_iff.2 (by rwa [Real.norm_eq_abs])⟩, ?_⟩
  rw [sideHeight, turnSqueeze, Homeomorph.apply_symm_apply]
  cases b <;> simp

variable [T2Space X] [CompactSpace X] {ι : Type} [Fintype ι] {e : ι → (I × I) × ℝ → X}

/-- What is left of the slabs has the number of prisms for Euler characteristic. -/
theorem exists_isHomologyFinite_sdiff_slabs (hB : IsClosed B)
    (hBfin : (connectedComponentIn B '' B).Finite) (he : ∀ s, IsOpenEmbedding (e s))
    (hd : Pairwise fun s t => Disjoint (range (e s)) (range (e t))) (heB : ∀ s, range (e s) ⊆ B)
    (hp : ∀ y ∈ B \ slabs e, IsPrism P (connectedComponentIn (B \ slabs e) y) ∨
      Nonempty (connectedComponentIn (B \ slabs e) y ≃ₜ closedBall (0 : ℂ) 1 × Circle)) :
    ∃ N, IsHomologyFinite ↥(B \ slabs e) N ∧ eulerCharacteristic ↥(B \ slabs e) =
      ({W ∈ connectedComponentIn (B \ slabs e) '' (B \ slabs e) | IsPrism P W}.ncard : ℤ) := by
  classical
  have hY : IsClosed (B \ slabs e) := hB.sdiff (isOpen_slabs he)
  have hfin := finite_pieces hB hBfin he hd heB
  let part : hfin.toFinset → Set ↥(B \ slabs e) := fun W => Subtype.val ⁻¹' W.1
  choose rep hrep hrepW using fun W : hfin.toFinset => hfin.mem_toFinset.1 W.2
  have hpo : ∀ W, IsOpen (part W) := fun W => by
    obtain ⟨O, hO, hOW⟩ := exists_isOpen_piece hY hfin (rep W)
    have : part W = Subtype.val ⁻¹' O := by
      show Subtype.val ⁻¹' W.1 = _
      rw [← hrepW W, hOW, preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact this ▸ hO.preimage continuous_subtype_val
  have hpd : Pairwise (Function.onFun Disjoint part) := fun W W' hne => disjoint_left.2
    fun x (hx : x.1 ∈ W.1) (hx' : x.1 ∈ W'.1) => hne (Subtype.ext (by
      rw [← hrepW W] at hx
      rw [← hrepW W'] at hx'
      rw [← hrepW W, ← hrepW W', connectedComponentIn_eq hx, connectedComponentIn_eq hx']))
  have hpcov : ⋃ W, part W = univ := eq_univ_of_forall fun x => mem_iUnion.2
    ⟨⟨_, hfin.mem_toFinset.2 (mem_image_of_mem _ x.2)⟩, mem_connectedComponentIn x.2⟩
  let ψ : ∀ W, ↥(part W) ≃ₜ ↥W.1 := fun W => SingularHomology.subspaceHomeomorph _
    ((hrepW W).symm.subset.trans (connectedComponentIn_subset _ _)) fun _ => Iff.rfl
  have hW := fun W : hfin.toFinset => isHomologyFinite_piece (P := P) (W := W.1)
    (hrepW W ▸ hp _ (hrep W))
  obtain ⟨N, -, hYf, -⟩ := exists_isHomologyFinite_of_parts part hpo hpd Finset.univ
    fun W _ => (hW W).1.of_homeomorph (ψ W).symm
  rw [show (⋃ W ∈ (Finset.univ : Finset hfin.toFinset), part W) = univ by simpa using hpcov] at hYf
  refine ⟨N, hYf.of_homeomorph (Homeomorph.Set.univ _), ?_⟩
  rw [eulerCharacteristic_eq_sum_of_parts part hpo hpd hpcov
      fun W => (hW W).1.of_homeomorph (ψ W).symm,
    Finset.sum_congr rfl fun W _ => (eulerCharacteristic_eq_of_homeomorph (ψ W)).trans
      (show eulerCharacteristic ↥W.1 = if IsPrism P W.1 then (1 : ℤ) else 0 by
        split_ifs with h
        exacts [(hW W).2.1 h, (hW W).2.2 h]),
    Finset.sum_coe_sort hfin.toFinset (fun W : Set X => if IsPrism P W then (1 : ℤ) else 0),
    Finset.sum_boole, ← ncard_coe_finset, Finset.coe_filter]
  simp

omit [CompactSpace X] in
/-- The halves of the neighbourhoods collar what is left of the slabs, in the whole. -/
theorem exists_halves (hB : IsClosed B) (he : ∀ s, IsOpenEmbedding (e s))
    (hd : Pairwise fun s t => Disjoint (range (e s)) (range (e t))) (heB : ∀ s, range (e s) ⊆ B) :
    ∃ (n : ℕ) (half : Fin n → (I × I) × ℝ → ↥B) (mid : ι → (I × I) × ℝ → ↥B),
      n = 2 * Fintype.card ι ∧ (∀ a, IsOpenEmbedding (half a)) ∧
      Pairwise (Function.onFun Disjoint fun a => range (half a)) ∧
      (∀ s, IsOpenEmbedding (mid s)) ∧
      Pairwise (Function.onFun Disjoint fun s => range (mid s)) ∧
      IsCollaredPiece (Subtype.val ⁻¹' (B \ slabs e) : Set ↥B)
        (fun q : (Fin n × (I × I)) × ℝ => half q.1.1 (q.1.2, q.2)) ∧
      ((Subtype.val ⁻¹' (B \ slabs e) : Set ↥B) ∪ ⋃ a, range (half a)) ∩ (⋃ s, range (mid s)) =
        ⋃ a, range (half a) ∧
      ((Subtype.val ⁻¹' (B \ slabs e) : Set ↥B) ∪ ⋃ a, range (half a)) ∪ (⋃ s, range (mid s)) =
        univ := by
  classical
  have hY : IsClosed (B \ slabs e) := hB.sdiff (isOpen_slabs he)
  let e' : ι → (I × I) × ℝ → ↥B := fun s q => ⟨e s q, heB s (mem_range_self q)⟩
  have hemb : ∀ s, IsOpenEmbedding (e' s) := fun s => by
    refine ⟨IsEmbedding.of_comp ((he s).continuous.subtype_mk _) continuous_subtype_val
      (he s).isEmbedding, ?_⟩
    have : range (e' s) = Subtype.val ⁻¹' range (e s) := by
      ext x
      exact ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
    exact this ▸ (he s).isOpen_range.preimage continuous_subtype_val
  have hd' : ∀ {s t : ι} {p q}, e' s p = e' t q → s = t ∧ p = q := by
    intro s t p q h
    obtain rfl : s = t := by
      by_contra hne
      exact disjoint_left.1 (hd hne) (mem_range_self p) ⟨q, (congrArg Subtype.val h).symm⟩
    exact ⟨rfl, (hemb s).injective h⟩
  let v := Fintype.equivFin (ι × Bool)
  let half : Fin (Fintype.card (ι × Bool)) → (I × I) × ℝ → ↥B := fun a q =>
    e' (v.symm a).1 (q.1, sideHeight (v.symm a).2 q.2)
  have hhalf : ∀ a, IsOpenEmbedding (half a) := fun a =>
    (hemb _).comp (IsOpenEmbedding.id.prodMap (isOpenEmbedding_sideHeight _))
  have hhd : Pairwise (Function.onFun Disjoint fun a => range (half a)) := by
    intro a a' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    obtain ⟨hs, h⟩ := hd' hq
    refine hne (v.symm.injective (Prod.ext hs.symm ?_))
    have h3 : sideHeight (v.symm a').2 q.2 = sideHeight (v.symm a).2 p.2 := congrArg Prod.snd h
    have h1 := (sideHeight_spec (v.symm a').2 q.2).1
    have h2 := (sideHeight_spec (v.symm a).2 p.2).1
    rw [h3] at h1
    revert h1 h2
    cases (v.symm a).2 <;> cases (v.symm a').2 <;> simp <;> intros <;> linarith
  let mid : ι → (I × I) × ℝ → ↥B := fun s q => e' s (q.1, turnSqueeze 2 q.2)
  have hmid : ∀ s, IsOpenEmbedding (mid s) := fun s =>
    (hemb s).comp (IsOpenEmbedding.id.prodMap (isOpenEmbedding_turnSqueeze two_ne_zero))
  have hmd : Pairwise (Function.onFun Disjoint fun s => range (mid s)) := fun s t hne =>
    disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => hne (hd' (hp.trans hq.symm)).1
  have hmidr : ∀ s q, |q.2| < 2 → e' s q ∈ range (mid s) := fun s q hq => by
    refine ⟨(q.1, Homeomorph.unitBall.symm ⟨q.2 / 2, ?_⟩), ?_⟩
    · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_div, abs_two]
      linarith
    · show e' s (q.1, turnSqueeze 2 _) = e' s q
      rw [turnSqueeze, Homeomorph.apply_symm_apply]
      congr 1
      exact Prod.ext rfl (mul_div_cancel₀ _ two_ne_zero)
  have hhalfr : ∀ s q, |q.2| < 2 → q.2 ≠ 0 → e' s q ∈ ⋃ a, range (half a) := fun s q hq hq0 => by
    obtain ⟨b, hb⟩ : ∃ b : Bool, 0 < (bif b then 1 else -1) * q.2 := by
      rcases hq0.lt_or_gt with h | h
      exacts [⟨false, by simpa using h⟩, ⟨true, by simpa using h⟩]
    obtain ⟨t, ht⟩ := exists_sideHeight_eq b hq hb
    refine mem_iUnion.2 ⟨v (s, b), (q.1, t), ?_⟩
    show e' (v.symm (v (s, b))).1 (q.1, sideHeight (v.symm (v (s, b))).2 t) = e' s q
    rw [Equiv.symm_apply_apply, ht]
  have hYmem : ∀ s q, e' s q ∈ (Subtype.val ⁻¹' (B \ slabs e) : Set ↥B) ↔ 1 ≤ |q.2| := fun s q =>
    ⟨fun h => one_le_abs_of_notMem_slabs h.2,
      fun h => ⟨heB s (mem_range_self q), notMem_slabs he hd h⟩⟩
  refine ⟨_, half, mid, by simp [mul_comm], hhalf, hhd, hmid, hmd,
    ⟨hY.preimage continuous_subtype_val, ?_, ?_, fun k t =>
      (hYmem _ _).trans (sideHeight_spec _ t).2.2.1⟩, ?_, ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · have : Continuous fun q : Fin (Fintype.card (ι × Bool)) × ((I × I) × ℝ) => half q.1 q.2 :=
        continuous_prod_of_discrete_left.2 fun i => (hhalf i).continuous
      exact this.comp (by fun_prop : Continuous
          fun q : (Fin (Fintype.card (ι × Bool)) × (I × I)) × ℝ => (q.1.1, q.1.2, q.2))
    · rintro ⟨⟨i, p⟩, t⟩ ⟨⟨j, q⟩, u⟩ h
      obtain rfl : i = j := by
        by_contra hne
        exact disjoint_left.1 (hhd hne) ⟨_, h⟩ (mem_range_self (q, u))
      obtain ⟨rfl, rfl⟩ : p = q ∧ t = u := Prod.mk.inj ((hhalf i).injective h)
      rfl
    · intro O hO
      rw [show (fun q : (Fin _ × (I × I)) × ℝ => half q.1.1 (q.1.2, q.2)) '' O =
          ⋃ i, half i '' {q | ((i, q.1), q.2) ∈ O} by
        ext x
        simp only [mem_image, mem_iUnion]
        exact ⟨fun ⟨⟨⟨i, p⟩, t⟩, h, hx⟩ => ⟨i, ⟨p, t⟩, h, hx⟩,
          fun ⟨i, ⟨p, t⟩, h, hx⟩ => ⟨((i, p), t), h, hx⟩⟩]
      exact isOpen_iUnion fun i => (hhalf _).isOpenMap _ (hO.preimage (by fun_prop))
  · refine Subset.antisymm (fun x hx => ?_) ?_
    · have hxY := (hY.preimage continuous_subtype_val).frontier_subset hx
      have hS : IsClosed (⋃ s, e s '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) := by
        refine isClosed_iUnion_of_finite fun s => (IsCompact.image ?_ (he s).continuous).isClosed
        have : {p : (I × I) × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 := by ext p; simp
        exact this ▸ isCompact_univ.prod isCompact_Icc
      by_cases hxS : x.1 ∈ ⋃ s, e s '' {q | q.2 ∈ Icc (-1 : ℝ) 1}
      · obtain ⟨s, q, hq, hqx⟩ := mem_iUnion.1 hxS
        have h1 := (hYmem s q).1 ((Subtype.ext hqx : e' s q = x) ▸ hxY)
        obtain ⟨b, hb⟩ : ∃ b : Bool, q.2 = bif b then 1 else -1 := by
          rcases le_abs.1 h1 with h | h
          exacts [⟨true, le_antisymm hq.2 h⟩, ⟨false, le_antisymm (show q.2 ≤ -1 by linarith) hq.1⟩]
        refine ⟨(v (s, b), q.1), Subtype.ext ?_⟩
        show e (v.symm (v (s, b))).1 (q.1, sideHeight (v.symm (v (s, b))).2 0) = x.1
        rw [Equiv.symm_apply_apply, (sideHeight_spec b 0).2.2.2, ← hb]
        exact hqx
      · have hsub : (Subtype.val ⁻¹' (⋃ s, e s '' {q | q.2 ∈ Icc (-1 : ℝ) 1})ᶜ : Set ↥B) ⊆
            Subtype.val ⁻¹' (B \ slabs e) := fun z hz => ⟨z.2, fun h =>
          hz (iUnion_mono (fun s => image_mono (f := e s) (show {q : (I × I) × ℝ | q.2 ∈
            Ioo (-1 : ℝ) 1} ⊆ {q | q.2 ∈ Icc (-1 : ℝ) 1} from fun q hq =>
              Ioo_subset_Icc_self hq)) h)⟩
        exact absurd (interior_maximal hsub (hS.isOpen_compl.preimage continuous_subtype_val) hxS)
          hx.2
    · rintro _ ⟨⟨i, p⟩, rfl⟩
      refine ⟨subset_closure ((hYmem _ _).2 ((sideHeight_spec _ 0).2.2.1.2 le_rfl)), fun hi => ?_⟩
      have hcl : (0 : ℝ) ∈ closure (Ioi 0) := by simp
      obtain ⟨t, ht, ht0⟩ := mem_closure_iff.1 hcl _ (isOpen_interior.preimage
        ((hhalf i).continuous.comp (by fun_prop : Continuous fun t : ℝ => (p, t)))) hi
      exact ((sideHeight_spec _ t).2.2.1.1 ((hYmem _ _).1 (interior_subset ht))).not_gt ht0
  · refine Subset.antisymm ?_ fun x hx => ⟨Or.inr hx, ?_⟩
    · rintro x ⟨hx | hx, hx'⟩
      · obtain ⟨s, q, rfl⟩ := mem_iUnion.1 hx'
        have h1 := (hYmem _ _).1 hx
        refine hhalfr s _ ?_ fun h0 => ?_
        · simpa using (turnSqueeze_spec (Or.inl (rfl : (1 : ℝ) = 1))
            (two_pos : (0 : ℝ) < 2) q.2).1
        · dsimp only at h0 h1
          rw [h0, abs_zero] at h1
          exact absurd h1 zero_lt_one.not_ge
      · exact hx
    · obtain ⟨a, q, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨(v.symm a).1, hmidr _ _ (sideHeight_spec _ _).2.1⟩
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x.1 ∈ slabs e
    · obtain ⟨s, q, hq, hqx⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨s, (Subtype.ext hqx : e' s q = x) ▸
        hmidr s q (lt_trans (abs_lt.2 hq) one_lt_two)⟩)
    · exact Or.inl (Or.inl ⟨x.2, hx⟩)

/-- **The Euler characteristic is the number of prisms less the number of squares.** -/
theorem eulerCharacteristic_eq_of_pieces (hB : IsClosed B)
    (hBfin : (connectedComponentIn B '' B).Finite) (he : ∀ s, IsOpenEmbedding (e s))
    (hd : Pairwise fun s t => Disjoint (range (e s)) (range (e t))) (heB : ∀ s, range (e s) ⊆ B)
    (hp : ∀ y ∈ B \ slabs e, IsPrism P (connectedComponentIn (B \ slabs e) y) ∨
      Nonempty (connectedComponentIn (B \ slabs e) y ≃ₜ closedBall (0 : ℂ) 1 × Circle)) :
    eulerCharacteristic ↥B =
      ({W ∈ connectedComponentIn (B \ slabs e) '' (B \ slabs e) | IsPrism P W}.ncard : ℤ) -
        Fintype.card ι := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨n, half, mid, hn, hhalf, hhd, hmid, hmd, hcY, hinter, hcover⟩ :=
    exists_halves hB he hd heB
  obtain ⟨N, fY, hχY⟩ := exists_isHomologyFinite_sdiff_slabs hB hBfin he hd heB hp
  obtain ⟨N₁, f₁, hχ₁⟩ := exists_isHomologyFinite_iUnion_range hmid hmd
  obtain ⟨N₂, f₂, hχ₂⟩ := exists_isHomologyFinite_iUnion_range hhalf hhd
  have hr : range (fun q : (Fin n × (I × I)) × ℝ => half q.1.1 (q.1.2, q.2)) =
      ⋃ a, range (half a) := by
    ext x
    simp only [mem_iUnion, mem_range]
    exact ⟨fun ⟨q, hq⟩ => ⟨_, _, hq⟩, fun ⟨a, q, hq⟩ => ⟨((a, q.1), q.2), hq⟩⟩
  obtain ⟨hU⟩ := hcY.nonempty_homotopyEquiv
  have hUo := hcY.isOpen_union_range
  have hχU := eulerCharacteristic_eq_of_homotopyEquiv hU
  let φ : ↥(Subtype.val ⁻¹' (B \ slabs e) : Set ↥B) ≃ₜ ↥(B \ slabs e) :=
    SingularHomology.subspaceHomeomorph _ sdiff_subset fun _ => Iff.rfl
  have fU := (fY.of_homeomorph φ.symm).of_homotopyEquiv hU.symm
  rw [hr] at fU hUo hχU
  obtain ⟨-, hχ⟩ := (fU.mono (le_max_left N (max N₁ N₂))).union_of_isOpen hUo
    (isOpen_iUnion fun s => (hmid s).isOpen_range)
    (f₁.mono ((le_max_left N₁ N₂).trans (le_max_right N _)))
    (hinter.symm ▸ f₂.mono ((le_max_right N₁ N₂).trans (le_max_right N _)))
  rw [hcover, hinter, eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ _), ← hχU,
    eulerCharacteristic_eq_of_homeomorph φ, hχY, hχ₁, hχ₂, Fintype.card_fin, hn] at hχ
  rw [hχ]
  push_cast
  ring

end SkeinStructure.Guts

end
