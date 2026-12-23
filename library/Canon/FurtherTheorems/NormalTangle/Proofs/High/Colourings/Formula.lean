/-
The number of colourings of a framed tangle.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Gluing
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Matching

/-!
# The number of colourings

A colouring of a framed tangle is given by the colours at the beginnings of its arcs and circles.
At the end of an arc stands the same colour, or its image under the sign if the bases turn along the
arc, and a circle along which the bases turn has a colour that the sign fixes.

## Main definitions

* `FieldTheoryResults.FramedCurves.IsScheme M p q T arc circle e ω`: the arcs of `M` join its ends as `e`
  tells, and the bases turn along the curves as the signs `ω` tell.

## Main results

* `FieldTheoryResults.FramedCurves.IsScheme.numColourings_eq`
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace FurtherNotions.SpinReduction HigherFusion.Ribbon
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} {m n : ℕ}

/-- The arcs of the framed tangle, numbered by `Fin m`, join its ends as `e` tells, and along the
arcs and the circles the bases turn as the signs `ω` tell. -/
structure IsScheme (M : FramedCurves k a b) (p : Fin a.length → ℝ) (q : Fin b.length → ℝ)
    (T : Set (EuclideanSpace ℝ (Fin (k + 2)))) (arc : Fin m → ℝ → EuclideanSpace ℝ (Fin (k + 2)))
    (circle : Fin n → ℝ → EuclideanSpace ℝ (Fin (k + 2)))
    (e : Fin m × Bool ≃ Fin a.length ⊕ Fin b.length) (ω : Fin m ⊕ Fin n → ℤˣ) : Prop where
  hasPositions : HasPositions M p q
  subset : T ⊆ M.carrier
  inter_subset : M.carrier ∩ heightCLM ⁻¹' Icc (0 : ℝ) 1 ⊆ T
  isParam : IsSlabParam T heightCLM 0 1 (fun x => cross (M.frameAt x)) arc circle
  arc_eq i ε : arc i (beyond ε 0) = endPoint p q (e (i, ε))
  hasTurning_arc i : HasTurning (fun t => completion (M.frameAt (arc i t)))
    (spinSign (k + 2) (ω (.inl i)) * endLift (endSign (e (i, true))) *
      (endLift (endSign (e (i, false))))⁻¹)
  hasTurning_circle j : HasTurning (fun t => completion (M.frameAt (circle j t)))
    (spinSign (k + 2) (ω (.inr j)))

namespace IsScheme

variable {M : FramedCurves k a b} {p : Fin a.length → ℝ} {q : Fin b.length → ℝ}
  {T : Set (EuclideanSpace ℝ (Fin (k + 2)))} {arc : Fin m → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {circle : Fin n → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {e : Fin m × Bool ≃ Fin a.length ⊕ Fin b.length} {ω : Fin m ⊕ Fin n → ℤˣ}
  (h : IsScheme M p q T arc circle e ω) {S : Type*} [MulAction ℤˣ S]
include h

theorem circle_mem (j : Fin n) (t : ℝ) : circle j t ∈ T :=
  ((Set.ext_iff.1 h.isParam.union_eq _).1 (.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))).1

theorem curve_mem (i : Fin m ⊕ Fin n) (t : unitInterval) :
    Sum.elim arc circle i t ∈ T ∩ heightCLM ⁻¹' Icc (0 : ℝ) 1 := by
  rw [← h.isParam.union_eq]
  rcases i with i | j
  · exact .inl (mem_iUnion.2 ⟨i, t, t.2, rfl⟩)
  · exact .inr (mem_iUnion.2 ⟨j, mem_range_self _⟩)

theorem arc_zero (i : Fin m) : arc i 0 = endPoint p q (e (i, false)) := by
  simpa using h.arc_eq i false

theorem arc_one (i : Fin m) : arc i 1 = endPoint p q (e (i, true)) := by
  simpa using h.arc_eq i true

/-- The curves have continuous lifts. -/
theorem exists_lifts : ∃ Φ : (Fin m ⊕ Fin n) × unitInterval → lifts M, Continuous Φ ∧
    (∀ i t, (Φ (i, t)).1.1 = Sum.elim arc circle i t) ∧
    (∀ i, Φ (.inl i, 0) = h.hasPositions.lift (e (i, false))) ∧
    (∀ i, Φ (.inl i, 1) = ω (.inl i) • h.hasPositions.lift (e (i, true))) ∧
    ∀ j, Φ (.inr j, 1) = ω (.inr j) • Φ (.inr j, 0) := by
  have hm : ∀ i t, Sum.elim arc circle i t ∈ M.carrier := by
    rintro (i | j) t
    · exact h.subset (h.isParam.arc_mem i t)
    · exact h.subset (h.circle_mem j t)
  have hc : ∀ i, Continuous (Sum.elim arc circle i) := by
    rintro (i | j)
    · exact (h.isParam.arc_contDiff i).continuous
    · exact (h.isParam.circle_contDiff j).continuous
  have hp : ∀ i t, completion (M.frameAt (Sum.elim arc circle i t)) ∈ DetPos (Fin (k + 2)) :=
    fun i t => completion_mem (linearIndependent_frameAt (hm i t))
  have hγ : ∀ i, Continuous fun t => completion (M.frameAt (Sum.elim arc circle i t)) := fun i =>
    continuousOn_completion.comp_continuous (continuousOn_frameAt.comp_continuous (hc i) (hm i))
      fun t => linearIndependent_frameAt (hm i t)
  have h0 : ∀ i, ∃ g : spin (EuclideanSpace ℝ (Fin (k + 2))), (rotation (k + 2) g).1 =
      polar (completion (M.frameAt (Sum.elim arc circle i 0))) ∧
        ∀ i', i = .inl i' → g = endLift (endSign (e (i', false))) := by
    rintro (i | j)
    · refine ⟨endLift (endSign (e (i, false))), ?_, by rintro _ ⟨⟩; rfl⟩
      rw [rotation_endLift, Sum.elim_inl, h.arc_zero, (h.hasPositions.endPoint_mem _).2]
      rfl
    · obtain ⟨g, hg⟩ := rotation_surjective (k + 2) ⟨_, polar_mem (hp (.inr j) 0)⟩
      exact ⟨g, congrArg Subtype.val hg, by rintro _ ⟨⟩⟩
  choose g hg hg' using h0
  choose δ hδ0 hδ using fun i => exists_lift (hγ i) (hp i) (hg i)
  refine ⟨fun x => ⟨(Sum.elim arc circle x.1 x.2, δ x.1 x.2), hm _ _, (h.curve_mem _ _).2, hδ _ _⟩,
    ?_, fun _ _ => rfl, fun i => ?_, fun i => ?_, fun j => ?_⟩
  · exact continuous_prod_of_discrete_left.2 fun i => Continuous.subtype_mk
      (((hc i).comp continuous_subtype_val).prodMk ((δ i).continuous.comp continuous_subtype_val)) _
  · refine Subtype.ext (Prod.ext (h.arc_zero i) ?_)
    exact (hδ0 _).trans (hg' _ i rfl)
  · refine Subtype.ext (Prod.ext (h.arc_one i) ?_)
    refine ((h.hasTurning_arc i).apply_one (δ (.inl i)).continuous (hδ _)).trans ?_
    rw [hδ0, hg' _ i rfl, inv_mul_cancel_right]
    rfl
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · have := h.isParam.circle_periodic j 0
      rwa [zero_add] at this
    · exact (h.hasTurning_circle j).apply_one (δ (.inr j)).continuous (hδ _)

/-- A colouring is given by the colours at the beginnings of the curves. -/
theorem exists_equiv : ∃ E : Colouring M S ≃
      {κ : Fin m ⊕ Fin n → S // ∀ j, ω (.inr j) • κ (.inr j) = κ (.inr j)},
    ∀ c i, c.colour (h.hasPositions.lift (e (i, false))) = (E c).1 (.inl i) ∧
      c.colour (h.hasPositions.lift (e (i, true))) = ω (.inl i) • (E c).1 (.inl i) := by
  obtain ⟨Φ, hΦ, hcurve, h0, h1, hω⟩ := h.exists_lifts
  have hconst : ∀ (c : Colouring M S) i t, c.colour (Φ (i, t)) = c.colour (Φ (i, 0)) := fun c i t =>
    (c.isLocallyConstant.comp_continuous (hΦ.comp (continuous_const.prodMk
      continuous_id))).apply_eq_of_preconnectedSpace t 0
  have hfree : ∀ {ε : ℤˣ} {y : lifts M}, y = ε • y → ε = 1 := fun {ε y} hy => by
    have h2 : y.1.2 = spinSign (k + 2) ε * y.1.2 := congrArg (fun y => y.1.2) hy
    exact spinSign_injective _ ((right_eq_mul.1 h2).trans (map_one _).symm)
  have hs : ∀ y, ∃ (ε : ℤˣ) (x : (Fin m ⊕ Fin n) × unitInterval), ε • Φ x = y := fun y => by
    have hy : y.1.1 ∈ T ∩ heightCLM ⁻¹' Icc (0 : ℝ) 1 :=
      ⟨h.inter_subset ⟨y.2.1, y.2.2.1⟩, y.2.2.1⟩
    obtain ⟨x, hx⟩ : ∃ x, (Φ x).1.1 = y.1.1 := by
      rw [← h.isParam.union_eq] at hy
      rcases hy with hy | hy
      · obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 hy
        exact ⟨(.inl i, ⟨t, ht⟩), (hcurve _ _).trans hit⟩
      · obtain ⟨j, t, hjt⟩ := mem_iUnion.1 hy
        refine ⟨(.inr j, ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩), ?_⟩
        rw [hcurve, ← hjt]
        have := (h.isParam.circle_periodic j).int_mul (-⌊t⌋) t
        rwa [mul_one, Int.cast_neg, ← sub_eq_add_neg] at this
    obtain ⟨ε, hε⟩ := exists_eq_spinSign_mul (g := (Φ x).1.2) (h := y.1.2)
      (Subtype.ext ((Φ x).2.2.2.trans (hx ▸ y.2.2.2.symm)))
    exact ⟨ε, x, Subtype.ext (Prod.ext hx hε.symm)⟩
  have hex : ∀ κ : Fin m ⊕ Fin n → S, (∀ j, ω (.inr j) • κ (.inr j) = κ (.inr j)) →
      ∃! c : Colouring M S, ∀ x, c.colour (Φ x) = κ x.1 := fun κ hκ => by
    refine existsUnique_colouring hΦ hs
      ((IsLocallyConstant.of_discrete κ).comp_continuous continuous_fst) ?_
    rintro ⟨i, t⟩ ⟨i', t'⟩ ε hx
    have hx' : Sum.elim arc circle i t = Sum.elim arc circle i' t' := by
      rw [← hcurve, ← hcurve, hx]
      rfl
    rcases i with i | j <;> rcases i' with i' | j'
    · obtain ⟨rfl, ht⟩ := h.isParam.arc_injective _ _ _ t.2 _ t'.2 hx'
      obtain rfl := Subtype.ext ht
      rw [hfree hx, one_smul]
    · exact absurd hx' (h.isParam.arc_ne_circle i j' t t.2 t')
    · exact absurd hx'.symm (h.isParam.arc_ne_circle i' j t' t'.2 t)
    · have key : ∀ j (t : unitInterval), ∃ (t₀ : unitInterval) (ε : ℤˣ), (t₀ : ℝ) ∈ Ico (0 : ℝ) 1 ∧
          Φ (.inr j, t) = ε • Φ (.inr j, t₀) ∧ ε • κ (.inr j) = κ (.inr j) := fun j t => by
        rcases t.2.2.lt_or_eq with ht | ht
        · exact ⟨t, 1, ⟨t.2.1, ht⟩, (one_smul _ _).symm, one_smul _ _⟩
        · obtain rfl : t = 1 := Subtype.ext ht
          exact ⟨0, ω (.inr j), ⟨le_rfl, one_pos⟩, hω j, hκ j⟩
      obtain ⟨t₀, ε₀, ht₀, h2, h3⟩ := key j t
      obtain ⟨t₁, ε₁, ht₁, h4, h5⟩ := key j' t'
      rw [h2, h4, ← eq_inv_smul_iff, ← mul_smul, ← mul_smul] at hx
      have h6 : circle j t₀ = circle j' t₁ := by
        have h7 := congrArg (fun y => y.1.1) hx
        exact ((hcurve _ _).symm.trans h7).trans (hcurve _ _)
      obtain ⟨rfl, ht⟩ := h.isParam.circle_injective _ _ _ ht₀ _ ht₁ h6
      obtain rfl := Subtype.ext ht
      have h8 := hfree hx
      rw [mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul] at h8
      show κ (.inr j) = ε • κ (.inr j)
      rw [h8, mul_smul, inv_smul_eq_iff.2 h5.symm, h3]
  refine ⟨Equiv.ofBijective (fun c => ⟨fun i => c.colour (Φ (i, 0)), fun j => ?_⟩)
    ⟨fun c c' hc => ?_, fun κ => ?_⟩, fun c i => ⟨?_, ?_⟩⟩
  · rw [← c.colour_smul, ← hω, hconst]
  · obtain ⟨d, -, hd⟩ := hex (fun i => c.colour (Φ (i, 0))) fun j => by
      rw [← c.colour_smul, ← hω, hconst]
    refine (hd c fun x => hconst c _ _).trans (hd c' fun x => ?_).symm
    exact (hconst c' _ _).trans (congrFun (congrArg Subtype.val hc) x.1).symm
  · obtain ⟨c, hc, -⟩ := hex κ.1 κ.2
    exact ⟨c, Subtype.ext (funext fun i => hc (i, 0))⟩
  · rw [← h0]
    rfl
  · show _ = _ • c.colour (Φ (.inl i, 0))
    rw [← hconst c _ 1, h1, c.colour_smul, smul_smul, Int.units_mul_self, one_smul]

/-- The colours at the ends of a colouring. -/
theorem map_colour_eq_iff (c : Colouring M S) (x : Fin a.length → S) (y : Fin b.length → S) :
    ((bottom M).map c.colour = List.ofFn x ∧ (top M).map c.colour = List.ofFn y) ↔
      ∀ z, c.colour (h.hasPositions.lift z) = Sum.elim x y z := by
  rw [(isRow_bottom M).eq h.hasPositions.isRow_bottom, (isRow_top M).eq h.hasPositions.isRow_top,
    List.map_ofFn, List.map_ofFn, List.ofFn_inj, List.ofFn_inj, funext_iff, funext_iff, Sum.forall]
  rfl

/-- **The number of colourings.** -/
theorem numColourings_eq (x : Fin a.length → S) (y : Fin b.length → S) :
    numColourings M (List.ofFn x) (List.ofFn y) = schemeCount e ω (Sum.elim x y) := by
  obtain ⟨E, hE⟩ := h.exists_equiv (S := S)
  rw [numColourings, Nat.card_congr (Equiv.subtypeEquivRight fun c => h.map_colour_eq_iff c x y),
    schemeCount]
  split_ifs with hxy
  · rw [← Nat.card_pi]
    refine Nat.card_congr (Equiv.ofBijective (fun c j => ⟨(E c.1).1 (.inr j), (E c.1).2 j⟩)
      ⟨fun c c' hc => Subtype.ext (E.injective (Subtype.ext (funext ?_))), fun f => ?_⟩)
    · rintro (i | j)
      · rw [← (hE c.1 i).1, ← (hE c'.1 i).1, c.2, c'.2]
      · exact congrArg Subtype.val (congrFun hc j)
    · let κ : {κ : Fin m ⊕ Fin n → S // ∀ j, ω (.inr j) • κ (.inr j) = κ (.inr j)} :=
        ⟨Sum.elim (fun i => Sum.elim x y (e (i, false))) fun j => (f j).1, fun j => (f j).2⟩
      refine ⟨⟨E.symm κ, fun z => ?_⟩, funext fun j => Subtype.ext ?_⟩
      · obtain ⟨⟨i, ε⟩, rfl⟩ := e.surjective z
        cases ε
        · rw [(hE _ i).1, E.apply_symm_apply]
          rfl
        · rw [(hE _ i).2, E.apply_symm_apply, hxy]
          rfl
      · simp only [E.apply_symm_apply]
        rfl
  · refine Nat.card_eq_zero.2 (.inl ⟨fun c => hxy fun i => ?_⟩)
    rw [← c.2, ← c.2, (hE c.1 i).1, (hE c.1 i).2]

end IsScheme

end FieldTheoryResults.FramedCurves
