/-
Discs retreat into the flat surface of some of the components.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Lemmas.LowDimensionalTopology.Tower.KeptDiscs.Spots
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat

/-!
# Discs retreat into the surface of some components

Let some components of the placed discs of numbers `x` be kept, and let numbers `y` count the kept
crossings on every edge.  The discs of `y` and the kept ones are carried onto each other along the
segments across them, inside their tetrahedra.  So a loop on the discs of `y` that bounds in a set
with all the tetrahedra is homotopic there to one on the kept part, and that part retreats with
the discs of `x`, being open and closed in them.

## Main results

* `LowDimensionalTopology.Tower.discsRetreat_placedBand_of_kept`: discs retreat into the discs of `y`.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ}

/-- The placed band at level zero is that of the discs. -/
theorem placedBand_zero_eq :
    placedBand V x {0} = {P | ∃ t k j, j < x (t, k.castLE (by norm_num)) ∧
      ∃ z ∈ flatPiece x t k j, placeMap V t z = P} := by
  ext P
  simp only [placedBand, mem_iUnion, mem_image, flatBand_singleton, mem_ofPred_eq]
  exact ⟨fun ⟨t, z, ⟨k, j, hj, hz⟩, he⟩ => ⟨t, k, j, hj, z, hz, he⟩,
    fun ⟨t, k, j, hj, z, hz, he⟩ => ⟨t, z, ⟨k, j, hj, hz⟩, he⟩⟩

open Classical in
/-- **Discs retreat into the flat surface of some components of a surface** when they retreat
into the whole surface. -/
theorem discsRetreat_placedBand_of_kept [Finite τ] {y : τ × Fin 10 → ℕ}
    (hx : IsLabelledNumbers V x) (hy : IsLabelledNumbers V y) {O S : Set (Fin N → ℝ)}
    (hO : ∀ t (z : stdSimplex ℝ (Fin 4)), placeMap V t z ∈ O) (hS : S ⊆ placedBand V x {0})
    (hSc : IsClosed S) (hSd : IsClosed (placedBand V x {0} \ S))
    (hcount : ∀ t a b, a ≠ b → edgeGaps y t a b = ((Finset.range (edgeGaps x t a b - 1)).filter
      fun i : ℕ => placeMap V t (edgePoint a b (((i : ℝ) + 1) / edgeGaps x t a b)) ∈ S).card + 1)
    (h : DiscsRetreat O (placedBand V x {0})) : DiscsRetreat O (placedBand V y {0}) := by
  have hk : IsKeptPart V x y S := ⟨hx, hy.numbers, hS, hSc, hSd, fun t a b hab => by
    rw [hcount t a b hab, Nat.count_eq_card_filter_range]
    rfl⟩
  -- the kept discs and their numbers
  set K : τ → Fin 7 → ℕ → Prop := fun t k j =>
    j < x (t, k.castLE (by norm_num)) ∧ IsKeptDisc V x S t k j
  have hlt : ∀ t k j, K t k j →
      Nat.count (IsKeptDisc V x S t k) j < y (t, k.castLE (by norm_num)) := fun t k j hj => by
    rw [← hk.count_eq t k]
    exact Nat.count_strict_mono hj.2 hj.1
  have hex : ∀ t k i, i < y (t, k.castLE (by norm_num)) →
      ∃ j, K t k j ∧ Nat.count (IsKeptDisc V x S t k) j = i := fun t k i hi => by
    obtain ⟨j, hj, hjk, e⟩ := exists_count_eq _ _ (lt_of_lt_of_eq hi (hk.count_eq t k).symm)
    exact ⟨j, ⟨hj, hjk⟩, e⟩
  choose! σ hσK hσ using hex
  obtain ⟨p, hp, hpe⟩ := exists_discMap hx hy.numbers K
    (fun t k => Nat.count (IsKeptDisc V x S t k)) (fun _ _ _ h => h.1) hlt
    fun t u k k' j j' e e' hj hj' he => (hk.discSpot_eq_iff hj.1 hj'.1 hj.2 hj'.2 e e').1 he
  obtain ⟨q, hq, hqe⟩ := exists_discMap hy hx.numbers
    (fun t k i => i < y (t, k.castLE (by norm_num))) σ (fun _ _ _ h => h)
    (fun t k i hi => (hσK t k i hi).1) fun t u k k' i i' e e' hi hi' he => by
      obtain ⟨hj, hjk⟩ := hσK t k i hi
      obtain ⟨hj', hjk'⟩ := hσK u k' i' hi'
      refine (hk.discSpot_eq_iff hj hj' hjk hjk' e e').2 ?_
      rwa [hσ t k i hi, hσ u k' i' hi']
  rw [← placedBand_zero_eq] at hq
  have hKS : {P | ∃ t k j, K t k j ∧ ∃ z ∈ flatPiece x t k j, placeMap V t z = P} = S := by
    refine Subset.antisymm ?_ fun P hP => ?_
    · rintro _ ⟨t, k, j, hj, z, hz, rfl⟩
      exact hj.2 z hz
    · obtain ⟨t, k, j, hj, z, hz, rfl⟩ := placedBand_zero_eq (V := V) ▸ hS hP
      exact ⟨t, k, j, ⟨hj, (hk.mem_iff hj hz).1 hP⟩, z, hz, rfl⟩
  rw [hKS] at hp
  -- where a disc of `y` and its disc of `x` lie
  have hback : ∀ P ∈ placedBand V y {0}, ∃ t, ∃ z w : stdSimplex ℝ (Fin 4),
      placeMap V t z = P ∧ placeMap V t w = q P ∧ q P ∈ S ∧ p (q P) = P := by
    intro P hP
    obtain ⟨t, k, i, hi, z, hz, rfl⟩ := placedBand_zero_eq (V := V) ▸ hP
    obtain ⟨hj, hjk⟩ := hσK t k i hi
    obtain ⟨w, hw, hwe⟩ := exists_levelMove_mem hy.numbers hx.numbers hi hj hz
    rw [hqe t k i hi z hz, ← hwe]
    refine ⟨t, z, w, rfl, rfl, hjk w hw, ?_⟩
    rw [hpe t k _ ⟨hj, hjk⟩ w hw, hσ t k i hi, hwe,
      levelMove_levelMove_self hy.numbers hx.numbers hi hj hz]
  have hfwd : MapsTo p S (placedBand V y {0}) := fun P hP => by
    rw [← hKS] at hP
    obtain ⟨t, k, j, hj, z, hz, rfl⟩ := hP
    obtain ⟨w, hw, hwe⟩ := exists_levelMove_mem hx.numbers hy.numbers hj.1 (hlt t k j hj) hz
    rw [hpe t k j hj z hz, ← hwe, placedBand_zero_eq]
    exact ⟨t, k, _, hlt t k j hj, w, hw, rfl⟩
  refine .of_nullhomotopic fun γ γ' he hnull => ?_
  -- the loop on the kept part
  have hqγ : Continuous fun z => q (γ z) :=
    hq.comp_continuous (continuous_subtype_val.comp γ.continuous) fun z => (γ z).2
  have hseg : ∀ (s : unitInterval) z,
      (1 - (s : ℝ)) • (γ' z : Fin N → ℝ) + (s : ℝ) • q (γ z) ∈ O := by
    intro s z
    obtain ⟨t, a, b, ha, hb, -, -⟩ := hback _ (γ z).2
    rw [← he, ← hb, ← ha, ← map_smul, ← map_smul, ← map_add]
    exact hO t ⟨_, convex_stdSimplex ℝ _ a.2 b.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)⟩
  have hqO : ∀ z, q (γ z) ∈ O := fun z => by simpa using hseg 1 z
  have hqS : ∀ z, q (γ z) ∈ S := fun z => by
    obtain ⟨-, -, -, -, -, h, -⟩ := hback _ (γ z).2
    exact h
  let δ : C(Circle, placedBand V x {0}) := ⟨fun z => ⟨q (γ z), hS (hqS z)⟩, hqγ.subtype_mk _⟩
  let δ' : C(Circle, O) := ⟨fun z => ⟨q (γ z), hqO z⟩, hqγ.subtype_mk _⟩
  obtain ⟨o, ho⟩ := hnull
  have hline : γ'.Homotopic δ' := ⟨{
    toFun := fun r => ⟨_, hseg r.1 r.2⟩
    continuous_toFun := by
      have := hqγ.comp (continuous_snd (X := unitInterval) (Y := Circle))
      exact Continuous.subtype_mk (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp
          (γ'.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul this)) _
    map_zero_left := fun z => Subtype.ext (by simp)
    map_one_left := fun z => Subtype.ext (by simp [δ']) }⟩
  have hδ : δ.Nullhomotopic :=
    h.nullhomotopic δ δ' (fun _ => rfl) ⟨o, hline.symm.trans ho⟩
  -- back onto the discs of `y`
  let f : (Fin N → ℝ) → Fin N → ℝ := fun P => if P ∈ S then p P else γ 1
  have hf : ContinuousOn f (placedBand V x {0}) := by
    rw [← union_sdiff_cancel hS]
    exact (hp.congr fun P hP => if_pos hP).union_of_isClosed
      (continuousOn_const.congr fun P hP => if_neg hP.2) hSc hSd
  have hfmem : ∀ P : placedBand V x {0}, f P ∈ placedBand V y {0} := fun P => by
    by_cases hP : (P : Fin N → ℝ) ∈ S
    · rw [show f P = p P from if_pos hP]
      exact hfwd hP
    · rw [show f P = γ 1 from if_neg hP]
      exact (γ 1).2
  let F : C(placedBand V x {0}, placedBand V y {0}) :=
    ⟨fun P => ⟨f P, hfmem P⟩, (hf.comp_continuous continuous_subtype_val fun P => P.2).subtype_mk _⟩
  have hFγ : F.comp δ = γ := ContinuousMap.ext fun z => Subtype.ext <| by
    obtain ⟨-, -, -, -, -, -, hpq⟩ := hback _ (γ z).2
    exact (if_pos (hqS z)).trans hpq
  exact hFγ ▸ hδ.comp_right F

end LowDimensionalTopology.Tower
