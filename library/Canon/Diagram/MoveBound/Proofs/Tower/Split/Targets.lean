/-
Common targets for two families of clusters, and products of maps with separate supports.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Split.Classes
import Canon.Diagram.MoveBound.Proofs.Tower.Follows
import Canon.Diagram.MoveBound.Proofs.Tower.Image

/-!
# Common targets

Two families of distinct points are joined to one family of points in general position by segments
missing the other points, so both families of clusters move to the same small simplices.  Maps
supported in simplices without common interior points combine to one map.

## Main results

* `LowDimensionalTopology.Tower.exists_targets`, `LowDimensionalTopology.Tower.exists_product`.

This file contains auxiliary lemmas only.
-/

open Set Bornology Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m m' : ℕ}

/-- A polygon that runs through the image of another fills it. -/
theorem IsImage.range_eq [NeZero m]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)}
    {H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)} (h : IsImage H v w) (i : Fin k) :
    range (polyCurve w i) = H '' range (polyCurve v i) := by
  refine Subset.antisymm (range_subset_iff.2 fun t => ?_) ?_
  · obtain ⟨φ, -, -, -, hφ⟩ := h i
    exact ⟨_, mem_range_self (φ t), (hφ t).symm⟩
  · have hrev : Follows H.symm (fun i => polyCurve w i) (fun _ => (m' : ℝ))
        (fun i => polyCurve v i) (fun _ => (m : ℝ)) :=
      Follows.reverse (f := H) (fun x => H.symm_apply_apply x)
        (fun _ => Nat.cast_pos.2 (NeZero.pos m)) h
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨ψ, -, -, -, hψ⟩ := hrev i
    exact ⟨ψ t, (H.apply_symm_apply _).symm.trans (congrArg H (hψ t).symm)⟩

/-- **Common targets in general position.** -/
theorem exists_targets {ι : Type*} [Finite ι] (c c' : ι → EuclideanSpace ℝ (Fin 3))
    (hc : Function.Injective c) (hc' : Function.Injective c') :
    ∃ p : ι → EuclideanSpace ℝ (Fin 3), ∀ i j, j ≠ i →
      (c j ∉ segment ℝ (c i) (p i) ∧ p j ∉ segment ℝ (c i) (p i)) ∧
        (c' j ∉ segment ℝ (c' i) (p i) ∧ p j ∉ segment ℝ (c' i) (p i)) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ S : Finset ι, ∃ p : ι → EuclideanSpace ℝ (Fin 3), ∀ i ∈ S,
      (∀ j, j ≠ i → c j ∉ segment ℝ (c i) (p i) ∧ c' j ∉ segment ℝ (c' i) (p i)) ∧
        ∀ j ∈ S, j ≠ i → p j ∉ segment ℝ (c i) (p i) ∧ p j ∉ segment ℝ (c' i) (p i) by
    obtain ⟨p, hp⟩ := h Finset.univ
    exact ⟨p, fun i j hji => ⟨⟨((hp i (Finset.mem_univ i)).1 j hji).1,
      ((hp i (Finset.mem_univ i)).2 j (Finset.mem_univ j) hji).1⟩,
      ((hp i (Finset.mem_univ i)).1 j hji).2,
      ((hp i (Finset.mem_univ i)).2 j (Finset.mem_univ j) hji).2⟩⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, -, hq⟩ := exists_generic (fun o : ι × Bool × Fin 3 =>
      let d := if o.2.1 then c else c'
      ![![d a, d o.1, d a], ![d a, p o.1, d a], ![d o.1, p o.1, d o.1]] o.2.2) isOpen_univ
      univ_nonempty
    have hline : ∀ (b : Bool) (j : ι) (l : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)),
        (let d := if b then c else c'
        ![![d a, d j, d a], ![d a, p j, d a], ![d j, p j, d j]] l) = ![x, y, x] →
        q ∉ line[ℝ, x, y] := fun b j l x y he hqxy => hq (j, b, l) <| by
      refine SetLike.le_def.1 (affineSpan_mono ℝ ?_) hqxy
      show ({x, y} : Set (EuclideanSpace ℝ (Fin 3))) ⊆ range _
      rw [show (let d := if b then c else c'
        ![![d a, d j, d a], ![d a, p j, d a], ![d j, p j, d j]] l) = ![x, y, x] from he]
      exact insert_subset ⟨0, rfl⟩ (singleton_subset_iff.2 ⟨1, rfl⟩)
    have hfar : ∀ x y : EuclideanSpace ℝ (Fin 3), q ∉ line[ℝ, x, y] → y ≠ x →
        y ∉ segment ℝ x q :=
      fun x y h hne hy => h (mem_affineSpan_of_mem_segment hy hne)
    have hon : ∀ x y : EuclideanSpace ℝ (Fin 3), q ∉ line[ℝ, x, y] → q ∉ segment ℝ x y :=
      fun x y h hqs => h <| by
        rw [segment_eq_image_lineMap] at hqs
        obtain ⟨t, -, rfl⟩ := hqs
        exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    refine ⟨Function.update p a q, fun i hi => ⟨fun j hji => ?_, fun j hj hji => ?_⟩⟩
    · rcases Finset.mem_insert.1 hi with rfl | hiS
      · rw [Function.update_self]
        exact ⟨hfar _ _ (hline true j 0 _ _ rfl) (hc.ne hji),
          hfar _ _ (hline false j 0 _ _ rfl) (hc'.ne hji)⟩
      · rw [Function.update_of_ne (by rintro rfl; exact ha hiS)]
        exact (hp i hiS).1 j hji
    · rcases Finset.mem_insert.1 hi with rfl | hiS
      · rw [Function.update_self, Function.update_of_ne hji]
        refine ⟨fun hpj => ?_, fun hpj => ?_⟩
        · rcases eq_or_ne (p j) (c i) with e | e
          · have hjS : j ∈ S := (Finset.mem_insert.1 hj).resolve_left hji
            exact ((hp j hjS).1 i hji.symm).1 (e ▸ right_mem_segment ℝ _ _)
          · exact hfar _ _ (hline true j 1 _ _ rfl) e hpj
        · rcases eq_or_ne (p j) (c' i) with e | e
          · have hjS : j ∈ S := (Finset.mem_insert.1 hj).resolve_left hji
            exact ((hp j hjS).1 i hji.symm).2 (e ▸ right_mem_segment ℝ _ _)
          · exact hfar _ _ (hline false j 1 _ _ rfl) e hpj
      · rw [Function.update_of_ne (by rintro rfl; exact ha hiS)]
        rcases Finset.mem_insert.1 hj with rfl | hjS
        · rw [Function.update_self]
          exact ⟨hon _ _ (hline true i 2 _ _ rfl), hon _ _ (hline false i 2 _ _ rfl)⟩
        · rw [Function.update_of_ne (by rintro rfl; exact ha hjS)]
          exact (hp i hiS).2 j hjS hji

/-- **Maps with separate supports combine.** -/
theorem exists_product {ι : Type*} [DecidableEq ι] (S : Finset ι) {Q : ℕ}
    (b : ι → AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → ∀ x, (∀ l, 0 < (b i).coord l x) → ∃ l, (b j).coord l x ≤ 0)
    (g : ι → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hg : ∀ i ∈ S, HasPieces Q (g i))
    (hfix : ∀ i ∈ S, ∀ x, (∃ l, (b i).coord l x ≤ 0) → g i x = x) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      HasPieces (Q ^ S.card) h ∧ IsBounded {x | h x ≠ x} ∧
      (∀ i ∈ S, ∀ x, (∀ l, 0 < (b i).coord l x) → (∀ l, 0 < (b i).coord l (g i x)) →
        h x = g i x) ∧
      ∀ x, (∀ i ∈ S, ∃ l, (b i).coord l x ≤ 0) → h x = x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl _, hasPieces_one_id, by simp, by simp, fun _ _ => rfl⟩
  | insert a S ha ih =>
    obtain ⟨h, hp, hbd, hin, hout⟩ := ih
      (fun i hi j hj => hb i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      fun i hi => hfix i (Finset.mem_insert_of_mem hi)
    have hga := hfix a (Finset.mem_insert_self a S)
    refine ⟨h.trans (g a), ((hg a (Finset.mem_insert_self a S)).comp hp).mono ?_,
      isBounded_moved_trans hbd ((isBounded_nonneg_coord (b a)).subset fun x hx => ?_),
      fun i hi x hx hgx => ?_, fun x hx => ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_comm]
    · by_contra hn
      simp only [mem_ofPred_eq, not_forall, not_le] at hn
      exact hx (hga x (hn.imp fun _ => le_of_lt))
    · rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 hi with rfl | hiS
      · rw [hout x fun j hj => hb i hi j (Finset.mem_insert_of_mem hj)
          (fun e => ha (e ▸ hj)) x hx]
      · rw [hin i hiS x hx hgx, hga _ (hb i hi a (Finset.mem_insert_self a S)
          (fun e => ha (e ▸ hiS)) _ hgx)]
    · rw [Homeomorph.trans_apply, hout x fun i hi => hx i (Finset.mem_insert_of_mem hi),
        hga x (hx a (Finset.mem_insert_self a S))]

/-- Affine pieces of a map given by the signs of affine functions. -/
theorem hasPieces_of_isPLWithin {N : ℕ}
    {h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)} (hh : IsPLWithin N h) :
    HasPieces (2 ^ N) h := by
  classical
  obtain ⟨s, hs, hreg⟩ := hh.affine_on_regions
  choose g hg using hreg
  have hcard : Fintype.card (s → Bool) = 2 ^ s.card := by simp
  let σ : (s → Bool) → (EuclideanSpace ℝ (Fin 3) →ᴬ[ℝ] ℝ) → Bool :=
    fun τ f => if hf : f ∈ s then τ ⟨f, hf⟩ else true
  refine HasPieces.mono (K := 2 ^ s.card) ?_ (Nat.pow_le_pow_right (by norm_num) hs)
  refine ⟨fun q => (g (σ ((Fintype.equivFinOfCardEq hcard).symm q)) :
    EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)), fun x _ => ?_⟩
  refine ⟨Fintype.equivFinOfCardEq hcard fun f => decide (0 ≤ f.1 x), ?_⟩
  simp only [Equiv.symm_apply_apply]
  refine hg _ fun f hf => ?_
  by_cases h0 : 0 ≤ f x <;> simp [σ, hf, h0, le_of_not_ge]

end LowDimensionalTopology.Tower
