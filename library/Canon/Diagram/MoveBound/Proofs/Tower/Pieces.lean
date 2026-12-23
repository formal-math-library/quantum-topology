/-
Maps with boundedly many affine pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.BoundedPL
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Maps with boundedly many affine pieces

A map has at most `K` pieces if at every point it agrees with one of `K` affine maps.  This count
multiplies under composition and does not grow on inverting a homeomorphism.  In dimension `d` a
homeomorphism with `K` pieces that moves only a bounded set is affine on the closed sign regions of
the `d K ^ 2` coordinate differences of its pieces.

## Main definitions

* `LowDimensionalTopology.Tower.HasPieces`.

## Main results

* `LowDimensionalTopology.Tower.HasPieces.comp`, `LowDimensionalTopology.Tower.HasPieces.symm`.
* `LowDimensionalTopology.Tower.HasPieces.isPLWithin`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {K L : ℕ}

/-- At every point the map agrees with one of `K` affine maps. -/
abbrev HasPieces (K : ℕ) (f : E → F) : Prop :=
  HasPiecesOn K f univ

/-- An affine map has one piece. -/
theorem hasPieces_one (A : E →ᵃ[ℝ] F) : HasPieces 1 A :=
  hasPiecesOn_affine A univ

/-- The identity has one piece. -/
theorem hasPieces_one_id : HasPieces 1 (id : E → E) :=
  hasPieces_one (AffineMap.id ℝ E)

/-- More pieces may be allowed. -/
theorem HasPieces.mono {f : E → F} (h : HasPieces K f) (hKL : K ≤ L) : HasPieces L f :=
  HasPiecesOn.mono h hKL

/-- The pieces of a composition are compositions of pieces. -/
theorem HasPieces.comp {g : F → G} {f : E → F} (hg : HasPieces L g) (hf : HasPieces K f) :
    HasPieces (L * K) (g ∘ f) :=
  HasPiecesOn.comp hg hf (mapsTo_univ _ _)

/-- A finite union of closed sets without interior has none. -/
theorem interior_biUnion_eq_empty {X ι : Type*} [TopologicalSpace X] (s : Finset ι) {Z : ι → Set X}
    (hZ : ∀ i ∈ s, IsClosed (Z i) ∧ interior (Z i) = ∅) : interior (⋃ i ∈ s, Z i) = ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty
      (hZ a (Finset.mem_insert_self _ _)).1 (ih fun i hi => hZ i (Finset.mem_insert_of_mem hi))]
    exact (hZ a (Finset.mem_insert_self _ _)).2

/-- **The inverse has no more pieces.** -/
theorem HasPieces.symm [FiniteDimensional ℝ E] {h : E ≃ₜ E} (hh : HasPieces K h) :
    HasPieces K h.symm := by
  classical
  obtain ⟨A, hA⟩ := hh
  let Z : Fin K → Set E := fun i => {x | h x = A i x}
  have hZ : ∀ i, IsClosed (Z i) := fun i =>
    isClosed_eq h.continuous (A i).continuous_of_finiteDimensional
  have hbad : ∀ i, ¬ Function.Bijective (A i) → interior (Z i) = ∅ := by
    intro i hi
    by_contra hne
    refine hi ((AffineMap.linear_bijective_iff (A i)).1 ?_)
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
    have hsub : (fun y => y - A i 0) '' (h '' interior (Z i)) ⊆
        LinearMap.range (A i).linear := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, ?_⟩
      have hy' : h y = A i y := interior_subset (s := Z i) hy
      simp only [hy']
      simp [congrFun (A i).decomp y]
    have hopen : IsOpen ((fun y => y - A i 0) '' (h '' interior (Z i))) :=
      (Homeomorph.subRight (A i 0)).isOpenMap _ (h.isOpenMap _ isOpen_interior)
    have htop := Submodule.eq_top_of_nonempty_interior' _
      ⟨h x - A i 0, interior_maximal hsub hopen
        (mem_image_of_mem (fun y => y - A i 0) (mem_image_of_mem h hx))⟩
    have hsurj := LinearMap.range_eq_top.1 htop
    exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  let B : Fin K → E →ᵃ[ℝ] E := fun i =>
    if hb : Function.Bijective (A i) then (AffineEquiv.ofBijective hb).symm.toAffineMap
    else AffineMap.id ℝ E
  refine ⟨B, fun y _ => ?_⟩
  set good : Set E := ⋃ i ∈ ({i | Function.Bijective (A i)} : Finset (Fin K)), Z i
  have hcover : (univ : Set E) ⊆ good := by
    have hcl : IsClosed good := isClosed_biUnion_finset fun i _ => hZ i
    have hrest : goodᶜ ⊆ ⋃ i ∈ ({i | ¬ Function.Bijective (A i)} : Finset (Fin K)), Z i :=
      fun x hx => by
        obtain ⟨i, hi⟩ := hA x (mem_univ x)
        simp only [good, mem_compl_iff, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          exists_prop, not_exists, not_and] at hx ⊢
        exact ⟨i, fun hb => hx i hb hi, hi⟩
    have := interior_maximal hrest hcl.isOpen_compl
    rw [interior_biUnion_eq_empty _ fun i hi =>
      ⟨hZ i, hbad i (Finset.mem_filter.1 hi).2⟩] at this
    intro x _
    by_contra hx
    exact this hx
  obtain ⟨i, hi, hix⟩ := mem_iUnion₂.1 (hcover (mem_univ (h.symm y)))
  have hb : Function.Bijective (A i) := (Finset.mem_filter.1 hi).2
  refine ⟨i, ?_⟩
  have hy : y = A i (h.symm y) := by simpa [Z] using hix
  conv_rhs => rw [hy]
  simp only [B, dif_pos hb]
  exact ((AffineEquiv.ofBijective hb).symm_apply_apply _).symm

/-- **A homeomorphism with `K` pieces moving only a bounded set is piecewise linear within
`d K ^ 2`, `d` being the dimension.** -/
theorem HasPieces.isPLWithin [FiniteDimensional ℝ E] {h : E ≃ₜ E} (hh : HasPieces K h)
    (hid : Bornology.IsBounded {x | h x ≠ x}) :
    IsPLWithin (Module.finrank ℝ E * K ^ 2) h := by
  classical
  refine ⟨?_, hid⟩
  obtain ⟨ψ, hψ⟩ := HasPiecesOn.exists_functions hh
  let Q := Fin (Module.finrank ℝ E * K ^ 2)
  let D : Q → E →ᴬ[ℝ] ℝ := fun q => ⟨ψ q, (ψ q).continuous_of_finiteDimensional⟩
  refine ⟨Finset.univ.image D, Finset.card_image_le.trans (Finset.card_fin _).le, fun σ₀ => ?_⟩
  suffices h' : ∃ g : E →ᵃ[ℝ] E,
      EqOn h g {x | ∀ q, if σ₀ (D q) then 0 ≤ ψ q x else ψ q x ≤ 0} by
    obtain ⟨g, hg⟩ := h'
    exact ⟨⟨g, g.continuous_of_finiteDimensional⟩, fun x hx =>
      hg fun q => hx _ (Finset.mem_image_of_mem D (Finset.mem_univ q))⟩
  set R : Set E := {x | ∀ q, if σ₀ (D q) then 0 ≤ ψ q x else ψ q x ≤ 0}
  rcases R.eq_empty_or_nonempty with hR | hR
  · exact ⟨AffineMap.id ℝ _, by rw [hR]; exact eqOn_empty _ _⟩
  obtain ⟨x₀, hx₀⟩ := hR
  have hw : ∀ q, ∃ x ∈ R, (∃ y ∈ R, ψ q y ≠ 0) → ψ q x ≠ 0 := fun q => by
    by_cases hq : ∃ y ∈ R, ψ q y ≠ 0
    · obtain ⟨y, hy, hy'⟩ := hq
      exact ⟨y, hy, fun _ => hy'⟩
    · exact ⟨x₀, hx₀, fun h => absurd h hq⟩
  choose w hwR hw using hw
  -- the signs, as factors
  let σ : Q → ℝ := fun q => if σ₀ (D q) then 1 else -1
  have hσ : ∀ q x, (if σ₀ (D q) then 0 ≤ ψ q x else ψ q x ≤ 0) ↔ 0 ≤ σ q * ψ q x := by
    intro q x
    by_cases hq : σ₀ (D q) <;> simp [σ, hq]
  have hcombo : ∀ (q : Q) (x y : E) {a c : ℝ}, a + c = 1 →
      σ q * ψ q (a • x + c • y) = a * (σ q * ψ q x) + c * (σ q * ψ q y) := fun q x y a c hac => by
    rw [Convex.combo_affine_apply hac, smul_eq_mul, smul_eq_mul]
    ring
  have hRconv : Convex ℝ R := fun x hx y hy a c ha hc hac q => (hσ q _).2 <| by
    rw [hcombo q x y hac]
    exact add_nonneg (mul_nonneg ha ((hσ q x).1 (hx q))) (mul_nonneg hc ((hσ q y).1 (hy q)))
  let U : Set E := {x ∈ R | ∀ q, (∃ y ∈ R, ψ q y ≠ 0) → 0 < σ q * ψ q x}
  have hlt : ∀ q, ∀ x ∈ R, ψ q x ≠ 0 → 0 < σ q * ψ q x := fun q x hx hne =>
    ((hσ q x).1 (hx q)).lt_of_ne
      (mul_ne_zero (by by_cases hq : σ₀ (D q) <;> simp [σ, hq]) hne).symm
  have hUconv : Convex ℝ U := fun x hx y hy a c ha hc hac =>
    ⟨hRconv hx.1 hy.1 ha hc hac, fun q hq => by
      rw [hcombo q x y hac]
      rcases ha.lt_or_eq with ha' | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx.2 q hq)) (mul_nonneg hc (hy.2 q hq).le)
      · rw [zero_add] at hac
        subst hac
        simpa using hy.2 q hq⟩
  -- a point off every zero set that does not hold the whole region
  let ν : Option Q → ℝ := fun _ => ((Fintype.card Q + 1 : ℕ) : ℝ)⁻¹
  let pt : Option Q → E := fun o => o.elim x₀ w
  have hν : ∑ o, ν o = 1 := by
    simp only [ν, Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
  have hpt : ∀ o, pt o ∈ R := fun o => by cases o <;> simp [pt, hx₀, hwR]
  set z := ∑ o, ν o • pt o
  have hzU : z ∈ U := by
    refine ⟨hRconv.sum_mem (fun o _ => by positivity) hν fun o _ => hpt o, fun q hq => ?_⟩
    have : ψ q z = ∑ o, ν o * ψ q (pt o) := by
      have := Finset.univ.map_affineCombination pt ν hν (ψ q)
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hν,
        Finset.affineCombination_eq_linear_combination _ _ _ hν] at this
      simpa [z] using this
    rw [this, Finset.mul_sum]
    refine Finset.sum_pos' (fun o _ => ?_) ⟨some q, Finset.mem_univ _, ?_⟩
    · rw [mul_left_comm]
      exact mul_nonneg (by positivity) ((hσ q _).1 (hpt o q))
    · rw [mul_left_comm]
      exact mul_pos (by positivity) (hlt q _ (hwR q) (hw q hq))
  obtain ⟨g, hg⟩ := hψ U (subset_univ _) ⟨z, hzU⟩ hUconv.isPreconnected h.continuous.continuousOn
    fun q => by
      by_cases hq : ∃ y ∈ R, ψ q y ≠ 0
      · by_cases hs : σ₀ (D q)
        · exact .inl fun x hx => by simpa [σ, hs] using hx.2 q hq
        · exact .inr (.inl fun x hx => by simpa [σ, hs] using hx.2 q hq)
      · push Not at hq
        exact .inr (.inr fun x hx => hq x hx.1)
  refine ⟨g, fun x hx => ?_⟩
  have hmem : x ∈ closure U := by
    have hseg : Ioc (0 : ℝ) 1 ⊆ (fun t => AffineMap.lineMap x z t) ⁻¹' U := fun t ht => by
      rw [mem_preimage, AffineMap.lineMap_apply_module]
      refine ⟨hRconv hx hzU.1 (sub_nonneg.2 ht.2) ht.1.le (by ring), fun q hq => ?_⟩
      rw [hcombo q x z (by ring)]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) ((hσ q x).1 (hx q)))
        (mul_pos ht.1 (hzU.2 q hq))
    have h0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
      rw [closure_Ioc zero_ne_one]
      exact left_mem_Icc.2 zero_le_one
    simpa using (AffineMap.lineMap_continuous.closure_preimage_subset U) (closure_mono hseg h0)
  exact hg.closure h.continuous g.continuous_of_finiteDimensional hmem

end LowDimensionalTopology.Tower
