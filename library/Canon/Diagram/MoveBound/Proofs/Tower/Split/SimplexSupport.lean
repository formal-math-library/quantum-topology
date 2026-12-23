/-
Piecewise linear homeomorphisms of space copied into a simplex.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ShiftMaps
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maps supported in a simplex

Three shifts of barycentric coordinates contract a compact subset of the interior of a simplex
towards a vertex and fix everything off the simplex.  Conjugating by such a contraction, a
homeomorphism with bounded support that carries the subset into the interior of the simplex is
replaced there by one supported in the simplex, with boundedly many more pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_contraction`.
* `LowDimensionalTopology.Tower.exists_eqOn_supported`.

This file contains auxiliary lemmas only.
-/

open Set Bornology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Moving along an edge changes the barycentric coordinates of its ends only. -/
theorem coord_add_smul_sub (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))) (i o j : Fin 4)
    (x : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    b.coord j (x + s • (b i - b o)) =
      b.coord j x + s * ((if j = i then 1 else 0) - if j = o then 1 else 0) := by
  have hd : (b.coord j).linear (b i - b o) =
      (if j = i then 1 else 0) - if j = o then 1 else 0 := by
    rw [← vsub_eq_sub, AffineMap.linearMap_vsub]
    simp [b.coord_apply]
  rw [show x + s • (b i - b o) = s • (b i - b o) +ᵥ x from add_comm _ _, AffineMap.map_vadd,
    map_smul, hd, vadd_eq_add, smul_eq_mul, add_comm]

/-- An affine equivalence carries a simplex to a simplex with the same coordinates. -/
theorem exists_affineBasis_map (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
    (e : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ∃ b' : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)), (∀ j, b' j = e (b j)) ∧
      ∀ j x, b'.coord j (e x) = b.coord j x := by
  let b' : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ⟨e ∘ b, b.ind.map' e.toAffineMap e.injective, by
      rw [range_comp, e.span_eq_top_iff.symm]
      exact b.tot⟩
  refine ⟨b', fun _ => rfl, fun j x => ?_⟩
  have hw := b.sum_coord_apply_eq_one (k := ℝ) x
  have h : e x = Finset.univ.affineCombination ℝ b' fun l => b.coord l x := by
    conv_lhs => rw [← b.affineCombination_coord_eq_self x]
    exact Finset.univ.map_affineCombination _ _ hw e.toAffineMap
  rw [h, b'.coord_apply_combination_of_mem (Finset.mem_univ j) hw]

/-- The simplex is bounded. -/
theorem isBounded_nonneg_coord (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))) :
    IsBounded {x | ∀ j, 0 ≤ b.coord j x} := by
  rw [← b.convexHull_eq_nonneg_coord]
  exact isBounded_convexHull.2 (finite_range b).isBounded

/-- A compact set in the interior of a simplex keeps away from its boundary. -/
theorem exists_le_coord (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKb : ∀ x ∈ K, ∀ j, 0 < b.coord j x) :
    ∃ μ > 0, ∀ x ∈ K, ∀ j, μ ≤ b.coord j x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  choose x₀ hx₀ hmin using fun j => hK.exists_isMinOn hne
    (b.coord j).continuous_of_finiteDimensional.continuousOn
  refine ⟨Finset.univ.inf' Finset.univ_nonempty fun j => b.coord j (x₀ j),
    (Finset.lt_inf'_iff _).2 fun j _ => hKb _ (hx₀ j) j, fun x hx j => ?_⟩
  exact (Finset.inf'_le _ (Finset.mem_univ j)).trans (isMinOn_iff.1 (hmin j) x hx)

/-- **One shift.**  A coordinate of a compact set in the interior of a simplex is scaled down along
an edge by a homeomorphism with six pieces that fixes everything off the interior. -/
theorem exists_coordShift (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))) {i o : Fin 4}
    (hoi : o ≠ i) {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKb : ∀ x ∈ K, ∀ j, 0 < b.coord j x) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), HasPieces 6 h ∧
      (∀ x, (∃ j, b.coord j x ≤ 0) → h x = x) ∧
      ∀ x ∈ K, h x = x - ((1 - ε) * b.coord i x) • (b i - b o) := by
  classical
  obtain ⟨μ, hμ, hμK⟩ := exists_le_coord b hK hKb
  have hne : (Finset.univ.erase i).Nonempty := ⟨o, by simp [hoi]⟩
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    (Finset.univ.erase i).inf' hne fun j => 1 / μ * b.coord j x
  let σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => max 0 (min ((1 - ε) * b.coord i x) (ρ x))
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => x - σ x • (b i - b o)
  have hc : ∀ j, Continuous (b.coord j) := fun j => (b.coord j).continuous_of_finiteDimensional
  have hσc : Continuous σ := continuous_const.max ((continuous_const.mul (hc i)).min
    (Continuous.finset_inf'_apply hne fun j _ => continuous_const.mul (hc j)))
  have hfix : ∀ x, (∃ j, b.coord j x ≤ 0) → σ x = 0 := fun x ⟨j, hj⟩ => by
    refine max_eq_left ?_
    by_cases hji : j = i
    · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hji ▸ hj))
    · exact (min_le_right _ _).trans ((Finset.inf'_le _ (by simp [hji])).trans
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hj))
  -- along the edge the shift grows more slowly than the point moves
  have hgrow : ∀ x, ∀ t : ℝ, 0 ≤ t → σ (x + t • (b i - b o)) ≤ σ x + (1 - ε) * t := by
    intro x t ht
    have hi : b.coord i (x + t • (b i - b o)) = b.coord i x + t := by
      simp [coord_add_smul_sub, hoi.symm]
    have hρ : ρ (x + t • (b i - b o)) ≤ ρ x := Finset.inf'_mono_fun fun j hj => by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [coord_add_smul_sub, if_neg (Finset.ne_of_mem_erase hj)]
      split_ifs <;> linarith
    have h1 : 0 ≤ (1 - ε) * t := mul_nonneg (by linarith) ht
    refine max_le (add_nonneg (le_max_left _ _) h1) ?_
    rcases le_total ((1 - ε) * b.coord i x) (ρ x) with h | h
    · refine (min_le_left _ _).trans ?_
      have : (1 - ε) * b.coord i x ≤ σ x := (min_eq_left h).symm.le.trans (le_max_right _ _)
      rw [hi, mul_add]
      linarith
    · refine (min_le_right _ _).trans ?_
      have : ρ x ≤ σ x := (min_eq_right h).symm.le.trans (le_max_right _ _)
      linarith
  have hd0 : b i - b o ≠ 0 := sub_ne_zero.2 fun h => hoi (b.ind.injective h.symm)
  have hinj : Function.Injective f := by
    intro x y hxy
    have key : ∀ x y, f x = f y → σ x ≤ σ y → x = y := fun x y hxy hle => by
      have hy : y = x + (σ y - σ x) • (b i - b o) := by
        have e : y - σ y • (b i - b o) = x - σ x • (b i - b o) := hxy.symm
        linear_combination (norm := module) e
      have := hgrow x _ (sub_nonneg.2 hle)
      rw [← hy] at this
      have ht : σ y - σ x = 0 := by nlinarith
      rw [hy, ht, zero_smul, add_zero]
    rcases le_total (σ x) (σ y) with h | h
    exacts [key x y hxy h, (key y x hxy.symm h).symm]
  have hsurj : Function.Surjective f := fun z => by
    let g : ℝ → ℝ := fun s => s - σ (z + s • (b i - b o))
    have hg : Continuous g := continuous_id.sub
      (hσc.comp (continuous_const.add (continuous_id.smul continuous_const)))
    set l := min 0 (-b.coord i z)
    set r := max 0 (b.coord o z)
    have hl : g l = l := by
      rw [sub_eq_self]
      refine hfix _ ⟨i, ?_⟩
      rw [coord_add_smul_sub, if_pos rfl, if_neg hoi.symm]
      linarith [min_le_right 0 (-b.coord i z)]
    have hr : g r = r := by
      rw [sub_eq_self]
      refine hfix _ ⟨o, ?_⟩
      rw [coord_add_smul_sub, if_neg hoi, if_pos rfl]
      linarith [le_max_right 0 (b.coord o z)]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc ((min_le_left _ _).trans (le_max_left _ _))
      hg.continuousOn ⟨hl.le.trans (min_le_left _ _), (le_max_left _ _).trans hr.ge⟩
    refine ⟨z + s • (b i - b o), ?_⟩
    show z + s • (b i - b o) - σ _ • (b i - b o) = z
    rw [show σ (z + s • (b i - b o)) = s by linarith [show s - σ _ = 0 from hs],
      add_sub_cancel_right]
  obtain ⟨R, hR⟩ := (isBounded_nonneg_coord b).exists_norm_le
  obtain ⟨h, hh⟩ := exists_homeomorph_of_id_near_infinity (f := f)
    (continuous_id.sub (hσc.smul continuous_const)) ⟨hinj, hsurj⟩ (R := R + 1) fun x hx => by
      have : ∃ j, b.coord j x ≤ 0 := by
        by_contra hn
        push Not at hn
        linarith [hR x fun j => (hn j).le]
      show x - σ x • _ = x
      rw [hfix x this, zero_smul, sub_zero]
  refine ⟨h, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · let φ : Option (Option (Fin 4)) → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ := fun p =>
      p.elim 0 fun q => q.elim ((1 - ε) • b.coord i) fun j => (1 / μ) • b.coord j
    have hcard : Fintype.card (Option (Option (Fin 4))) = 6 := by simp
    refine ⟨fun q => AffineMap.id ℝ _ - (LinearMap.toSpanSingleton ℝ _
      (b i - b o)).toAffineMap.comp (φ ((Fintype.equivFinOfCardEq hcard).symm q)), fun x _ => ?_⟩
    suffices ∃ p, σ x = φ p x by
      obtain ⟨p, hp⟩ := this
      exact ⟨Fintype.equivFinOfCardEq hcard p, by simp [hh, f, hp]⟩
    rcases max_choice 0 (min ((1 - ε) * b.coord i x) (ρ x)) with e | e
    · exact ⟨none, e.trans (by simp [φ])⟩
    rcases min_choice ((1 - ε) * b.coord i x) (ρ x) with e' | e'
    · exact ⟨some none, (e.trans e').trans (by simp [φ])⟩
    · obtain ⟨j, -, hj⟩ := (Finset.univ.erase i).exists_mem_eq_inf' hne
        fun j => 1 / μ * b.coord j x
      exact ⟨some (some j), (e.trans (e'.trans hj)).trans (by simp [φ])⟩
  · simp [hh, f, hfix x hx]
  · have h1 : (1 - ε) * b.coord i x ≤ ρ x := by
      refine Finset.le_inf' _ _ fun j hj => ?_
      have hμj : 1 ≤ 1 / μ * b.coord j x := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hμ, one_mul]
        exact hμK x hx j
      refine le_trans ?_ hμj
      have hsum := b.sum_coord_apply_eq_one (k := ℝ) x
      have := Finset.single_le_sum (f := fun l => b.coord l x) (fun l _ => (hKb x hx l).le)
        (Finset.mem_univ i)
      nlinarith [hKb x hx i]
    have hσx : σ x = (1 - ε) * b.coord i x := by
      show max 0 (min _ _) = _
      rw [min_eq_left h1, max_eq_right (mul_nonneg (by linarith) (hKb x hx i).le)]
    simp [hh, f, hσx]

/-- **A contraction towards a vertex.**  On a compact subset of the interior of a simplex a
homothety at a vertex agrees with a homeomorphism that fixes everything off the interior. -/
theorem exists_contraction (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKb : ∀ x ∈ K, ∀ j, 0 < b.coord j x) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), HasPieces (6 ^ 3) h ∧
      (∀ x, (∃ j, b.coord j x ≤ 0) → h x = x) ∧
      ∀ x ∈ K, h x = AffineMap.homothety (b 0) ε x := by
  suffices h : ∀ s : Finset (Fin 4), (0 : Fin 4) ∉ s →
      ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), HasPieces (6 ^ s.card) h ∧
        (∀ x, (∃ j, b.coord j x ≤ 0) → h x = x) ∧
        ∀ x ∈ K, h x = x - (1 - ε) • ∑ i ∈ s, b.coord i x • (b i - b 0) by
    obtain ⟨h, hp, hfix, hhK⟩ := h {1, 2, 3} (by decide)
    refine ⟨h, hp, hfix, fun x hx => ?_⟩
    have e : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)), b.coord i x • (b i - b 0) = x - b 0 := by
      conv_rhs => rw [← b.linear_combination_coord_eq_self x,
        ← one_smul ℝ (b 0), ← b.sum_coord_apply_eq_one (k := ℝ) x]
      simp only [Fin.sum_univ_four]
      simp
      module
    rw [hhK x hx, e, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, sub_smul, one_smul]
    abel
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨Homeomorph.refl _, hasPieces_one_id, fun _ _ => rfl, by simp⟩
  | insert i s hi ih =>
    intro h0
    rw [Finset.mem_insert, not_or] at h0
    obtain ⟨h, hp, hfix, hhK⟩ := ih h0.2
    have hcoord : ∀ x ∈ K, ∀ j, b.coord j (h x) =
        b.coord j x - (1 - ε) * ∑ l ∈ s, b.coord l x *
          ((if j = l then 1 else 0) - if j = 0 then 1 else 0) := fun x hx j => by
      rw [hhK x hx]
      have hlin : ∀ l, (b.coord j).linear (b l - b 0) =
          (if j = l then 1 else 0) - if j = 0 then 1 else 0 := fun l => by
        rw [← vsub_eq_sub, AffineMap.linearMap_vsub]
        simp [b.coord_apply]
      rw [sub_eq_add_neg, add_comm, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, map_neg,
        map_smul, map_sum]
      simp only [map_smul, hlin, smul_eq_mul]
      ring
    have hpos : ∀ y ∈ h '' K, ∀ j, 0 < b.coord j y := by
      rintro _ ⟨x, hx, rfl⟩ j
      have hnn : ∀ l ∈ s, 0 ≤ b.coord l x := fun l _ => (hKb x hx l).le
      rw [hcoord x hx]
      by_cases hj : j = 0
      · subst hj
        have : ∑ l ∈ s, b.coord l x * ((if (0 : Fin 4) = l then 1 else 0) -
            if (0 : Fin 4) = 0 then 1 else 0) = -∑ l ∈ s, b.coord l x := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [if_pos rfl, if_neg (fun e : (0 : Fin 4) = l => h0.2 (e ▸ hl))]
          ring
        rw [this]
        nlinarith [hKb x hx 0, Finset.sum_nonneg hnn]
      · simp only [if_neg hj, sub_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
        split_ifs <;> nlinarith [hKb x hx j]
    obtain ⟨g, hg, hgfix, hgK⟩ :=
      exists_coordShift b h0.1 (hK.image h.continuous) hpos hε hε1
    refine ⟨h.trans g, (hg.comp hp).mono ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [Finset.card_insert_of_notMem hi, pow_succ, mul_comm]
    · rw [Homeomorph.trans_apply, hfix x hx, hgfix x hx]
    · have hix : b.coord i (h x) = b.coord i x := by
        rw [hcoord x hx, Finset.sum_eq_zero, mul_zero, sub_zero]
        intro l hl
        rw [if_neg (fun e : i = l => hi (e ▸ hl)), if_neg (Ne.symm h0.1)]
        simp
      rw [Homeomorph.trans_apply, hgK _ (mem_image_of_mem _ hx), hix, hhK x hx,
        Finset.sum_insert hi, smul_add, smul_smul]
      abel

/-- **A copy supported in a simplex.**  A homeomorphism of bounded support carrying a compact
subset of the interior of a simplex into it agrees there with one supported in the simplex. -/
theorem exists_eqOn_supported {N : ℕ} (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hF : HasPieces N F)
    (hFb : IsBounded {x | F x ≠ x}) {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKb : ∀ x ∈ K, ∀ j, 0 < b.coord j x) (hFK : ∀ x ∈ K, ∀ j, 0 < b.coord j (F x)) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      HasPieces (6 ^ 6 * N) h ∧ (∀ x, (∃ j, b.coord j x ≤ 0) → h x = x) ∧ EqOn h F K := by
  classical
  set L := K ∪ F '' K
  have hLb : ∀ x ∈ L, ∀ j, 0 < b.coord j x := by
    rintro x (hx | ⟨y, hy, rfl⟩) j
    exacts [hKb x hx j, hFK y hy j]
  have hL : IsCompact L := hK.union (hK.image F.continuous)
  obtain ⟨μ, hμ, hμL⟩ := exists_le_coord b hL hLb
  -- a slightly smaller simplex
  set g := ∑ j, (1 / 4 : ℝ) • b j
  set δ := min μ (1 / 2)
  have hδ : 0 < δ := lt_min hμ (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    AffineEquiv.homothetyUnitsMulHom g (Units.mk0 (1 - δ) (by linarith))
  obtain ⟨b', -, hb'e⟩ := exists_affineBasis_map b e
  have hg : ∀ j, b.coord j g = 1 / 4 := fun j => by
    have := b.coord_apply_combination_of_mem (Finset.mem_univ j)
      (w := fun _ => (1 / 4 : ℝ)) (by simp)
    rwa [Finset.univ.affineCombination_eq_linear_combination _ _ (by simp)] at this
  have hb' : ∀ x j, b.coord j x = (1 - δ) * b'.coord j x + δ / 4 := fun x j => by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [hb'e]
    show b.coord j (AffineMap.homothety g (1 - δ) y) = _
    rw [AffineMap.homothety_eq_lineMap, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring',
      hg]
    ring
  have hL' : ∀ x ∈ L, ∀ j, 0 < b'.coord j x := fun x hx j => by
    have h1 := hb' x j
    have h2 := (min_le_left μ (1 / 2)).trans (hμL x hx j)
    by_contra hn
    push Not at hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 1 - δ by linarith) hn]
  have hout : ∀ x, (∃ j, b.coord j x ≤ 0) → ∃ j, b'.coord j x ≤ 0 := fun x ⟨j, hj⟩ => by
    refine ⟨j, ?_⟩
    rw [hb'] at hj
    nlinarith
  -- the support of the conjugate is near the vertex
  set p := b' 0
  have hp : ∀ j, 0 < b.coord j p := fun j => by
    rw [hb']
    have : 0 ≤ b'.coord j p := by rw [b'.coord_apply]; split_ifs <;> norm_num
    nlinarith
  have hopen : IsOpen {x | ∀ j, 0 < b.coord j x} := by
    rw [← b.interior_convexHull]
    exact isOpen_interior
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen p hp
  obtain ⟨R, hR⟩ := hFb.exists_norm_le
  set ε := min 1 (r / (2 * (|R| + ‖p‖ + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨S, hS, hSfix, hSL⟩ := exists_contraction b' hL hL' hε (min_le_left _ _)
  let τ : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    AffineEquiv.homothetyUnitsMulHom p (Units.mk0 ε hε.ne')
  let T := (AffineEquiv.toContinuousAffineEquiv τ).toHomeomorph
  have hTfix : ∀ x, (∃ j, b.coord j x ≤ 0) → T (F (T.symm x)) = x := fun x hx => by
    suffices F (T.symm x) = T.symm x by rw [this, T.apply_symm_apply]
    by_contra hne
    obtain ⟨j, hj⟩ := hx
    refine absurd (hball ?_ j) hj.not_gt
    have hy : ‖T.symm x‖ ≤ |R| := (hR _ hne).trans (le_abs_self R)
    rw [Metric.mem_ball, dist_eq_norm, ← T.apply_symm_apply x]
    show ‖AffineMap.homothety p ε (T.symm x) - p‖ < r
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hε]
    calc ε * ‖T.symm x - p‖ ≤ r / (2 * (|R| + ‖p‖ + 1)) * (|R| + ‖p‖) :=
          mul_le_mul (min_le_right _ _) ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)
            (by positivity)
      _ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg p, abs_nonneg R]
  refine ⟨(S.trans ((T.symm.trans F).trans T)).trans S.symm, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine (hS.symm.comp ((((hasPieces_one τ.toAffineMap).comp hF).comp
      (hasPieces_one τ.symm.toAffineMap)).comp hS)).mono (le_of_eq ?_)
    ring
  · simp only [Homeomorph.trans_apply, hSfix x (hout x hx), hTfix x hx]
    exact (Homeomorph.symm_apply_eq S).2 (hSfix x (hout x hx)).symm
  · have h1 : S x = T x := hSL x (.inl hx)
    simp only [Homeomorph.trans_apply, h1, Homeomorph.symm_apply_apply]
    exact (Homeomorph.symm_apply_eq S).2 (hSL (F x) (.inr (mem_image_of_mem _ hx))).symm

end LowDimensionalTopology.Tower
