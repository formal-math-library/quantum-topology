/-
Pair twins with the two sides exchanged.
-/
import Canon.Bridge.Proofs.BarNatan.CarriedCrossing.PairTwin
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Cylinders
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.ThirdMoveTwinLinks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.TurningTwin

/-!
# Twins read backwards

A twin read backwards switches the switched crossings back.  Heights on the switched crossings
change sign, cylinders are inverted, and on balanced states the gauges differ by a constant.  So
pair twins read backwards are pair twins with the two maps exchanged.

## Main definitions

* `LinkHomology.Twin.symm`.

## Main results

* `LinkHomology.Twin.IsPairTwinMap.of_symm`;
* `LinkHomology.Twin.IsTurning.symm`, `LinkHomology.Twin.IsThreeStep.of_symm`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Finset
open VirtualTangleDiagram (ofLinkDiagram)

private theorem pairGauge_backwards (a s c t p : Bool) :
    bit (pairGauge a s c t p) +
        (if p then bit (pairGauge c (c != t) a (a != s) p)
        else bit (pairGauge a (a != s) c (c != t) p)) =
      bit (a && c) * (bit s + bit t + bit p) := by
  revert a s c t p
  decide

namespace Twin

variable {D D' E E' : LinkDiagram} {τ : Twin D D'} {τ' : Twin E E'}

/-- A state read back from the state with the same smoothings. -/
theorem symmDiff_map_symm (τ : Twin D D') (B : Finset (Fin D'.numCrossings)) :
    (symmDiff B τ.arc').map τ.crossing.symm.toEmbedding = τ.state.symm B := by
  refine (Equiv.eq_symm_apply _).2 ?_
  rw [state_apply]
  ext y
  obtain ⟨x, rfl⟩ := τ.crossing.surjective y
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_symmDiff, Equiv.symm_symm,
    arc']
  tauto

/-- A twin read backwards. -/
def symm (τ : Twin D D') : Twin D' D where
  crossing := τ.crossing.symm
  arc := τ.arc'
  odd := τ.odd ∘ τ.crossing.symm
  point := τ.point.symm
  isPositive_crossing y := by
    obtain ⟨x, rfl⟩ := τ.crossing.surjective y
    simp only [Equiv.symm_apply_apply, arc', Finset.mem_map_equiv, τ.isPositive_crossing]
    by_cases hx : x ∈ τ.arc <;> simp [hx]
  markedCircle_point B p q := by
    rw [symmDiff_map_symm]
    obtain ⟨p, rfl⟩ := τ.point.surjective p
    obtain ⟨q, rfl⟩ := τ.point.surjective q
    obtain ⟨B, rfl⟩ := τ.state.surjective B
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (τ.markedCircle_point B p q).symm

/-- Read backwards, a state stands for the state that stands for it. -/
theorem symm_state (B : Finset (Fin D.numCrossings)) : τ.symm.state (τ.state B) = B :=
  (symmDiff_map_symm τ _).trans (τ.state.symm_apply_apply B)

/-- Read backwards, heights change sign. -/
theorem switchedHeight_symm (B : Finset (Fin D.numCrossings)) :
    τ.symm.switchedHeight (τ.state B) = -τ.switchedHeight B := by
  have h₁ : τ.state B ∩ τ.arc' = (τ.arc \ B).map τ.crossing.toEmbedding := by
    ext y
    obtain ⟨x, rfl⟩ := τ.crossing.surjective y
    simp [state_apply, arc', Finset.mem_symmDiff]
    tauto
  have h₂ : (τ.arc'.filter fun c => D'.isPositive c = false) =
      (τ.arc.filter fun c => D.isPositive c = true).map τ.crossing.toEmbedding := by
    ext y
    obtain ⟨x, rfl⟩ := τ.crossing.surjective y
    by_cases hx : x ∈ τ.arc <;> simp [arc', τ.isPositive_crossing, hx]
  show ((τ.state B ∩ τ.arc').card : ℤ) - (τ.arc'.filter fun c => D'.isPositive c = false).card =
    -(((B ∩ τ.arc).card : ℤ) - (τ.arc.filter fun c => D.isPositive c = false).card)
  rw [h₁, h₂, Finset.card_map, Finset.card_map]
  have hpos := Finset.card_filter_add_card_filter_not (s := τ.arc) fun c => D.isPositive c = false
  simp only [Bool.not_eq_false] at hpos
  have eA := Finset.card_sdiff_add_card_inter τ.arc B
  rw [Finset.inter_comm τ.arc B] at eA
  omega

/-- Read backwards, balanced states are balanced. -/
theorem isBalanced_symm {B : Finset (Fin D.numCrossings)} :
    τ.symm.IsBalanced (τ.state B) ↔ τ.IsBalanced B := by
  rw [← switchedHeight_eq_zero, ← switchedHeight_eq_zero, switchedHeight_symm, neg_eq_zero]

/-- The two gauges of a state differ by a constant and a multiple of its height. -/
theorem gauge_symm (B : Finset (Fin D.numCrossings)) :
    τ.symm.gauge (τ.state B) + τ.gauge B =
      (∑ x, ∑ y, if x < y then
          bit (decide (x ∈ τ.arc) && decide (y ∈ τ.arc) && decide (τ.crossing y < τ.crossing x))
        else 0) + ∑ x, bit (decide (x ∈ τ.arc) && τ.odd x) +
      ((B ∩ τ.arc).card : ZMod 2) * (τ.arc.card + 1) := by
  have hmem : ∀ x, decide (τ.crossing x ∈ τ.state B) = (decide (x ∈ τ.arc) != decide (x ∈ B)) :=
    fun x => by
      by_cases h : x ∈ τ.arc <;> by_cases h' : x ∈ B <;>
        simp [state_apply, Finset.mem_symmDiff, h, h']
  have harc : ∀ x, decide (τ.crossing x ∈ τ.arc') = decide (x ∈ τ.arc) := fun x => by simp [arc']
  have hlin : ∑ x, ∑ y, (if x < y then bit (decide (x ∈ τ.arc) && decide (y ∈ τ.arc)) *
      (bit (decide (x ∈ B)) + bit (decide (y ∈ B))) else 0) =
      ((B ∩ τ.arc).card : ZMod 2) * (τ.arc.card + 1) :=
    calc ∑ x, ∑ y, (if x < y then bit (decide (x ∈ τ.arc) && decide (y ∈ τ.arc)) *
          (bit (decide (x ∈ B)) + bit (decide (y ∈ B))) else 0)
        = ∑ x, ∑ y, bit (decide (x ≠ y) && decide (x ∈ τ.arc) && decide (y ∈ τ.arc)) *
            bit (decide (x ∈ B)) := by
          rw [sum_pairs_eq_lt
            (fun x y => bit (decide (x ≠ y) && decide (x ∈ τ.arc) && decide (y ∈ τ.arc)) *
              bit (decide (x ∈ B))) fun x => by simp [bit]]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs with hxy
          · simp [hxy.ne, hxy.ne', mul_add, Bool.and_comm]
          · rfl
      _ = ∑ x, if x ∈ B ∩ τ.arc then (τ.arc.card : ZMod 2) + 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ B ∩ τ.arc
          · rw [if_pos hx]
            rw [Finset.mem_inter] at hx
            have h1 : ∀ y, bit (decide (x ≠ y) && decide (x ∈ τ.arc) && decide (y ∈ τ.arc)) *
                bit (decide (x ∈ B)) = if y ∈ τ.arc.erase x then (1 : ZMod 2) else 0 := fun y => by
              rcases eq_or_ne x y with rfl | h₁
              · simp [bit]
              · by_cases h₂ : y ∈ τ.arc <;> simp [h₁, h₁.symm, h₂, hx.1, hx.2, bit]
            rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, nsmul_one, ← Finset.card_erase_add_one hx.2, Nat.cast_add,
              Nat.cast_one, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
          · rw [if_neg hx]
            refine Finset.sum_eq_zero fun y _ => ?_
            rw [Finset.mem_inter, not_and] at hx
            by_cases h : x ∈ B
            · simp [hx h, bit]
            · simp [h, bit]
      _ = _ := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hpairs : (∑ u, ∑ v, pairTerm τ.crossing.symm τ.arc' (τ.state B) u v) +
      ∑ x, ∑ y, pairTerm τ.crossing τ.arc B x y =
      (∑ x, ∑ y, if x < y then
          bit (decide (x ∈ τ.arc) && decide (y ∈ τ.arc) && decide (τ.crossing y < τ.crossing x))
        else 0) + ((B ∩ τ.arc).card : ZMod 2) * (τ.arc.card + 1) := by
    rw [← τ.crossing.sum_comp, Finset.sum_congr rfl fun x _ => (τ.crossing.sum_comp _).symm,
      sum_pairs_eq_lt _ fun x => by simp [pairTerm], ← hlin, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x < y
    swap
    · simp [pairTerm, hxy]
    have key := pairGauge_backwards (decide (x ∈ τ.arc)) (decide (x ∈ B)) (decide (y ∈ τ.arc))
      (decide (y ∈ B)) (decide (τ.crossing y < τ.crossing x))
    simp only [pairTerm, Equiv.symm_apply_apply, harc, hmem, hxy, hxy.not_gt,
      decide_true, decide_false]
    rcases lt_trichotomy (τ.crossing x) (τ.crossing y) with h | h | h
    · simp only [h, h.not_gt, decide_false, if_true, if_false, Bool.false_eq_true, bit,
        add_zero, Bool.and_false] at key ⊢
      linear_combination key
    · exact absurd (τ.crossing.injective h) hxy.ne
    · simp only [h, h.not_gt, decide_true, if_true, if_false, Bool.and_true] at key ⊢
      rw [show bit true = (1 : ZMod 2) from rfl] at key
      linear_combination key
  have hodd : (∑ u, bit (decide (u ∈ τ.arc') && decide (u ∈ τ.state B) &&
      τ.odd (τ.crossing.symm u))) +
      ∑ x, bit (decide (x ∈ τ.arc) && decide (x ∈ B) && τ.odd x) =
      ∑ x, bit (decide (x ∈ τ.arc) && τ.odd x) := by
    rw [← τ.crossing.sum_comp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [harc, hmem, Equiv.symm_apply_apply]
    generalize decide (x ∈ τ.arc) = a
    generalize decide (x ∈ B) = s
    generalize τ.odd x = o
    revert a s o
    decide
  rw [show τ.symm.gauge (τ.state B) =
      (∑ u, ∑ v, pairTerm τ.crossing.symm τ.arc' (τ.state B) u v) +
        ∑ u, bit (decide (u ∈ τ.arc') && decide (u ∈ τ.state B) && τ.odd (τ.crossing.symm u)) from
      rfl, show τ.gauge B = (∑ x, ∑ y, pairTerm τ.crossing τ.arc B x y) +
        ∑ x, bit (decide (x ∈ τ.arc) && decide (x ∈ B) && τ.odd x) from rfl]
  linear_combination hpairs + hodd

/-- On balanced states the two gauges differ by a constant. -/
theorem exists_gauge_symm_eq (τ : Twin D D') :
    ∃ d : ZMod 2, ∀ B, τ.IsBalanced B → τ.symm.gauge (τ.state B) = τ.gauge B + d :=
  ⟨(∑ x, ∑ y, if x < y then
        bit (decide (x ∈ τ.arc) && decide (y ∈ τ.arc) && decide (τ.crossing y < τ.crossing x))
      else 0) + ∑ x, bit (decide (x ∈ τ.arc) && τ.odd x) +
    ((τ.arc.filter fun c => D.isPositive c = false).card : ZMod 2) * (τ.arc.card + 1),
    fun B hB => by
      have h : (B ∩ τ.arc).card = _ := hB
      rw [← h, ← gauge_symm, add_comm (τ.gauge B), add_assoc,
        (by decide : ∀ z : ZMod 2, z + z = 0) (τ.gauge B), add_zero]⟩

variable {k : Type*} [CommRing k] {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}
  {hE' : (ofLinkDiagram E').IsPlanar}

/-- A cylinder and the cylinder of the twin read backwards make the identity. -/
theorem cylinder_comp_back (B : Finset (Fin D.numCrossings)) :
    (τ.cylinder k (hD := hD) (hD' := hD') B ≫ pointSurface k hD' hD (τ.state B) B
      (fun p q => q = τ.point.symm p) : StateHom k hD hD B B) = 𝟙 _ := by
  refine (pointSurface_comp_eq_comp k hD hD' hD hD (φ := τ.point) (ψ := id) (R := Eq)
    (τ.markedCircle_point B) τ.point.surjective (fun _ _ => Iff.rfl) Function.surjective_id
    (fun p q e => ⟨τ.point p, p, (τ.point.symm_apply_apply p).symm, rfl, by rw [e]; rfl⟩)
    fun p' q' e => ⟨q', q', rfl, ?_, rfl⟩).trans ?_
  · rw [e, Equiv.apply_symm_apply]
  · rw [pointSurface_eq_id, Category.id_comp]
    simp only [id, eq_comm, pointSurface_eq_id]

/-- The cylinder read backwards and the cylinder make the identity. -/
theorem back_comp_cylinder (B : Finset (Fin D.numCrossings)) :
    (pointSurface k hD' hD (τ.state B) B (fun p q => q = τ.point.symm p) ≫
      τ.cylinder k (hD := hD) (hD' := hD') B : StateHom k hD' hD' (τ.state B) (τ.state B)) =
      𝟙 _ := by
  refine (pointSurface_comp_eq_comp k hD' hD hD' hD' (φ := τ.point.symm) (ψ := id) (R := Eq)
    (fun p q => ?_) τ.point.symm.surjective (fun _ _ => Iff.rfl) Function.surjective_id
    (fun p q e => ⟨τ.point.symm p, p, (τ.point.apply_symm_apply p).symm, rfl,
      by rw [e]; rfl⟩)
    fun p' q' e => ⟨q', q', rfl, ?_, rfl⟩).trans ?_
  · have := τ.markedCircle_point B (τ.point.symm p) (τ.point.symm q)
    rw [τ.point.apply_symm_apply, τ.point.apply_symm_apply, ← state_apply] at this
    exact this.symm
  · rw [e, Equiv.symm_apply_apply]
  · rw [pointSurface_eq_id, Category.id_comp]
    simp only [id, eq_comm, pointSurface_eq_id]

/-- **Pair twins read backwards are pair twins with the maps exchanged.** -/
theorem IsPairTwinMap.of_symm {F : allStates k hD' ⟶ allStates k hE'}
    {F' : allStates k hD ⟶ allStates k hE} (h : IsPairTwinMap τ.symm τ'.symm k F F') :
    IsPairTwinMap τ τ' k F' F := by
  obtain ⟨ε, hε⟩ := h.agrees
  obtain ⟨d, hd⟩ := τ.exists_gauge_symm_eq
  obtain ⟨d', hd'⟩ := τ'.exists_gauge_symm_eq
  refine ⟨fun B C hlt => ?_, fun B C hlt => h.eq_zero _ _ ?_,
    ε * (-1) ^ (d + d').val, fun B C hB hC => ?_⟩
  · have e := h.eq_zero' (τ.state B) (τ'.state C) (by
      rw [switchedHeight_symm, switchedHeight_symm]; omega)
    rwa [symm_state, symm_state] at e
  · rw [switchedHeight_symm, switchedHeight_symm]; omega
  have key := hε (τ.state B) (τ'.state C) (isBalanced_symm.2 hB) (isBalanced_symm.2 hC)
  have aux : ∀ (B₀ : Finset (Fin D.numCrossings)) (C₀ : Finset (Fin E.numCrossings)),
      B₀ = B → C₀ = C → ∀ s : k,
      (pointSurface k hD' hD (τ.state B) B₀ (fun p q => q = τ.point.symm p) ≫ F' B₀ C₀ :
          StateHom k hD' hE (τ.state B) C₀) =
        s • (F (τ.state B) (τ'.state C) ≫ pointSurface k hE' hE (τ'.state C) C₀
          fun p q => q = τ'.point.symm p : StateHom k hD' hE (τ.state B) C₀) →
      (F' B C ≫ τ'.cylinder k C : StateHom k hD hE' B (τ'.state C)) =
        s • (τ.cylinder k B ≫ F (τ.state B) (τ'.state C)) := by
    rintro _ _ rfl rfl s e
    replace e := congrArg (fun g : StateHom k hD' hE _ _ =>
      ((τ.cylinder k (hD := hD) (hD' := hD') _ ≫ g) ≫ τ'.cylinder k (hD := hE) (hD' := hE') _ :
        StateHom k hD hE' _ _)) e
    simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc] at e
    rwa [back_comp_cylinder, Category.comp_id, ← Category.assoc (τ.cylinder k _),
      cylinder_comp_back, Category.id_comp] at e
  rw [aux _ _ (symm_state B) (symm_state C) _ key, smul_smul]
  have hs : τ.symm.sign τ'.symm k (τ.state B) (τ'.state C) =
      (-1) ^ (d + d').val * τ.sign τ' k B C := by
    rw [sign, sign, hd B hB, hd' C hC, neg_one_pow_val_mul,
      (by decide : ∀ g g' u u' : ZMod 2, g + u + (g' + u') = u + u' + (g + g'))]
  rw [hs]
  have hsq : τ.sign τ' k B C * τ.sign τ' k B C = 1 := by
    rw [sign, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hε' : ((ε : ℤ) : k) * ((ε : ℤ) : k) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hd2 : ((-1 : k) ^ (d + d').val) * (-1) ^ (d + d').val = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  push_cast
  rw [show ((ε : ℤ) : k) * (-1) ^ (d + d').val * τ.sign τ' k B C *
      (((ε : ℤ) : k) * ((-1) ^ (d + d').val * τ.sign τ' k B C)) =
    (((ε : ℤ) : k) * ((ε : ℤ) : k)) * (((-1 : k) ^ (d + d').val) * (-1) ^ (d + d').val) *
      (τ.sign τ' k B C * τ.sign τ' k B C) by ring, hε', hd2, hsq]
  simp

/-- A twin read backwards turns the slots back. -/
theorem IsTurning.symm {r : Fin D.numCrossings → Fin 4} (h : τ.IsTurning r) :
    τ.symm.IsTurning fun y => -r (τ.crossing.symm y) where
  numFreeCircles_eq := h.numFreeCircles_eq.symm
  point_inl y := by
    refine τ.point.symm_apply_eq.2 ?_
    rw [h.point_inl]
    exact congrArg Sum.inl (Prod.ext (τ.crossing.apply_symm_apply y.1).symm (by simp [Twin.symm]))
  point_inr i := by
    refine τ.point.symm_apply_eq.2 ?_
    rw [h.point_inr]
    exact congrArg Sum.inr (Fin.ext rfl)
  edge_eq y := by
    obtain ⟨x, s⟩ := y
    obtain ⟨x, rfl⟩ := τ.crossing.surjective x
    have e := h.edge_eq (x, s - r x)
    simp only [sub_add_cancel] at e
    show D.edge (τ.crossing.symm (τ.crossing x), s + -r (τ.crossing.symm (τ.crossing x))) =
      (τ.crossing.symm (D'.edge (τ.crossing x, s)).1, _)
    rw [e]
    simp [Equiv.symm_apply_apply, ← sub_eq_add_neg]

variable {H H' : LinkDiagram} {σ : Twin H H'} {σ' : Twin E E'}

/-- Twins of a third move read backwards are twins of the moves exchanged. -/
theorem IsThreeStep.of_symm {M : ReidemeisterThreeData H E} {M₂ : ReidemeisterThreeData H' E'}
    (h : IsThreeStep σ.symm σ'.symm M₂ M) : IsThreeStep σ σ' M M₂ where
  crossing_crossingA := σ.crossing.symm.injective
    ((σ.crossing.symm_apply_apply _).trans h.crossing_crossingB.symm)
  crossing_crossingB := σ.crossing.symm.injective
    ((σ.crossing.symm_apply_apply _).trans h.crossing_crossingA.symm)
  crossing_crossingC := σ.crossing.symm.injective
    ((σ.crossing.symm_apply_apply _).trans h.crossing_crossingC.symm)
  crossing_samePlace x := σ'.crossing.symm.injective <| by
    rw [σ'.crossing.symm_apply_apply]
    exact (congrArg M.samePlace (σ.crossing.symm_apply_apply x).symm).trans
      (h.crossing_samePlace (σ.crossing x)).symm
  crossingA_mem := by
    have := h.crossingB_mem
    rw [← h.crossing_crossingB] at *
    simpa [symm, arc'] using this
  crossingB_mem := by
    have := h.crossingA_mem
    rw [← h.crossing_crossingA] at *
    simpa [symm, arc'] using this
  crossingC_notMem := by
    have := h.crossingC_notMem
    rw [← h.crossing_crossingC] at *
    simpa [symm, arc'] using this
  mem_arc_iff x := by
    have := h.mem_arc_iff (σ.crossing x)
    rw [show M₂.samePlace (σ.crossing x) = σ'.crossing (M.samePlace x) from
      σ'.crossing.symm.injective (((h.crossing_samePlace _).trans
        (congrArg M.samePlace (σ.crossing.symm_apply_apply x))).trans
          (σ'.crossing.symm_apply_apply _).symm)] at this
    simpa [symm, arc'] using this
  odd_eq x hx := by
    have := h.odd_eq (σ.crossing x) (by simpa [symm, arc'] using hx)
    rw [show M₂.samePlace (σ.crossing x) = σ'.crossing (M.samePlace x) from
      σ'.crossing.symm.injective (((h.crossing_samePlace _).trans
        (congrArg M.samePlace (σ.crossing.symm_apply_apply x))).trans
          (σ'.crossing.symm_apply_apply _).symm)] at this
    simpa [symm] using this
  odd_ne := by
    rw [← h.crossing_crossingB, ← h.crossing_crossingA]
    exact h.odd_ne.symm
  point_slidPoint p := σ'.point.symm.injective <| by
    rw [σ'.point.symm_apply_apply]
    exact (congrArg M.slidPoint (σ.point.symm_apply_apply p).symm).trans
      (h.point_slidPoint (σ.point p)).symm
  isSidePoint_iff p :=
    ((h.isSidePoint_iff (σ.point p)).symm.trans (Iff.of_eq
      (congrArg M.IsSidePoint (σ.point.symm_apply_apply p))))

end Twin

end Canon.LinkHomology

end
