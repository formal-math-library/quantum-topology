/-
The sides of crossed edges at the points of the surface of a cut target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CollapseLift

/-!
# Positive labels on the surface

At a point of the surface of a cut target every label of its carrier is on its side.  A two-sided
marking of the crossed edges calls the labels of one side positive.  A lift of a point to the list
of the cut has with a label every uncrossed label of the carrier on its side, and no crossed one.

## Main definitions

* `LowDimensionalTopology.Tower.IsPositiveLabel`: a label on the first side.

## Main results

* `LowDimensionalTopology.Tower.IsTargetCut.isPositiveLabel_crossed`: crossed labels have opposite sides.
* `LowDimensionalTopology.Tower.IsBandCollapse.isSideLabel_of_not_crossed`: lifts and uncrossed labels.
* `LowDimensionalTopology.Tower.IsBandCollapse.isClosed_sideLabel`: the lifts on the side of a label.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A crossed edge from `i` to a label of the carrier of `z` has `i` on its first side. -/
def IsPositiveLabel {N : ℕ} (X pos : Fin N → Fin N → Prop) (z : Fin N → ℝ) (i : Fin N) : Prop :=
  ∃ i', X i i' ∧ z i' ≠ 0 ∧ pos i i'

/-- The other sides are a choice of sides too. -/
theorem swap_sides {U : Type*} {F : U → U → U → Prop} {Y pos : U → U → Prop}
    (hswap : ∀ a b, Y a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p q, IsSlide F Y p q → (pos p.1 p.2 ↔ pos q.1 q.2)) :
    (∀ a b, Y a b → (swap pos b a ↔ ¬ swap pos a b)) ∧
      ∀ p q, IsSlide F Y p q → (swap pos p.1 p.2 ↔ swap pos q.1 q.2) := by
  refine ⟨fun a b h => ?_, fun p q h => ?_⟩
  · have := hswap a b h
    simp only [swap]
    tauto
  · have h₁ := hswap _ _ h.1
    have h₂ := hswap _ _ h.2.1
    have h₃ := hside _ _ h
    simp only [swap]
    tauto

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} {s j : ℕ}

namespace IsTargetCut

variable (hd : IsTetrahedronList d) (hy : IsTargetCut s j d V y) {z : Fin (d.1 + 1) → ℝ}
  (hz : z ∈ tetrahedraSpace d) {a b : Fin (d.1 + 1)}
include hd hy hz

/-- A tetrahedron at a point. -/
theorem exists_carrier : ∃ t : Fin (tetraList d).length, ∀ i, z i ≠ 0 → i ∈ range (V t) := by
  obtain ⟨l, hl, -, h0⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hz
  obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hd hy.label hl
  exact ⟨t, fun i hi => (ht i).2 (not_not.1 fun h => hi (h0 i h))⟩

/-- Every label of the carrier of a point of the surface is on its side. -/
theorem isSideLabel_of_mem_surface (hB : z ∈ placedBand V y {0}) (ha : z a ≠ 0) :
    IsSideLabel (placedBand V y {0}) z a := by
  obtain ⟨t, ht⟩ := hy.exists_carrier hd hz
  obtain ⟨b, rfl⟩ := ht a ha
  obtain ⟨k, hk, hhalf⟩ := (mem_surface_iff hy hz ht).1 hB
  refine (isSideLabel_iff hd hy hz ht).2 ⟨ha, fun k' hk' => ?_⟩
  obtain rfl := hy.eq_of_ne_zero hk' hk
  exact ⟨fun _ => hhalf.ge, fun _ => hhalf.le⟩

/-- Every label of the carrier of a point of the surface has one across the surface. -/
theorem exists_crossed (hB : z ∈ placedBand V y {0}) (ha : z a ≠ 0) :
    ∃ b, IsCrossed V y a b ∧ z b ≠ 0 := by
  obtain ⟨t, ht⟩ := hy.exists_carrier hd hz
  obtain ⟨c, rfl⟩ := ht a ha
  obtain ⟨k, hk, hhalf⟩ := (mem_surface_iff hy hz ht).1 hB
  rw [separatedWeight_apply] at hhalf
  have hsum := (discSide_iff hy hk (A := separatedCorners k) (Or.inl rfl) hz ht).2.2.2
  by_cases hc : c ∈ separatedCorners k
  · obtain ⟨e, he, he0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i ∈ (separatedCorners k)ᶜ, z (V t i) ≠ 0 by linarith)
    exact ⟨V t e, (hy.isCrossed_disc_iff hk).2 (by simp [hc, Finset.mem_compl.1 he]), he0⟩
  · obtain ⟨e, he, he0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ i ∈ separatedCorners k, z (V t i) ≠ 0 by linarith)
    exact ⟨V t e, (hy.isCrossed_disc_iff hk).2 (by simp [hc, he]), he0⟩

/-- A point with two crossed labels on its side is on the surface. -/
theorem mem_surface_of_crossed (ha : IsSideLabel (placedBand V y {0}) z a)
    (hb : IsSideLabel (placedBand V y {0}) z b) (hab : IsCrossed V y a b) :
    z ∈ placedBand V y {0} := by
  obtain ⟨t, ht⟩ := hy.exists_carrier hd hz
  obtain ⟨i, rfl⟩ := ht a ha.1
  obtain ⟨i', rfl⟩ := ht b hb.1
  obtain ⟨k, hk, hiff⟩ := hy.isCrossed_iff.1 hab
  refine (mem_surface_iff hy hz ht).2 ⟨k, hk, ?_⟩
  obtain ⟨h₁, h₂⟩ := ((isSideLabel_iff hd hy hz ht).1 ha).2 k hk
  obtain ⟨h₁', h₂'⟩ := ((isSideLabel_iff hd hy hz ht).1 hb).2 k hk
  by_cases hi : i ∈ separatedCorners k
  · exact le_antisymm (h₂' (hiff.1 hi)) (h₁ hi)
  · exact le_antisymm (h₂ hi) (h₁' (by tauto))

variable {pos : Fin (d.1 + 1) → Fin (d.1 + 1) → Prop}
  (hside : ∀ p q, IsSlide (listFace d) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))

include hside

omit hd hy in
/-- Any crossed label tells the side. -/
theorem isPositiveLabel_iff (ha : z a ≠ 0) (hb : z b ≠ 0) (hab : IsCrossed V y a b) :
    IsPositiveLabel (IsCrossed V y) pos z a ↔ pos a b :=
  ⟨fun ⟨c, hac, hc, hp⟩ =>
      (hside (a, c) (a, b) ⟨hac, hab, Or.inl ⟨rfl, listFace_of_ne_zero hz ha hc hb⟩⟩).1 hp,
    fun h => ⟨b, hab, hb, h⟩⟩

variable (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
include hswap

/-- **Crossed labels have opposite sides.** -/
theorem isPositiveLabel_crossed (ha : z a ≠ 0) (hb : z b ≠ 0) (hab : IsCrossed V y a b) :
    IsPositiveLabel (IsCrossed V y) pos z b ↔ ¬ IsPositiveLabel (IsCrossed V y) pos z a := by
  rw [isPositiveLabel_iff hz hside ha hb hab,
    isPositiveLabel_iff hz hside hb ha ((hy.isMarking hd).symm hab)]
  exact hswap a b hab

omit hswap

end IsTargetCut

open IsTargetCut

variable {dZ : ℕ × List (List ℕ)} {L Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  (hd : IsTetrahedronList d) (hy : IsTargetCut s j d V y) (hc : IsBandCollapse d V y dZ L Q)
  {u : Fin (dZ.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace dZ) {a b : Fin (d.1 + 1)}
include hd hy hc hu

/-- Two labels on the side of a placed point are not crossed. -/
theorem IsBandCollapse.not_crossed_of_isSideLabel
    (ha : IsSideLabel (placedBand V y {0}) (L u) a)
    (hb : IsSideLabel (placedBand V y {0}) (L u) b) : ¬ IsCrossed V y a b := fun hab => by
  obtain ⟨hcut, hmem⟩ := hc.place_mem hd hy.label hu
  obtain ⟨t, ht⟩ := hy.exists_carrier hd hmem
  obtain ⟨k, hk, h⟩ :=
    (mem_surface_iff hy hmem ht).1 (hy.mem_surface_of_crossed hd hmem ha hb hab)
  rcases (mem_cutComplement_iff hy hmem ht).1 hcut k hk with h' | h' <;> linarith

/-- **Uncrossed labels of the carrier are on the side as well.** -/
theorem IsBandCollapse.isSideLabel_of_not_crossed
    (ha : IsSideLabel (placedBand V y {0}) (L u) a) (hb : Q u b ≠ 0)
    (hab : ¬ IsCrossed V y a b) : IsSideLabel (placedBand V y {0}) (L u) b := by
  have hmem := (hc.place_mem hd hy.label hu).2
  obtain ⟨t, ht⟩ := hy.exists_carrier hd hmem
  have hb' : L u b ≠ 0 := fun h => hb ((hc.supp u hu b).2 h)
  obtain ⟨i, rfl⟩ := ht a ha.1
  obtain ⟨i', rfl⟩ := ht b hb'
  refine (isSideLabel_iff hd hy hmem ht).2 ⟨hb', fun k hk => ?_⟩
  obtain ⟨h₁, h₂⟩ := ((isSideLabel_iff hd hy hmem ht).1 ha).2 k hk
  rw [hy.isCrossed_disc_iff hk] at hab
  exact ⟨fun h => h₁ (by tauto), fun h => h₂ (by tauto)⟩

omit hu in
/-- **The lifts on the side of a label are closed.** -/
theorem IsBandCollapse.isClosed_sideLabel (a : Fin (d.1 + 1)) :
    IsClosed {w | w ∈ tetrahedraSpace dZ ∧
      (L w a = 0 ∨ IsSideLabel (placedBand V y {0}) (L w) a)} := by
  classical
  set C : Fin (tetraList d).length → Set (Fin (dZ.1 + 1) → ℝ) := fun t =>
    tetrahedraSpace dZ ∩ {w | ∀ i, i ∉ range (V t) → L w i = 0} ∩ ({w | L w a = 0} ∪
      {w | ∀ b, V t b = a → ∀ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0 →
        (b ∈ separatedCorners k → 1 / 2 ≤ separatedWeight V t k (L w)) ∧
        (b ∉ separatedCorners k → separatedWeight V t k (L w) ≤ 1 / 2)})
  have hcont : ∀ i, Continuous fun w : Fin (dZ.1 + 1) → ℝ => L w i := fun i =>
    (continuous_apply i).comp L.continuous_of_finiteDimensional
  have hclosed : ∀ t, IsClosed (C t) := fun t => by
    refine ((isCompact_iff_compactSpace.2 compactSpace_tetrahedraSpace).isClosed.inter ?_).inter
      ((isClosed_eq (hcont a) continuous_const).union ?_)
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (hcont i) continuous_const
    · simp only [ofPred_forall, ofPred_and]
      refine isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun k =>
        isClosed_iInter fun _ => IsClosed.inter ?_ ?_
      · exact isClosed_iInter fun _ => isClosed_le continuous_const
          ((separatedWeight V t k).comp L).continuous_of_finiteDimensional
      · exact isClosed_iInter fun _ => isClosed_le
          ((separatedWeight V t k).comp L).continuous_of_finiteDimensional continuous_const
  convert isClosed_iUnion_of_finite hclosed using 1
  ext w
  simp only [C, mem_iUnion, mem_inter_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨hw, h⟩
    have hmem := (hc.place_mem hd hy.label hw).2
    obtain ⟨t, ht⟩ := hy.exists_carrier hd hmem
    refine ⟨t, ⟨hw, fun i hi => not_not.1 fun h => hi (ht i h)⟩, h.imp_right fun h b hb => ?_⟩
    exact ((isSideLabel_iff hd hy hmem ht).1 (hb ▸ h)).2
  · rintro ⟨t, ⟨hw, ht⟩, h⟩
    refine ⟨hw, ?_⟩
    by_cases h0 : L w a = 0
    · exact Or.inl h0
    · have ht' : ∀ i, L w i ≠ 0 → i ∈ range (V t) := fun i hi => by_contra fun hn => hi (ht i hn)
      obtain ⟨b, rfl⟩ := ht' a h0
      exact Or.inr ((isSideLabel_iff hd hy (hc.place_mem hd hy.label hw).2 ht').2
        ⟨h0, h.resolve_left h0 b rfl⟩)

end LowDimensionalTopology.Tower
