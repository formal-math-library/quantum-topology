/-
Sides of the surface of a target in weights.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCrossings
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Lemmas.NormalSurfaces.Conjugacy.Interface
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology

/-!
# Sides of the surface in weights

The closed bands of the surface are closed by a linear map from the list of the cut to the target.
In a tetrahedron the band, what the cut keeps and the two halves of the disc are read off the
weight on the corners that the disc separates.

## Main definitions

* `LowDimensionalTopology.Tower.IsSideLabel`: a label of the carrier of a point on the side of the point.
* `LowDimensionalTopology.Tower.IsBandCollapse`: the list of a cut with its map back.

## Main results

* `LowDimensionalTopology.Tower.IsTargetCut.isSideLabel_iff`: sides in weights.
-/

open Set Function Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The label `i` carries weight at `z`, and the way from `z` to its vertex misses `B`. -/
def IsSideLabel {N : ℕ} (B : Set (Fin N → ℝ)) (z : Fin N → ℝ) (i : Fin N) : Prop :=
  z i ≠ 0 ∧ Disjoint (openSegment ℝ z (Pi.single i 1)) B

/-- The list `dZ` is placed by `L` on what the open bands about the surface leave, and `Q` closes
the bands. -/
structure IsBandCollapse (d : ℕ × List (List ℕ))
    (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
    (y : Fin (tetraList d).length × Fin 10 → ℕ) (dZ : ℕ × List (List ℕ))
    (L Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ) : Prop where
  injOn_place : InjOn L (tetrahedraSpace dZ)
  image_place : L '' tetrahedraSpace dZ = cutComplement V y
  mapsTo : MapsTo Q (tetrahedraSpace dZ) (tetrahedraSpace d)
  surjOn : SurjOn Q (tetrahedraSpace dZ) (tetrahedraSpace d)
  injOn : InjOn Q (tetrahedraSpace dZ \ Q ⁻¹' placedBand V y {0})
  two : ∀ z ∈ placedBand V y {0}, (tetrahedraSpace dZ ∩ Q ⁻¹' {z}).ncard = 2
  supp : ∀ u ∈ tetrahedraSpace dZ, ∀ i, Q u i = 0 ↔ L u i = 0
  band : ∀ u ∈ tetrahedraSpace dZ,
    Q u ∈ placedBand V y {0} ↔ L u ∈ placedBand V y {r | |r| ≤ 1 / 4}

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} {s j : ℕ}

/-- A homeomorphism that is a linear map of the weights gives a collapse. -/
theorem IsBandCollapse.of_homeomorph {dZ : ℕ × List (List ℕ)}
    {L Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
    {φ : tetrahedraSpace dZ ≃ₜ ↥(cutComplement V y)}
    (hφ : ∀ z, (φ z : Fin (d.1 + 1) → ℝ) = L z)
    (hQ : MapsTo Q (tetrahedraSpace dZ) (tetrahedraSpace d))
    (hQsurj : SurjOn Q (tetrahedraSpace dZ) (tetrahedraSpace d))
    (hQinj : InjOn Q (tetrahedraSpace dZ \ Q ⁻¹' placedBand V y {0}))
    (hQsupp : ∀ (z : tetrahedraSpace dZ) i, Q z i = 0 ↔ L z i = 0)
    (hQtwo : ∀ w ∈ placedBand V y {0}, (tetrahedraSpace dZ ∩ Q ⁻¹' {w}).ncard = 2)
    (hQband : ∀ z : tetrahedraSpace dZ, (Q z ∈ placedBand V y {0} ↔
      (φ z : Fin (d.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4}) ∧
      (Q z ∈ placedBand V y {0} ↔
        ∀ v, (z : Fin (dZ.1 + 1) → ℝ) v ≠ 0 → Q (Pi.single v 1) ∈ placedBand V y {0})) :
    IsBandCollapse d V y dZ L Q where
  injOn_place := fun u hu u' hu' h => congrArg Subtype.val
    (φ.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨u', hu'⟩) (Subtype.ext (by rw [hφ, hφ]; exact h)))
  image_place := by
    refine subset_antisymm ?_ fun z hz => ⟨_, (φ.symm ⟨z, hz⟩).2, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hφ ⟨u, hu⟩ ▸ (φ ⟨u, hu⟩).2
    · rw [← hφ, Homeomorph.apply_symm_apply]
  mapsTo := hQ
  surjOn := hQsurj
  injOn := hQinj
  two := hQtwo
  supp := fun u hu => hQsupp ⟨u, hu⟩
  band := fun u hu => by rw [← hφ ⟨u, hu⟩]; exact (hQband ⟨u, hu⟩).1

section Weights

variable (hd : IsTetrahedronList d) (hy : IsTargetCut s j d V y)
  {t : Fin (tetraList d).length} {z : Fin (d.1 + 1) → ℝ}
  (hz : z ∈ tetrahedraSpace d) (hzt : ∀ i, z i ≠ 0 → i ∈ range (V t))

/-- The weight of `z` on the side of the disc `k` that holds its separated corners. -/
def separatedWeight (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
    (t : Fin (tetraList d).length) (k : Fin 7) : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ b ∈ separatedCorners k, LinearMap.proj (V t b)

/-- The weight on a side is a sum of weights. -/
theorem separatedWeight_apply (k : Fin 7) :
    separatedWeight V t k z = ∑ b ∈ separatedCorners k, z (V t b) := by
  simp [separatedWeight]

include hy hz hzt

/-- A point of a tetrahedron in its coordinates. -/
theorem exists_coordinates : ∃ w : stdSimplex ℝ (Fin 4),
    (∀ b, (w : Fin 4 → ℝ) b = z (V t b)) ∧ placeMap V t w = z := by
  obtain ⟨l, -, hz1, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hz
  have hinj := hy.numbers.label_injective t
  have hsum : ∑ b, z (V t b) = 1 := by
    rw [← hz1.2]
    refine (Finset.sum_image (f := z) hinj.injOn).symm.trans
      (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_)
    exact not_not.1 fun h => hv (by simpa using hzt v h)
  refine ⟨⟨fun b => z (V t b), fun b => hz1.1 _, hsum⟩, fun b => rfl, funext fun v => ?_⟩
  by_cases hv : ∃ b, V t b = v
  · obtain ⟨b, rfl⟩ := hv
    exact placeMap_apply_label hy.numbers.label_injective t _ b
  · rw [placeMap_apply_of_notMem t _ fun b hb => hv ⟨b, hb⟩]
    exact (not_not.1 fun h => hv (hzt v h)).symm

/-- Bands in a tetrahedron in weights. -/
theorem mem_band_iff_separatedWeight {R : Set ℝ} (hneg : ∀ r ∈ R, -r ∈ R)
    (hsmall : ∀ r ∈ R, |r| < 1 / 2) :
    z ∈ placedBand V y R ↔
      ∃ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0 ∧ 1 - 2 * separatedWeight V t k z ∈ R := by
  obtain ⟨w, hw, hwz⟩ := exists_coordinates hy hz hzt
  have hlev : ∀ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0 →
      discLevel y t k w - ((0 : ℕ) + 1) = 1 - 2 * separatedWeight V t k z := fun k hk => by
    rw [hy.discLevel_eq hk, separatedWeight_apply]
    have h := (Finset.sum_add_sum_compl (separatedCorners k) (w : Fin 4 → ℝ)).trans w.2.2
    simp only [hw] at h ⊢
    push_cast
    linarith
  constructor
  · intro h
    obtain ⟨u, w', hw', he⟩ := mem_iUnion.1 h
    obtain ⟨k, i, hi, hr⟩ :=
      (hy.numbers.mem_flatBand_iff hneg hsmall (t := u) (u := t) (y := w') (y' := w)
        (he.trans hwz.symm)).2 hw'
    have hk : y (t, k.castLE (by norm_num)) ≠ 0 := Nat.ne_zero_of_lt hi
    obtain rfl : i = 0 := by have := hy.eq_one hk; omega
    exact ⟨k, hk, hlev k hk ▸ hr⟩
  · rintro ⟨k, hk, hr⟩
    exact mem_iUnion.2 ⟨t, w, ⟨k, 0, Nat.pos_of_ne_zero hk, (hlev k hk).symm ▸ hr⟩, hwz⟩

/-- The surface in a tetrahedron: one half on either side. -/
theorem mem_surface_iff : z ∈ placedBand V y {0} ↔
    ∃ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0 ∧ separatedWeight V t k z = 1 / 2 := by
  rw [mem_band_iff_separatedWeight hy hz hzt (by simp) (by simp)]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [mem_singleton_iff]
  constructor <;> intro h <;> linarith

/-- The closed bands in a tetrahedron. -/
theorem mem_closedBand_iff : z ∈ placedBand V y {r | |r| ≤ 1 / 4} ↔
    ∃ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0 ∧
      3 / 8 ≤ separatedWeight V t k z ∧ separatedWeight V t k z ≤ 5 / 8 := by
  obtain ⟨-, -, h₁, h₂⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  rw [mem_band_iff_separatedWeight hy hz hzt h₁ h₂]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [mem_ofPred_eq, abs_le]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

/-- What the open bands leave in a tetrahedron. -/
theorem mem_cutComplement_iff : z ∈ cutComplement V y ↔
    ∀ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0 →
      separatedWeight V t k z ≤ 3 / 8 ∨ 5 / 8 ≤ separatedWeight V t k z := by
  obtain ⟨h₁, h₂, -, -⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  obtain ⟨w, -, hwz⟩ := exists_coordinates hy hz hzt
  have hiff : z ∈ cutComplement V y ↔ z ∉ placedBand V y {r | |r| < 1 / 4} := by
    constructor
    · intro h hb
      obtain ⟨u, a, ha, he⟩ := mem_iUnion.1 h
      obtain ⟨u', a', ha', he'⟩ := mem_iUnion.1 hb
      exact ha ((hy.numbers.mem_flatBand_iff h₁ h₂ (he'.trans he.symm)).2 ha')
    · exact fun h => mem_iUnion.2 ⟨t, w, fun hw => h (mem_iUnion.2 ⟨t, w, hw, hwz⟩), hwz⟩
  rw [hiff, mem_band_iff_separatedWeight hy hz hzt h₁ h₂]
  simp only [not_exists, not_and, mem_ofPred_eq, abs_lt]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  constructor
  · intro h
    by_contra! hc
    linarith [h (by linarith [hc.2]), hc.1]
  · rintro (h | h) hlt <;> linarith

include hd in
/-- **Sides in weights.**  A label of a tetrahedron is on the side of a point when its side of
every disc has at least half the weight. -/
theorem isSideLabel_iff {b : Fin 4} : IsSideLabel (placedBand V y {0}) z (V t b) ↔
    z (V t b) ≠ 0 ∧ ∀ k : Fin 7, y (t, k.castLE (by norm_num)) ≠ 0 →
      (b ∈ separatedCorners k → 1 / 2 ≤ separatedWeight V t k z) ∧
      (b ∉ separatedCorners k → separatedWeight V t k z ≤ 1 / 2) := by
  refine and_congr_right fun _ => ?_
  have hinj := hy.numbers.label_injective t
  set c : Fin (d.1 + 1) → ℝ := Pi.single (V t b) 1 with hc
  obtain ⟨l, -, hz1, -⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hz
  have hspace : ∀ a ∈ openSegment ℝ z c,
      a ∈ tetrahedraSpace d ∧ ∀ i, a i ≠ 0 → i ∈ range (V t) := by
    rintro a ⟨p, q, hp, hq, hpq, rfl⟩
    have hsupp : ∀ i, (p • z + q • c) i ≠ 0 → i ∈ range (V t) := fun i hi => by
      by_contra hn
      refine hi ?_
      have h0 : z i = 0 := not_not.1 fun h => hn (hzt i h)
      have h1 : c i = 0 :=
        Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : i = V t b => hn ⟨b, e.symm⟩) _
      simp [h0, h1]
    refine ⟨?_, hsupp⟩
    obtain ⟨k, hk, e⟩ := mem_tetraList.1 (List.getElem_mem (l := tetraList d) t.isLt)
    refine NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨k, hk,
      convex_stdSimplex ℝ _ hz1 (single_mem_stdSimplex ℝ _) hp.le hq.le hpq, fun i hi => ?_⟩
    by_contra h
    exact hi (by
      have := (mem_range_label_iff hd hy.label t i).1 (hsupp i h)
      rw [← e, mem_sortLabels] at this
      exact this.2)
  have hval : ∀ k : Fin 7, separatedWeight V t k c = if b ∈ separatedCorners k then 1 else 0 :=
    fun k => by simp [separatedWeight_apply, c, Pi.single_apply, hinj.eq_iff]
  constructor
  · intro h k hk
    have key : ∀ p q : ℝ, 0 < p → 0 < q → p + q = 1 →
        p * separatedWeight V t k z + q * separatedWeight V t k c ≠ 1 / 2 :=
      fun p q hp hq hpq he => by
      obtain ⟨ha, ha'⟩ := hspace _ ⟨p, q, hp, hq, hpq, rfl⟩
      refine Set.disjoint_left.1 h ⟨p, q, hp, hq, hpq, rfl⟩
        ((mem_surface_iff hy ha ha').2 ⟨k, hk, ?_⟩)
      simpa [map_add, map_smul] using he
    constructor
    · intro hb
      by_contra! hlt
      rw [hval, if_pos hb] at key
      have hs : 0 < 1 - separatedWeight V t k z := by linarith
      refine key (1 / 2 / (1 - separatedWeight V t k z)) (1 - 1 / 2 / (1 - separatedWeight V t k z))
        (by positivity) ?_ (by ring) ?_
      · rw [sub_pos, div_lt_one hs]; linarith
      · field_simp
        ring
    · intro hb
      by_contra! hlt
      rw [hval, if_neg hb] at key
      have hs : 0 < separatedWeight V t k z := by linarith
      refine key (1 / 2 / separatedWeight V t k z) (1 - 1 / 2 / separatedWeight V t k z)
        (by positivity) ?_ (by ring) ?_
      · rw [sub_pos, div_lt_one hs]; linarith
      · field_simp
        ring
  · intro h
    refine Set.disjoint_left.2 ?_
    rintro a ha hB
    obtain ⟨haS, hat⟩ := hspace a ha
    obtain ⟨k, hk, hhalf⟩ := (mem_surface_iff hy haS hat).1 hB
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := ha
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hval] at hhalf
    by_cases hb : b ∈ separatedCorners k
    · rw [if_pos hb] at hhalf
      nlinarith [(h k hk).1 hb]
    · rw [if_neg hb] at hhalf
      nlinarith [(h k hk).2 hb]

end Weights

/-- One of the two sides of a disc. -/
def IsDiscSide (k : Fin 7) (A : Finset (Fin 4)) : Prop :=
  A = separatedCorners k ∨ A = (separatedCorners k)ᶜ

/-- The other side of a side is a side, and a side is neither empty nor everything. -/
theorem IsDiscSide.compl {k : Fin 7} {A : Finset (Fin 4)} (h : IsDiscSide k A) :
    IsDiscSide k Aᶜ ∧ A.Nonempty ∧ Aᶜ.Nonempty := by
  have hk := (by decide : ∀ k : Fin 7, (separatedCorners k).Nonempty ∧
    (separatedCorners k)ᶜ.Nonempty) k
  rcases h with rfl | rfl
  · exact ⟨Or.inr rfl, hk⟩
  · exact ⟨Or.inl (compl_compl _), hk.2, by rw [compl_compl]; exact hk.1⟩

section Side

variable (hy : IsTargetCut s j d V y)
  {t : Fin (tetraList d).length} {k : Fin 7} (hk : y (t, k.castLE (by norm_num)) ≠ 0)
  {A : Finset (Fin 4)} (hA : IsDiscSide k A) {z : Fin (d.1 + 1) → ℝ}
  (hz : z ∈ tetrahedraSpace d) (hzt : ∀ i, z i ≠ 0 → i ∈ range (V t))
include hy hk hA hz hzt

/-- The surface, the closed bands and their complement read on one side. -/
theorem discSide_iff :
    (z ∈ placedBand V y {0} ↔ ∑ b ∈ A, z (V t b) = 1 / 2) ∧
    (z ∈ placedBand V y {r | |r| ≤ 1 / 4} ↔
      3 / 8 ≤ ∑ b ∈ A, z (V t b) ∧ ∑ b ∈ A, z (V t b) ≤ 5 / 8) ∧
    (z ∈ cutComplement V y ↔ ∑ b ∈ A, z (V t b) ≤ 3 / 8 ∨ 5 / 8 ≤ ∑ b ∈ A, z (V t b)) ∧
    ∑ b ∈ A, z (V t b) + ∑ b ∈ Aᶜ, z (V t b) = 1 := by
  obtain ⟨w, hw, -⟩ := exists_coordinates hy hz hzt
  have hsum : ∀ B : Finset (Fin 4), ∑ b ∈ B, z (V t b) + ∑ b ∈ Bᶜ, z (V t b) = 1 := fun B => by
    simp only [← hw]
    exact (Finset.sum_add_sum_compl B _).trans w.2.2
  have hex : ∀ P : Fin 7 → Prop,
      (∃ i : Fin 7, y (t, i.castLE (by norm_num)) ≠ 0 ∧ P i) ↔ P k := fun P =>
    ⟨fun ⟨i, hi, h⟩ => hy.eq_of_ne_zero hi hk ▸ h, fun h => ⟨k, hk, h⟩⟩
  have hall : ∀ P : Fin 7 → Prop,
      (∀ i : Fin 7, y (t, i.castLE (by norm_num)) ≠ 0 → P i) ↔ P k := fun P =>
    ⟨fun h => h k hk, fun h i hi => hy.eq_of_ne_zero hk hi ▸ h⟩
  rw [mem_surface_iff hy hz hzt, mem_closedBand_iff hy hz hzt,
    mem_cutComplement_iff hy hz hzt, hex, hex, hall, separatedWeight_apply]
  refine ⟨?_, ?_, ?_, hsum A⟩
  all_goals
    have h := hsum (separatedCorners k)
    rcases hA with rfl | rfl
    · rfl
    · constructor
      all_goals
        intro h'
        first
        | linarith
        | exact ⟨by linarith [h'.1, h'.2], by linarith [h'.1, h'.2]⟩
        | exact h'.symm.imp (fun e => by linarith) fun e => by linarith

end Side

end LowDimensionalTopology.Tower
