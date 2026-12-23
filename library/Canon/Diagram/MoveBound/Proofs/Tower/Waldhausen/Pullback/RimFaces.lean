/-
The surface of a pulled cut and its sides on the frontier of the piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.BandSideWeights
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.TwinSigns

/-!
# The rim of a pulled cut

On the frontier of a pulled piece the edges that meet the surface are those of the target under
the map, so the frontier of the piece meets the surface over that of the target, and the walks on
the frontier keep the vertices of the cut on their side.

## Main results

* `LowDimensionalTopology.Tower.IsPulledCut.frontier_band_iff`: the rim lies over that of the target.
* `LowDimensionalTopology.Tower.IsPulledCut.frontier_sideLabel`: sides are kept on the frontier.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s j w : ℕ} {dY d d₁ : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  (hY : IsTetrahedronList dY) (hy : IsTargetCut s j dY V y)
  (hp : IsMatchedPiece s dY X g d P f π)
  (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)

include hp hU in
/-- The bands on a frontier simplex, in weights on the ends of the crossed edges. -/
theorem IsPulledCut.frontier_mem_band_iff {v : Fin (d.1 + 1) → ℝ} (hv : v ∈ tetrahedraSpace d)
    (hfr : P v ∈ frontier X) {R : Set ℝ} (hneg : ∀ r ∈ R, -r ∈ R)
    (hsmall : ∀ r ∈ R, |r| < 1 / 2) :
    (v ∈ placedBand Vd x R ↔ ∃ i, v i ≠ 0 ∧
      1 - 2 * sideWeight (fun a b => IsCrossed V y (f a) (f b)) i v ∈ R) := by
  obtain ⟨l, hl, hv1, h0⟩ := mem_tetrahedraSpace.1 hv
  obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hp.isList hU.label hl
  have hr : ∀ k, k ∉ range (Vd t) → v k = 0 := fun k hk =>
    h0 k fun h => hk ((ht k).2 h)
  have hv' := IsTargetCut.placeMap_eq_self (V := Vd) (hU.numbers.label_injective t) hr
  have hw : (fun b => v (Vd t b)) ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun b => hv1.1 _, by rw [← sum_placeMap Vd t, hv']; exact hv1.2⟩
  have hX : ∀ a b, v (Vd t a) ≠ 0 → v (Vd t b) ≠ 0 → edgeGaps x t a b ≤ 2 ∧
      (edgeGaps x t a b = 2 ↔ IsCrossed V y (f (Vd t a)) (f (Vd t b))) := by
    intro a b ha hb
    refine hU.frontier_gaps t a b (hp.frontier_faces v hv _ ?_ (fun i hi => ?_) hfr)
    · refine mem_tetrahedraSpace.2 ⟨l, hl, convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ _)
        (single_mem_stdSimplex ℝ _) (by norm_num) (by norm_num) (by norm_num), fun i hi => ?_⟩
      have hia : i ≠ Vd t a := fun e => hi ((ht i).1 ⟨a, e.symm⟩)
      have hib : i ≠ Vd t b := fun e => hi ((ht i).1 ⟨b, e.symm⟩)
      simp [hia, hib]
    · have hia : i ≠ Vd t a := fun e => ha (e ▸ hi)
      have hib : i ≠ Vd t b := fun e => hb (e ▸ hi)
      simp [hia, hib]
  have key := mem_placedBand_iff_sideWeight (V := Vd) (t := t)
    (w := ⟨fun b => v (Vd t b), hw⟩) (X := fun a b => IsCrossed V y (f a) (f b)) hU.numbers hX
    hneg hsmall
  simp only [hv'] at key
  refine key.trans ⟨fun ⟨c, hc, h⟩ => ⟨_, hc, h⟩, fun ⟨i, hi, h⟩ => ?_⟩
  obtain ⟨c, rfl⟩ : i ∈ range (Vd t) := not_not.1 fun hn => hi (hr i hn)
  exact ⟨c, hi, h⟩

include hp in
/-- The map of the frontier carries the weight of a label to its image. -/
theorem IsMatchedPiece.map_frontier_eq_sum {v : Fin (d.1 + 1) → ℝ} (hv : v ∈ tetrahedraSpace d)
    (hfr : P v ∈ frontier X) : g (P v) = ∑ i, v i • Pi.single (f i) (1 : ℝ) := by
  rw [hp.linear_frontier v hv hfr]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : v i = 0
  · simp [hi]
  · rw [hp.vertex_frontier v hv hfr i hi]

include hp in
/-- The map of the frontier in weights. -/
theorem IsMatchedPiece.map_spec {v : Fin (d.1 + 1) → ℝ} (hv : v ∈ tetrahedraSpace d)
    (hfr : P v ∈ frontier X) :
    g (P v) ∈ tetrahedraSpace dY ∧
    (∀ k, g (P v) k ≠ 0 ↔ ∃ i, v i ≠ 0 ∧ f i = k) ∧
    ∀ (S : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop) i, sideWeight S (f i) (g (P v)) =
      sideWeight (fun a b => S (f a) (f b)) i v := by
  classical
  have hg := hp.map_frontier_eq_sum hv hfr
  obtain ⟨l, -, hv1, -⟩ := mem_tetrahedraSpace.1 hv
  refine ⟨hp.map_mem_space hfr, fun k => ?_, fun S i => hg ▸ sideWeight_map S f i v⟩
  rw [hg, Finset.sum_apply, ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => ?_]
  · constructor
    · intro h
      push Not at h
      obtain ⟨i, -, hi⟩ := h
      simp only [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hi
      exact ⟨i, hi.1, not_not.1 fun hne => hi.2 (Pi.single_eq_of_ne (Ne.symm hne) _)⟩
    · rintro ⟨i, hi, rfl⟩ h
      exact hi (by simpa using h i (Finset.mem_univ i))
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (hv1.1 i) ((single_mem_stdSimplex ℝ (f i)).1 k)

include hY hy hp hU in
/-- **The rim lies over the rim of the target.** -/
theorem IsPulledCut.frontier_band_iff {v : Fin (d.1 + 1) → ℝ} (hv : v ∈ tetrahedraSpace d)
    (hfr : P v ∈ frontier X) :
    v ∈ placedBand Vd x {0} ↔ g (P v) ∈ placedBand V y {0} := by
  obtain ⟨hz, hsupp, hside⟩ := hp.map_spec hv hfr
  replace hside := hside (IsCrossed V y)
  rw [hU.frontier_mem_band_iff hp hv hfr (by simp) (by simp),
    hy.mem_band_iff_sideWeight hY hz (by simp) (by simp)]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨f i, (hsupp _).2 ⟨i, hi, rfl⟩, by rwa [hside]⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨i, hi, rfl⟩ := (hsupp k).1 hk
    exact ⟨i, hi, by rwa [← hside]⟩

include hY hy hp hU in
/-- **Sides are kept on the frontier.** -/
theorem IsPulledCut.frontier_sideLabel {u : Fin (d₁.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace d₁)
    (hfr : P (q u) ∈ frontier X) {b : Fin (d₁.1 + 1)} (hb : u b ≠ 0) :
    IsSideLabel (placedBand V y {0}) (g (P (q u))) (f₁ b) := by
  classical
  set W := sideWeight (fun a b => IsCrossed V y (f a) (f b))
  have hmark := hy.isMarking hY
  set v := q u
  have hv : v ∈ tetrahedraSpace d := hU.mapsTo_collapse hu
  obtain ⟨l, hl, hv1, hv0⟩ := mem_tetrahedraSpace.1 hv
  obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hp.isList hU.label hl
  have hbij : BijOn L (tetrahedraSpace d₁) (cutComplement Vd x) :=
    hU.image_place ▸ hU.injOn_place.bijOn_image
  have hLmem : ∀ {u'}, u' ∈ tetrahedraSpace d₁ → L u' ∈ tetrahedraSpace d := fun hu' =>
    cutComplement_subset_space hp.isList hU.label x (hbij.mapsTo hu')
  have hLv : ∀ i, v i = 0 ↔ L u i = 0 := hU.supp_collapse u hu
  obtain ⟨-, -, hsmall, hsmall'⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  obtain ⟨hsymm, hsmall₀, -, -⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  -- weights of two ends on the carrier
  have hrel : ∀ {p : Fin (d.1 + 1) → ℝ}, p ∈ tetrahedraSpace d → P p ∈ frontier X → ∀ {i i'},
      p i ≠ 0 → p i' ≠ 0 → (¬IsCrossed V y (f i) (f i') → W i p = W i' p) ∧
        (IsCrossed V y (f i) (f i') → W i p + W i' p = 1) := by
    intro p hp' hfr' i i' hi hi'
    obtain ⟨hz, hsupp, hside⟩ := hp.map_spec hp' hfr'
    replace hside := hside (IsCrossed V y)
    simp only [W, ← hside]
    exact hy.sideWeight_rel_of_mem hY hz ((hsupp _).2 ⟨i, hi, rfl⟩) ((hsupp _).2 ⟨i', hi', rfl⟩)
  -- the side of the point
  set a := L u
  have haS : ∀ i, v i = 0 → a i = 0 := fun i => (hLv i).1
  have hafr : P a ∈ frontier X := hp.frontier_faces v hv a (hLmem hu) haS hfr
  have hcases : ∀ i, a i ≠ 0 → 5 / 8 ≤ W i a ∨ W i a ≤ 3 / 8 := by
    intro i hi
    by_contra! hcon
    obtain ⟨t', w', hw', e⟩ := mem_iUnion.1 (hbij.mapsTo hu)
    have hband : a ∈ placedBand Vd x {r | |r| < 1 / 4} :=
      (hU.frontier_mem_band_iff hp (hLmem hu) hafr hsymm hsmall₀).2
        ⟨i, hi, by rw [mem_ofPred_eq, abs_lt]; constructor <;> linarith [hcon.1, hcon.2]⟩
    obtain ⟨t'', w'', hw'', e'⟩ := mem_iUnion.1 hband
    exact hw' ((hU.numbers.mem_flatBand_iff hsymm hsmall₀ (e'.trans e.symm)).2 hw'')
  obtain ⟨i, hi, hWi⟩ : ∃ i, a i ≠ 0 ∧ 5 / 8 ≤ W i a := by
    obtain ⟨la, -, ha1, -⟩ := mem_tetrahedraSpace.1 (hLmem hu)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ha1.2.trans_ne one_ne_zero)
    rcases hcases i hi with h | h
    · exact ⟨i, hi, h⟩
    obtain ⟨i', hi', hx'⟩ : ∃ i', a i' ≠ 0 ∧ IsCrossed V y (f i) (f i') := by
      by_contra! hcon
      have h1 : W i a = 1 := by
        simp only [W, sideWeight_apply, ← ha1.2]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : a k = 0
        · rw [hk, ite_self]
          exact hk.symm
        · exact if_neg (hcon k hk)
      linarith
    exact ⟨i', hi', by linarith [(hrel (hLmem hu) hafr hi hi').2 hx']⟩
  have hvi : v i ≠ 0 := fun h => hi (haS i h)
  -- the segment to the corner
  set c : Fin (d.1 + 1) → ℝ := Pi.single i 1
  let seg : ℝ → Fin (d.1 + 1) → ℝ := fun r => (1 - r) • a + r • c
  have hWc : W i c = 1 := by
    simp only [W, sideWeight_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [c, hk]) (by simp),
      if_neg (hmark.irrefl (f i))]
    simp [c]
  have hsegW : ∀ r, W i (seg r) = (1 - r) * W i a + r := fun r => by
    simp [seg, hWc]
  obtain ⟨la, -, ha1, -⟩ := mem_tetrahedraSpace.1 (hLmem hu)
  have hseg0 : ∀ r : ℝ, ∀ k, v k = 0 → seg r k = 0 := fun r k hk => by
    have : k ≠ i := fun e => hvi (e ▸ hk)
    simp [seg, haS k hk, c, this]
  have hsegS : ∀ r ∈ Icc (0 : ℝ) 1, seg r ∈ tetrahedraSpace d := fun r hr =>
    mem_tetrahedraSpace.2 ⟨l, hl, convex_stdSimplex ℝ _ ha1 (single_mem_stdSimplex ℝ i)
      (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r), fun k hk => hseg0 r k (hv0 k hk)⟩
  have hsegfr : ∀ r ∈ Icc (0 : ℝ) 1, P (seg r) ∈ frontier X := fun r hr =>
    hp.frontier_faces v hv _ (hsegS r hr) (hseg0 r) hfr
  have hsegi : ∀ r ∈ Icc (0 : ℝ) 1, seg r i ≠ 0 := by
    intro r hr h
    have hai : 0 < a i := (ha1.1 i).lt_of_ne' hi
    simp only [seg, c, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at h
    have hr0 : r = 0 := by linarith [hr.1, mul_nonneg (sub_nonneg.2 hr.2) hai.le]
    rw [hr0] at h
    linarith
  have hcut : ∀ r ∈ Icc (0 : ℝ) 1, seg r ∈ cutComplement Vd x := by
    intro r hr
    obtain ⟨l', hl', hs1, hs0⟩ := mem_tetrahedraSpace.1 (hsegS r hr)
    obtain ⟨t', ht'⟩ := exists_tetrahedron_of_mem hp.isList hU.label hl'
    have e := IsTargetCut.placeMap_eq_self (V := Vd) (hU.numbers.label_injective t')
      (z := seg r) fun k hk => hs0 k fun h => hk ((ht' k).2 h)
    refine mem_iUnion.2 ⟨t', ⟨fun b => seg r (Vd t' b), fun b => hs1.1 _, by
      rw [← sum_placeMap Vd t', e]; exact hs1.2⟩, fun hband => ?_, e⟩
    obtain ⟨k, hk, hk'⟩ := (hU.frontier_mem_band_iff hp (hsegS r hr) (hsegfr r hr) hsymm
      hsmall₀).1 (mem_iUnion.2 ⟨t', _, hband, e⟩)
    rw [mem_ofPred_eq, abs_lt] at hk'
    have hW : 5 / 8 ≤ W i (seg r) := by rw [hsegW]; nlinarith [hr.1, hr.2]
    obtain ⟨heq, hadd⟩ := hrel (hsegS r hr) (hsegfr r hr) (hsegi r hr) hk
    by_cases hX : IsCrossed V y (f i) (f k)
    · linarith [hadd hX, hk'.1, hk'.2]
    · linarith [heq hX, hk'.1, hk'.2]
  have : CompactSpace (tetrahedraSpace d₁) := compactSpace_tetrahedraSpace
  let e : tetrahedraSpace d₁ ≃ₜ cutComplement Vd x := Continuous.homeoOfEquivCompactToT2
    (f := hbij.equiv L)
    ((L.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  let us : I → Fin (d₁.1 + 1) → ℝ := fun r => (e.symm ⟨seg r, hcut r r.2⟩).1
  have hus : Continuous us := continuous_subtype_val.comp (e.symm.continuous.comp
    (Continuous.subtype_mk (by simp only [seg]; fun_prop) _))
  have husS : ∀ r, us r ∈ tetrahedraSpace d₁ := fun r => (e.symm _).2
  have hLus : ∀ r, L (us r) = seg r := fun r =>
    congrArg Subtype.val (e.apply_symm_apply ⟨seg r, hcut r r.2⟩)
  -- the vertices of the points on the segment
  have hvert : ∀ r b', us r b' ≠ 0 → ∃ i', seg r i' ≠ 0 ∧ v i' ≠ 0 ∧ f₁ b' = f i' := by
    intro r b' hb'
    obtain ⟨m, hm, hm1, hm0⟩ := mem_tetrahedraSpace.1 (husS r)
    have hfl : ∀ {c'}, us r c' ≠ 0 → (c' : ℕ) ∈ d₁.2.flatten := fun {c'} hc' =>
      List.mem_flatten.2 ⟨m, hm, by_contra fun h => hc' (hm0 c' h)⟩
    have hcar : ∀ k, seg r k = 0 → L (Pi.single b' 1) k = 0 := fun k hk => by
      rw [← hLus, linearMap_eq_sum, Finset.sum_apply] at hk
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => ?_).1 hk b' (Finset.mem_univ b')
      · simpa [hb'] using h
      · by_cases hc' : us r c' = 0
        · simp [hc']
        · obtain ⟨-, -, h1, -⟩ :=
            mem_tetrahedraSpace.1 (hLmem (single_mem_tetrahedraSpace (hfl hc')))
          exact mul_nonneg (hm1.1 c') (h1.1 k)
    obtain ⟨i', hi', hfi⟩ := hU.approximates b' (hfl hb') (hp.frontier_faces _ (hsegS r r.2) _
      (hLmem (single_mem_tetrahedraSpace (hfl hb'))) hcar (hsegfr r r.2))
    exact ⟨i', fun h => hi' (hcar i' h), fun h => hi' (hcar i' (hseg0 r i' h)), hfi⟩
  obtain ⟨hz, hsupp, hside⟩ := hp.map_spec hv hfr
  replace hside := hside (IsCrossed V y)
  obtain ⟨lz, hlz, hz1, hz0⟩ := mem_tetrahedraSpace.1 hz
  have hface : ∀ {p p' p''}, g (P v) p ≠ 0 → g (P v) p' ≠ 0 → g (P v) p'' ≠ 0 →
      listFace dY p p' p'' := fun {p p' p''} h h' h'' =>
    ⟨lz, hlz, not_not.1 fun n => h (hz0 p n), not_not.1 fun n => h' (hz0 p' n),
      not_not.1 fun n => h'' (hz0 p'' n)⟩
  have hpair : ∀ r b₁ b₂, us r b₁ ≠ 0 → us r b₂ ≠ 0 → ¬IsCrossed V y (f₁ b₁) (f₁ b₂) := by
    intro r b₁ b₂ h₁ h₂
    rcases eq_or_ne b₁ b₂ with rfl | hne
    · exact hmark.irrefl _
    obtain ⟨m, hm, -, hm0⟩ := mem_tetrahedraSpace.1 (husS r)
    have hin : ∀ {b'}, us r b' ≠ 0 → (b' : ℕ) ∈ m := fun {b'} hb' =>
      by_contra fun h => hb' (hm0 b' h)
    have hwalk := (hU.isWalkMap.walk b₁ b₂ ⟨m, hm, hin h₁, hin h₁, hin h₂⟩).1
    rw [hU.walk_frontier (us r) (husS r) (by rw [hLus]; exact hsegfr r r.2) b₁ b₂ h₁ h₂ hne]
      at hwalk
    exact (List.isChain_cons_cons.1 hwalk).1.2.2
  set A : Set I := {r | ∃ b', us r b' ≠ 0 ∧ ¬IsCrossed V y (f i) (f₁ b')}
  have hAiff : ∀ r, r ∈ A ↔ ∀ b', us r b' ≠ 0 → ¬IsCrossed V y (f i) (f₁ b') := by
    refine fun r => ⟨fun ⟨b', hb', hn⟩ b₂ h₂ hx₂ => ?_, fun h => ?_⟩
    · obtain ⟨i₁, -, hv₁, e₁⟩ := hvert r b' hb'
      obtain ⟨i₂, -, hv₂, e₂⟩ := hvert r b₂ h₂
      have := hmark.even (hface ((hsupp (f i)).2 ⟨i, hvi, rfl⟩)
        ((hsupp _).2 ⟨i₁, hv₁, e₁.symm⟩) ((hsupp _).2 ⟨i₂, hv₂, e₂.symm⟩))
      have := hpair r b' b₂ hb' h₂
      tauto
    · obtain ⟨m, -, hm1, -⟩ := mem_tetrahedraSpace.1 (husS r)
      obtain ⟨b', -, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hm1.2.trans_ne one_ne_zero)
      exact ⟨b', hb', h b' hb'⟩
  have hopen : ∀ S : Set (Fin (d₁.1 + 1)), IsOpen {r : I | ∃ b', us r b' ≠ 0 ∧ b' ∈ S} := by
    intro S
    simp only [ofPred_exists]
    refine isOpen_iUnion fun b' => ?_
    by_cases hb' : b' ∈ S
    · simpa [hb'] using isOpen_ne_fun ((continuous_apply b').comp hus) continuous_const
    · simp [hb']
  have hAuniv : A = univ := by
    have h1 : us 1 ∈ {p | ∀ b', p b' ≠ 0 → ¬IsCrossed V y (f i) (f₁ b')} := by
      intro b' hb'
      obtain ⟨i', hi', -, e'⟩ := hvert 1 b' hb'
      obtain rfl : i' = i := by_contra fun h => hi' (by simp [seg, c, h])
      exact e' ▸ hmark.irrefl _
    refine IsClopen.eq_univ ⟨?_, hopen _⟩ ⟨1, (hAiff 1).2 h1⟩
    rw [← isOpen_compl_iff]
    convert hopen {b' | IsCrossed V y (f i) (f₁ b')} using 1
    ext r
    rw [mem_compl_iff, hAiff]
    simp
  -- at the point itself
  have hu0 : us 0 = u := hbij.injOn (husS 0) hu (by
    rw [hLus]
    change (1 - ((0 : I) : ℝ)) • a + ((0 : I) : ℝ) • c = a
    simp)
  have hib : ¬IsCrossed V y (f i) (f₁ b) :=
    (hAiff 0).1 (hAuniv ▸ mem_univ _) b (by rw [hu0]; exact hb)
  -- the collapse keeps the half
  have hhalf : 1 / 2 ≤ W i v := by
    by_contra! hlt
    have hq : Continuous fun r => W i (q (us r)) :=
      (W i).continuous_of_finiteDimensional.comp (q.continuous_of_finiteDimensional.comp hus)
    have h0 : W i (q (us 0)) = W i v := by rw [hu0]
    have h1 : W i (q (us 1)) = 1 := by
      have hs := hU.supp_collapse _ (husS 1)
      obtain ⟨m, -, hm1, -⟩ := mem_tetrahedraSpace.1 (hU.mapsTo_collapse (husS 1))
      have hz' : ∀ k, k ≠ i → q (us 1) k = 0 := fun k hk => by
        rw [hs, hLus]; simp [seg, c, hk]
      rw [show q (us 1) = c from funext fun k => ?_, hWc]
      by_cases hk : k = i
      · rw [hk, ← Fintype.sum_eq_single (f := q (us 1)) i hz', hm1.2]
        simp [c]
      · rw [hz' k hk]; simp [c, hk]
    obtain ⟨r, hr⟩ := intermediate_value_univ (0 : I) 1 hq
      (show (1 / 2 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    have hqS := hU.mapsTo_collapse (husS r)
    have hq0 : ∀ k, q (us r) k = 0 ↔ seg r k = 0 := fun k => by
      rw [hU.supp_collapse _ (husS r), hLus]
    have hqfr : P (q (us r)) ∈ frontier X :=
      hp.frontier_faces v hv _ hqS (fun k hk => (hq0 k).2 (hseg0 r k hk)) hfr
    have hband : q (us r) ∈ placedBand Vd x {0} :=
      (hU.frontier_mem_band_iff hp hqS hqfr (by simp) (by simp)).2
        ⟨i, fun h => hsegi r r.2 ((hq0 i).1 h), by
          simp only [mem_singleton_iff] at hr ⊢
          linarith⟩
    have hclosed := (hU.band_collapse _ (husS r)).1.1 hband
    rw [hLus] at hclosed
    obtain ⟨k, hk, hk'⟩ :=
      (hU.frontier_mem_band_iff hp (hsegS r r.2) (hsegfr r r.2) hsmall hsmall').1 hclosed
    rw [mem_ofPred_eq, abs_le] at hk'
    obtain ⟨heq, hadd⟩ := hrel (hsegS r r.2) (hsegfr r r.2) (hsegi r r.2) hk
    have hle : W i (seg r) ≤ 5 / 8 := by
      by_cases hX : IsCrossed V y (f i) (f k)
      · linarith [hadd hX, hk'.1, hk'.2]
      · linarith [heq hX, hk'.1, hk'.2]
    rw [hsegW] at hle
    rcases eq_or_lt_of_le r.2.1 with hr0 | hr0
    · obtain rfl : r = 0 := Subtype.ext hr0.symm
      linarith
    · nlinarith [r.2.2]
  -- a side label
  obtain ⟨i', -, hvi', hfi⟩ := hvert 0 b (by rw [hu0]; exact hb)
  set z := g (P v)
  have hzb : z (f₁ b) ≠ 0 := (hsupp _).2 ⟨i', hvi', hfi.symm⟩
  have hzW : 1 / 2 ≤ sideWeight (IsCrossed V y) (f₁ b) z := by
    rw [← (hy.sideWeight_rel_of_mem hY hz ((hsupp _).2 ⟨i, hvi, rfl⟩) hzb).1 hib, hside]
    exact hhalf
  refine ⟨hzb, Set.disjoint_left.2 ?_⟩
  rintro p ⟨α, β, hα, hβ, hαβ, rfl⟩ hpB
  set e₁ : Fin (dY.1 + 1) → ℝ := Pi.single (f₁ b) 1
  have hpS : α • z + β • e₁ ∈ tetrahedraSpace dY := by
    refine mem_tetrahedraSpace.2 ⟨lz, hlz, convex_stdSimplex ℝ _ hz1 (single_mem_stdSimplex ℝ _)
      hα.le hβ.le hαβ, fun k hk => ?_⟩
    have : k ≠ f₁ b := fun h => hzb (h ▸ hz0 k hk)
    simp [hz0 k hk, e₁, this]
  have hpb : (α • z + β • e₁) (f₁ b) ≠ 0 := fun h => by
    have hpos : 0 < z (f₁ b) := (hz1.1 _).lt_of_ne' hzb
    simp only [e₁, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at h
    nlinarith
  obtain ⟨k, hk, hk'⟩ := (hy.mem_band_iff_sideWeight hY hpS (by simp) (by simp)).1 hpB
  rw [mem_singleton_iff] at hk'
  have he₁ : sideWeight (IsCrossed V y) (f₁ b) e₁ = 1 := by
    rw [sideWeight_apply, Finset.sum_eq_single (f₁ b) (fun k _ hk => by simp [e₁, hk]) (by simp),
      if_neg (hmark.irrefl _)]
    simp [e₁]
  have hgt : 1 / 2 < sideWeight (IsCrossed V y) (f₁ b) (α • z + β • e₁) := by
    rw [map_add, map_smul, map_smul, he₁, smul_eq_mul, smul_eq_mul]
    nlinarith
  obtain ⟨heq, hadd⟩ := hy.sideWeight_rel_of_mem hY hpS hpb hk
  by_cases hX : IsCrossed V y (f₁ b) k
  · linarith [hadd hX]
  · linarith [heq hX]

end LowDimensionalTopology.Tower
