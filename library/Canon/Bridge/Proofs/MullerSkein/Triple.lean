/-
The Kauffman relation for the classes of links by their lifts.
-/
import Canon.Bridge.Proofs.MullerSkein.TripleCrossing
import Canon.Bridge.Proofs.MullerSkein.Value
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftKauffman

/-!
# The Kauffman relation for lifts

The lifts of a Kauffman triple, the crossing in standard position and the smoothings moved to
the standard smoothings, form a skein triple of tangles.  The twists and the pairs of ends agree,
so the classes of links obey the Kauffman relation.

## Main results

* `Canon.MarkedSurface.isSkeinTriple_of_standard`: tangles in standard position form a triple;
* `Canon.MarkedSurface.exists_isSkeinTriple_liftTangle`: the lifts of a Kauffman triple;
* `Canon.MarkedSurface.HasLiftExchange.liftValue_kauffman`: the relation.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Canon.Skein Canon.Skein.Shift

variable {S : MarkedSurface} {hS : S.BoundaryMarked} {L : Link S}
  {χ : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- The part of a set in a ball over a window, from its points there. -/
lemma inter_windowBall_eq {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {k h₀ δ : ℝ}
    {T : Set (S.carrier × ℝ)} {P : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ q ∈ _root_.Skein.standardBall, windowBall φ k h₀ δ q ∈ T ↔ q ∈ P) :
    T ∩ windowBall φ k h₀ δ '' _root_.Skein.standardBall =
      windowBall φ k h₀ δ '' (P ∩ _root_.Skein.standardBall) := by
  ext p
  constructor
  · rintro ⟨hp, q, hq, rfl⟩
    exact ⟨q, ⟨(h q hq).1 hp, hq⟩, rfl⟩
  · rintro ⟨q, ⟨hP, hq⟩, rfl⟩
    exact ⟨(h q hq).2 hP, q, hq, rfl⟩

/-- The two criteria for a band of half-width a quarter at the scale `4 * r`. -/
lemma abs_four_mul_sub_le_iff {r a b : ℝ} (hr : 0 < r) :
    |4 * r * a - 4 * r * b| ≤ r ↔ |a - b| ≤ 1 / 4 := by
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * r), mul_comm, ← le_div_iff₀
    (by positivity)]
  rw [show r / (4 * r) = (1 / 4 : ℝ) by field_simp]

/-- **Tangles in standard position form a skein triple.** -/
theorem isSkeinTriple_of_standard (hχ : IsPlanarWindow S χ)
    (hD : L.image ∩ χ '' modelSquare = χ '' (crossingShape ∩ modelSquare))
    {G GA : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hG0 : ∀ z ∈ modelSquare, ∀ u, G (χ z) u = 0) {r k : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {h : Fin L.numCurves → ℝ → ℝ} (C : IsCrossingLift hS χ L G r k F h)
    {TA TB : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)}
    (hAB : ∀ T ∈ [TA, TB], ∀ y ∉ χ '' modelSquare, ∀ t : ℝ,
      (y, t) ∈ T.1.1 ↔ ∃ u ∈ L.directions y, |t - GA y u| ≤ r)
    (hGA : ∀ y ∉ χ '' modelSquare, G y = GA y)
    (hA : ∀ z ∈ modelSquare, ∀ t : ℝ,
      (χ (F 1 z), t) ∈ TA.1.1 ↔ z ∈ scaledLine k 1 ∧ |t| ≤ r)
    (hB : ∀ z ∈ modelSquare, ∀ t : ℝ,
      (χ (F 1 z), t) ∈ TB.1.1 ↔ z ∈ scaledLine k (-1) ∧ |t| ≤ r)
    (hends : ∀ T ∈ [TA, TB], ∀ l p, p ∈ T.1.2 l ↔ p ∈ T.1.1 ∧ p.1 ∈ S.marked) :
    _root_.Skein.StatedTangle.IsSkeinTriple (_root_.Manifold.Orientation.ofOther S.orientation)
      (liftTangle hS C.isLiftHeight) TA TB := by
  set H := C.isLiftHeight
  have hr := H.width_pos
  have hk := C.scale_pos
  have hF := C.isSquareMove
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set φ' : EuclideanSpace ℝ (Fin 2) → S.carrier := χ ∘ F 1
  set ψ := windowBall φ' k 0 (4 * r)
  set Tp := liftTangle hS H
  set Box : Set S.carrier := χ '' (F 1 '' crossingBox k)
  have hbox : crossingBox k ⊆ modelSquare := fun z hz i => by
    linarith [hz i, C.scale_le]
  have hbase : ∀ q ∈ _root_.Skein.standardBall,
      k • (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) ∈ crossingBox k := fun q hq i => by
    fin_cases i <;> simp [abs_mul, abs_of_pos hk] <;>
      [nlinarith [hq 0]; nlinarith [hq 1]]
  have hψ : ∀ q, ψ q = (χ (F 1 (k • !₂[q 0, q 1])), 4 * r * q 2) := fun q =>
    Prod.ext rfl (zero_add _)
  -- over the box everything is in the ball
  have hball : ∀ z ∈ crossingBox k, ∀ t : ℝ, |t| ≤ 12 * r →
      (χ (F 1 z), t) ∈ ψ '' _root_.Skein.standardBall := fun z hz t ht => by
    refine ⟨!₂[z 0 / k, z 1 / k, t / (4 * r)], fun i => ?_, ?_⟩
    · fin_cases i <;> simp [abs_div, abs_of_pos hk, abs_of_pos hr, div_le_iff₀, hk, hr] <;>
        [linarith [hz 0]; linarith [hz 1]; linarith]
    · rw [hψ]
      refine Prod.ext (congrArg χ (congrArg (F 1) ?_)) ?_
      · ext i; fin_cases i <;> simp <;> field_simp
      · simp; field_simp
  have hballBox : ∀ p ∈ ψ '' _root_.Skein.standardBall, p.1 ∈ Box := by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_image_of_mem χ (mem_image_of_mem _ (hbase q hq))
  have hhill : ∀ X, |_root_.Skein.hill X| ≤ 1 := fun X => by
    rw [abs_of_nonneg (_root_.Skein.hill_nonneg X)]; exact _root_.Skein.hill_le_one X
  have hTpBox : ∀ p ∈ Tp.1.1, p.1 ∈ Box → p ∈ ψ '' _root_.Skein.standardBall := by
    rintro ⟨y, t⟩ hp ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have habs : ∀ X, |4 * r * _root_.Skein.hill X| ≤ 4 * r := fun X => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * r)]
      exact mul_le_of_le_one_right (by positivity) (hhill X)
    refine hball z hz t ?_
    rcases (C.inside z hz t).1 hp with ⟨-, hle⟩ | ⟨-, hle⟩
    · linarith [abs_sub_abs_le_abs_sub t (4 * r * _root_.Skein.hill (z 0 / k)), habs (z 0 / k)]
    · rw [← sub_neg_eq_add] at hle
      linarith [abs_sub_abs_le_abs_sub t (-(4 * r * _root_.Skein.hill (z 1 / k))),
        abs_neg (4 * r * _root_.Skein.hill (z 1 / k)), habs (z 1 / k)]
  -- the smoothings
  have hsmooth : ∀ T ∈ [TA, TB], ∀ κ : ℝ, (κ = 1 ∨ κ = -1) →
      (∀ z ∈ modelSquare, ∀ t : ℝ, (χ (F 1 z), t) ∈ T.1.1 ↔ z ∈ scaledLine k κ ∧ |t| ≤ r) →
      T.1.1 ∩ ψ '' _root_.Skein.standardBall =
          ψ '' ({q | |q 2| ≤ 1 / 4 ∧ |Skein.OtherBridge.acrossCoord κ (q 0) (q 1)| =
            _root_.Skein.smoothAbs (Skein.OtherBridge.alongCoord κ (q 0) (q 1))} ∩
              _root_.Skein.standardBall) ∧
        Tp.1.1 \ ψ '' _root_.Skein.standardBall = T.1.1 \ ψ '' _root_.Skein.standardBall := by
    intro T hT κ hκ hin
    refine ⟨inter_windowBall_eq fun q hq => ?_, ?_⟩
    · show ψ q ∈ T.1.1 ↔ _
      rw [hψ, hin _ (hbox (hbase q hq)), mem_ofPred_eq, and_comm]
      refine and_congr ?_ ?_
      · simpa using abs_four_mul_sub_le_iff hr (a := q 2) (b := 0)
      · have e1 : Skein.OtherBridge.acrossCoord κ (k * q 0) (k * q 1) =
            k * Skein.OtherBridge.acrossCoord κ (q 0) (q 1) := by
          simp only [Skein.OtherBridge.acrossCoord]; ring
        have e2 : Skein.OtherBridge.alongCoord κ (k * q 0) (k * q 1) / k =
            Skein.OtherBridge.alongCoord κ (q 0) (q 1) := by
          simp only [Skein.OtherBridge.alongCoord]; field_simp
        simp [scaledLine, e1, e2, abs_mul, abs_of_pos hk, hk.ne']
    · have key : ∀ p : S.carrier × ℝ, p.1 ∉ Box → (p ∈ Tp.1.1 ↔ p ∈ T.1.1) := by
        rintro ⟨y, t⟩ hy
        rw [C.outside y hy]
        by_cases hsq : y ∈ χ '' modelSquare
        rotate_left
        · rw [hAB T hT y hsq, hGA y hsq]
        obtain ⟨w, hw, rfl⟩ := hsq
        obtain ⟨z, rfl⟩ := hF.surjective hone w
        have hz := (hF.mem_modelSquare_iff hone).1 hw
        rw [hin z hz]
        obtain ⟨i, hi⟩ : ∃ i, 3 * k < |z i| := by
          by_contra hc
          push Not at hc
          exact hy (mem_image_of_mem χ (mem_image_of_mem _ hc))
        rw [mem_scaledLine_iff hk hκ ⟨i, hi⟩]
        constructor
        · rintro ⟨u, hu, hle⟩
          obtain ⟨w', hw', e⟩ := hD.le ⟨CurveDiagram.mem_image_of_mem_directions hu,
            mem_image_of_mem χ hw⟩
          obtain ⟨z', hz', e'⟩ := C.axes.ge hw'
          rw [hG0 _ hw, sub_zero] at hle
          exact ⟨hF.injective 1 hone (e'.trans (hχ.2.1 e)) ▸ hz'.1, hle⟩
        · rintro ⟨hz', hle⟩
          obtain ⟨u, hu⟩ := CurveDiagram.exists_directions_of_mem_image
            (hD.ge (mem_image_of_mem χ (C.axes.le (mem_image_of_mem _ ⟨hz', hz⟩)))).1
          exact ⟨u, hu, by rwa [hG0 _ hw, sub_zero]⟩
      have hTBox : ∀ p ∈ T.1.1, p.1 ∈ Box → p ∈ ψ '' _root_.Skein.standardBall := by
        rintro ⟨y, t⟩ hp ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact hball z hz t (((hin z (hbox hz) t).1 hp).2.trans (by linarith))
      refine Subset.antisymm ?_ ?_
      · rintro p ⟨hp, hpb⟩
        exact ⟨(key p fun hb => hpb (hTpBox p hp hb)).1 hp, hpb⟩
      · rintro p ⟨hp, hpb⟩
        exact ⟨(key p fun hb => hpb (hTBox p hp hb)).2 hp, hpb⟩
  obtain ⟨hA1, hA2⟩ := hsmooth TA (by simp) 1 (.inl rfl) hA
  obtain ⟨hB1, hB2⟩ := hsmooth TB (by simp) (-1) (.inr rfl) hB
  have hsame : ∀ T ∈ [TA, TB],
      Tp.1.1 \ ψ '' _root_.Skein.standardBall = T.1.1 \ ψ '' _root_.Skein.standardBall →
      Tp.1.2 = T.1.2 := by
    intro T hT e
    have hm : ∀ {p : S.carrier × ℝ}, p.1 ∈ S.marked → p ∉ ψ '' _root_.Skein.standardBall :=
      fun hp hpb => by
        obtain ⟨z, _, e⟩ := hballBox _ hpb
        exact (hχ.2.2 z).2.1 (e ▸ hp)
    refine funext fun l => Set.ext fun p => ?_
    rw [mem_liftTangle_ends_iff hS H, hends T hT]
    exact and_congr_left fun hp =>
      ⟨fun h' => (e.le ⟨h', hm hp⟩).1, fun h' => (e.ge ⟨h', hm hp⟩).1⟩
  refine ⟨ψ, (hχ.comp_move hF hone).isOrientedBall_windowBall hk (by positivity) 0,
    ⟨_, _, _, _, H.isTangleParam hS, rfl, C.over_strip, C.under_strip⟩,
    inter_windowBall_eq fun q hq => ?_, hA1.trans ?_, hB1.trans ?_, hA2, hB2,
    hsame TA (by simp) hA2, hsame TB (by simp) hB2⟩
  · show ψ q ∈ Tp.1.1 ↔ _
    rw [hψ, C.inside _ (hbase q hq)]
    have e0 : k * q 0 / k = q 0 := by field_simp
    have e1 : k * q 1 / k = q 1 := by field_simp
    have hneg : |4 * r * q 2 + 4 * r * _root_.Skein.hill (q 1)| ≤ r ↔
        |q 2 + _root_.Skein.hill (q 1)| ≤ 1 / 4 := by
      rw [← sub_neg_eq_add, ← mul_neg, abs_four_mul_sub_le_iff hr, sub_neg_eq_add]
    simp [e0, e1, hk.ne', hneg, abs_four_mul_sub_le_iff hr]
    simp [_root_.Skein.hill]
  · refine congrArg _ (congrArg (· ∩ _) (Set.ext fun q => ?_))
    simp [Skein.OtherBridge.acrossCoord, Skein.OtherBridge.alongCoord, add_comm]
  · refine congrArg _ (congrArg (· ∩ _) (Set.ext fun q => ?_))
    simp [Skein.OtherBridge.acrossCoord, Skein.OtherBridge.alongCoord, sub_eq_add_neg, add_comm]

/-- A Kauffman triple has the same points outside a closed disc free of marked points, and the
same crossing data at the marked points. -/
theorem Link.IsKauffmanTriple.exists_sdiff_eq {LA LB : Link S} (h : L.IsKauffmanTriple LA LB) :
    ∃ W : Set S.carrier, IsClosed W ∧ (∀ y ∈ S.marked, y ∉ W) ∧
      (LA.image \ W = L.image \ W ∧ LB.image \ W = L.image \ W) ∧
      ∀ y ∈ S.marked, LA.IsOver y = L.IsOver y ∧ LB.IsOver y = L.IsOver y := by
  obtain ⟨φ, hr, -, hout⟩ := h
  set U := φ '' modelSquare with hU
  have hφ := hr.1
  have hUm : ∀ y ∈ S.marked, y ∉ U := fun y hy ⟨p, _, hp⟩ => (hφ.2.2 p).2.1 (hp ▸ hy)
  have hW : L.toCurveDiagram.IsCrossingWindow φ := hr.isCrossingWindow
  obtain ⟨hiA, hiB⟩ := hW.isResolution_iff.1 hr
  set W := φ '' coreDisc with hWd
  have hWc : IsClosed W := ((isCompact_closedBall 0 _).image hφ.1.continuous).isClosed
  have hWU : W ⊆ U := image_mono coreDisc_subset_modelSquare
  have hWm : ∀ y ∈ S.marked, y ∉ W := fun y hy h => hUm y hy (hWU h)
  have hsX : ∀ {X : Link S} {P : Set (EuclideanSpace ℝ (Fin 2))},
      X.image = L.image \ W ∪ φ '' (P ∩ coreDisc) → X.image \ W = L.image \ W := by
    intro X P hX
    rw [hX]; ext x; constructor
    · rintro ⟨hx | hx, hxW⟩
      exacts [⟨hx.1, hxW⟩, absurd (image_mono inter_subset_right hx) hxW]
    · exact fun hx => ⟨.inl hx, hx.2⟩
  have hsA := hsX hiA
  have hsB := hsX hiB
  exact ⟨W, hWc, hWm, ⟨hsA, hsB⟩, fun y hy => hout y (hUm y hy)⟩

/-- **The lifts of a Kauffman triple form a skein triple**, at heights which follow the order of
the boxes `B` at the marked points. -/
theorem exists_isSkeinTriple_liftTangle (hS : S.BoundaryMarked) (B : ShiftBoxes S)
    {LA LB : Link S} (h : L.IsKauffmanTriple LA LB) :
    ∃ (hL : Fin L.numCurves → ℝ → ℝ) (hA : Fin LA.numCurves → ℝ → ℝ)
      (hB : Fin LB.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L hL r)
      (HA : IsLiftHeight LA hA r) (HB : IsLiftHeight LB hB r)
      (TA TB : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)),
      (IsShiftHeight B L hL ∧ IsShiftHeight B LA hA ∧ IsShiftHeight B LB hB) ∧
      _root_.Skein.StatedTangle.IsSkeinTriple (_root_.Manifold.Orientation.ofOther S.orientation)
        (liftTangle hS H) TA TB ∧
      (liftTangle hS HA).IsotopicB TA ∧ (liftTangle hS HB).IsotopicB TB := by
  classical
  obtain ⟨φ, hr, hover, hout⟩ := h
  obtain ⟨hcA, hcB⟩ := hr.crossingPoints_eq
  set U := φ '' modelSquare with hU
  have hφ := hr.1
  have hUm : ∀ y ∈ S.marked, y ∉ U := fun y hy ⟨p, _, hp⟩ => (hφ.2.2 p).2.1 (hp ▸ hy)
  have hnoA : ∀ x ∈ U, x ∉ LA.crossingPoints := by
    rintro _ ⟨z, hz, rfl⟩
    refine CurveDiagram.notMem_crossingPoints_of_smoothing hφ (one_pow 2) ?_ hz
    rw [hr.2.2.1]
    exact image_mono fun p hp => by simpa [smoothingShapeA] using hp.1
  have hnoB : ∀ x ∈ U, x ∉ LB.crossingPoints := by
    rintro _ ⟨z, hz, rfl⟩
    refine CurveDiagram.notMem_crossingPoints_of_smoothing hφ (ε := -1) (by norm_num) ?_ hz
    rw [hr.2.2.2.1]
    exact image_mono fun p hp => by simpa [smoothingShapeB, sub_eq_add_neg] using hp.1
  have hnoL : ∀ x ∈ U, x ∈ L.crossingPoints → x = φ 0 := fun x hx hc =>
    by_contra fun hne => hnoA x hx (hcA.ge ⟨hc, hne⟩)
  have hW : L.toCurveDiagram.IsCrossingWindow φ := hr.isCrossingWindow
  obtain ⟨hiA, hiB⟩ := hW.isResolution_iff.1 hr
  set W := φ '' coreDisc with hWd
  have hWc : IsClosed W := ((isCompact_closedBall 0 _).image hφ.1.continuous).isClosed
  have hWU : W ⊆ U := image_mono coreDisc_subset_modelSquare
  have hWm : ∀ y ∈ S.marked, y ∉ W := fun y hy h => hUm y hy (hWU h)
  have hsX : ∀ {X : Link S} {P : Set (EuclideanSpace ℝ (Fin 2))},
      X.image = L.image \ W ∪ φ '' (P ∩ coreDisc) → X.image \ W = L.image \ W := by
    intro X P hX
    rw [hX]; ext x; constructor
    · rintro ⟨hx | hx, hxW⟩
      exacts [⟨hx.1, hxW⟩, absurd (image_mono inter_subset_right hx) hxW]
    · exact fun hx => ⟨.inl hx, hx.2⟩
  have hsA := hsX hiA
  have hsB := hsX hiB
  -- the inner window
  have hr' := hr.comp_shrinkPlane
  set χ := φ ∘ shrinkPlane with hχd
  have hχ := hr'.1
  have hclU : χ '' {z | ∀ i, |z i| ≤ 1} ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem φ (shrinkPlane_mem_modelSquare hz)
  have hsqU : χ '' modelSquare ⊆ U := fun x hx =>
    hclU (image_mono (show modelSquare ⊆ {z | ∀ i, |z i| ≤ 1} from fun z hz i => (hz i).le) hx)
  have hWχ : W ⊆ χ '' modelSquare := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, coreDisc_subset_modelSquare hz,
      congrArg φ (shrinkPlane_eq_self (abs_le_of_mem_coreDisc hz))⟩
  have hcl : IsClosed (χ '' {z | ∀ i, |z i| ≤ 1}) := by
    refine (IsCompact.image ?_ hχ.1.continuous).isClosed
    have e : {z : EuclideanSpace ℝ (Fin 2) | ∀ i, |z i| ≤ 1} =
        EuclideanSpace.equiv (Fin 2) ℝ ⁻¹' univ.pi fun _ => Icc (-1) 1 := by
      ext v
      simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
      rfl
    rw [e]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨a, ha0, ha1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 2)
    (hφ.isOpenMap _ isOpen_modelSquare).isClosed_compl hcl
    (disjoint_compl_left_iff_subset.2 hclU) (n := ⊤)
  obtain ⟨G₀, F₀⟩ := exists_shiftField B L
  set G := fun x u => (1 - a x) * G₀ x u with hGd
  have hG : IsLineField S G := F₀.line.sub_mul a.contMDiff
  have hGout : ∀ x ∉ U, G x = G₀ x := fun x hx => funext fun u => by
    have e : a x = 0 := ha0 hx
    simp [hGd, e]
  have hG0 : ∀ z ∈ modelSquare, ∀ u, G (χ z) u = 0 := fun z hz u => by
    have e : a (χ z) = 1 := ha1 (mem_image_of_mem χ fun i => (hz i).le)
    simp [hGd, e]
  have hX : ∀ {X : Link S}, X.image \ W = L.image \ W → (∀ x ∈ U, x ∉ X.crossingPoints) →
      (∀ x ∉ U, X.IsOver x = L.IsOver x) → IsShiftField B X G := fun {X} hXi hno hov =>
    { line := hG
      crossing := fun x hx u w hc => by
        by_cases hxU : x ∈ U
        · exact absurd (hc.mem_crossingPoints_or_marked.resolve_right hx) (hno x hxU)
        · rw [hGout x hxU]
          exact F₀.crossing x hx u w (hov x hxU ▸ hc)
      marked := fun p u hu => by
        rw [hGout p (hUm p p.2)]
        exact F₀.marked p u
          ((CurveDiagram.directions_eq_of_image_sdiff_eq hWc hXi (hWm p p.2)).le hu) }
  have FA : IsShiftField B LA G := hX hsA hnoA fun x hx => (hout x hx).1
  have FB : IsShiftField B LB G := hX hsB hnoB fun x hx => (hout x hx).2
  -- the width
  obtain ⟨rA, HA⟩ := FA.isShiftHeight.toIsLinkHeight.exists_isLiftHeight hS
  obtain ⟨rB, HB⟩ := FB.isShiftHeight.toIsLinkHeight.exists_isLiftHeight hS
  obtain ⟨r₀, H₀⟩ := F₀.isShiftHeight.toIsLinkHeight.exists_isLiftHeight hS
  set r := min r₀ (min rA rB)
  have hr0 : 0 < r := lt_min H₀.width_pos (lt_min HA.width_pos HB.width_pos)
  have HA' := HA.mono hr0 ((min_le_right _ _).trans (min_le_left _ _))
  have HB' := HB.mono hr0 ((min_le_right _ _).trans (min_le_right _ _))
  have H₀' := H₀.mono hr0 (min_le_left _ _)
  -- the strands at the crossing
  have hdχ : ∀ l : Fin 2, mfderiv (𝓡 2) (𝓡∂ 2) χ 0 (EuclideanSpace.single l 1) =
      mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single l 1) := fun l => by
    have e : χ =ᶠ[nhds 0] φ := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
        (show (0 : ℝ) < 13 / 20 by norm_num)] with z hz
      exact congrArg φ (shrinkPlane_eq_self (abs_le_of_mem_coreDisc hz))
    rw [e.mfderiv_eq]
    rfl
  have hχ0 : χ 0 = φ 0 := congrArg φ (shrinkPlane_eq_self fun i => by simp; norm_num)
  obtain ⟨i', s', hs', j', t', ht', hi', hj', hlt', hu', hw'⟩ := hover
  have hG₀out : ∀ x, x ∉ U → ∀ u, G x u = G₀ x u := fun x hx u => by rw [hGout x hx]
  obtain ⟨k, F, hh, C⟩ := exists_isCrossingLift (hS := hS) (G := G) (r := r)
    (I := ![i', j']) (T := ![s', t']) hχ hr'.2.1
    (fun x hx hc => (hnoL x (hsqU hx) hc).trans hχ0.symm)
    (Fin.forall_fin_two.2 ⟨CurveDiagram.mem_innerDomain_of_notMem_marked hs'
        (hi' ▸ (hφ.2.2 0).2.1),
      CurveDiagram.mem_innerDomain_of_notMem_marked ht' (hj' ▸ (hφ.2.2 0).2.1)⟩)
    (Fin.forall_fin_two.2 ⟨hi'.trans hχ0.symm, hj'.trans hχ0.symm⟩)
    (Fin.forall_fin_two.2 ⟨by rw [hdχ]; exact hu', by rw [hdχ]; exact hw'⟩)
    hlt' hG hG0 hr0
    (fun i j s hs t ht e hne hsq => by
      have hU' : L.curve i s ∉ U := fun hxU => hsq (by
        rw [hnoL _ hxU ⟨i, j, s, hs, t, ht, rfl, e.symm, hne⟩, ← hχ0]
        exact mem_image_of_mem χ fun _ => by simp)
      simp only [fieldHeight, hG₀out _ hU', hG₀out _ (e ▸ hU' : L.curve j t ∉ U)]
      exact ⟨H₀'.crossing i j s hs t ht e hne, H₀'.crossing_gap i j s hs t ht e hne⟩)
    (fun i hi a' j hj b e hne => by
      have hm := hUm _ (L.isTransverse.end_mem_marked hi a')
      have hm' := hUm _ (L.isTransverse.end_mem_marked hj b)
      simp only [fieldHeight, hG₀out _ hm, hG₀out _ hm']
      exact H₀'.end_gap i hi a' j hj b e hne)
  obtain ⟨TA, iA, oA, nA, eA⟩ := exists_isotopicB_standardSmoothing hS hχ hG C.scale_pos
    C.scale_le (.inl rfl) C.isSquareMove (by
      rw [hr'.2.2.1]
      refine congrArg _ (congrArg (· ∩ _) (Set.ext fun z => ?_))
      simp only [smoothingShapeA, smoothingLine, mem_ofPred_eq, Skein.OtherBridge.acrossCoord,
        Skein.OtherBridge.alongCoord, one_mul, Canon.Skein.smoothingWidth]
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_inj (sq_nonneg _)
        (Canon.Skein.sq_add_bend_pos _).le, add_comm (z 1) (z 0)]
      constructor <;> intro e <;> linarith) hG0 HA'
  obtain ⟨TB, iB, oB, nB, eB⟩ := exists_isotopicB_standardSmoothing hS hχ hG C.scale_pos
    C.scale_le (.inr rfl) C.isSquareMove (by
      rw [hr'.2.2.2.1]
      refine congrArg _ (congrArg (· ∩ _) (Set.ext fun z => ?_))
      simp only [smoothingShapeB, smoothingLine, mem_ofPred_eq, Skein.OtherBridge.acrossCoord,
        Skein.OtherBridge.alongCoord, neg_one_mul, sub_neg_eq_add, Canon.Skein.smoothingWidth]
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_inj (sq_nonneg _)
        (Canon.Skein.sq_add_bend_pos _).le, ← sub_eq_add_neg,
        show (z 1 - z 0) ^ 2 = (z 0 - z 1) ^ 2 by ring]
      constructor <;> intro e <;> linarith) hG0 HB'
  have hdir : ∀ {X : Link S}, X.image \ W = L.image \ W → ∀ y ∉ χ '' modelSquare,
      X.directions y = L.directions y := fun hXi y hy =>
    CurveDiagram.directions_eq_of_image_sdiff_eq hWc hXi fun hm => hy (hWχ hm)
  have htriple := isSkeinTriple_of_standard hχ hr'.2.1 hG0 C (GA := G) (TA := TA) (TB := TB)
    (fun T hT y hy t => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · rw [oA y hy, hdir hsA y hy]
      · rw [oB y hy, hdir hsB y hy])
    (fun _ _ => rfl) nA nB (fun T hT => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      exacts [eA, eB])
  have FL : IsShiftHeight B L hh := ⟨C.isLiftHeight.toIsLinkHeight, fun i hi a' j hj b e hb => by
    rw [C.end_eq i hi, C.end_eq j hj]
    simp only [fieldHeight, hGout _ (hUm _ (L.isTransverse.end_mem_marked hi a')),
      hGout _ (hUm _ (L.isTransverse.end_mem_marked hj b))]
    exact F₀.isShiftHeight.end_order i hi a' j hj b e hb⟩
  exact ⟨_, _, _, r, C.isLiftHeight, HA', HB', TA, TB,
    ⟨FL, FA.isShiftHeight, FB.isShiftHeight⟩, htriple, iA, iB⟩

namespace HasLiftExchange

variable {R : Type*} [CommRing R] {v : Rˣ}

/-- **The classes of links obey the Kauffman relation.** -/
theorem liftValue_kauffman
    (hex : HasLiftExchange hS (_root_.Manifold.Orientation.ofOther S.orientation) v)
    {LA LB : Link S} (h : L.IsKauffmanTriple LA LB) :
    liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) v L =
      ((v ^ (2 : ℤ) : Rˣ) : R) •
          liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) v LA +
        ((v ^ (-2 : ℤ) : Rˣ) : R) •
          liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) v LB := by
  obtain ⟨B⟩ := exists_shiftBoxes hS
  obtain ⟨W, hWc, hWm, ⟨hsA, hsB⟩, hover⟩ := h.exists_sdiff_eq
  obtain ⟨htA, hNA⟩ := Link.endpointTwist_numEndPairs_eq_of_sdiff_eq hWc hWm hsA
    fun y hy => (hover y hy).1
  obtain ⟨htB, hNB⟩ := Link.endpointTwist_numEndPairs_eq_of_sdiff_eq hWc hWm hsB
    fun y hy => (hover y hy).2
  obtain ⟨hL, hA, hB, r, H, HA, HB, TA, TB, ⟨FL, FA, FB⟩, htriple, iA, iB⟩ :=
    exists_isSkeinTriple_liftTangle hS B h
  have eLA : liftExponent LA hA = liftExponent L hL := by
    simp only [liftExponent, htA, hNA, B.inversions_eq_empty FA, B.inversions_eq_empty FL,
      Finset.card_empty]
  have eLB : liftExponent LB hB = liftExponent L hL := by
    simp only [liftExponent, htB, hNB, B.inversions_eq_empty FB, B.inversions_eq_empty FL,
      Finset.card_empty]
  rw [hex.liftValue_eq_smul_mk H, hex.liftValue_eq_smul_mk HA, hex.liftValue_eq_smul_mk HB, eLA,
    eLB]
  show _ • _root_.Skein.MullerSkein.mk _ _ _ _ _ = _ • _ • _root_.Skein.MullerSkein.mk _ _ _ _ _ +
    _ • _ • _root_.Skein.MullerSkein.mk _ _ _ _ _
  rw [_root_.Skein.MullerSkein.mk_skein _ _ _ _ htriple,
    ← _root_.Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _ iA,
    ← _root_.Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _ iB, smul_add]
  congr 1 <;> rw [smul_smul, smul_smul, mul_comm]
  · rw [zpow_ofNat]
  · rw [zpow_neg, zpow_ofNat]

end HasLiftExchange

end Canon.MarkedSurface
