import Canon.Export.Waldhausen.PinchedCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushEdge
import Mathlib.Topology.Order.IsLUB

/-!
# Crossings and pinched product regions in the other part of the library

The crossings of this library restrict to those of the other one on the coordinates of absolute
value less than one, and these extend to those of this library along the increasing odd map of
the line onto `(-1, 1)`.  A pinched product region of small enough width gives a pinch and a
filling of the other part of the library with the same image.

## Main results

* `Export.SurfaceCrossing.toOther`, `Export.SurfaceCrossing.ofOther`
* `Export.SurfaceCrossing.ProductRegion.toOther`
* `Export.SurfaceCrossing.ProductRegion.isFilling_fill`,
  `Export.SurfaceCrossing.ProductRegion.image_fill`
-/

noncomputable section

open Set Function Topology Filter TopManifold

namespace Export

/-- The increasing odd map of the line onto the interval `(-1, 1)`. -/
def squeeze : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph

theorem squeeze_coe (x : ℝ) : (squeeze x : ℝ) = x / (1 + |x|) := by
  simp [squeeze, orderIsoIooNegOneOne]
  rfl

theorem squeeze_zero : squeeze 0 = ⟨0, by simp⟩ :=
  Subtype.ext (by rw [squeeze_coe]; simp)

theorem squeeze_neg (x : ℝ) : (squeeze (-x) : ℝ) = -squeeze x := by
  rw [squeeze_coe, squeeze_coe, abs_neg, neg_div]

/-- Squeezing the coordinates keeps the sides of the diagonals. -/
theorem sign_squeeze {l r : ℝ} (hl : l = 1 ∨ l = -1) (hr : r = 1 ∨ r = -1) (a b : ℝ) :
    SignType.sign (l * squeeze a + r * squeeze b) = SignType.sign (l * a + r * b) := by
  have hu : ∀ {s : ℝ}, (s = 1 ∨ s = -1) → ∀ x, s * (squeeze x : ℝ) = squeeze (s * x) := by
    rintro s (rfl | rfl) x <;> simp [squeeze_neg]
  rw [hu hl, hu hr]
  generalize l * a = x, r * b = y
  have hm : ∀ u v, (squeeze u : ℝ) < squeeze v ↔ u < v := fun u v =>
    (orderIsoIooNegOneOne ℝ).lt_iff_lt
  rcases lt_trichotomy x (-y) with h | h | h
  · have h' := (hm _ _).2 h
    rw [squeeze_neg] at h'
    rw [sign_neg (by linarith), sign_neg (by linarith)]
  · rw [h, squeeze_neg]; simp
  · have h' := (hm _ _).2 h
    rw [squeeze_neg] at h'
    rw [sign_pos (by linarith), sign_pos (by linarith)]

namespace SurfaceCrossing

variable {X : Type*} [TopologicalSpace X] {S T O : Set X}

/-- A crossing as one of the other part of the library: the coordinates are restricted to `(-1, 1)`. -/
def toOther (C : SurfaceCrossing S T O) : Canon.Crossing S T O where
  left q := C.left.toFun (q.1, q.2)
  right q := C.right.toFun (q.1, q.2)
  tube q := C.tube (q.1, q.2.1, q.2.2)
  isCompact_inter := C.isCompact_inter
  isOpenEmbedding_left := C.left.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  isOpenEmbedding_right := C.right.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  isOpenEmbedding_tube := C.isOpenEmbedding_tube.comp (IsOpenEmbedding.id.prodMap
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal))
  left_zero := C.left.zero
  right_zero := C.right.zero
  tube_zero := C.tube_zero
  range_left := range_subset_iff.2 fun _ => C.range_left (mem_range_self _)
  range_right := range_subset_iff.2 fun _ => C.range_right (mem_range_self _)
  left_tube p a b := C.left_tube p a b
  right_tube p a b := C.right_tube p a b

/-- A crossing of the other part of the library between surfaces as one of this library. -/
def ofOther (C : Canon.Crossing S T O) (hS : IsTopologicalManifold 2 (S ∩ O : Set X))
    (hS₀ : boundary 2 (S ∩ O : Set X) = ∅) (hT : IsTopologicalManifold 2 (T ∩ O : Set X))
    (hT₀ : boundary 2 (T ∩ O : Set X) = ∅) : SurfaceCrossing S T O where
  isSurface_left := hS
  boundary_left := hS₀
  isSurface_right := hT
  boundary_right := hT₀
  left :=
    { toFun := ⟨fun q => C.left (q.1, squeeze q.2),
        C.isOpenEmbedding_left.continuous.comp (by fun_prop)⟩
      isOpenEmbedding := C.isOpenEmbedding_left.comp
        (IsOpenEmbedding.id.prodMap squeeze.isOpenEmbedding)
      zero := fun x => by
        show C.left (x, squeeze 0) = x.1
        rw [squeeze_zero]; exact C.left_zero x }
  right :=
    { toFun := ⟨fun q => C.right (q.1, squeeze q.2),
        C.isOpenEmbedding_right.continuous.comp (by fun_prop)⟩
      isOpenEmbedding := C.isOpenEmbedding_right.comp
        (IsOpenEmbedding.id.prodMap squeeze.isOpenEmbedding)
      zero := fun x => by
        show C.right (x, squeeze 0) = x.1
        rw [squeeze_zero]; exact C.right_zero x }
  tube q := C.tube (q.1, squeeze q.2.1, squeeze q.2.2)
  isCompact_inter := C.isCompact_inter
  isOpenEmbedding_tube := C.isOpenEmbedding_tube.comp
    (IsOpenEmbedding.id.prodMap (squeeze.isOpenEmbedding.prodMap squeeze.isOpenEmbedding))
  tube_zero p := by rw [squeeze_zero]; exact C.tube_zero p
  range_left := range_subset_iff.2 fun _ => C.range_left (mem_range_self _)
  range_right := range_subset_iff.2 fun _ => C.range_right (mem_range_self _)
  left_tube p a b := by
    simp only [squeeze_zero]
    exact C.left_tube p (squeeze a) (squeeze b)
  right_tube p a b := by
    simp only [squeeze_zero]
    exact C.right_tube p (squeeze a) (squeeze b)

/-- A crossing transverse relative to the edge is adapted to it in the other part of the library. -/
theorem IsTransverseRelEdge.toOther {C : SurfaceCrossing S T O} {h : X → ℝ}
    (hC : C.IsTransverseRelEdge h) : C.toOther.IsEdgeAdapted h := by
  refine ⟨hC.nonneg, hC.isClopen_edge, fun p hp => ?_⟩
  obtain ⟨l, r, hl, hr, hs⟩ := hC.exists_signs p hp
  refine ⟨l, r, hl, hr, fun a b => ⟨?_, ?_⟩⟩
  · exact (sign_nonneg_iff.symm.trans (Iff.of_eq (congrArg (0 ≤ ·) (hs a b)))).trans
      sign_nonneg_iff
  · exact (sign_eq_zero_iff.symm.trans (Iff.of_eq (congrArg (· = 0) (hs a b)))).trans
      sign_eq_zero_iff

/-- A crossing adapted in the other part of the library is transverse relative to the edge. -/
theorem isTransverseRelEdge_ofOther {C : Canon.Crossing S T O} {h : X → ℝ}
    (hC : C.IsEdgeAdapted h) {hS hS₀ hT hT₀} :
    (ofOther C hS hS₀ hT hT₀).IsTransverseRelEdge h := by
  refine ⟨hC.nonneg, hC.isClopen_edge, fun p hp => ?_⟩
  obtain ⟨l, r, hl, hr, hs⟩ := hC.exists_signs p hp
  refine ⟨l, r, hl, hr, fun a b => ?_⟩
  obtain ⟨h₁, h₂⟩ := hs (squeeze a) (squeeze b)
  show SignType.sign (h (C.tube (p, squeeze a, squeeze b))) = _
  rw [← sign_squeeze hl hr a b]
  rcases lt_trichotomy (h (C.tube (p, squeeze a, squeeze b))) 0 with h' | h' | h'
  · rw [sign_neg h', sign_neg (not_le.1 fun hn => h'.not_ge (h₁.2 hn))]
  · rw [h', h₂.1 h']
  · rw [sign_pos h', sign_pos ((h₁.1 h'.le).lt_of_ne fun e => h'.ne' (h₂.2 e.symm))]

theorem crossLeft_injective (C : SurfaceCrossing S T O) {p p' b b'}
    (h : C.crossLeft p b = C.crossLeft p' b') : p = p' ∧ b = b' := by
  have := C.isOpenEmbedding_tube.injective (congrArg Subtype.val h)
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1, this.2.2⟩

theorem continuous_crossLeft (C : SurfaceCrossing S T O) :
    Continuous fun q : (S ∩ T ∩ O : Set X) × ℝ => C.crossLeft q.1 q.2 :=
  (C.isOpenEmbedding_tube.continuous.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).subtype_mk _

namespace ProductRegion

variable {C : SurfaceCrossing S T O} (P : C.ProductRegion)

/-- The map of a pinched product region is continuous. -/
theorem continuous_map : Continuous P.map :=
  continuous_subtype_val.comp P.isQuotientMap.continuous

theorem crossLeft_mem_base {p} (hp : p ∈ P.rim) : C.crossLeft p 0 ∈ P.base :=
  (P.mem_base_iff p hp 0 (by simpa using P.width_pos)).2 le_rfl

/-- The two sides of a point of the rim are inside the base and outside it, and over any other
point the band is wholly inside or wholly outside: so the rim is clopen. -/
theorem isClopen_rim [T2Space X] : IsClopen P.rim := by
  have hw := half_pos P.width_pos
  have hc := C.continuous_crossLeft
  have hfr : ∀ p b, C.crossLeft p b ∈ frontier P.base → p ∈ P.rim ∧ b = 0 := by
    intro p b h
    obtain ⟨p', hp', he⟩ := P.frontier_base h
    obtain ⟨rfl, rfl⟩ := C.crossLeft_injective he
    exact ⟨hp', rfl⟩
  have hcl : IsClosed P.base := P.isCompact_base.isClosed
  constructor
  · have : P.rim = (C.crossLeft · 0) ⁻¹' frontier P.base := by
      ext p
      refine ⟨fun hp => ⟨subset_closure (P.crossLeft_mem_base hp), fun h => ?_⟩,
        fun h => (hfr p 0 h).1⟩
      have hev : ∀ᶠ b in 𝓝[<] (0 : ℝ), C.crossLeft p b ∈ P.base :=
        nhdsWithin_le_nhds (((hc.comp (Continuous.prodMk_right p)).tendsto 0).eventually
          (mem_interior_iff_mem_nhds.1 h))
      obtain ⟨b, hb, hb0⟩ := (hev.and (Ioo_mem_nhdsLT (neg_lt_zero.2 P.width_pos))).exists
      exact hb0.2.not_ge ((P.mem_base_iff p hp b (by
        rw [abs_of_neg hb0.2]; linarith [hb0.1])).1 hb)
    rw [this]
    exact isClosed_frontier.preimage (hc.comp (Continuous.prodMk_left 0))
  · have : P.rim = {p | C.crossLeft p (P.width / 2) ∈ interior P.base} ∩
        {p | C.crossLeft p (-(P.width / 2)) ∉ P.base} := by
      ext p
      refine ⟨fun hp => ⟨?_, fun h => ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
      · by_contra h
        exact hw.ne' (hfr p _ ⟨subset_closure ((P.mem_base_iff p hp _ (by
          rw [abs_of_pos hw]; linarith [P.width_pos])).2 hw.le), h⟩).2
      · linarith [(P.mem_base_iff p hp _ (by
          rw [abs_neg, abs_of_pos hw]; linarith [P.width_pos])).1 h]
      · by_contra hp
        have hg : IsClopen (C.crossLeft p ⁻¹' P.base) := by
          rw [isClopen_iff_frontier_eq_empty, eq_empty_iff_forall_notMem]
          exact fun b hb => hp (hfr p b ((hc.comp (Continuous.prodMk_right p)
            ).frontier_preimage_subset _ hb)).1
        exact h₂ (hg.eq_univ ⟨_, interior_subset (s := P.base) h₁⟩ ▸ mem_univ _ :
          -(P.width / 2) ∈ C.crossLeft p ⁻¹' P.base)
    rw [this]
    exact (isOpen_interior.preimage (hc.comp (Continuous.prodMk_left _))).inter
      (hcl.isOpen_compl.preimage (hc.comp (Continuous.prodMk_left _)))

/-- The rim is compact. -/
theorem isCompact_rim [T2Space X] : IsCompact P.rim := by
  have : CompactSpace (S ∩ T ∩ O : Set X) := isCompact_iff_compactSpace.1 C.isCompact_inter
  exact P.isClopen_rim.isClosed.isCompact

/-- In a band narrow enough the negative half of the band of `T` misses the top. -/
theorem exists_narrow [T2Space X] : ∃ w, 0 < w ∧ w ≤ P.width ∧ w ≤ 1 / 2 ∧
    ∀ p ∈ P.rim, ∀ b : ℝ, |b| < w → b < 0 → ∀ y, (C.crossRight p b : X) ≠ P.map (y, 1) := by
  have : CompactSpace P.base := isCompact_iff_compactSpace.1 P.isCompact_base
  set A : Set P.base := {y | ∀ p ∈ P.rim, ∀ b : ℝ, |b| < P.width → C.crossLeft p b ≠ y.1}
  have hA : IsClosed A := by
    have hband : IsOpen ((fun q : (S ∩ T ∩ O : Set X) × ℝ => C.crossLeft q.1 q.2) ''
        (P.rim ×ˢ {b | |b| < P.width})) := by
      refine isOpen_induced_iff.2 ⟨C.tube '' {q | q.1 ∈ P.rim ∧ |q.2.2| < P.width},
        C.isOpenEmbedding_tube.isOpenMap _ ((P.isClopen_rim.isOpen.preimage continuous_fst).inter
          (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const)), ?_⟩
      ext y
      constructor
      · rintro ⟨⟨p, a, b⟩, ⟨hp, hb⟩, he⟩
        refine ⟨(p, b), ⟨hp, hb⟩, Subtype.ext ?_⟩
        obtain ⟨h, hl⟩ := C.left_tube p a b
        have hy : C.left.toFun (y, 0) = C.left.toFun (⟨C.tube (p, 0, b), h⟩, a) :=
          (C.left.zero y).trans (hl ▸ he.symm)
        exact congrArg (fun q => (q.1 : X)) (C.left.isOpenEmbedding.injective hy).symm
      · rintro ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩
        exact ⟨(p, 0, b), ⟨hp, hb⟩, rfl⟩
    convert hband.isClosed_compl.preimage (continuous_subtype_val (p := (· ∈ P.base))) using 1
    ext y
    exact ⟨fun h ⟨q, hq, e⟩ => h q.1 hq.1 q.2 hq.2 e,
      fun h p hp b hb e => h ⟨(p, b), ⟨hp, hb⟩, e⟩⟩
  have hK : IsClosed ((fun y => P.map (y, 1)) '' A) :=
    (hA.isCompact.image (P.continuous_map.comp (Continuous.prodMk_left 1))).isClosed
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma P.isCompact_rim
    (isCompact_singleton (x := (0 : ℝ)))
    (hK.isOpen_compl.preimage (C.isOpenEmbedding_tube.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)) :
      Continuous fun q : (S ∩ T ∩ O : Set X) × ℝ => C.tube (q.1, q.2, 0)))
    (by
      rintro ⟨p, a⟩ ⟨hp, rfl⟩ ⟨y, hy, he⟩
      have he' : P.map (y, 1) = P.map (⟨_, P.crossLeft_mem_base hp⟩, 0) := by
        rw [P.map_zero]; exact he
      exact hy p hp 0 (by simpa using P.width_pos)
        (congrArg Subtype.val ((P.map_eq_map_iff _ _ _ _).1 he').1).symm)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  refine ⟨min ε (min P.width (1 / 2)), lt_min hε (lt_min P.width_pos (by norm_num)),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    fun p hp b hb hb0 y he => ?_⟩
  by_cases hy : y ∈ A
  · refine huv (show (p, b) ∈ u ×ˢ v from ⟨hu hp, hball ?_⟩) ⟨y, hy, he.symm⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hb.trans_le (min_le_left _ _)
  · simp only [A, mem_ofPred_eq, not_forall, not_not] at hy
    obtain ⟨p', hp', b', hb', e⟩ := hy
    have hm : C.crossLeft p' b' ∈ P.base := e ▸ y.2
    have h1 := P.map_crossLeft p' hp' b' hb' hm
    rw [show (⟨C.crossLeft p' b', hm⟩ : P.base) = y from Subtype.ext e, ← he] at h1
    have h2 := C.isOpenEmbedding_tube.injective h1
    simp only [Prod.mk.injEq] at h2
    linarith [(P.mem_base_iff p' hp' b' hb').1 hm, h2.2.1]

variable [T2Space X]

/-- The width of the band of the pinch of the other part of the library. -/
def narrowWidth : ℝ := P.exists_narrow.choose

theorem narrowWidth_pos : 0 < P.narrowWidth := P.exists_narrow.choose_spec.1

theorem narrowWidth_le : P.narrowWidth ≤ P.width := P.exists_narrow.choose_spec.2.1

/-- A rim in the other part of the library. -/
def toRim : C.toOther.Rim where
  rim := P.rim
  isClopen_rim := P.isClopen_rim
  width := P.narrowWidth
  width_pos := P.narrowWidth_pos
  width_le := P.exists_narrow.choose_spec.2.2.1

variable [Nonempty (T ∩ O : Set X)]

open scoped Classical in
/-- The pairing of the base and of the band round the rim with `T`. -/
def pair (y : (S ∩ O : Set X)) : (T ∩ O : Set X) :=
  if h : y ∈ P.base then ⟨P.map (⟨y, h⟩, 1), P.map_one _⟩
  else if h' : ∃ q : (S ∩ T ∩ O : Set X) × ℝ, C.crossLeft q.1 q.2 = y then
    C.crossRight h'.choose.1 h'.choose.2
  else Classical.arbitrary _

omit [T2Space X] in
theorem pair_of_mem {y} (h : y ∈ P.base) : (P.pair y : X) = P.map (⟨y, h⟩, 1) := by
  rw [pair, dif_pos h]

theorem pair_crossLeft {p} (hp : p ∈ P.rim) {b : ℝ} (hb : |b| < P.narrowWidth) :
    P.pair (C.crossLeft p b) = C.crossRight p b := by
  by_cases h : C.crossLeft p b ∈ P.base
  · exact Subtype.ext ((P.pair_of_mem h).trans
      (P.map_crossLeft p hp b (hb.trans_le P.narrowWidth_le) h))
  · have h' : ∃ q : (S ∩ T ∩ O : Set X) × ℝ, C.crossLeft q.1 q.2 = C.crossLeft p b :=
      ⟨(p, b), rfl⟩
    obtain ⟨e₁, e₂⟩ := C.crossLeft_injective h'.choose_spec
    rw [pair, dif_neg h, dif_pos h', e₁, e₂]

theorem continuousOn_pair : ContinuousOn P.pair (P.base ∪ P.toRim.band) := by
  refine continuousOn_of_forall_continuousAt fun y hy => ?_
  by_cases hband : y ∈ P.toRim.band
  · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hband
    rw [← C.toOther.isOpenEmbedding_crossLeft.continuousAt_iff]
    refine ContinuousAt.congr C.toOther.continuous_crossRight.continuousAt ?_
    filter_upwards [(P.isClopen_rim.isOpen.prod
      (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
        (show (p, b) ∈ P.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < P.narrowWidth} from ⟨hp, hb⟩)]
      with q hq
    exact (P.pair_crossLeft hq.1 hq.2).symm
  · have hyb : y ∈ P.base := hy.resolve_right hband
    have hint : P.base ∈ 𝓝 y := by
      refine mem_interior_iff_mem_nhds.1 (by_contra fun h => hband ?_)
      obtain ⟨p, hp, rfl⟩ := P.frontier_base ⟨subset_closure hyb, h⟩
      exact ⟨(p, ⟨0, by simp⟩), ⟨hp, show |(0 : ℝ)| < P.narrowWidth by
        simpa using P.narrowWidth_pos⟩, rfl⟩
    refine ContinuousOn.continuousAt (s := P.base) ?_ hint
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_induced_rng.2 ((P.continuous_map.comp (Continuous.prodMk_left 1)).congr
      fun z => ?_)
    exact (P.pair_of_mem z.2).symm

theorem injOn_pair : InjOn P.pair (P.base ∪ P.toRim.band) := by
  have hneg : ∀ y ∈ P.toRim.band, y ∉ P.base →
      ∃ p ∈ P.rim, ∃ b : ℝ, |b| < P.narrowWidth ∧ b < 0 ∧ C.crossLeft p b = y := by
    rintro _ ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ hn
    exact ⟨p, hp, b, hb, not_le.1 fun h0 => hn
      ((P.mem_base_iff p hp b (hb.trans_le P.narrowWidth_le)).2 h0), rfl⟩
  have key : ∀ y y', P.pair y = P.pair y' → y ∈ P.base → y' ∈ P.toRim.band → y' ∈ P.base := by
    intro y y' e hy hy'
    by_contra hn
    obtain ⟨p, hp, b, hb, hb0, rfl⟩ := hneg y' hy' hn
    rw [P.pair_crossLeft hp hb] at e
    exact P.exists_narrow.choose_spec.2.2.2 p hp b hb hb0 ⟨y, hy⟩
      ((congrArg Subtype.val e).symm.trans (P.pair_of_mem hy))
  intro y hy y' hy' e
  by_cases h : y ∈ P.base
  · have h' : y' ∈ P.base := hy'.elim id fun hb => key y y' e h hb
    have e' := congrArg Subtype.val e
    rw [P.pair_of_mem h, P.pair_of_mem h'] at e'
    exact congrArg Subtype.val ((P.map_eq_map_iff _ _ _ _).1 e').1
  · by_cases h' : y' ∈ P.base
    · exact absurd (key y' y e.symm h' (hy.resolve_left h)) h
    · obtain ⟨p, hp, b, hb, -, rfl⟩ := hneg y (hy.resolve_left h) h
      obtain ⟨p', hp', b', hb', -, rfl⟩ := hneg y' (hy'.resolve_left h') h'
      rw [P.pair_crossLeft hp hb, P.pair_crossLeft hp' hb'] at e
      have := C.isOpenEmbedding_tube.injective (congrArg Subtype.val e)
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2.1]

/-- A pinched product region as a pinch of the other part of the library. -/
def toOther : C.toOther.Pinch where
  toRim := P.toRim
  part := P.base
  isCompact_part := P.isCompact_base
  pair := P.pair
  continuousOn_pair := P.continuousOn_pair
  injOn_pair := P.injOn_pair
  pair_crossLeft _ hp _ hb := P.pair_crossLeft hp hb
  mem_part_iff p hp b hb := P.mem_base_iff p hp b (lt_of_lt_of_le hb P.narrowWidth_le)
  frontier_part y hy := by
    obtain ⟨p, hp, rfl⟩ := P.frontier_base hy
    exact ⟨(p, ⟨0, by simp⟩), ⟨hp, rfl⟩, rfl⟩
  pair_mem y hy y' hy' e := by
    rw [P.pair_of_mem hy, ← P.map_zero ⟨y', hy'⟩] at e
    obtain ⟨-, h | ⟨p, hp, h⟩⟩ := (P.map_eq_map_iff _ _ _ _).1 e
    · exact absurd h one_ne_zero
    · exact ⟨(p, ⟨0, by simp⟩), ⟨hp, rfl⟩, h⟩

/-- The depth of a base point is zero exactly on the rim. -/
theorem depth_eq_zero_iff (y : P.base) :
    P.toOther.depth y.1 = 0 ↔ ∃ p ∈ P.rim, C.crossLeft p 0 = y.1 := by
  refine ⟨fun h => ?_, fun ⟨p, hp, e⟩ => ?_⟩
  · obtain ⟨p, hp, e⟩ := P.toOther.eq_of_depth_eq_zero h
    exact ⟨p, hp, e.symm⟩
  · rw [← e, show C.crossLeft p 0 = C.toOther.crossLeft (p, ⟨0, by simp⟩) from rfl,
      P.toOther.depth_crossLeft hp (by simpa using P.toOther.width_pos)]
    have := P.toOther.width_pos
    rw [min_eq_right (by simp; linarith), max_eq_right (by simp; linarith)]

theorem depth_pos {y : P.base} (h : ¬ ∃ p ∈ P.rim, C.crossLeft p 0 = y.1) :
    0 < P.toOther.depth y.1 :=
  ((P.toOther.depth_nonneg_iff _).2 y.2).lt_of_ne fun e =>
    h ((P.depth_eq_zero_iff y).1 e.symm)

/-- The proportion of a height in the interval over a point. -/
def fraction (y : (S ∩ O : Set X)) (t : ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one (t / P.toOther.depth y)

open scoped Classical in
/-- The filling of the pinch of the other part of the library. -/
def fill (q : (S ∩ O : Set X) × ℝ) : X :=
  if h : q.1 ∈ P.base then P.map (⟨q.1, h⟩, P.fraction q.1 q.2) else q.1

theorem mem_base_of_mem_region {q} (hq : q ∈ P.toOther.region) : q.1 ∈ P.base :=
  (P.toOther.depth_nonneg_iff _).1 (hq.1.trans hq.2)

theorem fill_eq {q} (h : q.1 ∈ P.base) : P.fill q = P.map (⟨q.1, h⟩, P.fraction q.1 q.2) := by
  rw [fill, dif_pos h]

theorem map_eq_zero {y : P.base} (h : P.toOther.depth y.1 = 0) (t : unitInterval) :
    P.map (y, t) = y :=
  ((P.map_eq_map_iff _ _ _ _).2 ⟨rfl, .inr ((P.depth_eq_zero_iff y).1 h)⟩).trans (P.map_zero y)

/-- The filling fills the whole region. -/
theorem image_fill : P.fill '' P.toOther.region = range P.map := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    rw [P.fill_eq (P.mem_base_of_mem_region hq)]
    exact mem_range_self _
  · rintro _ ⟨⟨y, s⟩, rfl⟩
    have hd := (P.toOther.depth_nonneg_iff y.1).2 y.2
    refine ⟨(y.1, s * P.toOther.depth y.1),
      ⟨mul_nonneg s.2.1 hd, mul_le_of_le_one_left hd s.2.2⟩, ?_⟩
    rw [P.fill_eq y.2]
    rcases hd.eq_or_lt with h | h
    · rw [P.map_eq_zero h.symm, P.map_eq_zero h.symm]
    · rw [fraction, mul_div_assoc, div_self h.ne', mul_one, projIcc_val]

theorem continuousOn_fill : ContinuousOn P.fill P.toOther.region := by
  have hd : Continuous fun q : (S ∩ O : Set X) × ℝ => P.toOther.depth q.1 :=
    P.toOther.continuous_depth.comp continuous_fst
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro q
  set b : P.toOther.region → P.base := fun q => ⟨q.1.1, P.mem_base_of_mem_region q.2⟩
  have hb : Continuous b := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have he : P.toOther.region.domRestrict P.fill =
      fun q => P.map (b q, P.fraction q.1.1 q.1.2) :=
    funext fun q => P.fill_eq (P.mem_base_of_mem_region q.2)
  rw [he]
  rcases ((P.toOther.depth_nonneg_iff _).2 (b q).2).eq_or_lt with h | h
  · intro V hV
    simp only [P.map_eq_zero h.symm] at hV
    obtain ⟨W, hWV, hW, hyW⟩ := mem_nhds_iff.1 hV
    obtain ⟨u, v, hu, -, hyu, hIv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := b q)) (isCompact_univ (X := unitInterval))
      (hW.preimage P.continuous_map) (by
        rintro ⟨y, t⟩ ⟨rfl, -⟩
        show P.map _ ∈ W
        rwa [P.map_eq_zero h.symm])
    rw [Filter.mem_map]
    filter_upwards [(hu.preimage hb).mem_nhds (hyu rfl)] with z hz
    exact hWV (huv (show (b z, _) ∈ u ×ˢ v from ⟨hz, hIv trivial⟩))
  · refine P.continuous_map.continuousAt.comp (hb.continuousAt.prodMk ?_)
    exact continuous_projIcc.continuousAt.comp (ContinuousAt.div
      (by fun_prop) (hd.comp continuous_subtype_val).continuousAt h.ne')

/-- The region is filled in the sense of the other part of the library. -/
theorem isFilling_fill : P.toOther.IsFilling P.fill where
  continuousOn := P.continuousOn_fill
  injOn := by
    intro q hq q' hq' e
    rw [P.fill_eq (P.mem_base_of_mem_region hq), P.fill_eq (P.mem_base_of_mem_region hq')] at e
    obtain ⟨hy, ht⟩ := (P.map_eq_map_iff _ _ _ _).1 e
    have hy' : q.1 = q'.1 := congrArg Subtype.val hy
    have hqb := P.mem_base_of_mem_region hq
    obtain ⟨h0, h1⟩ : 0 ≤ q.2 ∧ q.2 ≤ P.toOther.depth q.1 := hq
    obtain ⟨h0', h1'⟩ : 0 ≤ q'.2 ∧ q'.2 ≤ P.toOther.depth q'.1 := hq'
    rw [← hy'] at h1'
    refine Prod.ext hy' ?_
    rcases (h0.trans h1).eq_or_lt with h | h
    · linarith
    · rcases ht with ht | ht
      · have hm : ∀ t, 0 ≤ t → t ≤ P.toOther.depth q.1 →
            ((P.fraction q.1 t : unitInterval) : ℝ) = t / P.toOther.depth q.1 := fun t a c => by
          rw [fraction, projIcc_of_mem _ ⟨div_nonneg a h.le, (div_le_one h).2 c⟩]
        rw [← hy'] at ht
        have ht' := congrArg Subtype.val ht
        rw [hm _ h0 h1, hm _ h0' h1'] at ht'
        exact (div_left_inj' h.ne').1 ht'
      · exact absurd ((P.depth_eq_zero_iff ⟨q.1, hqb⟩).2 ht) h.ne'
  mapsTo q hq := by
    rw [P.fill_eq (P.mem_base_of_mem_region hq)]
    exact P.range_map (mem_range_self _)
  apply_zero y hy := by
    rw [P.fill_eq (q := (y, 0)) hy, fraction, zero_div, projIcc_left]
    exact P.map_zero ⟨y, hy⟩
  apply_depth y hy := by
    rw [P.fill_eq (q := (y, _)) hy]
    refine Eq.trans ?_ (P.pair_of_mem hy).symm
    rcases ((P.toOther.depth_nonneg_iff _).2 hy).eq_or_lt with h | h
    · rw [P.map_eq_zero (y := ⟨y, hy⟩) h.symm, P.map_eq_zero (y := ⟨y, hy⟩) h.symm]
    · rw [fraction, div_self h.ne', projIcc_right]
      rfl
  left_mem y hy hd := by
    rw [P.image_fill]
    filter_upwards [P.left_mem ⟨y, hy⟩ fun p hp e =>
      hd.ne' ((P.depth_eq_zero_iff ⟨y, hy⟩).2 ⟨p, hp, e⟩),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht ht'
    show C.left.toFun (y, (Canon.halfClamp t : ℝ)) ∈ _
    rwa [Canon.halfClamp_of_abs_le (abs_le.2 ⟨by linarith [ht'.1], ht'.2.le⟩)]
  right_mem y hy hd := by
    rw [P.image_fill]
    filter_upwards [P.right_mem ⟨y, hy⟩ fun p hp e =>
      hd.ne' ((P.depth_eq_zero_iff ⟨y, hy⟩).2 ⟨p, hp, e⟩),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht ht'
    show C.right.toFun (P.pair y, (Canon.halfClamp t : ℝ)) ∈ _
    rw [Canon.halfClamp_of_abs_le (abs_le.2 ⟨by linarith [ht'.1], ht'.2.le⟩),
      show P.pair y = ⟨P.map (⟨y, hy⟩, 1), P.map_one _⟩ from Subtype.ext (P.pair_of_mem hy)]
    exact ht

end ProductRegion

end SurfaceCrossing

end Export

end
