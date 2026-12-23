/-
The degree map of the gadget of the pants centre, and its properness.
-/
import Canon.Lemmas.CassonGordon.Gadget.PantsDegree.Vectors

/-!
# The degree map

The coordinates on the centre and on the legs agree where these meet in the gadget, so they give a
map of the gadget to the projective plane.  A compact set without the four punctures has compact
preimage: a point of it has bounded fibre, and near an end of the base a fibre away from zero.

## Main definitions and results

* `CassonGordon.PantsDegree.Degrees.map`, `map_centre`, `map_leg`, `continuous_map`.
* `CassonGordon.PantsDegree.Degrees.isCompact_preimage_map`.
-/

open Set Function Topology Filter Complex Kirby
open Knot.CassonGordon.SquareSurface (pairEquiv)
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace CassonGordon.PantsDegree

namespace Degrees

variable {n : ℕ} [NeZero n] {a b : ℤ} {A : ∀ i, PantsArm n a b (PantsCentre.endOf i)}
  (P : Degrees A) {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction (rootsOfUnity n ℂ) W]
  (Φ : Gadget (PantsCentre.centre A) W)

open Classical in
/-- **The map** of the gadget to the projective plane. -/
def map (p : W) : ProjectivePlane :=
  if h : ∃ x, Φ.centre x = p then proj (P.centreVec h.choose)
  else if h' : ∃ (i : Fin 3) (g : rootsOfUnity n ℂ) (v : (A i).leg.Plane),
      Φ.leg i (inducedClass (A i).leg.char g v) = p then
    proj (P.legVec h'.choose (h'.choose_spec.choose_spec.choose : EuclideanSpace ℝ (Fin 4)))
  else proj ![0, 0, 1]

/-- The value on the centre. -/
theorem map_centre (x : PantsCentre n a b) : P.map Φ (Φ.centre x) = proj (P.centreVec x) := by
  have h : ∃ x', Φ.centre x' = Φ.centre x := ⟨x, rfl⟩
  rw [map, dif_pos h, Φ.isOpenEmbedding_centre.injective h.choose_spec]

/-- The value on a leg. -/
theorem map_leg (i : Fin 3) (g : rootsOfUnity n ℂ) (v : (A i).leg.Plane) :
    P.map Φ (Φ.leg i (inducedClass (A i).leg.char g v)) =
      proj (P.legVec i (v : EuclideanSpace ℝ (Fin 4))) := by
  set p := Φ.leg i (inducedClass (A i).leg.char g v) with hp
  by_cases h : ∃ x, Φ.centre x = p
  · obtain ⟨x, hx⟩ := h
    obtain ⟨hv, rfl⟩ := (Φ.leg_eq_centre_iff i g v x).1 hx.symm
    rw [← hx, map_centre, ← P.proj_centreVec_map i hv]
    refine congrArg proj (funext fun k => ?_)
    simp only [PantsCentre.centre, centreVec, PantsCentre.x_smul, PantsCentre.fibre_smul]
  · have h' : ∃ (j : Fin 3) (g' : rootsOfUnity n ℂ) (w : (A j).leg.Plane),
        Φ.leg j (inducedClass (A j).leg.char g' w) = p := ⟨i, g, v, rfl⟩
    rw [map, dif_neg h, dif_pos h']
    have key : ∀ (j : Fin 3) (g' : rootsOfUnity n ℂ) (w : (A j).leg.Plane),
        Φ.leg j (inducedClass (A j).leg.char g' w) = p →
        proj (P.legVec j (w : EuclideanSpace ℝ (Fin 4))) =
          proj (P.legVec i (v : EuclideanSpace ℝ (Fin 4))) := by
      intro j g' w e
      obtain rfl : i = j := by
        by_contra hne
        exact disjoint_left.1 (Φ.disjoint_leg i j hne) ⟨_, hp.symm⟩ ⟨_, e⟩
      obtain ⟨k, -, hk⟩ := inducedClass_eq_iff.1 ((Φ.isOpenEmbedding_leg i).injective e)
      rw [← hk, Leg.coe_smul, P.legVec_rot]
    exact key _ _ _ h'.choose_spec.choose_spec.choose_spec

/-- Every point is of the centre or of a leg. -/
theorem exists_rep (p : W) : (∃ x, Φ.centre x = p) ∨ ∃ (i : Fin 3) (g : rootsOfUnity n ℂ)
    (v : (A i).leg.Plane), Φ.leg i (inducedClass (A i).leg.char g v) = p := by
  rcases Φ.exists_eq p with h | ⟨i, q, rfl⟩
  · exact Or.inl h
  · obtain ⟨g, v, rfl⟩ := exists_inducedClass_eq q
    exact Or.inr ⟨i, g, v, rfl⟩

/-- The map is continuous. -/
theorem continuous_map : Continuous (P.map Φ) := by
  have key : ∀ {Y : Type} [TopologicalSpace Y] (j : Y → W), IsOpenMap j →
      Continuous (fun y => P.map Φ (j y)) → ∀ y, ContinuousAt (P.map Φ) (j y) :=
    fun j hj hc y s hs => mem_map.2 (mem_of_superset
      (hj.image_mem_nhds (hc.continuousAt hs)) (image_subset_iff.2 fun _ h => h))
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases exists_rep Φ p with ⟨x, rfl⟩ | ⟨i, g, v, rfl⟩
  · refine key _ Φ.isOpenEmbedding_centre.isOpenMap ?_ x
    refine (continuous_iff_continuousAt.2 fun y => ?_).congr fun y => (P.map_centre Φ y).symm
    exact (continuousAt_proj (P.centreVec_ne_zero y)).comp' P.continuous_centreVec.continuousAt
  · refine key (fun w => Φ.leg i (inducedClass (A i).leg.char g w))
      (Φ.isLocalDiffeomorph_leg i g).isOpenMap ?_ v
    refine (continuous_iff_continuousAt.2 fun w => ?_).congr fun w => (P.map_leg Φ i g w).symm
    exact ContinuousAt.comp' (g := proj) (continuousAt_proj (P.legVec_ne_zero i w))
      (f := fun w : (A i).leg.Plane => P.legVec i (w : EuclideanSpace ℝ (Fin 4)))
      ((P.continuous_legVec i).comp continuous_subtype_val).continuousAt

omit [NeZero n] in
/-- A box of the centre away from the ends is compact. -/
theorem isCompact_centreBox (hn : n ≠ 0) {δ R : ℝ} (hδ : 0 < δ) :
    IsCompact {p : PantsCentre n a b |
      (δ ≤ ‖p.x‖ ∧ δ ≤ ‖p.x - 1‖ ∧ ‖p.x‖ ≤ δ⁻¹) ∧ ‖p.fibre‖ ≤ R} := by
  let Z : Set ℂ := {x | δ ≤ ‖x‖ ∧ δ ≤ ‖x - 1‖} ∩ Metric.closedBall 0 δ⁻¹
  have hZ : IsCompact Z := (isCompact_closedBall _ _).of_isClosed_subset
    (((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_const
      (continuous_id.sub continuous_const).norm)).inter Metric.isClosed_closedBall)
    inter_subset_right
  have hZ0 : ∀ x ∈ Z, x ≠ 0 ∧ x ≠ 1 := fun x hx =>
    ⟨fun h => by simpa [h, hδ.not_ge] using hx.1.1, fun h => by simpa [h, hδ.not_ge] using hx.1.2⟩
  have hf : ContinuousOn (pantsFunction a b) Z := fun x hx =>
    ((continuousAt_id.zpow₀ a (.inl (hZ0 x hx).1)).mul
      ((continuousAt_id.sub continuousAt_const).zpow₀ b
        (.inl (sub_ne_zero.2 (hZ0 x hx).2)))).continuousWithinAt
  obtain ⟨C, hC⟩ := hZ.exists_bound_of_continuousOn hf
  let B : Set (EuclideanSpace ℝ (Fin 4) × ℂ) :=
    (pairEquiv '' (Z ×ˢ Metric.closedBall 0 R)) ×ˢ Metric.closedBall (0 : ℂ) (max 1 C)
  have hB : IsCompact B :=
    ((hZ.prod (isCompact_closedBall _ _)).image pairEquiv.continuous).prod
      (isCompact_closedBall _ _)
  have hz : ∀ q ∈ B, (pairEquiv.symm q.1).1 ∈ Z ∧ ‖(pairEquiv.symm q.1).2‖ ≤ R := by
    rintro ⟨_, y⟩ ⟨⟨z, hz, rfl⟩, -⟩
    rw [pairEquiv.symm_apply_apply]
    exact ⟨hz.1, mem_closedBall_zero_iff.1 hz.2⟩
  have hq : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 4) × ℂ =>
      q.2 ^ n - pantsFunction a b (pairEquiv.symm q.1).1) B :=
    (continuous_snd.pow n).continuousOn.sub (hf.comp
      (continuous_fst.comp (pairEquiv.symm.continuous.comp continuous_fst)).continuousOn
      fun q hq => (hz q hq).1)
  refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  convert hB.of_isClosed_subset (hq.preimage_isClosed_of_isClosed hB.isClosed
    (isClosed_singleton (x := (0 : ℂ)))) inter_subset_left using 1
  ext q
  constructor
  · rintro ⟨p, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
    refine ⟨⟨⟨(PantsCentre.x p, PantsCentre.fibre p), ⟨⟨⟨h1, h2⟩, mem_closedBall_zero_iff.2 h3⟩,
      mem_closedBall_zero_iff.2 h4⟩, pairEquiv.apply_symm_apply (PantsCentre.proj p)⟩,
      mem_closedBall_zero_iff.2 ?_⟩, sub_eq_zero.2 (PantsCentre.root_pow p)⟩
    show ‖PantsCentre.root p‖ ≤ max 1 C
    rcases le_or_gt ‖PantsCentre.root p‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · refine ((le_self_pow₀ h.le hn).trans ?_).trans (le_max_right _ _)
      rw [← norm_pow, PantsCentre.root_pow p]
      exact hC _ ⟨⟨h1, h2⟩, mem_closedBall_zero_iff.2 h3⟩
  · rintro ⟨hqB, hq0⟩
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz q hqB
    refine ⟨⟨q, (hZ0 _ (hz q hqB).1).1, (hZ0 _ (hz q hqB).1).2, sub_eq_zero.1 hq0⟩,
      ⟨⟨h1, h2, mem_closedBall_zero_iff.1 h3⟩, h4⟩, rfl⟩

omit [NeZero n] in
/-- A box of a leg away from the fibre zero is compact. -/
theorem isCompact_legBox (i : Fin 3) {c δ R : ℝ} (hδ : 0 < δ) :
    IsCompact {v : (A i).leg.Plane | ‖Leg.fst (v : EuclideanSpace ℝ (Fin 4))‖ ≤ c ∧
      δ ≤ ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ ∧
      ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ ≤ R} := by
  refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  have hS : IsCompact (pairEquiv '' (Metric.closedBall (0 : ℂ) c ×ˢ
      (Metric.closedBall (0 : ℂ) R ∩ {z | δ ≤ ‖z‖}))) :=
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm))).image pairEquiv.continuous
  convert hS using 1
  ext v
  constructor
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨(Leg.fst (w : EuclideanSpace ℝ (Fin 4)), Leg.snd (w : EuclideanSpace ℝ (Fin 4))),
      ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h3, h2⟩, Leg.pairEquiv_fst_snd _⟩
  · rintro ⟨z, ⟨h1, h3, h2⟩, rfl⟩
    refine ⟨⟨pairEquiv z, Or.inl fun e => ?_⟩, ⟨?_, ?_, ?_⟩, rfl⟩
    · have h0 : z = 0 := pairEquiv.map_eq_zero_iff.1 e
      rw [h0] at h2
      simp at h2
      linarith
    · simpa using h1
    · simpa using h2
    · simpa using h3

/-- **Compact sets without punctures have compact preimages.** -/
theorem isCompact_preimage_map {K : Set ProjectivePlane} (hK : IsCompact K)
    (hKV : K ⊆ puncturedPlane) : IsCompact (P.map Φ ⁻¹' K) := by
  have hKc : IsClosed K := hK.isClosed
  have hout : ∀ {q}, q ∈ punctures → q ∉ K := fun {q} hq hqK => hKV hqK hq
  obtain ⟨R₀, hR₀, hbd⟩ := exists_bound_of_isCompact hK (hout (by simp [punctures]))
  -- near the origin of an end the image leaves the set
  have hend : ∀ e : PantsEnd, ∃ δ > 0, ∀ c s : ℂ, ‖c‖ < δ → ‖s‖ < δ →
      proj (P.endVec e c s) ∉ K := by
    intro e
    have h0 : proj (P.endVec e 0 0) ∉ K := hout (by
      cases e <;> simp [punctures, endVec, P.basePow_pos.ne'])
    have hcont : ContinuousAt (fun q : ℂ × ℂ => proj (P.endVec e q.1 q.2)) (0, 0) :=
      ContinuousAt.comp' (g := proj) (continuousAt_proj (P.endVec_ne_zero e 0 0))
        (P.continuousAt_endVec e (q := (0, 0)) (by simp))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
      (hcont.eventually (hKc.isOpen_compl.mem_nhds h0))
    refine ⟨δ, hδ, fun c s hc hs => h (y := (c, s)) ?_⟩
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt hc hs
  choose δ₀ hδ₀ hδK using hend
  set δ := min (min (δ₀ .zero) (δ₀ .one)) (min (δ₀ .infty) (1 / 16)) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (hδ₀ _) (hδ₀ _)) (lt_min (hδ₀ _) (by norm_num))
  have hδe : ∀ e, δ ≤ δ₀ e := fun e => by
    cases e
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ16 : δ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  set R := max 1 R₀
  let T : Set W := Φ.centre '' {p | (δ ≤ ‖p.x‖ ∧ δ ≤ ‖p.x - 1‖ ∧ ‖p.x‖ ≤ δ⁻¹) ∧ ‖p.fibre‖ ≤ R} ∪
    ⋃ i : Fin 3, ⋃ g : rootsOfUnity n ℂ,
      (fun v : (A i).leg.Plane => Φ.leg i (inducedClass (A i).leg.char g v)) ''
        {v | ‖Leg.fst (v : EuclideanSpace ℝ (Fin 4))‖ ≤ 2 ∧
          δ ≤ ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ ∧
          ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ ≤ R}
  have hT : IsCompact T := ((isCompact_centreBox (NeZero.ne n) hδ).image
      Φ.isOpenEmbedding_centre.continuous).union
    (isCompact_iUnion fun i => isCompact_iUnion fun g => (isCompact_legBox i hδ).image
      (Φ.isLocalDiffeomorph_leg i g).contMDiff.continuous)
  have hroot : ∀ {z : ℂ}, ‖z‖ ^ P.fibrePow < R₀ → ‖z‖ ≤ R := fun {z} hz => by
    rcases le_or_gt ‖z‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((le_self_pow₀ h.le P.fibrePow_pos.ne').trans hz.le).trans (le_max_right _ _)
  refine hT.of_isClosed_subset (hKc.preimage (P.continuous_map Φ)) fun p (hp : P.map Φ p ∈ K) => ?_
  by_cases hsmall : ∃ (i : Fin 3) (g : rootsOfUnity n ℂ) (v : (A i).leg.Plane),
      Φ.leg i (inducedClass (A i).leg.char g v) = p ∧
      ‖P.legDisc i (v : EuclideanSpace ℝ (Fin 4))‖ < δ
  · obtain ⟨i, g, v, rfl, hv⟩ := hsmall
    rw [P.map_leg] at hp
    refine Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨g, v, ⟨?_, ?_, ?_⟩, rfl⟩⟩)
    · by_contra hlt
      push Not at hlt
      have hm : (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region :=
        lt_trans (by norm_num : (1 : ℝ) < 2) hlt
      rw [P.legDisc_of_mem hm, (A i).norm_discCoord hm, PantsArm.discRadius] at hv
      have : ‖Leg.fst (v : EuclideanSpace ℝ (Fin 4))‖⁻¹ < 1 / 2 := by
        rw [one_div]
        exact inv_strictAnti₀ two_pos hlt
      linarith
    · by_contra hlt
      push Not at hlt
      refine hδK _ _ _ (hv.trans_le (hδe _)) ?_ hp
      rw [norm_pow, RCLike.norm_conj]
      exact (pow_le_of_le_one (norm_nonneg _) (hlt.le.trans (hδ16.trans (by norm_num)))
        P.fibrePow_pos.ne').trans_lt (hlt.trans_le (hδe _))
    · refine hroot ?_
      have h := hbd _ (P.legVec_ne_zero i _) hp
      rw [legVec] at h
      have hc := P.norm_legDisc_lt i (v : EuclideanSpace ℝ (Fin 4))
      generalize P.legDisc i (v : EuclideanSpace ℝ (Fin 4)) = c at h hc
      suffices key : ∀ e : PantsEnd, ‖P.endVec e c (conj (Leg.snd
          (v : EuclideanSpace ℝ (Fin 4))) ^ P.fibrePow) 2‖ <
            R₀ * (‖P.endVec e c (conj (Leg.snd (v : EuclideanSpace ℝ (Fin 4))) ^ P.fibrePow) 0‖ +
              ‖P.endVec e c (conj (Leg.snd (v : EuclideanSpace ℝ (Fin 4))) ^ P.fibrePow) 1‖) →
          ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ ^ P.fibrePow < R₀ from key _ h
      intro e h
      have hc1 : c ≠ 1 := fun e => by rw [e] at hc; norm_num at hc
      have hc2 : 1 + c ≠ 0 := fun e => by
        rw [show c = -1 by linear_combination e] at hc
        norm_num at hc
      cases e <;> simp only [endVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        norm_mul, norm_zpow, norm_pow, norm_one, RCLike.norm_conj, norm_dir (sub_ne_zero.2 hc1),
        norm_dir hc2, norm_dir (sub_ne_zero.2 hc1.symm), one_zpow, one_mul, norm_real,
        Real.norm_of_nonneg (add_nonneg zero_le_one (pow_nonneg (norm_nonneg _) _))] at h
      · exact lt_of_mul_lt_mul_right (h.trans_eq (by ring)) (by positivity)
      · exact lt_of_mul_lt_mul_right (h.trans_eq (by ring)) (by positivity)
      · rw [add_comm _ (1 : ℝ)] at h
        exact lt_of_mul_lt_mul_right h (by positivity)
  · obtain ⟨x, rfl⟩ : ∃ x, Φ.centre x = p := by
      rcases exists_rep Φ p with h | ⟨i, g, v, rfl⟩
      · exact h
      · have hm : (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region := by
          by_contra hm
          refine hsmall ⟨i, g, v, rfl, ?_⟩
          rw [legDisc, max_eq_left (not_lt.1 hm)]
          simpa using hδ
        exact ⟨g • (A i).map v, ((Φ.leg_eq_centre_iff i g v _).2 ⟨hm, rfl⟩).symm⟩
    have hcoord : ∀ i, δ ≤ ‖(PantsCentre.endOf i).coord x.x‖ := by
      intro i
      by_contra hlt
      push Not at hlt
      have hmem : x ∈ ⋃ g : rootsOfUnity n ℂ, (fun v => g • (A i).map v) ''
          (Leg.region ∩ {v | ‖Leg.fst v‖ ≤ 2 ∧ ‖Leg.snd v‖ ≤ ‖x.fibre‖}) := by
        rw [(A i).iUnion_smul_map_image]
        exact ⟨one_lt_two, hlt.le.trans (hδ16.trans (by norm_num)), le_rfl⟩
      obtain ⟨g, v, ⟨hv, -, -⟩, rfl⟩ := mem_iUnion.1 hmem
      refine hsmall ⟨i, g, ⟨v, (A i).leg.mem_points_of_mem_region hv⟩,
        (Φ.leg_eq_centre_iff i g _ _).2 ⟨hv, rfl⟩, ?_⟩
      rw [P.legDisc_of_mem hv]
      simpa [PantsCentre.x_smul, (A i).x_map hv] using hlt
    refine Or.inl ⟨x, ⟨⟨hcoord 0, hcoord 1, ?_⟩, ?_⟩, rfl⟩
    · have h := hcoord 2
      rw [show PantsCentre.endOf 2 = .infty from rfl, PantsEnd.coord, norm_inv] at h
      exact (le_inv_comm₀ hδ (norm_pos_iff.2 x.x_ne_zero)).1 h
    · refine hroot ?_
      rw [P.map_centre] at hp
      have h := hbd _ (P.centreVec_ne_zero x) hp
      simp only [centreVec, winding, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        norm_mul, norm_zpow, norm_pow, norm_one, RCLike.norm_conj, norm_dir x.x_ne_zero,
        norm_dir (sub_ne_zero.2 x.x_ne_one), one_zpow, one_mul, norm_real,
        Real.norm_of_nonneg (add_nonneg zero_le_one (pow_nonneg (norm_nonneg _) _))] at h
      exact lt_of_mul_lt_mul_right h (by positivity)

end Degrees

end CassonGordon.PantsDegree

end
