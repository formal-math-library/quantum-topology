/-
The pieces after a step at a given torus, up to homeomorphism.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.BandCollapse
import Canon.Lemmas.Manifold3.GlueCollar
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Chain

/-!
# The pieces after a step

An inner torus of a piece that is parallel to no component of its boundary gives a step whose band
is about its image under a homeomorphism of the piece.  The widening of the old bands is undone by
a homeomorphism of the manifold that moves points only along the old bands, so the new pieces in
the piece are the closures of the components of the complement of the torus.

## Main results

* `NormalSurfaces.TorusUniqueness.BandFamily.exists_step_image`: the step at the torus.
* `NormalSurfaces.TorusUniqueness.BandFamily.exists_homeomorph_widen`: the undone widening.
* `NormalSurfaces.TorusUniqueness.BandFamily.exists_step_pieces`: **the new pieces**.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness.BandFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  (S : BandFamily M)

omit [CompactSpace M] in
/-- **The step at a torus.**  Its band lies in the piece, about the image of the torus under a
homeomorphism of the piece. -/
theorem exists_step_image {x : M} (hx : x ∈ S.cut) {F : Set ↥(S.piece x)} (hF : IsInnerTorus F)
    (hnp : ∀ b ∈ Canon.manifoldBoundary 3 ↥(S.piece x), ∀ W,
      ¬ IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 ↥(S.piece x)) b) W) :
    ∃ (s : S.Step) (Φ : ↥(S.piece x) ≃ₜ ↥(S.piece x)), s.x = x ∧ range s.e ⊆ S.piece x ∧
      (Subtype.val ⁻¹' range (fun k => s.e (k, 0)) : Set ↥(S.piece x)) = Φ '' F := by
  obtain ⟨⟨cF, hcF, hcFi, hcFr⟩, hFi⟩ := hF
  -- the collar in the manifold
  have hoff : ∀ p, (cF p : M) ∉ S.ends ∧ (cF p : M) ∉ (𝓡∂ 3).boundary M := fun p => by
    have h : cF p ∉ Canon.manifoldBoundary 3 ↥(S.piece x) := fun h => h (hcFi ⟨p, rfl⟩)
    rw [S.manifoldBoundary_piece hx] at h
    exact not_or.1 h
  let d : (Circle × Circle) × ℝ → M := fun p => cF p
  have hd : IsOpenEmbedding d := by
    refine ⟨IsEmbedding.subtypeVal.comp hcF.isEmbedding, isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨p, rfl⟩
    obtain ⟨O, hO, hOr⟩ := isOpen_induced_iff.1 hcF.isOpen_range
    refine Filter.mem_of_superset (Filter.inter_mem
      (hO.mem_nhds (hOr.superset (mem_range_self p) :))
      (S.mem_nhds_piece hx (cF p).2 (hoff p).1)) fun z hz => ?_
    obtain ⟨q, hq⟩ := (hOr.subset (show (⟨z, hz.2⟩ : ↥(S.piece x)) ∈ Subtype.val ⁻¹' O from hz.1))
    exact ⟨q, congrArg Subtype.val hq⟩
  -- a smooth collar after a homeomorphism
  obtain ⟨N, _, _, _, _, κ, hκd, hκo, hκr⟩ := Canon.exists_interiorManifold_of_equiv
    (𝓡∂ 3) M (E' := EuclideanSpace ℝ (Fin 3)) (ContinuousLinearEquiv.refl ℝ _)
  have hdκ : ∀ p, ∃ z, κ z = d p := fun p => by
    refine hκr.superset ?_
    rw [← ModelWithCorners.compl_boundary]
    exact (hoff p).2
  choose dN hdN using hdκ
  have hdNo : IsOpenEmbedding dN :=
    IsOpenEmbedding.of_comp dN hκo (by rwa [show κ ∘ dN = d from funext hdN])
  obtain ⟨Ψ, eN, K, hK, hKd, hΨK, heN, heNd, heNK, heN0⟩ := exists_smooth_collar hdNo
  obtain ⟨ψ, hψ, hψK⟩ := Canon.exists_homeomorph_extend hκo Ψ hK fun z hz => hΨK hz
  have hK' : IsCompact (κ '' K) := hK.image hκo.continuous
  have hK'd : κ '' K ⊆ range d := image_subset_iff.2 fun z hz => by
    obtain ⟨p, rfl⟩ := hKd hz
    exact ⟨p, (hdN p).symm⟩
  have hK'P : κ '' K ⊆ S.piece x := hK'd.trans (range_subset_iff.2 fun p => (cF p).2)
  -- the room beside the old bands
  have h1 : ∀ i (q : (Circle × Circle) × ℝ), |q.2| ≤ 1 → S.band i q ∉ κ '' K := fun i q hq hqK => by
    have h1q : 1 ≤ |q.2| := S.mem_cut_iff.1 (S.piece_subset x (hK'P hqK)) i q rfl
    obtain ⟨p, hp⟩ := hK'd hqK
    refine (hoff p).1 ?_
    show d p ∈ S.ends
    rw [hp]
    exact mem_iUnion.2 ⟨i, q, (abs_eq zero_le_one).1 (le_antisymm hq h1q), rfl⟩
  obtain ⟨a, ha, hroom⟩ : ∃ a, 1 < a ∧ ∀ i q, |q.2| ≤ a → S.band i q ∉ κ '' K := by
    set C : Set ℝ := ⋃ i, (fun q : (Circle × Circle) × ℝ => |q.2|) ''
      ((univ ×ˢ Icc (-2 : ℝ) 2) ∩ S.band i ⁻¹' (κ '' K))
    have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
      (((isCompact_univ.prod isCompact_Icc).inter_right
        (hK'.isClosed.preimage (S.isOpenEmbedding i).continuous)).image
          (continuous_snd.abs)).isClosed
    have hC1 : (1 : ℝ) ∉ C := fun h => by
      obtain ⟨i, q, hq, hq1⟩ := mem_iUnion.1 h
      exact h1 i q hq1.le hq.2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hC.isOpen_compl 1 hC1
    refine ⟨min 2 (1 + δ / 2), lt_min one_lt_two (by linarith), fun i q hq hqK => ?_⟩
    have hgt : 1 < |q.2| := not_le.1 fun hle => h1 i q hle hqK
    refine hball (Metric.mem_ball.2 ?_) (mem_iUnion.2 ⟨i, q,
      ⟨⟨mem_univ _, abs_le.1 (hq.trans (min_le_left _ _))⟩, hqK⟩, rfl⟩)
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
    linarith [hq.trans (min_le_right _ _)]
  obtain ⟨h, hh⟩ := exists_widening ha
  have hψP : ∀ z, z ∈ S.piece x ↔ ψ z ∈ S.piece x := fun z => by
    by_cases hz : z ∈ κ '' K
    · refine iff_of_true (hK'P hz) (hK'P (by_contra fun hn => ?_))
      exact hn ((ψ.injective (hψK _ hn)).symm ▸ hz)
    · rw [hψK z hz]
  let Φ : ↥(S.piece x) ≃ₜ ↥(S.piece x) := ψ.subtype hψP
  let e : (Circle × Circle) × ℝ → M := κ ∘ eN
  have heK : range e ⊆ κ '' K := range_subset_iff.2 fun p => ⟨_, heNK ⟨p, rfl⟩, rfl⟩
  have heP : range e ⊆ S.piece x := heK.trans hK'P
  have hmid : (Subtype.val ⁻¹' range (fun k => e (k, 0)) : Set ↥(S.piece x)) = Φ '' F := by
    rw [← hcFr, ← range_comp]
    ext z
    refine exists_congr fun k => ?_
    rw [Subtype.ext_iff]
    show e (k, 0) = z ↔ ψ (d (k, 0)) = z
    rw [← hdN, hψ, ← heN0]
    rfl
  have hfix : ∀ z ∈ Canon.manifoldBoundary 3 ↥(S.piece x), Φ.symm z = z := fun z hz => by
    rw [S.manifoldBoundary_piece hx] at hz
    refine Φ.symm_apply_eq.2 (Subtype.ext (hψK z fun hzK => ?_).symm)
    obtain ⟨q, hq⟩ := hK'd hzK
    exact hz.elim (fun he => (hoff q).1 (show d q ∈ S.ends by rwa [hq]))
      fun he => (hoff q).2 (show d q ∈ (𝓡∂ 3).boundary M by rwa [hq])
  have heo : IsOpenEmbedding e := hκo.comp heN
  refine ⟨({
    h := h
    x := x
    mem_cut := hx
    e := e
    isOpenEmbedding := heo
    isLocalDiffeomorphAt := fun p => (heNd p).comp (K := 𝓡∂ 3) (P := M) (hκd _)
    range_subset_interior := hκr ▸ range_comp_subset_range eN κ
    range_subset_piece := heP
    disjoint := fun i => disjoint_left.2 ?_
    isInnerTorus := ?_
    not_isParallelBy := fun b hb W hW => ?_ } : S.Step), Φ, rfl, heP, hmid⟩
  · rintro _ ⟨p, rfl⟩ hp
    exact hroom i (p.1, h.toFun p.2) (hh p.2).le (heK hp)
  · refine ⟨⟨fun p => ⟨e p, heP ⟨p, rfl⟩⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap
      (heo.continuous.subtype_mk _) (fun p q hpq => heo.injective (congrArg Subtype.val hpq))
      (fun W hW => ?_), ?_, ?_⟩, hmid ▸ hFi.image Φ⟩
    · refine isOpen_induced_iff.2 ⟨e '' W, heo.isOpenMap W hW, ?_⟩
      ext z
      exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, hw, Subtype.ext hwz⟩,
        fun ⟨w, hw, hwz⟩ => ⟨w, hw, congrArg Subtype.val hwz⟩⟩
    · refine range_subset_iff.2 fun p => by_contra fun hn => ?_
      have hb' : (⟨e p, heP ⟨p, rfl⟩⟩ : ↥(S.piece x)) ∈ Canon.manifoldBoundary 3 ↥(S.piece x) := hn
      rw [S.manifoldBoundary_piece hx] at hb'
      obtain ⟨q, hq⟩ := hK'd (heK ⟨p, rfl⟩)
      exact hb'.elim (fun he => (hoff q).1 (show d q ∈ S.ends by rwa [hq]))
        fun he => (hoff q).2 (show d q ∈ (𝓡∂ 3).boundary M by rwa [hq])
    · ext z
      exact ⟨fun ⟨k, hk⟩ => ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
  · refine hnp b hb (Φ.symm '' W) ?_
    have h' := (hmid ▸ hW).image Φ.symm.isEmbedding
    have hC : EqOn Φ.symm id (connectedComponentIn (Canon.manifoldBoundary 3 ↥(S.piece x)) b) :=
      fun z hz => hfix z (connectedComponentIn_subset _ _ hz)
    rwa [← image_comp, Φ.symm_comp_self, image_id, hC.image_eq, image_id] at h'

omit [SecondCountableTopology M] [CompactSpace M] in
/-- **Undoing a widening.**  A homeomorphism of the manifold carries the cut manifold onto the
widened one inside each piece, and fixes what lies off the widened bands. -/
theorem exists_homeomorph_widen (h : Widening) : ∃ τ : M ≃ₜ M,
    τ '' S.cut = (S.widen h).cut ∧ (∀ z, (∀ i, z ∉ range ((S.widen h).band i)) → τ z = z) ∧
      ∀ z ∈ S.cut, τ z ∈ S.piece z := by
  obtain ⟨c, hc, -, -, hcut, -, himg⟩ := S.exists_collar
  set b := h.toFun 1 with hb
  set A := h.toFun 2 with hA
  have hb1 : 1 < b := h.one_lt
  have hbA : b < A := h.strictMono one_lt_two
  set k := (A - b) / (A - 1) with hkdef
  have hk : 0 < k := div_pos (by linarith) (by linarith)
  have hkb : k < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hkA : k * (A - 1) = A - b := div_mul_cancel₀ _ (by linarith)
  let ρ : ℝ → ℝ := fun t => k * t + (b - k) * max (-1) (min 1 t)
  have hρc : Continuous ρ := by fun_prop
  have hρm : StrictMono ρ := fun t u htu => by
    refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left htu hk) ?_
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl htu.le)) (by linarith)
  have hhi : ∀ t, 1 ≤ t → ρ t = k * t + (b - k) := fun t ht => by
    simp [ρ, min_eq_left ht]
  have hlo : ∀ t, t ≤ -1 → ρ t = k * t - (b - k) := fun t ht => by
    simp only [ρ, min_eq_right (ht.trans (by norm_num) : t ≤ 1), max_eq_left ht]
    ring
  have hρ1 : ρ 1 = b := by rw [hhi 1 le_rfl]; ring
  have hρn1 : ρ (-1) = -b := by rw [hlo (-1) le_rfl]; ring
  have hρA : ρ A = A := by rw [hhi A (by linarith)]; linarith
  have hρnA : ρ (-A) = -A := by rw [hlo (-A) (by linarith)]; linarith
  have hρlt : ∀ t, |ρ t| < b ↔ |t| < 1 := fun t => by
    rw [abs_lt, abs_lt, ← hρn1, ← hρ1, hρm.lt_iff_lt, hρm.lt_iff_lt]
  let r : Icc (-A) A ≃ₜ Icc (-A) A :=
    let e₀ : Icc (-A) A ≃ Icc (-A) A := Equiv.ofBijective
      (fun t => ⟨ρ t, hρnA.ge.trans (hρm.monotone t.2.1), (hρm.monotone t.2.2).trans hρA.le⟩)
      ⟨fun t u htu => Subtype.ext (hρm.injective (congrArg Subtype.val htu)), fun u => by
        obtain ⟨t, ht, htu⟩ := intermediate_value_Icc (by linarith : -A ≤ A) hρc.continuousOn
          (show (u : ℝ) ∈ Icc (ρ (-A)) (ρ A) by rw [hρnA, hρA]; exact u.2)
        exact ⟨⟨t, ht⟩, Subtype.ext htu⟩⟩
    Continuous.homeoOfEquivCompactToT2 (f := e₀)
      ((hρc.comp continuous_subtype_val).subtype_mk _)
  have hr : ∀ t, (r t : ℝ) = ρ t := fun t => rfl
  have : CompactSpace ↥(⋃₀ S.tori) := isCompact_iff_compactSpace.1 S.isCompact_union
  let κ : ↥(⋃₀ S.tori) × Icc (-A) A → M := fun p => c (p.1, p.2)
  have hκ : IsClosedEmbedding κ := (hc.continuous.comp (by fun_prop)).isClosedEmbedding
    fun p q hpq => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hc.injective hpq)
      exact Prod.ext h₁ (Subtype.ext h₂)
  let V : Set (↥(⋃₀ S.tori) × Icc (-A) A) := {p | (p.2 : ℝ) ∈ Ioo (-A) A}
  have hV : IsOpen (κ '' V) := by
    rw [show κ '' V = c '' {p | p.2 ∈ Ioo (-A) A} from Subset.antisymm
      (image_subset_iff.2 fun p hp => ⟨_, hp, rfl⟩)
      (image_subset_iff.2 fun p hp => ⟨(p.1, ⟨p.2, Ioo_subset_Icc_self hp⟩), hp, rfl⟩)]
    exact hc.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)
  obtain ⟨τ, hτ, hτout⟩ := Manifold3.GluePieces.exists_homeomorph_extend_fixing hκ hV
    ((Homeomorph.refl _).prodCongr r) fun p hp => by
      refine Prod.ext rfl (Subtype.ext ?_)
      show (r p.2 : ℝ) = p.2
      rw [hr]
      rcases eq_or_lt_of_le p.2.2.1 with h1 | h1
      · rw [← h1, hρnA]
      · rw [eq_of_le_of_not_lt p.2.2.2 fun h2 => hp ⟨h1, h2⟩, hρA]
  have hτc : ∀ (u : ↥(⋃₀ S.tori)) (t : ℝ), t ∈ Icc (-A) A → τ (c (u, t)) = c (u, ρ t) :=
    fun u t ht => (hτ (u, ⟨t, ht⟩)).trans (congrArg (fun s => c (u, s)) (hr _))
  -- the cut manifolds
  have hA1 : Ioo (-1 : ℝ) 1 ⊆ Icc (-A) A := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcutc : ∀ z, z ∈ S.cut ↔ z ∉ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := fun z =>
    ⟨fun hz => hcut.symm.subset hz, fun hz => hcut.subset hz⟩
  have hwc : ∀ z, z ∈ (S.widen h).cut ↔ z ∉ c '' {p | p.2 ∈ Ioo (-b) b} := fun z => by
    rw [S.mem_cut_widen_iff, himg]
    simp only [mem_iUnion, mem_image, not_exists, not_and, mem_ofPred_eq]
    exact ⟨fun h' i p hp hpz => (h' i p hpz).not_gt (abs_lt.2 hp),
      fun h' i p hpz => not_lt.1 fun hlt => h' i p (abs_lt.1 hlt) hpz⟩
  have himage : τ '' (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) = c '' {p | p.2 ∈ Ioo (-b) b} := by
    ext z
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [show p = (p.1, p.2) from rfl, hτc p.1 p.2 (hA1 hp)]
      exact ⟨_, abs_lt.1 ((hρlt _).2 (abs_lt.2 hp)), rfl⟩
    · rintro ⟨⟨u, s⟩, hs, rfl⟩
      obtain ⟨t, -, hts⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hρc.continuousOn
        (show s ∈ Icc (ρ (-1)) (ρ 1) by rw [hρn1, hρ1]; exact ⟨hs.1.le, hs.2.le⟩)
      have ht : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 ((hρlt t).1 (hts ▸ abs_lt.2 hs))
      exact ⟨c (u, t), ⟨(u, t), ht, rfl⟩, by rw [hτc u t (hA1 ht), hts]⟩
  refine ⟨τ, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · ext z
    rw [hwc, ← himage, τ.image_eq_preimage_symm S.cut, mem_preimage, hcutc,
      τ.image_eq_preimage_symm]
    rfl
  · refine hτout z fun ⟨p, hp⟩ => ?_
    obtain ⟨i, q, hq, hqz⟩ := mem_iUnion.1 ((himg (Icc (-A) A)).subset ⟨_, p.2.2, hp⟩)
    have hodd : h.toFun (-2) = -A := h.map_neg 2
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2)
      h.contDiff.continuous.continuousOn (show q.2 ∈ Icc (h.toFun (-2)) (h.toFun 2) by
        rw [hodd]; exact hq)
    refine hz i ⟨(q.1, t), ?_⟩
    show S.band i (q.1, h.toFun t) = z
    rw [ht]
    exact hqz
  · by_cases hzr : z ∈ range κ
    · obtain ⟨⟨u, t⟩, rfl⟩ := hzr
      show τ (c (u, (t : ℝ))) ∈ S.piece _
      rw [hτc u t t.2]
      have ht : 1 ≤ |(t : ℝ)| := not_lt.1 fun hlt => (hcutc _).1 hz ⟨_, abs_lt.1 hlt, rfl⟩
      refine (isPreconnected_uIcc.image (fun s : ℝ => c (u, s))
        (hc.continuous.comp (by fun_prop)).continuousOn).subset_connectedComponentIn
        ⟨t, left_mem_uIcc, rfl⟩ (image_subset_iff.2 fun s hs => (hcutc _).2 ?_)
        ⟨ρ t, right_mem_uIcc, rfl⟩
      rintro ⟨q, hq, hqs⟩
      obtain rfl := hc.injective hqs
      have hρt : b ≤ |ρ t| := not_lt.1 fun hlt => ht.not_gt ((hρlt _).1 hlt)
      rcases le_abs.1 ht with h' | h'
      · have : b ≤ ρ t := hρ1 ▸ hρm.monotone h'
        exact hq.2.not_ge (le_trans (le_min h' (by linarith)) hs.1)
      · have : ρ t ≤ -b := hρn1 ▸ hρm.monotone (show (t : ℝ) ≤ -1 by linarith)
        exact hq.1.not_ge (hs.2.trans (max_le (by linarith) (by linarith)))
    · rw [hτout z hzr]
      exact S.mem_piece hz

/-- **The new pieces.**  An inner torus of a piece parallel to no component of its boundary, whose
two sides no connected set off it joins, gives a step in the piece such that the closure of each
component of its complement in the piece is homeomorphic to a new piece in the old one. -/
theorem exists_step_pieces {y : M} (hy : y ∈ S.cut) {T : Set ↥(S.piece y)}
    (hT : IsInnerTorus T) (hnp : ∀ b ∈ Canon.manifoldBoundary 3 ↥(S.piece y), ∀ W,
      ¬ IsParallelBy T (connectedComponentIn (Canon.manifoldBoundary 3 ↥(S.piece y)) b) W)
    (hsep : ∀ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c →
      range c ⊆ (𝓡∂ 3).interior M → ∀ K : Set M, IsPreconnected K → (∀ u, c (u, 0) ∉ K) →
      ∀ a b, c (a, -1) ∈ K → c (b, 1) ∉ K) :
    ∃ s : S.Step, s.x = y ∧ ∀ z ∉ T, ∃ y' ∈ s.next.cut, y' ∈ S.piece y ∧
      Nonempty (↥(closure (connectedComponentIn Tᶜ z)) ≃ₜ ↥(s.next.piece y')) := by
  obtain ⟨s, Φ, hsx, hes, hmid⟩ := S.exists_step_image hy hT hnp
  refine ⟨s, hsx, fun z hz => ?_⟩
  obtain ⟨τ, hτcut, hτfix, hτpiece⟩ := S.exists_homeomorph_widen s.h
  have : CompactSpace ↥(S.piece y) := isCompact_iff_compactSpace.1 (S.isClosed_piece hy).isCompact
  let eP : (Circle × Circle) × ℝ → ↥(S.piece y) := fun p => ⟨s.e p, hes ⟨p, rfl⟩⟩
  have heP : IsOpenEmbedding eP := ⟨⟨.of_comp (s.isOpenEmbedding.continuous.subtype_mk _)
    continuous_subtype_val s.isOpenEmbedding.isInducing, fun p q h =>
      s.isOpenEmbedding.injective (congrArg Subtype.val h)⟩, by
    rw [show range eP = Subtype.val ⁻¹' range s.e from ext fun w =>
      ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩]
    exact s.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val⟩
  -- the middle as a collared set of the piece
  let T' : Set ↥(S.piece y) := Φ '' T
  have hTmid : ∀ w : ↥(S.piece y), w ∈ T' ↔ ∃ q, eP (q, 0) = w := fun w => by
    rw [show T' = _ from hmid.symm, mem_preimage]
    exact exists_congr fun q => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hem : IsEmbedding fun q => eP (q, 0) :=
    heP.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let φ : Circle × Circle ≃ₜ T' := hem.toHomeomorph.trans
    (Homeomorph.setCongr (ext fun w => (hTmid w).symm))
  let c : ↥T' × ℝ → ↥(S.piece y) := eP ∘ Prod.map φ.symm id
  have hc : IsOpenEmbedding c :=
    heP.comp (φ.symm.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  have h0 : ∀ u : T', c (u, 0) = u := fun u =>
    congrArg Subtype.val (φ.apply_symm_apply u) |>.trans rfl
  have hband : c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} =
      Subtype.val ⁻¹' (s.e '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(φ.symm p.1, p.2), hp, rfl⟩
    · rintro ⟨q, hq, hqw⟩
      exact ⟨(φ q.1, q.2), hq, Subtype.ext (by simpa [c, eP] using hqw)⟩
  have hT' : IsCompact T' :=
    isCompact_iff_compactSpace.2 φ.compactSpace
  have hzT : Φ z ∉ T' := fun h => hz (Φ.injective.mem_set_image.1 h)
  obtain ⟨w, hw, ⟨g⟩⟩ := LowDimensionalTopology.Tower.exists_homeomorph_closure_component hT' hc h0
    (fun v _ u hup hlow => hsep s.e s.isOpenEmbedding s.range_subset_interior
      (Subtype.val '' connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ v)
      (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
      (fun q ⟨w, hw, hwq⟩ => connectedComponentIn_subset _ _ hw
        (hband.superset ⟨(q, 0), by norm_num, hwq.symm⟩))
      (φ.symm u) (φ.symm u) ⟨_, hlow, rfl⟩ ⟨_, hup, rfl⟩) hzT
  -- the new piece
  rw [hband] at hw g
  set E := s.e '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
  have hwcut : (w : M) ∈ S.cut \ E := ⟨S.piece_subset y w.2, hw⟩
  have hnext : τ '' (S.cut \ E) = s.next.cut := by
    rw [image_sdiff τ.injective, hτcut]
    have hE : τ '' E = E := by
      have : EqOn τ id E := fun v hv => hτfix v fun i hi =>
        disjoint_left.1 (s.disjoint i) hi (image_subset_range _ _ hv)
      rw [this.image_eq, image_id]
    rw [hE]
    exact ((S.widen s.h).cut_snoc).symm
  have hKP : connectedComponentIn (S.cut \ E) w ⊆ S.piece y := by
    exact (connectedComponentIn_mono _ sdiff_subset).trans (S.piece_eq w.2).ge
  have hcomp : Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' E : Set ↥(S.piece y))ᶜ w =
      connectedComponentIn (S.cut \ E) w := by
    refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨w, mem_connectedComponentIn hw, rfl⟩ ?_) fun v hv => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨S.piece_subset y q.2, connectedComponentIn_subset _ _ hq⟩
    · refine ⟨⟨v, hKP hv⟩, ?_, rfl⟩
      have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn (S.cut \ E) w : Set ↥(S.piece y)) :=
        IsInducing.subtypeVal.isPreconnected_image.1 (by
          rw [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
          exact isPreconnected_connectedComponentIn)
      exact hpre.subset_connectedComponentIn (mem_connectedComponentIn hwcut)
        (fun q hq => (connectedComponentIn_subset (S.cut \ E) _ hq).2) hv
  refine ⟨τ w, hnext.subset (mem_image_of_mem τ hwcut),
    (S.piece_eq w.2).ge (hτpiece w hwcut.1), ⟨?_⟩⟩
  have hΦc : Φ '' closure (connectedComponentIn Tᶜ z) =
      closure (connectedComponentIn T'ᶜ (Φ z)) := by
    rw [Φ.image_closure, Φ.image_connectedComponentIn hz, Φ.image_compl]
  exact (Φ.image _).trans ((Homeomorph.setCongr hΦc).trans (g.trans
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr hcomp).trans
      ((τ.image _).trans (Homeomorph.setCongr (by
        rw [τ.image_connectedComponentIn hwcut, hnext]
        rfl)))))))

end NormalSurfaces.TorusUniqueness.BandFamily

end
