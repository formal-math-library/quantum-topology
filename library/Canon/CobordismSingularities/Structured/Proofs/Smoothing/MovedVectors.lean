import Canon.CobordismSingularities.Proofs.Generic.AdaptedPerturbation
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveValue
import Canon.Lemmas.Topology.CollarReparam

/-!
# The moved vectors of a continuous family of fibres

Along a continuous map into the labels the points of a stratum of the fibres, and their doubles,
are compact over compact sets of parameters, as the fibres form bundles.  So a smoothing map of
their vectors, linear and injective on the vectors over every point, has a continuous inverse,
and the points moved by a move are compact over compact sets of parameters.

## Main results

* `CobordismSingularities.StrataSmoothing.isCompact_doublePoints`: the doubles over a compact set.
* `exists_continuousOn_inverse`: the continuous inverse of a smoothing map.
* `IsMove.isCompact_image`: the moved doubles over a compact set.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- Over a neighbourhood in the labels a stratum of the fibres of the greatest codimension is a
trivial family. -/
theorem exists_isTrivialOver (j : Fin (k + 1)) (x₀ : X.topBundle.Base) :
    ∃ (U : Set X.topBundle.Base) (r : ℕ), IsOpen U ∧ x₀ ∈ U ∧
      X.toStructuredShape.IsTrivialOver (Fin.last k) j x₀ U r := by
  obtain ⟨U, r, -, hU, hx, -, htriv, -⟩ := (X.isLinkBundle (Fin.last k)).2.2.2 x₀
  exact ⟨U, r, hU, hx, htriv j⟩

variable {X} {u : ExtSimplex l → X.topBundle.Base}

/-- Over a compact neighbourhood of a parameter a stratum of the fibres is the image of a compact
set of points times the neighbourhood, with the vectors over them moved linearly. -/
theorem exists_local_parametrisation (hu : Continuous u) (j : Fin (k + 1)) (s₀ : ExtSimplex l)
    {O : Set (ExtSimplex l)} (hO : O ∈ 𝓝 s₀) :
    ∃ K ∈ 𝓝 s₀, IsCompact K ∧ K ⊆ O ∧ ∃ (r : ℕ) (h : ExtSimplex l × PointVector → PointVector)
      (g : ExtSimplex l × PointVector → PointVector)
      (ψ : ExtSimplex l → (Fin r → ℝ) → (Fin r → ℝ)) (C : Set ((Fin r → ℝ) × (Fin r → ℝ))),
      IsClosed C ∧ IsCompact (Prod.fst '' C) ∧
      (∀ e v, (e, v) ∈ C → ∀ c : ℝ, (e, c • v) ∈ C) ∧
      ContinuousOn (fun p : ExtSimplex l × (Fin r → ℝ) ↦ ψ p.1 p.2) (K ×ˢ univ) ∧
      ContinuousOn (fun p : ExtSimplex l × (Fin r → ℝ) ↦ fderiv ℝ (ψ p.1) p.2) (K ×ˢ univ) ∧
      ∀ s ∈ K, (∀ e v, (e, v) ∈ C →
          (u s, h (s, (extendZero r e, extendZero r v))) ∈
            X.toStructuredShape.linkVectors (Fin.last k) j ∧
          h (s, (extendZero r e, extendZero r v)) =
            (extendZero r (ψ s e), extendZero r (fderiv ℝ (ψ s) e v)) ∧
          g (s, h (s, (extendZero r e, extendZero r v))) = (extendZero r e, extendZero r v)) ∧
        ∀ q, (u s, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j → ∃ e v, (e, v) ∈ C ∧
          q = h (s, (extendZero r e, extendZero r v)) := by
  obtain ⟨U, r, hU, hxU, h, g, -, -, hinv, ψ, hψ, hrep⟩ := exists_isTrivialOver X j (u s₀)
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds
    (inter_mem hO ((hU.preimage hu).mem_nhds hxU))
  let C : Set ((Fin r → ℝ) × (Fin r → ℝ)) :=
    {q | (u s₀, (extendZero r q.1, extendZero r q.2)) ∈
      X.toStructuredShape.linkVectors (Fin.last k) j}
  have hreg := isRegularLink_last X j
  have hext : Continuous (extendZero r) := continuous_pi fun i ↦ by
    unfold extendZero
    split_ifs <;> fun_prop
  have hC : IsClosed C :=
    (hreg.isClosed_vectors (u s₀)).preimage (hext.fst'.prodMk hext.snd')
  have hrange : ∀ q, (u s₀, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
      ∃ e v : Fin r → ℝ, q = (extendZero r e, extendZero r v) := fun q hq ↦ by
    obtain ⟨e, v, he, -⟩ := hrep (u s₀) hxU q hq
    exact ⟨e, v, he⟩
  have hsmooth := isSmoothAlongFibres_of_isSmoothFamily hψ
  have hmaps : MapsTo (fun p : ExtSimplex l × (Fin r → ℝ) ↦ (p.2, u p.1)) (K ×ˢ univ)
      (univ ×ˢ U) := fun p hp ↦ ⟨mem_univ _, (hKO hp.1).2⟩
  have hswap : Continuous fun p : ExtSimplex l × (Fin r → ℝ) ↦ (p.2, u p.1) :=
    continuous_snd.prodMk (hu.comp continuous_fst)
  refine ⟨K, hK, hKc, fun s hs ↦ (hKO hs).1, r, fun p ↦ h (u p.1, p.2), fun p ↦ g (u p.1, p.2),
    fun s ↦ ψ (u s), C, hC, ?_, fun e v hev c ↦ ?_,
    hsmooth.continuousOn.comp hswap.continuousOn hmaps,
    (hsmooth.fibreDeriv (isOpen_univ.prod hU)).continuousOn.comp hswap.continuousOn hmaps,
    fun s hs ↦ ⟨fun e v hev ↦ ?_, fun q hq ↦ ?_⟩⟩
  · convert (hreg.isCompact_points (u s₀)).image
      (f := fun w : ℕ → ℝ ↦ fun i : Fin r ↦ w i) (continuous_pi fun i ↦ continuous_apply _) using 1
    ext e
    constructor
    · rintro ⟨⟨e', v⟩, hev, rfl⟩
      exact ⟨extendZero r e', ⟨(extendZero r e', extendZero r v), hev, rfl⟩,
        funext fun i ↦ dif_pos i.2⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨e', v, rfl⟩ := hrange q hq
      exact ⟨(e', v), hq, funext fun i ↦ (Generic.extendZero_val e' i).symm⟩
  · have h1 := hreg.smul_add _ _ _ _ hev hev c 0
    rw [zero_smul, add_zero] at h1
    show (u s₀, (extendZero r e, extendZero r (c • v))) ∈
      X.toStructuredShape.linkVectors (Fin.last k) j
    have hsc : extendZero r (c • v) = c • extendZero r v := funext fun i ↦ by simp [extendZero]
    rw [hsc]
    exact h1
  · have hsU : u s ∈ U := (hKO hs).2
    obtain ⟨h1, h2⟩ := (hinv _ hsU).1 _ hev
    obtain ⟨e', v', he, he'⟩ := hrep _ hsU _ hev
    obtain ⟨h3, h4⟩ := Prod.mk.inj he
    obtain rfl := extendZero_injective r h3
    obtain rfl := extendZero_injective r h4
    exact ⟨h1, he', h2⟩
  · obtain ⟨h1, h2⟩ := (hinv _ (hKO hs).2).2 q hq
    obtain ⟨e, v, he⟩ := hrange _ h1
    refine ⟨e, v, ?_, ?_⟩
    · show (u s₀, (extendZero r e, extendZero r v)) ∈
        X.toStructuredShape.linkVectors (Fin.last k) j
      rw [← he]
      exact h1
    · show q = h (u s, _)
      rw [← he]
      exact h2.symm

/-- The points of a stratum of the fibres over a compact set of parameters form a compact set. -/
theorem isCompact_stratumPoints (hu : Continuous u) (j : Fin (k + 1)) {K : Set (ExtSimplex l)}
    (hK : IsCompact K) :
    IsCompact {p : ExtSimplex l × (ℕ → ℝ) | p.1 ∈ K ∧ (u p.1, (p.2, (0 : ℕ → ℝ))) ∈
      X.toStructuredShape.linkVectors (Fin.last k) j} := by
  choose K' hK' hK'c _ r h g ψ C hC hCc hsmul hψc _ hspec using
    fun s ↦ exists_local_parametrisation (X := X) hu j s (univ_mem (f := 𝓝 s))
  obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover K' fun s _ ↦ hK' s
  have hpiece : ∀ s, IsCompact
      ((fun p : ExtSimplex l × (Fin (r s) → ℝ) ↦ (p.1, extendZero (r s) (ψ s p.1 p.2))) ''
        ((K' s ∩ K) ×ˢ (Prod.fst '' C s))) := fun s ↦ by
    refine (((hK'c s).inter_right hK.isClosed).prod (hCc s)).image_of_continuousOn
      (continuousOn_fst.prodMk ?_)
    have hext : Continuous (extendZero (r s)) := continuous_pi fun i ↦ by
      unfold extendZero
      split_ifs <;> fun_prop
    exact hext.comp_continuousOn ((hψc s).mono fun p hp ↦ ⟨hp.1.1, mem_univ _⟩)
  convert t.finite_toSet.isCompact_biUnion fun s _ ↦ hpiece s using 1
  ext p
  simp only [mem_iUnion, Finset.mem_coe]
  constructor
  · rintro ⟨hpK, hp⟩
    obtain ⟨s, hst, hps⟩ := mem_iUnion₂.1 (htK hpK)
    obtain ⟨e, v, hev, hq⟩ := (hspec s p.1 hps).2 _ hp
    refine ⟨s, hst, (p.1, e), ⟨⟨hps, hpK⟩, (e, v), hev, rfl⟩, Prod.ext rfl ?_⟩
    rw [((hspec s p.1 hps).1 e v hev).2.1] at hq
    exact (congrArg Prod.fst hq).symm
  · rintro ⟨s, -, ⟨a, e⟩, ⟨⟨ha, haK⟩, ⟨e', v⟩, hev, rfl⟩, rfl⟩
    obtain ⟨h1, h2, -⟩ := (hspec s a ha).1 e' v hev
    rw [h2] at h1
    exact ⟨haK, (isRegularLink_last X j).zero_mem h1⟩

/-- **The doubles over a compact set of parameters** form a compact set. -/
theorem isCompact_doublePoints (hu : Continuous u) (j : Fin (k + 1)) {K : Set (ExtSimplex l)}
    (hK : IsCompact K) :
    IsCompact {p : ExtSimplex l × (ℕ → ℝ) | p.1 ∈ K ∧ p.2 ∈ doublePoints X j (u p.1)} := by
  set P := {p : ExtSimplex l × (ℕ → ℝ) | p.1 ∈ K ∧ (u p.1, (p.2, (0 : ℕ → ℝ))) ∈
    X.toStructuredShape.linkVectors (Fin.last k) j}
  have hP : IsCompact P := isCompact_stratumPoints hu j hK
  have hentry : ∀ i, Continuous fun p : ExtSimplex l × (ℕ → ℝ) ↦ |p.2 i| := fun i ↦
    ((continuous_apply i).comp continuous_snd).abs
  choose b hb using fun i : ℕ ↦ (hP.image (hentry i)).bddAbove
  have hfold : Continuous fun p : ExtSimplex l × (ℕ → ℝ) ↦ (p.1, foldSeq (k - (j : ℕ)) p.2) := by
    refine continuous_fst.prodMk (continuous_pi fun i ↦ ?_)
    simp only [foldSeq]
    split_ifs
    · exact continuous_abs.comp ((continuous_apply i).comp continuous_snd)
    · exact (continuous_apply i).comp continuous_snd
  refine (hK.prod (isCompact_univ_pi fun i ↦
    isCompact_Icc (a := -b i) (b := b i))).of_isClosed_subset ?_ fun p hp ↦
      ⟨hp.1, fun i _ ↦ abs_le.1 ?_⟩
  · exact hP.isClosed.preimage hfold
  · have := hb i ⟨(p.1, foldSeq (k - (j : ℕ)) p.2), ⟨hp.1, hp.2⟩, rfl⟩
    simp only [foldSeq] at this
    split_ifs at this
    · rwa [abs_abs] at this
    · exact this

/-- **The inverse of a smoothing map.** A smoothing map of the vectors of the fibres over a
continuous family of frames has a continuous inverse on its image. -/
theorem exists_continuousOn_inverse {β : ExtSimplex l → X.TopFrame}
    (hβ : Continuous fun s ↦ (β s).proj) {j : Fin (k + 1)}
    {G : Set ((ExtSimplex l × PointVector) × PointVector)}
    (h : IsSmoothingMap k (X.smoothingDomain β j) G) :
    ∃ τ : ExtSimplex l × PointVector → PointVector,
      ContinuousOn τ ((fun w ↦ (w.1.1, w.2)) '' G) ∧ ∀ w ∈ G, τ (w.1.1, w.2) = w.1.2 := by
  classical
  obtain ⟨σ, hG, -, hinj, -, hsm⟩ := h
  let τ : ExtSimplex l × PointVector → PointVector := fun y ↦
    if hy : ∃ q, ((y.1, q), y.2) ∈ G then hy.choose else 0
  have hτ : ∀ w ∈ G, τ (w.1.1, w.2) = w.1.2 := by
    rintro ⟨⟨s, q⟩, y⟩ hw
    have hex : ∃ q, ((s, q), y) ∈ G := ⟨q, hw⟩
    show τ (s, y) = q
    rw [show τ (s, y) = hex.choose from dif_pos hex]
    have h' := hex.choose_spec
    obtain ⟨p, hp, he⟩ := (Set.ext_iff.1 hG _).1 hw
    obtain ⟨p', hp', he'⟩ := (Set.ext_iff.1 hG _).1 h'
    obtain ⟨rfl, h1⟩ := Prod.mk.inj he
    obtain ⟨h2, h3⟩ := Prod.mk.inj he'
    have h4 : p'.1 = s := congrArg Prod.fst h2
    have := congrArg Prod.snd (hinj hp' hp (Prod.ext h4 (h3.trans h1.symm)))
    rw [h2] at this
    exact this
  refine ⟨τ, ?_, hτ⟩
  rintro ⟨s₀, y₀⟩ hy₀
  obtain ⟨U, hU, hsU, M, N, Ψ, hΨ, hσ⟩ := hsm s₀
  obtain ⟨K, hK, hKc, hKU, r, hh, hg, ψ, C, hC, hCc, hsmul, hψc, hdψc, hspec⟩ :=
    exists_local_parametrisation (X := X) hβ j s₀ (hU.mem_nhds hsU)
  -- the composite and its derivative along the fibre
  let Φ : ExtSimplex l × (Fin r → ℝ) → Fin N → ℝ := fun p ↦ Ψ p.1 (padTo r M (ψ p.1 p.2))
  let L : ExtSimplex l × (Fin r → ℝ) → (Fin r → ℝ) →L[ℝ] (Fin N → ℝ) := fun p ↦
    (fderiv ℝ (Ψ p.1) (padTo r M (ψ p.1 p.2))).comp ((padTo r M).comp (fderiv ℝ (ψ p.1) p.2))
  have hsmooth := isSmoothAlongFibres_of_isSmoothFamily hΨ
  have hinner : ContinuousOn
      (fun p : ExtSimplex l × (Fin r → ℝ) ↦ (padTo r M (ψ p.1 p.2), p.1)) (K ×ˢ univ) :=
    ((padTo r M).continuous.comp_continuousOn hψc).prodMk continuousOn_fst
  have hmaps : MapsTo (fun p : ExtSimplex l × (Fin r → ℝ) ↦ (padTo r M (ψ p.1 p.2), p.1))
      (K ×ˢ univ) (univ ×ˢ U) := fun p hp ↦ ⟨mem_univ _, hKU hp.1⟩
  have hΦc : ContinuousOn Φ (K ×ˢ univ) := hsmooth.continuousOn.comp hinner hmaps
  have hLc : ContinuousOn L (K ×ˢ univ) :=
    ((hsmooth.fibreDeriv (isOpen_univ.prod hU)).continuousOn.comp hinner hmaps).clm_comp
      (continuousOn_const.clm_comp hdψc)
  have hval : ∀ s ∈ K, ∀ e v, (e, v) ∈ C →
      (s, hh (s, (extendZero r e, extendZero r v))) ∈ X.smoothingDomain β j ∧
      σ (s, hh (s, (extendZero r e, extendZero r v))) =
        (extendZero N (Φ (s, e)), extendZero N (L (s, e) v)) := by
    intro s hs e v hev
    obtain ⟨h1, h2, -⟩ := (hspec s hs).1 e v hev
    refine ⟨h1, ?_⟩
    obtain ⟨e₂, v₂, he, hy⟩ := hσ (s, hh (s, (extendZero r e, extendZero r v))) h1 (hKU hs)
    rw [hy]
    obtain ⟨h3, h4⟩ := Prod.mk.inj (h2.symm.trans he)
    have e3 : e₂ = padTo r M (ψ s e) := funext fun i ↦ by
      rw [padTo_apply, h3]
      exact (Generic.extendZero_val _ i).symm
    have e4 : v₂ = padTo r M (fderiv ℝ (ψ s) e v) := funext fun i ↦ by
      rw [padTo_apply, h4]
      exact (Generic.extendZero_val _ i).symm
    rw [e3, e4]
    rfl
  -- the vectors are moved injectively
  have hne : ∀ s ∈ K, ∀ e v, (e, v) ∈ C → L (s, e) v = 0 → v = 0 := by
    intro s hs e v hev h0
    have hzero : (e, (0 : Fin r → ℝ)) ∈ C := by simpa using hsmul e v hev 0
    obtain ⟨hd, hy⟩ := hval s hs e v hev
    obtain ⟨hd', hy'⟩ := hval s hs e 0 hzero
    have heq := congrArg Prod.snd (hinj hd hd' (Prod.ext rfl
      (hy.trans ((by rw [map_zero, h0] : (extendZero N (Φ (s, e)), extendZero N (L (s, e) v)) =
        (extendZero N (Φ (s, e)), extendZero N (L (s, e) 0))).trans hy'.symm))))
    have hl := congrArg (fun z ↦ hg (s, z)) heq
    rw [((hspec s hs).1 e v hev).2.2, ((hspec s hs).1 e 0 hzero).2.2] at hl
    exact extendZero_injective r (congrArg Prod.snd hl)
  obtain ⟨c, hc, hcb⟩ : ∃ c > 0, ∀ s ∈ K, ∀ e v, (e, v) ∈ C → c * ‖v‖ ≤ ‖L (s, e) v‖ := by
    let T := K ×ˢ (C ∩ Prod.snd ⁻¹' Metric.sphere (0 : Fin r → ℝ) 1)
    have hT : IsCompact T := hKc.prod
      ((hCc.prod (isCompact_sphere (0 : Fin r → ℝ) 1)).of_isClosed_subset
        (hC.inter (Metric.isClosed_sphere.preimage continuous_snd))
        fun q hq ↦ ⟨⟨q, hq.1, rfl⟩, hq.2⟩)
    have hnorm : ContinuousOn
        (fun q : ExtSimplex l × ((Fin r → ℝ) × (Fin r → ℝ)) ↦ ‖L (q.1, q.2.1) q.2.2‖) T :=
      ((hLc.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
        fun q hq ↦ ⟨hq.1, mem_univ _⟩).clm_apply continuous_snd.snd.continuousOn).norm
    have hpos : ∀ q ∈ T, 0 < ‖L (q.1, q.2.1) q.2.2‖ := by
      rintro ⟨s, e, v⟩ ⟨hs, hev, hv⟩
      refine norm_pos_iff.2 fun h0 ↦ ?_
      simp [hne s hs e v hev h0] at hv
    obtain ⟨c, hc, hcb⟩ := hT.exists_forall_le' hnorm hpos
    refine ⟨c, hc, fun s hs e v hev ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    have := hcb (s, (e, ‖v‖⁻¹ • v)) ⟨hs, hsmul e v hev _, by simp [norm_smul, hv]⟩
    rw [map_smul, norm_smul, norm_inv, norm_norm] at this
    rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hv), mul_comm] at this
  -- near the image the preimage is bounded
  let res : (ℕ → ℝ) → Fin N → ℝ := fun w i ↦ w i
  have hres : Continuous res := continuous_pi fun i ↦ continuous_apply _
  set R := ‖res y₀.2‖ + 1
  let F : ExtSimplex l × ((Fin r → ℝ) × (Fin r → ℝ)) → ExtSimplex l × PointVector := fun q ↦
    (q.1, (extendZero N (Φ (q.1, q.2.1)), extendZero N (L (q.1, q.2.1) q.2.2)))
  let T := K ×ˢ (C ∩ Prod.snd ⁻¹' Metric.closedBall (0 : Fin r → ℝ) (R / c))
  have hT : IsCompact T := hKc.prod
    ((hCc.prod (isCompact_closedBall (0 : Fin r → ℝ) (R / c))).of_isClosed_subset
      (hC.inter (Metric.isClosed_closedBall.preimage continuous_snd))
      fun q hq ↦ ⟨⟨q, hq.1, rfl⟩, hq.2⟩)
  have hextc : ∀ m, Continuous (extendZero m) := fun m ↦ continuous_pi fun i ↦ by
    unfold extendZero
    split_ifs <;> fun_prop
  have hpair : MapsTo (fun q : ExtSimplex l × ((Fin r → ℝ) × (Fin r → ℝ)) ↦ (q.1, q.2.1)) T
      (K ×ˢ univ) := fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hpairc : Continuous fun q : ExtSimplex l × ((Fin r → ℝ) × (Fin r → ℝ)) ↦ (q.1, q.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hF : ContinuousOn F T := continuousOn_fst.prodMk
    (((hextc N).comp_continuousOn (hΦc.comp hpairc.continuousOn hpair)).prodMk
      ((hextc N).comp_continuousOn
        ((hLc.comp hpairc.continuousOn hpair).clm_apply continuous_snd.snd.continuousOn)))
  have hg' : ContinuousOn (fun q : ExtSimplex l × ((Fin r → ℝ) × (Fin r → ℝ)) ↦
      (extendZero r (ψ q.1 q.2.1), extendZero r (fderiv ℝ (ψ q.1) q.2.1 q.2.2))) T :=
    ((hextc r).comp_continuousOn (hψc.comp hpairc.continuousOn hpair)).prodMk
      ((hextc r).comp_continuousOn
        ((hdψc.comp hpairc.continuousOn hpair).clm_apply continuous_snd.snd.continuousOn))
  have hcomp : ∀ q ∈ T, τ (F q) =
      (extendZero r (ψ q.1 q.2.1), extendZero r (fderiv ℝ (ψ q.1) q.2.1 q.2.2)) := by
    rintro ⟨s, e, v⟩ ⟨hs, hev, -⟩
    obtain ⟨hd, hy⟩ := hval s hs e v hev
    have := hτ ((s, hh (s, (extendZero r e, extendZero r v))),
      σ (s, hh (s, (extendZero r e, extendZero r v)))) (hG ▸ ⟨_, hd, rfl⟩)
    rw [hy] at this
    exact this.trans ((hspec s hs).1 e v hev).2.1
  obtain ⟨K₀, hK₀K, hK₀, hsK₀⟩ := mem_nhds_iff.1 hK
  let W : Set (ExtSimplex l × PointVector) := {y | y.1 ∈ K₀ ∧ ‖res y.2.2‖ < R}
  have hW : IsOpen W := (hK₀.preimage continuous_fst).inter
    (isOpen_lt (hres.comp continuous_snd.snd).norm continuous_const)
  have hW₀ : (s₀, y₀) ∈ W := ⟨hsK₀, lt_add_one _⟩
  refine (continuousWithinAt_inter (hW.mem_nhds hW₀)).1
    (((continuousOn_image_of_comp_eq hT hF hg' hcomp).mono ?_) _ ⟨hy₀, hW₀⟩)
  rintro ⟨s, y⟩ ⟨⟨⟨⟨s', q⟩, y'⟩, hw, hwe⟩, hsK, hyR⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwe
  rw [hG] at hw
  obtain ⟨p, hp, hpe⟩ := hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
  obtain ⟨e, v, hev, hq⟩ := (hspec s' (hK₀K hsK)).2 q hp
  obtain ⟨-, hy⟩ := hval s' (hK₀K hsK) e v hev
  rw [← hq] at hy
  refine ⟨(s', (e, v)), ⟨hK₀K hsK, hev, mem_closedBall_zero_iff.2 ?_⟩, Prod.ext rfl hy.symm⟩
  rw [le_div_iff₀ hc, mul_comm]
  refine (hcb s' (hK₀K hsK) e v hev).trans (le_of_eq_of_le ?_ hyR.le)
  congr 1
  funext i
  show L (s', e) v i = (σ (s', q)).2 i
  rw [hy]
  show L (s', e) v i = extendZero N (L (s', e) v) i
  exact (Generic.extendZero_val _ i).symm

variable {C : Set (ExtSimplex l)} {N : ℕ} {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}

/-- The points of the doubles moved by a move over a compact set of parameters form a compact
set. -/
theorem IsMove.isCompact_image (h : IsMove X u C N σ) (hu : Continuous u) (j : Fin (k + 1))
    {K : Set (ExtSimplex l)} (hK : IsCompact K) (hKC : K ⊆ C) :
    IsCompact ((fun p : ExtSimplex l × (ℕ → ℝ) ↦ (p.1, σ j p.1 p.2)) ''
      {p | p.1 ∈ K ∧ p.2 ∈ doublePoints X j (u p.1)}) := by
  refine (isCompact_doublePoints hu j hK).image_of_continuousOn
    (continuousOn_fst.prodMk fun p hp ↦ ?_)
  obtain ⟨U, hU, hsU, M, Ψ, -, hΨ, hspec⟩ := h.smooth j p.1 (hKC hp.1)
  let res : (ℕ → ℝ) → Fin M → ℝ := fun w i ↦ w i
  have hres : Continuous res := continuous_pi fun i ↦ continuous_apply _
  have hext : Continuous (extendZero N) := continuous_pi fun i ↦ by
    unfold extendZero
    split_ifs <;> fun_prop
  have hcont : ContinuousOn (fun q : ExtSimplex l × (ℕ → ℝ) ↦ extendZero N (Ψ q.1 (res q.2)))
      {q | q.1 ∈ U ∩ C} :=
    hext.comp_continuousOn ((isSmoothAlongFibres_of_isSmoothFamily hΨ).continuousOn.comp
      ((hres.comp continuous_snd).prodMk continuous_fst).continuousOn
      fun q hq ↦ ⟨mem_univ _, hq⟩)
  refine (continuousWithinAt_inter ((hU.preimage continuous_fst).mem_nhds hsU)).1
    ((hcont.mono (fun q hq ↦ ⟨hq.2, hKC hq.1.1⟩ : {p : ExtSimplex l × (ℕ → ℝ) | p.1 ∈ K ∧
      p.2 ∈ doublePoints X j (u p.1)} ∩ Prod.fst ⁻¹' U ⊆ {q | q.1 ∈ U ∩ C})).congr
      (fun q hq ↦ ?_) p ⟨hp, hsU⟩)
  obtain ⟨hM, hval⟩ := hspec q.1 ⟨hq.2, hKC hq.1.1⟩
  obtain ⟨f, hf⟩ := hM q.2 hq.1.2
  have hr : res q.2 = f := by
    funext i
    show q.2 i = f i
    rw [hf]
    exact dif_pos i.2
  show σ j q.1 q.2 = extendZero N (Ψ q.1 (res q.2))
  rw [hr, ← (hval f (hf ▸ hq.1.2)).1, ← hf]

end CobordismSingularities.StrataSmoothing
