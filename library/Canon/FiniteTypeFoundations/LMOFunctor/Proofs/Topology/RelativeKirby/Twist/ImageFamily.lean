/-
Images of a family of framed tangles under maps that are smooth near the tangles.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Configuration
import Canon.Lemmas.StatementNotions.BlowDown.TwistedTangle
import Canon.Lemmas.Tangle.Components

/-!
# Images along a family

A map that is smooth and injective only near a framed tangle, such as a twist, still has an image
of the tangle.  If a family of tangles and a family of such maps are given, the images move by an
isotopy.

## Main results

* `StatementNotions.BlowDown.IsImageUnder.exists_of_family`
-/

open Set Filter Topology Function Real
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

open StatementNotions.BlowDown

/-- The coordinate space of three real numbers. -/
private abbrev P3 : Type := ℝ × ℝ × ℝ

variable {a k : ℕ}

/-- The pairs of times and points of a family of tangles with times in `[0, 1]` form a compact
set. -/
theorem isCompact_familyCarrier {F : ℝ → TangleB a k} (hF : TangleB.IsSmoothFamily F) :
    IsCompact {q : ℝ × P3 | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ (F q.1).carrier} := by
  have e : {q : ℝ × P3 | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ (F q.1).carrier} =
      (⋃ i, (fun q : ℝ × ℝ => (q.1, (F q.1).arc i q.2)) '' Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∪
        ⋃ j, (fun q : ℝ × ℝ => (q.1, (F q.1).circle j q.2)) '' Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨u, p⟩
    simp only [TangleB.carrier, mem_ofPred_eq, mem_union, mem_iUnion, mem_image, mem_range,
      mem_prod, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨hu, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩⟩
      · exact Or.inl ⟨i, u, t, ⟨hu, ht⟩, rfl, rfl⟩
      · exact Or.inr ⟨j, u, Int.fract t, ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl,
          (F u).circle_fract j t⟩
    · rintro (⟨i, u', t, ⟨hu, ht⟩, rfl, rfl⟩ | ⟨j, u', t, ⟨hu, ht⟩, rfl, rfl⟩)
      · exact ⟨hu, Or.inl ⟨i, t, ht, rfl⟩⟩
      · exact ⟨hu, Or.inr ⟨j, t, rfl⟩⟩
  rw [e]
  exact (isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image
      (continuous_fst.prodMk (hF.2.2.1 i).continuous)).union
    (isCompact_iUnion fun j => (isCompact_Icc.prod isCompact_Icc).image
      (continuous_fst.prodMk (hF.2.2.2 j).continuous))

/-- **Images along a family.**  Let the tangles `F u` lie in the open set of the times and points
where the maps `f u` form a smooth family, are injective with injective differentials and map
the open box to itself, and let the maps be the identity near the end points.  Then an image
of `F 0` under `f 0` moves by an isotopy to an image of `F 1` under `f 1`. -/
theorem _root_.StatementNotions.BlowDown.IsImageUnder.exists_of_family {F : ℝ → FramedTangleB a k}
    (hF : FramedTangleB.IsSmoothFamily F)
    (hE : TangleB.HasFixedEnds fun s => (F s).toTangleB) {f : ℝ → P3 → P3} {U : Set (ℝ × P3)}
    (hU : IsOpen U) (hFU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ (F u).carrier, (u, p) ∈ U)
    (hf : ContDiffOn ℝ ∞ (uncurry f) U) (hinj : ∀ u, InjOn (f u) {p | (u, p) ∈ U})
    (hd : ∀ u p, (u, p) ∈ U → Injective (fderiv ℝ (f u) p))
    (hmem : ∀ u p, (u, p) ∈ U → p ∈ TangleB.openBox (F 0).width (F 0).height →
      f u p ∈ TangleB.openBox (F 0).width (F 0).height)
    (hend : ∀ u, ∀ p ∈ TangleB.endLines (F 0).width (F 0).height, f u =ᶠ[𝓝 p] id)
    {R' : FramedTangleB a k} (h0 : IsImageUnder (f 0) (F 0) R') :
    ∃ R'', IsImageUnder (f 1) (F 1) R'' ∧ R'.FixedEndIsotopic R'' := by
  have hw : ∀ s, (F s).width = (F 0).width := hF.1.1
  have hh : ∀ s, (F s).height = (F 0).height := hF.1.2.1
  have hK := isCompact_familyCarrier hF.1
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_eventuallyEq (f := uncurry f) hK
    (mem_of_superset (hU.mem_nhdsSet.2 fun q hq => hFU q.1 hq.1 q.2 hq.2)
      fun q hq => hf.contDiffAt (hU.mem_nhds hq))
  -- on the tangles the global maps are the given ones
  have hgev : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ (F u).carrier, (fun q => g (u, q)) =ᶠ[𝓝 p] f u :=
    fun u hu p hp => ((eventually_nhdsSet_iff_forall.1 hgf) (u, p) ⟨hu, hp⟩).filter_mono le_rfl
      |> fun h => (Continuous.prodMk_right u).continuousAt.eventually h
  have hgd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ (F u).carrier,
      fderiv ℝ (fun q => g (u, q)) p = fderiv ℝ (f u) p :=
    fun u hu p hp => (hgev u hu p hp).fderiv_eq
  have hgu : ∀ u, ContDiff ℝ ∞ fun q => g (u, q) := fun u =>
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hgD : ContDiff ℝ ∞ fun q : ℝ × P3 × P3 => fderiv ℝ (fun x => g (q.1, x)) q.2.1 q.2.2 := by
    have h : ContDiff ℝ ∞ fun q : ℝ × P3 => fderiv ℝ (fun x => g (q.1, x)) q.2 :=
      ContDiff.fderiv (f := fun (q : ℝ × P3) x => g (q.1, x)) (g := fun q : ℝ × P3 => q.2)
        (hg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd le_rfl
    exact (h.comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_apply contDiff_snd.snd
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, (F u).IsCarriedBy (fun q => g (u, q))
      fun q => fderiv ℝ (fun x => g (u, x)) q.1 q.2 := by
    intro u hu
    have hoc : ∀ q ∈ (F u).toTangleB.orientedCarrier, q.1 ∈ (F u).carrier ∧ q.2 ≠ 0 := by
      rintro _ (⟨i, t, ht, c, hc, rfl⟩ | ⟨j, t, c, hc, rfl⟩)
      · exact ⟨(F u).toTangleB.arc_mem_carrier i ht,
          smul_ne_zero hc.ne' ((F u).arc_deriv_ne_zero i t ht)⟩
      · exact ⟨(F u).toTangleB.circle_mem_carrier j t,
          smul_ne_zero hc.ne' ((F u).circle_deriv_ne_zero j t)⟩
    have hD : ∀ q ∈ (F u).toTangleB.orientedCarrier,
        Injective (fderiv ℝ (fun x => g (u, x)) q.1) := fun q hq => by
      rw [hgd u hu _ (hoc q hq).1]
      exact hd u _ (hFU u hu _ (hoc q hq).1)
    have he : ∀ p ∈ TangleB.endLines (F u).width (F u).height, p ∈ (F u).carrier →
        (fun q => g (u, q)) =ᶠ[𝓝 p] id := fun p hp hpc => by
      rw [hw, hh] at hp
      exact (hgev u hu p hpc).trans (hend u p hp)
    refine ⟨⟨hgu u, fun p hp q hq h => ?_, fun q hq h => (hoc q hq).2 ?_, fun p hp hpb => ?_,
      fun i => ?_, fun i => ?_⟩, ?_, fun p ν v hν hv r h => ?_, fun i => ?_, fun i => ?_⟩
    · have h : f u p = f u q :=
        ((hgev u hu p hp).self_of_nhds).symm.trans (h.trans (hgev u hu q hq).self_of_nhds)
      exact hinj u (hFU u hu p hp) (hFU u hu q hq) h
    · exact hD q hq (by rw [h, map_zero])
    · show g (u, p) ∈ _
      rw [show g (u, p) = f u p from (hgev u hu p hp).self_of_nhds, hw, hh]
      rw [hw, hh] at hpb
      exact hmem u p (hFU u hu p hp) hpb
    · exact (he _ ((F u).arc_zero_mem i) ((F u).toTangleB.arc_mem_carrier i ⟨le_rfl, zero_le_one⟩)
        ).self_of_nhds
    · exact (he _ ((F u).arc_one_mem i) ((F u).toTangleB.arc_mem_carrier i ⟨zero_le_one, le_rfl⟩)
        ).self_of_nhds
    · exact hgD.comp (contDiff_const.prodMk contDiff_id)
    · have e : ν = r • v := hD _ hv (h.trans (map_smul _ r v).symm)
      exact (F u).ne_smul_of_mem_framing hν hv r e
    · show fderiv ℝ (fun x => g (u, x)) ((F u).arc i 0) (0, -1, 0) = (0, -1, 0)
      rw [(he _ ((F u).arc_zero_mem i)
        ((F u).toTangleB.arc_mem_carrier i ⟨le_rfl, zero_le_one⟩)).fderiv_eq, fderiv_id]
      rfl
    · show fderiv ℝ (fun x => g (u, x)) ((F u).arc i 1) (0, -1, 0) = (0, -1, 0)
      rw [(he _ ((F u).arc_one_mem i)
        ((F u).toTangleB.arc_mem_carrier i ⟨zero_le_one, le_rfl⟩)).fderiv_eq, fderiv_id]
      rfl
  have hσ : ∀ s : ℝ, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hσs : ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothTransition q.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hσF : ContDiff ℝ ∞ fun q : ℝ × ℝ => (smoothTransition q.1, q.2) := hσs.prodMk contDiff_snd
  let K : ℝ → FramedTangleB a k := fun s => (hc _ (hσ s)).image
  refine ⟨(hc 1 ⟨zero_le_one, le_rfl⟩).image, ⟨⟨rfl, rfl⟩, fun i t ht => ?_, fun j t => ?_⟩, K,
    ⟨TangleB.IsSmoothFamily.of_forall (fun s => (hw _).trans (hw _).symm)
      (fun s => (hh _).trans (hh _).symm) (fun i => ?_) (fun j => ?_), fun i => ?_, fun j => ?_⟩,
    TangleB.HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_), ?_, ?_⟩
  · have hp := (F 1).toTangleB.arc_mem_carrier i ht
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact ⟨(hgev 1 h1 _ hp).self_of_nhds, DFunLike.congr_fun (hgd 1 h1 _ hp) _⟩
  · have hp := (F 1).toTangleB.circle_mem_carrier j t
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact ⟨(hgev 1 h1 _ hp).self_of_nhds, DFunLike.congr_fun (hgd 1 h1 _ hp) _⟩
  · exact hg.comp (hσs.prodMk ((hF.1.2.2.1 i).comp hσF))
  · exact hg.comp (hσs.prodMk ((hF.1.2.2.2 j).comp hσF))
  · exact hgD.comp (hσs.prodMk (((hF.1.2.2.1 i).comp hσF).prodMk ((hF.2.1 i).comp hσF)))
  · exact hgD.comp (hσs.prodMk (((hF.1.2.2.2 j).comp hσF).prodMk ((hF.2.2 j).comp hσF)))
  · show g (_, (F _).arc i 0) = g (_, (F _).arc i 0)
    have e := fun s => (hc _ (hσ s)).toTangleB.arc_zero i
    exact (e s).trans ((((hE _ i).1.trans (hE _ i).1.symm)).trans (e 0).symm)
  · show g (_, (F _).arc i 1) = g (_, (F _).arc i 1)
    have e := fun s => (hc _ (hσ s)).toTangleB.arc_one i
    exact (e s).trans ((((hE _ i).2.trans (hE _ i).2.symm)).trans (e 0).symm)
  · have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hK0 : K 0 = (hc 0 h00).image := by
      simp only [K, smoothTransition.zero]
    rw [hK0]
    refine FramedTangleB.isReparam_of_eqOn h0.size_eq.1 h0.size_eq.2 (fun i t ht => ?_)
      (fun j t => ?_) (fun i t ht => ?_) fun j t => ?_
    · exact ((hgev 0 h00 _ ((F 0).toTangleB.arc_mem_carrier i ht)).self_of_nhds).trans
        (h0.arc i t ht).1.symm
    · exact ((hgev 0 h00 _ ((F 0).toTangleB.circle_mem_carrier j t)).self_of_nhds).trans
        (h0.circle j t).1.symm
    · exact (DFunLike.congr_fun (hgd 0 h00 _ ((F 0).toTangleB.arc_mem_carrier i ht)) _).trans
        (h0.arc i t ht).2.symm
    · exact (DFunLike.congr_fun (hgd 0 h00 _ ((F 0).toTangleB.circle_mem_carrier j t)) _).trans
        (h0.circle j t).2.symm
  · have e : K 1 = (hc 1 ⟨zero_le_one, le_rfl⟩).image := by
      simp only [K, smoothTransition.one]
    rw [e]
    exact FramedTangleB.IsReparam.refl _

end FiniteTypeFoundations.RelativeKirby

end
