import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Vectors

/-!
# Nearby points of the links of a datum have nearby representatives

The label over a point of a link is that which the bundle of links gives the zero vector, so it
moves continuously, and frames over nearby labels may be chosen continuously through a given one;
the vectors of the representatives with these frames move continuously with them.

## Main results

* `CobordismSingularities.Collar.eventually_rep_ofShape`: nearby points have nearby
  representatives.
-/

open Bundle Set Filter HigherBord Canon.Bordism
open CobordismSingularities.Structured.Excision
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} (X : StructuredSingularityDatum n k) {I : Fin k}

/-- The label of a representative moves continuously with the point and the frame. -/
theorem exists_continuous_label (j : Fin ((I : ℕ) + 1)) :
    ∃ b : {x : (ofShape X.toStructuredShape).Frame I.succ × (ℕ → ℝ) |
        ∃ r, (x.2, r) ∈ (ofShape X.toStructuredShape).link I x.1 j} →
          (X.bundle (j.castLE (Nat.succ_le_succ I.isLt.le))).Base,
      Continuous b ∧ ∀ x r, (x.1.2, r) ∈ (ofShape X.toStructuredShape).link I x.1.1 j →
        (labelOf X.toStructuredShape r).proj = b x := by
  set S := {x : (ofShape X.toStructuredShape).Frame I.succ × (ℕ → ℝ) |
    ∃ r, (x.2, r) ∈ (ofShape X.toStructuredShape).link I x.1 j}
  obtain ⟨F, hFc, hFeq⟩ := (X.isLinkBundle I).1 j
  let src : S → PointVector × (ℝ × (X.bundle I.succ).Total) := fun x ↦
    ((x.1.2, (0 : ℕ → ℝ)), ((0 : ℝ), ⟨OrthonormalFrameB.proj x.1.1,
      (OrthonormalFrameB.basis x.1.1).repr.symm 0⟩))
  have hsrc : Continuous src := by
    refine ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const).prodMk
      (continuous_const.prodMk ?_)
    simp only [map_zero]
    exact (Trivialization.continuous_zeroSection ℝ
      (F := EuclideanSpace ℝ (Fin (n - (I.succ : ℕ)))) (E := (X.bundle I.succ).Fiber)).comp
        (OrthonormalFrameB.continuous_proj.comp (continuous_fst.comp continuous_subtype_val))
  have hlink : ∀ (x : S) (r), (x.1.2, r) ∈ (ofShape X.toStructuredShape).link I x.1.1 j →
      ∃ a : Fin (n - (j : ℕ)) → ℝ, (src x, (⟨(labelOf X.toStructuredShape r).proj,
        ∑ q, a q • (labelOf X.toStructuredShape r).basis q⟩ :
          (X.bundle (j.castLE (Nat.succ_le_succ I.isLt.le))).Total)) ∈ X.link I j := fun x r hr ↦
    (exists_frameComb_eq X hr 0 0 (u := 0) ((exists_link_iff X).1 ⟨r, hr⟩)).imp fun _ h ↦ h.2
  have hmem : ∀ x, src x ∈ Prod.fst '' X.link I j := fun x ↦
    let ⟨r, hr⟩ := x.2
    let ⟨_, ha⟩ := hlink x r hr
    ⟨_, ha, rfl⟩
  refine ⟨fun x ↦ (F ⟨src x, hmem x⟩).proj,
    (FiberBundle.continuous_proj _ _).comp (hFc.comp (hsrc.subtype_mk hmem)), fun x r hr ↦ ?_⟩
  obtain ⟨a, ha⟩ := hlink x r hr
  rw [show X.link I j = _ from hFeq] at ha
  obtain ⟨q, hq⟩ := ha
  obtain ⟨h1, h2⟩ := Prod.mk.inj hq
  exact (congrArg TotalSpace.proj ((congrArg F (Subtype.ext h1.symm)).trans h2)).symm

/-- **Nearby points have nearby representatives.** -/
theorem eventually_rep_ofShape {f : (ofShape X.toStructuredShape).Frame I.succ}
    {j : Fin ((I : ℕ) + 1)} {e : ℕ → ℝ}
    {r : StratumRep (ofShape X.toStructuredShape) (j.castLE (Nat.succ_le_succ I.isLt.le))}
    (hr : (e, r) ∈ (ofShape X.toStructuredShape).link I f j) :
    ∀ V ∈ 𝓝 r,
      ∀ᶠ x in 𝓝[{x : (ofShape X.toStructuredShape).Frame I.succ × (ℕ → ℝ) |
        ∃ r, (x.2, r) ∈ (ofShape X.toStructuredShape).link I x.1 j}] (f, e),
          ∃ r' ∈ V, (x.2, r') ∈ (ofShape X.toStructuredShape).link I x.1 j := by
  intro V hV
  set S := {x : (ofShape X.toStructuredShape).Frame I.succ × (ℕ → ℝ) |
    ∃ r, (x.2, r) ∈ (ofShape X.toStructuredShape).link I x.1 j}
  let jj := j.castLE (Nat.succ_le_succ I.isLt.le)
  obtain ⟨b, hb, hblabel⟩ := exists_continuous_label X j
  obtain ⟨G, hG, hGvec⟩ := continuous_vec_ofShape X I j
  let x₀ : S := ⟨(f, e), r, hr⟩
  obtain ⟨U, hU, hy₀, S₀, hS₀⟩ := OrthonormalFrameB.exists_continuousOn_frames
    (n := n - (jj : ℕ)) (E := (X.bundle jj).Fiber) (labelOf X.toStructuredShape r).proj
  let g := frameMatrix (S₀ (labelOf X.toStructuredShape r).proj)
    (labelOf X.toStructuredShape r).basis
  let fr : (X.bundle jj).Base → OrthonormalFrameB (n - (jj : ℕ)) (X.bundle jj).Fiber :=
    fun y ↦ g • OrthonormalFrameB.mk y (S₀ y)
  have hfr₀ : fr (b x₀) = labelOf X.toStructuredShape r := by
    rw [← hblabel x₀ r hr]
    exact congrArg (OrthonormalFrameB.mk _) (rotateBasis_frameMatrix _ _)
  have hfr : ContinuousOn fr U := by
    refine Continuous.comp_continuousOn (continuous_const_smul g) ?_
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine OrthonormalFrameB.isInducing_toProd.continuous_iff.2 ?_
    exact continuous_subtype_val.prodMk (continuous_pi fun i ↦
      continuousOn_iff_continuous_domRestrict.1 (hS₀ i))
  have hbx₀ : b x₀ ∈ U := hblabel x₀ r hr ▸ hy₀
  have hrep : ∀ x : S, ∃ r', (x.1.2, r') ∈ (ofShape X.toStructuredShape).link I x.1.1 j ∧
      r'.frame = fr (b x) := fun x ↦ by
    obtain ⟨R, hR⟩ := x.2
    have htrans : ∀ (p : OrthonormalFrameB (n - (jj : ℕ)) (X.bundle jj).Fiber)
        (B : OrthonormalBasis (Fin (n - (jj : ℕ))) ℝ ((X.bundle jj).Fiber p.proj)),
        frameMatrix p.basis B • p = OrthonormalFrameB.mk p.proj B := fun p B ↦
      congrArg (OrthonormalFrameB.mk p.proj) (rotateBasis_frameMatrix _ _)
    let h := frameMatrix (labelOf X.toStructuredShape R).basis
      (rotateBasis g (S₀ (labelOf X.toStructuredShape R).proj))
    refine ⟨_, (ofShape X.toStructuredShape).smul_mem_link I x.1.1 j h x.1.2 R hR, ?_⟩
    rw [← hblabel x R hR]
    exact htrans (labelOf X.toStructuredShape R) _
  choose R' hR' hRf using hrep
  have hpt : ∀ x : S, ((x.1, (R' x).frame)) ∈
      {x : ((ofShape X.toStructuredShape).Frame I.succ × (ℕ → ℝ)) ×
        (ofShape X.toStructuredShape).Frame jj |
          ∃ r, (x.1.2, r) ∈ (ofShape X.toStructuredShape).link I x.1.1 j ∧ r.frame = x.2} :=
    fun x ↦ ⟨R' x, hR' x, rfl⟩
  have hframe : ContinuousAt (fun x : S ↦ (R' x).frame) x₀ := by
    have h : ContinuousAt (fun x : S ↦ fr (b x)) x₀ :=
      (hfr.continuousAt (hU.mem_nhds hbx₀)).comp hb.continuousAt
    exact h.congr (Eventually.of_forall fun x ↦ (hRf x).symm)
  have hvec : ContinuousAt (fun x : S ↦ G (x.1, (R' x).frame)) x₀ := by
    have h := (continuous_subtype_val.continuousAt.prodMk hframe)
    exact (hG _ (hpt x₀)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hpt⟩)
  have hR₀ : ((R' x₀).frame, (R' x₀).vec) = (r.frame, r.vec) := by
    have h1 : (R' x₀).frame = r.frame := (hRf x₀).trans hfr₀
    exact Prod.ext h1 ((hGvec _ _ _ (hR' x₀)).trans (by rw [h1, ← hGvec _ _ _ hr]))
  have hR : Tendsto R' (𝓝 x₀) (𝓝 r) := by
    refine (Topology.IsInducing.tendsto_nhds_iff (g := fun r :
      StratumRep (ofShape X.toStructuredShape) jj ↦ (r.frame, r.vec)) ⟨rfl⟩).2 ?_
    rw [← hR₀]
    refine Tendsto.congr (f₁ := fun x : S ↦ ((R' x).frame, G (x.1, (R' x).frame)))
      (fun x ↦ Prod.ext rfl (hGvec _ _ _ (hR' x)).symm) ?_
    rw [show (R' x₀).vec = G (x₀.1, (R' x₀).frame) from hGvec _ _ _ (hR' x₀)]
    exact hframe.prodMk hvec
  rw [nhdsWithin_eq_map_subtype_coe (show (f, e) ∈ S from ⟨r, hr⟩), eventually_map]
  filter_upwards [hR hV] with x hx using ⟨R' x, hx, hR' x⟩

end CobordismSingularities.Collar
