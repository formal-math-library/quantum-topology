/-
Good pieces do not decrease when a system is cut along a disc of its side.
-/
import Canon.Bridge.Proofs.KneserMilnor.SurgeryPieces
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Mathlib.Data.Set.Card

/-!
# Cutting the side of a system along a disc

When the piece through the disc is two-trivial the disc separates it: a loop crossing the disc
once would wind once round the circle.  Both halves are retracts of the piece, so they are
two-trivial, and they are not both planar when the piece is not.

* `KneserMilnor.piece_top_ne_piece_bottom`, `KneserMilnor.isTwoTrivial_piece_top`.
* `KneserMilnor.encard_goodPieces_le_handleCut`.
-/

open Set Metric Filter Topology Canon.Chartwise Geometry
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- A number cut down to the unit interval. -/
private def clamp (u : ℝ) : ℝ := max 0 (min 1 u)

private theorem clamp_mem (u : ℝ) : clamp u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clamp_of_nonpos {u : ℝ} (hu : u ≤ 0) : clamp u = 0 :=
  max_eq_left ((min_le_right _ _).trans hu)

private theorem clamp_of_one_le {u : ℝ} (hu : 1 ≤ u) : clamp u = 1 := by
  rw [clamp, min_eq_left hu, max_eq_right zero_le_one]

private theorem continuous_clamp : Continuous clamp := by
  unfold clamp
  fun_prop

/-- The piece through the disc is covered by the two ends of the handle and the cylinder in the
slab. -/
private theorem piece_subset_union (hh₁ : IsSphereSystem h₁)
    (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) :
    piece h (e (0, 0)) ⊆ piece h₁ (e (0, τ)) ∪ piece h₁ (e (0, -τ)) ∪
      e '' (closedBall 0 1 ×ˢ Icc (-τ) τ) := fun x hx ↦ by
  by_cases hx₁ : 0 ≤ h₁ x
  · exact Or.inl (mem_piece_top_or_bottom hh₁ he hc hx hx₁)
  by_cases hxs : x ∈ e '' slab τ
  · obtain ⟨q, hq, rfl⟩ := hxs
    refine Or.inr ⟨q, ⟨mem_closedBall_zero_iff.2 ?_, hq.2⟩, rfl⟩
    exact (he.nonneg_iff (hc.slab_subset hq)).1 (connectedComponentIn_subset {z | 0 ≤ h z} _ hx)
  · exact absurd ((nonneg_iff_of_notMem hc hxs).2
      (connectedComponentIn_subset {z | 0 ≤ h z} _ hx)) hx₁

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The cylinder inside a slab lies in the slab. -/
private theorem cylinder_subset (hc : IsHandleCut h e τ h₁) :
    closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ ⊆ slab τ :=
  prod_mono (closedBall_subset_closedBall (by linarith [hc.pos])) subset_rfl

omit [IsManifold (𝓡 3) ∞ N] in
/-- The cylinder inside the slab is closed. -/
private theorem isClosed_cylinder (hc : IsHandleCut h e τ h₁) :
    IsClosed (e '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ)) :=
  (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    (e.continuousOn.mono ((cylinder_subset hc).trans hc.slab_subset))).isClosed

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A continuous map of the cylinder read in the chart. -/
private theorem continuousOn_cylinder {Y : Type*} [TopologicalSpace Y]
    (hc : IsHandleCut h e τ h₁) {F : ℂ × ℝ → Y}
    (hF : ContinuousOn F (closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ)) :
    ContinuousOn (fun x ↦ F (e.symm x)) (e '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ)) := by
  refine hF.comp (e.continuousOn_symm.mono ?_) ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact e.map_source (hc.slab_subset (cylinder_subset hc hq))
  · rintro _ ⟨q, hq, rfl⟩
    rwa [e.left_inv (hc.slab_subset (cylinder_subset hc hq))]

/-- The ends of the handle are in different pieces when the piece through the disc is
two-trivial. -/
theorem piece_top_ne_piece_bottom (hh₁ : IsSphereSystem h₁) (he : IsMeridianChart h e)
    (hc : IsHandleCut h e τ h₁) (hP : IsTwoTrivial (piece h (e (0, 0)))) :
    piece h₁ (e (0, τ)) ≠ piece h₁ (e (0, -τ)) := by
  classical
  intro heq
  have hτ := hc.pos
  obtain ⟨σ, hσ, hsrc⟩ := exists_larger_slab hc.slab_subset hτ
  have hsσ : slab τ ⊆ slab σ := prod_mono (closedBall_subset_closedBall (by linarith))
    (Icc_subset_Icc (by linarith) hσ.le)
  set P := piece h (e (0, 0))
  set R := piece h₁ (e (0, τ))
  set C := e '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ)
  set F : ℂ × ℝ → Circle := fun q ↦
    Circle.exp (2 * Real.pi * clamp ((q.2 / handleHeight τ q.1 + 1) / 2))
  set g : N → Circle := fun x ↦ if x ∈ R then 1 else F (e.symm x)
  have hF : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ, e q ∈ R → F q = 1 := fun q hq hqR ↦ by
    obtain ⟨hw, hle⟩ := (nonneg_cut_iff hc (hc.slab_subset (cylinder_subset hc hq))).1
      (connectedComponentIn_subset {z | 0 ≤ h₁ z} _ hqR)
    have hH := (handleHeight_mem hτ hw).1
    rcases le_abs.1 hle with h' | h'
    · have : 1 ≤ (q.2 / handleHeight τ q.1 + 1) / 2 := by
        linarith [(one_le_div hH).2 h']
      simp only [F, clamp_of_one_le this, mul_one, Circle.exp_two_pi]
    · have : q.2 / handleHeight τ q.1 ≤ -1 := by
        rw [div_le_iff₀ hH]
        linarith
      simp only [F, clamp_of_nonpos (show (q.2 / handleHeight τ q.1 + 1) / 2 ≤ 0 by linarith),
        mul_zero, Circle.exp_zero]
  have hgC : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ, g (e q) = F q := fun q hq ↦ by
    by_cases hqR : e q ∈ R
    · simp only [g, if_pos hqR, hF q hq hqR]
    · simp only [g, if_neg hqR, e.left_inv (hc.slab_subset (cylinder_subset hc hq))]
  have hgc : ContinuousOn g P := by
    refine ContinuousOn.mono ?_ (fun x hx ↦ (piece_subset_union hh₁ he hc hx).imp
      (fun h' ↦ h'.elim id fun h' ↦ show x ∈ R from heq ▸ h') id : P ⊆ R ∪ C)
    refine ContinuousOn.union_of_isClosed
      ((continuousOn_const (c := (1 : Circle))).congr fun x hx ↦ if_pos hx) ?_
      (isClosed_piece hc.contMDiff.continuous _) (isClosed_cylinder hc)
    refine (continuousOn_cylinder hc (F := F) ?_).congr ?_
    · refine Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul
        (continuous_clamp.comp_continuousOn (((continuousOn_snd.div
          (continuousOn_handleHeight.comp continuousOn_fst fun q hq ↦ hq.1)
          fun q hq ↦ (handleHeight_mem hτ (mem_closedBall_zero_iff.1 hq.1)).1.ne').add
            continuousOn_const).div_const 2)))
    · rintro _ ⟨q, hq, rfl⟩
      simp only [hgC q hq, e.left_inv (hc.slab_subset (cylinder_subset hc hq))]
  -- the loop
  set H₀ := handleHeight τ 0
  obtain ⟨hH₀, hH₀τ⟩ : H₀ ∈ Ioc 0 τ := handleHeight_mem hτ (by simp)
  let seg : ℝ → ℂ × ℝ := fun t ↦ (0, H₀ * (2 * t - 1))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ := fun t ht ↦
    ⟨by simp [seg], by simp only [seg]; nlinarith [ht.1, ht.2],
      by simp only [seg]; nlinarith [ht.1, ht.2]⟩
  have hsegP : ∀ t ∈ Icc (0 : ℝ) 1, e (seg t) ∈ P := fun t ht ↦
    mem_piece_centre he hc (cylinder_subset hc (hseg t ht)) (by simp [seg])
  have hmem : ∀ t : unitInterval, e (seg t) ∈ P := fun t ↦ hsegP t t.2
  have hsegc : Continuous fun t : unitInterval ↦ e (seg t) :=
    e.continuousOn.comp_continuous (by fun_prop) fun t ↦
      hc.slab_subset (cylinder_subset hc (hseg t t.2))
  have htop : e (seg 1) ∈ R := mem_piece_of_handleHeight_le hc hσ hsrc
    (hsσ (cylinder_subset hc (hseg 1 (by simp)))) (by simp [seg]) (by simp [seg, H₀]; norm_num)
  have hbot : e (seg 0) ∈ R := heq ▸ mem_piece_of_handleHeight_le_neg hc hσ hsrc
    (hsσ (cylinder_subset hc (hseg 0 (by simp)))) (by simp [seg]) (by simp [seg, H₀])
  have hR : IsPathConnected R := by
    rw [show R = piece h₁ (e (seg 1)) from piece_eq_of_mem htop]
    exact hh₁.isPathConnected_piece (connectedComponentIn_subset {z | 0 ≤ h₁ z} _ htop)
  have hRP : R ⊆ P := piece_top_subset he hc
  have hj := hR.joinedIn _ htop _ hbot
  let γ : Path (⟨e (seg 0), hsegP 0 (by simp)⟩ : P) ⟨e (seg 1), hsegP 1 (by simp)⟩ :=
    ⟨⟨fun t ↦ ⟨e (seg t), hmem t⟩, hsegc.subtype_mk hmem⟩, rfl, rfl⟩
  let δ : Path (⟨e (seg 1), hsegP 1 (by simp)⟩ : P) ⟨e (seg 0), hsegP 0 (by simp)⟩ :=
    ⟨⟨fun t ↦ ⟨hj.somePath t, hRP (hj.somePath_mem t)⟩,
      hj.somePath.continuous.subtype_mk _⟩, Subtype.ext hj.somePath.source,
      Subtype.ext hj.somePath.target⟩
  let G : C(P, Circle) := ⟨P.domRestrict g, hgc.domRestrict⟩
  have hG : G ⟨e (seg 0), hsegP 0 (by simp)⟩ = 1 := if_pos hbot
  let ψ : FundamentalGroup P ⟨e (seg 0), hsegP 0 (by simp)⟩ →* Multiplicative (ZMod 2) :=
    ((Int.castAddHom (ZMod 2)).toMultiplicative.comp Circle.degreeEquiv.toMonoidHom).comp
      (FundamentalGroup.mapOfEq G hG)
  let L₁ : Path (0 : ℝ) (2 * Real.pi) :=
    ⟨⟨fun t ↦ 2 * Real.pi * t, by fun_prop⟩, by simp, by simp⟩
  have hval : ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ))) =
      Multiplicative.ofAdd 1 := by
    have hdeg : Circle.degreeEquiv (FundamentalGroup.mapOfEq G hG
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ)))) =
          Multiplicative.ofAdd (1 : ℤ) := by
      rw [show FundamentalGroup.mapOfEq G hG
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((γ.trans δ).map G.continuous).cast hG.symm hG.symm)) by
          rw [FundamentalGroup.mapOfEq_apply]; rfl]
      refine Circle.degreeEquiv_of_lift
        (L₁.trans (Path.refl (2 * Real.pi))).toContinuousMap (fun t ↦ ?_) (by simp)
      show Circle.exp ((L₁.trans (Path.refl (2 * Real.pi))) t) = G ((γ.trans δ) t)
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · set u : unitInterval := ⟨2 * t, _⟩
        show Circle.exp (2 * Real.pi * u) = g (e (seg u))
        rw [hgC _ (hseg u u.2)]
        simp only [F, seg]
        rw [mul_div_cancel_left₀ _ hH₀.ne',
          show (2 * (u : ℝ) - 1 + 1) / 2 = u by ring, clamp, min_eq_right u.2.2,
          max_eq_right u.2.1]
      · set u : unitInterval := ⟨2 * t - 1, _⟩
        show Circle.exp (2 * Real.pi) = g (hj.somePath u)
        rw [Circle.exp_two_pi]
        exact (if_pos (hj.somePath_mem u)).symm
    show (Int.castAddHom (ZMod 2)).toMultiplicative (Circle.degreeEquiv _) = _
    rw [hdeg]
    rfl
  have h1 : ψ = 1 := (hP _).elim _ _
  rw [h1, MonoidHom.one_apply] at hval
  exact absurd hval (by decide)

/-- When the ends of the handle are in different pieces, that at the top is two-trivial if the
piece through the disc is. -/
theorem isTwoTrivial_piece_top (hh₁ : IsSphereSystem h₁) (he : IsMeridianChart h e)
    (hc : IsHandleCut h e τ h₁) (hne : piece h₁ (e (0, τ)) ≠ piece h₁ (e (0, -τ)))
    (hP : IsTwoTrivial (piece h (e (0, 0)))) : IsTwoTrivial (piece h₁ (e (0, τ))) := by
  classical
  have hτ := hc.pos
  obtain ⟨σ, hσ, hsrc⟩ := exists_larger_slab hc.slab_subset hτ
  have hsσ : slab τ ⊆ slab σ := prod_mono (closedBall_subset_closedBall (by linarith))
    (Icc_subset_Icc (by linarith) hσ.le)
  set P := piece h (e (0, 0))
  set R := piece h₁ (e (0, τ))
  set R' := piece h₁ (e (0, -τ))
  set C := e '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ)
  set z₀ := e (0, handleHeight τ 0)
  set s : ℂ × ℝ → ℝ := fun q ↦ clamp (q.2 / handleHeight τ q.1)
  set f : ℂ × ℝ → ℂ × ℝ := fun q ↦ (s q • q.1, max q.2 (handleHeight τ (s q • q.1)))
  set r : N → N := fun x ↦ if x ∈ R then x else if x ∈ R' then z₀ else e (f (e.symm x))
  have hdisj : ∀ y ∈ R, y ∉ R' := fun y h1 h2 ↦
    hne ((piece_eq_of_mem h1).trans (piece_eq_of_mem h2).symm)
  have hfmem : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ,
      f q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ := fun q hq ↦ by
    have hw : ‖s q • q.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (clamp_mem _).1]
      exact mul_le_one₀ (clamp_mem _).2 (norm_nonneg _) (mem_closedBall_zero_iff.1 hq.1)
    exact ⟨mem_closedBall_zero_iff.2 hw, hq.2.1.trans (le_max_left _ _),
      max_le hq.2.2 (handleHeight_mem hτ hw).2⟩
  have hfR : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ, e (f q) ∈ R := fun q hq ↦
    mem_piece_of_handleHeight_le hc hσ hsrc (hsσ (cylinder_subset hc (hfmem q hq)))
      (mem_closedBall_zero_iff.1 (hfmem q hq).1) (le_max_right _ _)
  have hrC : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ, r (e q) = e (f q) := fun q hq ↦ by
    have hqs := cylinder_subset hc hq
    have hw := mem_closedBall_zero_iff.1 hq.1
    obtain ⟨hH, -⟩ := handleHeight_mem hτ hw
    by_cases hqR : e q ∈ R
    · simp only [r, if_pos hqR]
      obtain ⟨-, hle⟩ := (nonneg_cut_iff hc (hc.slab_subset hqs)).1
        (connectedComponentIn_subset {z | 0 ≤ h₁ z} _ hqR)
      rcases le_abs.1 hle with h' | h'
      · have hs : s q = 1 := clamp_of_one_le ((one_le_div hH).2 h')
        simp only [f, hs, one_smul, max_eq_left h']
      · exact absurd (mem_piece_of_handleHeight_le_neg hc hσ hsrc (hsσ hqs) hw h') (hdisj _ hqR)
    by_cases hqR' : e q ∈ R'
    · simp only [r, if_neg hqR, if_pos hqR', z₀]
      obtain ⟨-, hle⟩ := (nonneg_cut_iff hc (hc.slab_subset hqs)).1
        (connectedComponentIn_subset {z | 0 ≤ h₁ z} _ hqR')
      rcases le_abs.1 hle with h' | h'
      · exact absurd hqR' (hdisj _ (mem_piece_of_handleHeight_le hc hσ hsrc (hsσ hqs) hw h'))
      · have hs : s q = 0 := clamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hH.le)
        have h0 := (handleHeight_mem hτ (w := 0) (by simp)).1
        simp only [f, hs, zero_smul, max_eq_right (show q.2 ≤ handleHeight τ 0 by linarith)]
    · simp only [r, if_neg hqR, if_neg hqR', e.left_inv (hc.slab_subset hqs)]
  have hz₀ : z₀ ∈ R := by
    obtain ⟨hH, hHτ⟩ := handleHeight_mem hτ (w := 0) (by simp)
    exact mem_piece_of_handleHeight_le hc hσ hsrc
      (hsσ ⟨by simp; linarith, by constructor <;> linarith⟩) (by simp) le_rfl
  refine hP.of_retraction (piece_top_subset he hc) (r := r) ?_ (fun x hx ↦ ?_)
    fun x hx ↦ if_pos hx
  · refine ContinuousOn.mono ?_ (piece_subset_union hh₁ he hc)
    refine ((continuousOn_id.congr fun x hx ↦ if_pos hx).union_of_isClosed ?_
      (isClosed_piece hc.contMDiff.continuous _) (isClosed_piece hc.contMDiff.continuous _)
      ).union_of_isClosed ?_ ((isClosed_piece hc.contMDiff.continuous _).union
        (isClosed_piece hc.contMDiff.continuous _)) (isClosed_cylinder hc)
    · exact (continuousOn_const (c := z₀)).congr fun x hx ↦
        (if_neg fun h' ↦ hdisj x h' hx).trans (if_pos hx)
    · refine (continuousOn_cylinder hc (F := fun q ↦ e (f q)) ?_).congr ?_
      · have hs : ContinuousOn s (closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ) :=
          continuous_clamp.comp_continuousOn (continuousOn_snd.div
            (continuousOn_handleHeight.comp continuousOn_fst fun q hq ↦ hq.1)
            fun q hq ↦ (handleHeight_mem hτ (mem_closedBall_zero_iff.1 hq.1)).1.ne')
        refine e.continuousOn.comp ((hs.smul continuousOn_fst).prodMk
          (continuous_max.comp_continuousOn (continuousOn_snd.prodMk
            (continuousOn_handleHeight.comp (hs.smul continuousOn_fst) fun q hq ↦ (hfmem q hq).1))))
          fun q hq ↦ hc.slab_subset (cylinder_subset hc (hfmem q hq))
      · rintro _ ⟨q, hq, rfl⟩
        show r (e q) = e (f (e.symm (e q)))
        rw [hrC q hq, e.left_inv (hc.slab_subset (cylinder_subset hc hq))]
  · rcases piece_subset_union hh₁ he hc hx with (h' | h') | ⟨q, hq, rfl⟩
    · rwa [show r x = x from if_pos h']
    · rw [show r x = z₀ from (if_neg fun h'' ↦ hdisj x h'' h').trans (if_pos h')]
      exact hz₀
    · rw [hrC q hq]
      exact hfR q hq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {φ : E → N}

/-- A cut of the side along a disc does not decrease the number of good pieces. -/
theorem encard_goodPieces_le_handleCut [SigmaCompactSpace N] (hh : IsSphereSystem h)
    (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) :
    (goodPieces K φ h).encard ≤ (goodPieces K φ h₁).encard := by
  have hh₁ := hh.handleCut he hc
  set P := piece h (e (0, 0))
  have hother : ∀ Q ∈ goodPieces K φ h, Q ≠ P →
      Q ∈ goodPieces K φ h₁ ∧ ∀ y ∈ Q, y ∉ P := by
    rintro Q ⟨⟨x, hx, rfl⟩, hK, h2, hp⟩ hne
    obtain ⟨hx₁, heq⟩ := piece_cut_eq_piece he hc hx hne
    exact ⟨⟨⟨x, hx₁, heq.symm⟩, hK, h2, hp⟩,
      fun y hy hyP ↦ hne ((piece_eq_of_mem hy).trans (piece_eq_of_mem hyP).symm)⟩
  by_cases hPg : P ∈ goodPieces K φ h
  · obtain ⟨-, hPK, hP2, hPp⟩ := hPg
    have hne := piece_top_ne_piece_bottom hh₁ he hc hP2
    have htop := isTwoTrivial_piece_top hh₁ he hc hne hP2
    have hbot : IsTwoTrivial (piece h₁ (e (0, -τ))) := by
      simpa [flipChart_apply] using isTwoTrivial_piece_top hh₁ (isMeridianChart_flipChart he)
        (isHandleCut_flipChart hc) (by simpa [flipChart_apply] using hne.symm)
        (by simpa [flipChart_apply] using hP2)
    have hτ := hc.pos
    have hbotsub : piece h₁ (e (0, -τ)) ⊆ P := by
      simpa [flipChart_apply] using
        piece_top_subset (isMeridianChart_flipChart he) (isHandleCut_flipChart hc)
    obtain ⟨ε, hε, hRp⟩ : ∃ ε, (ε = τ ∨ ε = -τ) ∧ ¬IsPlanar (piece h₁ (e (0, ε))) := by
      by_contra! hall
      exact hPp (isPlanar_piece_of_handleCut hh hh₁ he hc hne (hall τ (Or.inl rfl))
        (hall (-τ) (Or.inr rfl)))
    have hR : piece h₁ (e (0, ε)) ⊆ P ∧ IsTwoTrivial (piece h₁ (e (0, ε))) ∧
        0 ≤ h₁ (e (0, ε)) := by
      have hε0 : ∀ u, |u| = τ → 0 ≤ h₁ (e (0, u)) := fun u hu ↦
        (nonneg_cut_iff hc (hc.slab_subset ⟨by simp; linarith, abs_le.1 hu.le⟩)).2
          ⟨by simp, hu.symm ▸ (handleHeight_mem hτ (by simp)).2⟩
      rcases hε with rfl | rfl
      · exact ⟨piece_top_subset he hc, htop, hε0 _ (abs_of_pos hτ)⟩
      · exact ⟨hbotsub, hbot, hε0 _ (by rw [abs_neg, abs_of_pos hτ])⟩
    set R := piece h₁ (e (0, ε))
    have hRg : R ∈ goodPieces K φ h₁ :=
      ⟨⟨_, hR.2.2, rfl⟩, hR.1.trans hPK, hR.2.1, hRp⟩
    have hsub : goodPieces K φ h \ {P} ⊆ goodPieces K φ h₁ \ {R} := fun Q ⟨hQ, hQP⟩ ↦ by
      obtain ⟨hQ₁, hQd⟩ := hother Q hQ hQP
      refine ⟨hQ₁, fun hQR ↦ ?_⟩
      have hy : e (0, ε) ∈ R := mem_piece_self hR.2.2
      exact hQd _ ((mem_singleton_iff.1 hQR).symm ▸ hy) (hR.1 hy)
    calc (goodPieces K φ h).encard
        ≤ (goodPieces K φ h \ {P}).encard + 1 := by
          simpa using Set.encard_le_encard_sdiff_add_encard (goodPieces K φ h) {P}
      _ ≤ (goodPieces K φ h₁ \ {R}).encard + 1 := by gcongr
      _ = (goodPieces K φ h₁).encard := Set.encard_sdiff_singleton_add_one hRg
  · exact Set.encard_le_encard fun Q hQ ↦ (hother Q hQ fun h' ↦ hPg (h' ▸ hQ)).1

end KneserMilnor

end
