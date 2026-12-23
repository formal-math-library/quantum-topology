/-
Lemmas only: the four-chains of the zero section and the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.Brane.Embedding
import Canon.Lemmas.BareCurves.Brane.Sheets
import Canon.Lemmas.BareCurves.PhaseRoom
import Canon.Lemmas.BareCurves.SheetChains

/-!
# The chains of the threefold

The zero section and the shifted conormal of a knot bound two sheets each.  These are chains for
every path of tamed almost complex structures, and their direction is determined by the structure.

## Main results

* `BareCurves.exists_chainSystem_phaseBrane`: the chains.
-/

open Function KnotContact Manifold Metric Set SkeinCount SkeinsOnBranes.Flat
open Homfly (Annulus.region shadow)
open TopologicalSpace (Opens)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The points of the thickened disc. -/
private theorem mem_thickening_ball {p : R3} :
    p ∈ thickening (ball 0 (1 / 2)) ↔ ‖shadow p‖ < 1 / 2 := by
  change shadow p ∈ interior (ball 0 (1 / 2)) ↔ _
  rw [isOpen_ball.interior_eq, mem_ball_zero_iff]

/-- The parts of the threefold. -/
private def phasePiece : Fin 2 → Opens R3 :=
  ![thickening (ball 0 (1 / 2)), thickening Annulus.region]

private theorem mem_phasePiece {m : R3} (hm : m ∈ thickening phaseRegion) (k : Fin 2) :
    m ∈ phasePiece k ↔ phasePart m = k := by
  have h1 := mem_thickening_phaseRegion.1 hm
  revert k
  refine Fin.forall_fin_two.2 ⟨mem_thickening_ball.trans ?_,
    Homfly.Annulus.mem_thickening_region.trans ?_⟩
  all_goals
    rw [phasePart]
    split_ifs with h2
  · exact iff_of_true (h1.resolve_right fun h => by linarith [h.1]) rfl
  · exact iff_of_false (fun h => h2 (h.trans (by norm_num))) one_ne_zero
  · exact iff_of_false (fun h => by linarith [h.1]) zero_ne_one
  · exact iff_of_true (h1.resolve_left fun h => h2 (h.trans (by norm_num))) rfl

private theorem phasePiece_le (k : Fin 2) : phasePiece k ≤ thickening phaseRegion := by
  revert k
  exact Fin.forall_fin_two.2
    ⟨fun p hp => mem_thickening_phaseRegion.2 (.inl (mem_thickening_ball.1 hp)),
      fun p hp => mem_thickening_phaseRegion.2 (.inr (Homfly.Annulus.mem_thickening_region.1 hp))⟩

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space}

/-- The sheets of the chains. -/
private def phaseSheet (K : SpaceKnot) (b g : ℝ → ℝ) (N N' : ℝ → Space) (r : ℝ) (ξ : Space → Space)
    (k : Fin 2) (t : ℝ) (p : wall (phasePiece k)) : Phase :=
  if k = 0 then zeroSheet ξ p else conormalSheet K b g N N' r (Real.smoothTransition t) p

/-- The vectors in which the sheets leave the threefold. -/
private def sheetVector (K : SpaceKnot) (b g : ℝ → ℝ) (N N' : ℝ → Space) (r : ℝ) (ξ : Space → Space)
    (k : Fin 2) (t : ℝ) (m : R3) : Phase :=
  if k = 0 then (0, ξ (discPoint m)) else
    r • deriv (fun c => conormalPoint K b g N N' c (Real.smoothTransition t) 0 (torusCoord 0 m)) 0

section Sheet

variable (h : IsConormalFrame K b g N N') {δ r : ℝ}
  (hδ : ∀ q : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → 0 < ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫)
  (hr : |r| < δ) {ξ : Space → Space} (hξ : ContDiff ℝ ∞ ξ)

include h hδ hr hξ

private theorem contMDiff_phaseSheet (k : Fin 2) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Phase) ∞
    fun q : ℝ × wall (phasePiece k) => phaseSheet K b g N N' r ξ k q.1 q.2 := by
  revert k
  exact Fin.forall_fin_two.2 ⟨(contMDiff_zeroSheet (fun _ => mem_thickening_ball.1) hξ).comp
    contMDiff_snd, contMDiff_conormalSheet h hδ hr⟩

private theorem isProperMap_phaseSheet (hξ0 : ∀ x, ξ x ≠ 0) (k : Fin 2) :
    IsProperMap fun q : ℝ × wall (phasePiece k) =>
      (q.1, phaseSheet K b g N N' r ξ k q.1 q.2) := by
  revert k
  exact Fin.forall_fin_two.2 ⟨isProperMap_id.prodMap (isProperMap_zeroSheet
    (fun _ => mem_thickening_ball.1) (fun _ => mem_thickening_ball.2) hξ hξ0),
    isProperMap_conormalSheet h hδ hr⟩

private theorem mfderiv_phaseSheet (k : Fin 2) (t : ℝ) (m : phasePiece k) :
    (show Phase from mfderiv (𝓡∂ 4) 𝓘(ℝ, Phase) (phaseSheet K b g N N' r ξ k t) (wallEdge _ m)
      (EuclideanSpace.single 0 1)) = sheetVector K b g N N' r ξ k t m := by
  revert k
  exact Fin.forall_fin_two.2 ⟨mfderiv_zeroSheet (fun _ => mem_thickening_ball.1) hξ,
    mfderiv_conormalSheet h hδ hr t⟩

end Sheet

/-- The edges of the sheets. -/
private theorem phaseSheet_wallEdge (r : ℝ) (ξ : Space → Space) (k : Fin 2) (t : ℝ)
    (m : phasePiece k) : phaseSheet K b g N N' r ξ k t (wallEdge _ m) =
      phaseBrane K b g N N' ⟨m, phasePiece_le k m.2⟩ := by
  have h1 := (mem_phasePiece (phasePiece_le k m.2) k).1 m.2
  revert k
  exact Fin.forall_fin_two.2
    ⟨fun m h1 => (zeroSheet_wallEdge m).trans (if_pos h1).symm, fun m h1 =>
      (conormalSheet_wallEdge r _ m).trans (if_neg (by rw [h1]; exact one_ne_zero)).symm⟩

/-- The sheets meet the threefold at their edges only. -/
private theorem eq_zero_of_phaseSheet_eq (h : IsConormalFrame K b g N N') {δ r : ℝ}
    (hδ : ∀ q : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → 0 < ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫)
    (hδ' : ∀ q q' : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → ‖q'.2‖ < δ →
      tubeBase K N N' q = tubeBase K N N' q' → q.2 = q'.2 ∧ ∃ k : ℤ, q.1 - q'.1 = k * (2 * Real.pi))
    (hr : |r| < δ) (hr0 : r ≠ 0) {ξ : Space → Space} (hξ0 : ∀ x, ξ x ≠ 0)
    (hξK : ∀ t, ⟪ξ (K 0 t), deriv (K 0) t⟫ = 0) (k : Fin 2) (t : ℝ) (p : wall (phasePiece k))
    (m : thickening phaseRegion)
    (hp : phaseSheet K b g N N' r ξ k t p = phaseBrane K b g N N' m) :
    phasePart m = k ∧ p.1.1 0 = 0 := by
  have hl : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  by_cases hm : phasePart m = 0
  · rw [phaseBrane, if_pos hm] at hp
    revert k
    refine Fin.forall_fin_two.2 ⟨fun p hp => ⟨hm, ?_⟩, fun p hp =>
      absurd (congrArg Prod.snd hp) (snd_conormalSheet_ne_zero h hδ hr hl p)⟩
    exact (smul_eq_zero.1 (congrArg Prod.snd hp)).resolve_right (hξ0 _)
  · obtain ⟨x, rfl⟩ : ∃ x, ringPoint x = m := ⟨_, ringPoint_torusCoord 0 hm⟩
    rw [phaseBrane_ringPoint h] at hp
    revert k
    refine Fin.forall_fin_two.2 ⟨fun p hp => absurd (inner_conormalPoint_zero h x).2.2 ?_,
      fun p hp => ⟨phasePart_ringPoint x, eq_zero_of_conormalSheet_eq hr hδ' hr0 hp⟩⟩
    have h1 : discPoint (edgeInv p.1) = K 0 x.1 := by
      have h2 := congrArg Prod.fst hp
      rwa [conormalPoint_zero h] at h2
    rw [← congrArg Prod.snd hp]
    change ⟪p.1.1 0 • ξ (discPoint (edgeInv p.1)), _⟫ ≠ _
    rw [h1, real_inner_smul_left, hξK, mul_zero]
    exact (h.shift_pos x.1).1.ne

/-- The base points of the sheets over the shifted conormal leave the knot. -/
private theorem fst_deriv_conormalPoint (l : ℝ) (x : ℝ × ℂ) :
    (deriv (fun c => conormalPoint K b g N N' c l 0 x) 0).1 = N x.1 := by
  have h1 : DifferentiableAt ℝ (fun c => conormalPoint K b g N N' c l 0 x) 0 := by
    have h2 : DifferentiableAt ℝ (fun c : ℝ => deriv (K 0) x.1 + (l * c) • deriv N x.1) 0 := by
      fun_prop
    refine DifferentiableAt.prodMk (by fun_prop) ((differentiableAt_const _).add
      ((((differentiableAt_const _).sub ((differentiableAt_const _).inner ℝ h2)).div
        ((differentiableAt_const _).inner ℝ h2) ?_).smul_const _))
    simpa using K.deriv_ne_zero 0 x.1
  have h2 : HasDerivAt (fun c : ℝ => K 0 x.1 + c • N x.1) (N x.1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (N x.1)).const_add (K 0 x.1)
  exact ((ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt 0
    h1.hasDerivAt).unique h2

/-- The sheets leave the threefold. -/
private theorem sheetVector_ne (h : IsConormalFrame K b g N N') {r : ℝ} (hr0 : r ≠ 0)
    {ξ : Space → Space} (hξ0 : ∀ x, ξ x ≠ 0) (k : Fin 2) (t : ℝ) (m : thickening phaseRegion)
    (hm : phasePart m = k) (w : R3) : sheetVector K b g N N' r ξ k t m ≠
      threefoldDeriv (E := Phase) (phaseBrane K b g N N') m w := by
  subst hm
  rcases (contMDiffAt_phaseBrane h m).2 with ⟨hm, T, -, hT⟩ | ⟨x, rfl, T, -, hT⟩ <;> rw [hT]
  · rw [sheetVector, if_pos hm]
    exact fun h1 => hξ0 _ (congrArg Prod.snd h1)
  · rw [sheetVector, if_neg (by rw [phasePart_ringPoint]; exact one_ne_zero)]
    obtain ⟨Z, hZ⟩ := fderiv_conormalPoint_zero h x
    obtain ⟨k, hk⟩ := torusPoint_eq_iff.1 (torusPoint_torusCoord 0 (torusPoint x)).symm
    rw [hZ]
    intro h1
    have h2 := congrArg (fun q : Phase => ⟪q.1, N x.1⟫) h1
    have h3 : N (torusCoord 0 (ringPoint x)).1 = N x.1 :=
      (congrArg (fun y : ℝ × ℂ => N y.1) hk).trans (h.periodic.1.int_mul k x.1)
    have h4 : ‖N x.1‖ = 1 := (h.orthonormal x.1).1 0
    simp only [Prod.smul_fst, fst_deriv_conormalPoint, h3, real_inner_smul_left,
      real_inner_comm (N x.1) (deriv (K 0) x.1), (h.inner_deriv x.1).1, mul_zero,
      real_inner_self_eq_norm_sq, h4, one_pow, mul_one] at h2
    exact hr0 h2

/-- **The chains of the threefold**: two sheets over each part, fixed over the zero section, and
moving over the conormal. -/
theorem exists_chainSystem_phaseBrane (h : IsConormalFrame K b g N N')
    {J : ℝ → EndoField Phase Phase}
    (hJ : ∀ t, IsSmoothFamily J t) (hJ' : ∀ t, phase.IsTamed (J t)) {ξ : Space → Space}
    (hξ : ContDiff ℝ ∞ ξ) (hξ0 : ∀ x, ξ x ≠ 0) (hξK : ∀ t, ⟪ξ (K 0 t), deriv (K 0) t⟫ = 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ S : ChainSystem phasePart J (phaseBrane K b g N N'),
      (∀ t (u : BareMap (range (phaseBrane K b g N N'))),
        S.hits 0 (t, 0) u univ =
          sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet ξ) (zeroSheet (-ξ)) u.toFun ∧
        S.hits 1 (t, 0) u univ = sheetHits (U := thickening Annulus.region)
          (conormalSheet K b g N N' r (Real.smoothTransition t))
          (conormalSheet K b g N N' (-r) (Real.smoothTransition t)) u.toFun) ∧
      ∀ (t : ℝ) (m : thickening phaseRegion) (v v' : EuclideanSpace ℝ (Fin 3)) (c : ℝ), 0 < c →
        let d (v : EuclideanSpace ℝ (Fin 3)) : Phase :=
          mfderiv (𝓡 3) 𝓘(ℝ, Phase) (phaseBrane K b g N N') m v
        let e : Phase := if phasePart m = 0 then (0, ξ (discPoint m)) else
          deriv (fun x => conormalPoint K b g N N' x (Real.smoothTransition t) 0 (torusCoord 0 m)) 0
        (show Phase from J t (phaseBrane K b g N N' m) (d v)) = c • e + d v' →
        ∃ c' : ℝ, 0 < c' ∧ S.direction (t, 0) m = c' • v := by
  obtain ⟨δ, hδ0, hδ, hδ'⟩ := exists_tube_radius h.toIsSpaceFrame
  obtain ⟨hL, -, hc⟩ := isLagrangianEmbedding_phaseBrane h
  obtain ⟨T, hT⟩ := exists_equiv_phaseRoom
  refine ⟨δ, hδ0, fun r hr => ?_⟩
  have hr1 : |r| < δ := (abs_of_pos hr.1).trans_lt hr.2
  have hr2 : |-r| < δ := (abs_neg r).trans_lt hr1
  have hξ' : ContDiff ℝ ∞ (-ξ) := hξ.neg
  have hξ0' (x) : (-ξ) x ≠ 0 := neg_ne_zero.2 (hξ0 x)
  have hξK' (t) : ⟪(-ξ) (K 0 t), deriv (K 0) t⟫ = 0 := by simp [hξK]
  obtain ⟨S, hS, hS'⟩ := exists_chainSystem_of_sheets (part := phasePart) (room := phaseRoom)
    (f := phaseSheet K b g N N' r ξ) (g := phaseSheet K b g N N' (-r) (-ξ))
    hL hc hJ hJ' (hT ▸ T.toHomeomorph.isOpenEmbedding) (hT ▸ T.contDiff.contMDiff)
    (fun t hJt => preserves_phaseRoom hJt (hJ' t) (e := id) mdifferentiable_id
      fun x v => by rw [mfderiv_id]; rfl)
    phasePiece_le (fun m hm k => mem_phasePiece hm k)
    (contMDiff_phaseSheet h hδ hr1 hξ) (contMDiff_phaseSheet h hδ hr2 hξ')
    (isProperMap_phaseSheet h hδ hr1 hξ hξ0) (isProperMap_phaseSheet h hδ hr2 hξ' hξ0')
    (phaseSheet_wallEdge r ξ) (phaseSheet_wallEdge (-r) (-ξ))
    (eq_zero_of_phaseSheet_eq h hδ hδ' hr1 hr.1.ne' hξ0 hξK)
    (eq_zero_of_phaseSheet_eq h hδ hδ' hr2 (neg_ne_zero.2 hr.1.ne') hξ0' hξK')
    (fun k t m => by
      rw [mfderiv_phaseSheet h hδ hr1 hξ, mfderiv_phaseSheet h hδ hr2 hξ', sheetVector,
        sheetVector]
      split_ifs
      · exact Prod.ext neg_zero.symm rfl
      · exact neg_smul _ _)
    fun k t m w => by
      rw [mfderiv_phaseSheet h hδ hr1 hξ]
      exact sheetVector_ne h hr.1.ne' hξ0 k t ⟨m, phasePiece_le k m.2⟩
        ((mem_phasePiece (phasePiece_le k m.2) k).1 m.2) w
  have hS0 (t) (u : BareMap (range (phaseBrane K b g N N'))) (k) : S.hits k (t, 0) u univ =
      sheetHits (phaseSheet K b g N N' r ξ k t) (phaseSheet K b g N N' (-r) (-ξ) k t) u.toFun :=
    hS t u k
  refine ⟨S, fun t u => ⟨hS0 t u 0, hS0 t u 1⟩, ?_⟩
  intro t m v v' c hc d e hd
  refine hS' (phasePart m) t ⟨m, (mem_phasePiece m.2 _).2 rfl⟩ v v'
    (if phasePart m = 0 then c else c / r) ?_ (hd.trans (congrArg (· + d v') ?_))
  · split_ifs
    exacts [hc, div_pos hc hr.1]
  · rw [mfderiv_phaseSheet h hδ hr1 hξ, sheetVector]
    simp only [e]
    split_ifs
    · rfl
    · rw [smul_smul, div_mul_cancel₀ _ hr.1.ne']

end BareCurves
