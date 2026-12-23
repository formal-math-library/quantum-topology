import Canon.CobordismProgram.Noncompact.Proofs.Positive.Frames
import Canon.CobordismProgram.Noncompact.Proofs.Positive.Labels
import Canon.CobordismProgram.Noncompact.Proofs.Positive.LineChart
import Canon.CobordismProgram.Noncompact.Proofs.Positive.Lines
import Canon.CobordismProgram.Noncompact.Proofs.Positive.Rising
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.BoxMove
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Moved

/-!
# Frames and labels put on the positive eigenline

On a rising family with an extended frame a deformation of the frames and the labels alone, keeping
adapted labels, makes the labels kill the eigenline of the larger eigenvalue of the Hessian near
the critical points without adapted labels and turns the second vector onto it in its first chart.
This is a chart of positive lines.

## Main definitions

* `CobordismProgram.Noncompact.orbitHessian`: the Hessian read off an extension of the frame.

## Main results

* `CobordismProgram.Noncompact.exists_lineDeformation`.
-/

open CategoryTheory Set Filter Metric Canon Canon.Bordism
open CobordismLow
open CobordismLow.DimensionTwo (isSmoothAlongFibres_clm_apply)
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Generic (atParam IsChartBound)
open CobordismLow.Opens (value)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismProgram.Noncompact

/-- A smooth function on an open set, constant in the parameters, is smooth along fibres. -/
theorem isSmoothAlongFibres_of_contDiffOn {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] {g : E → F} {V : Set E}
    (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V) :
    IsSmoothAlongFibres (fun q : E × P ↦ g q.1) (V ×ˢ univ) :=
  ⟨fun _ hq ↦ hg.contDiffAt (hV.mem_nhds hq.1), fun i ↦
    (((hg.continuousOn_iteratedFDerivWithin (mod_cast le_top) hV.uniqueDiffOn).congr
      fun _ hy ↦ (iteratedFDerivWithin_of_isOpen i hV hy).symm).comp continuous_fst.continuousOn
        fun _ hq ↦ hq.1)⟩

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × TopologicalSimplex b.len)}
  {f : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N}

/-- A cut-off times a function smooth along the fibres near its support is smooth along them. -/
theorem isSmoothAlongFibres_cutoff_mul {U : Set (Coords N × TopologicalSimplex b.len)}
    (hU : IsOpen U) {κ g : Coords N × TopologicalSimplex b.len → ℝ}
    (hκ : IsSmoothAlongFibres κ univ) (hκU : tsupport κ ⊆ U) (hg : IsSmoothAlongFibres g U) :
    IsSmoothAlongFibres (fun q ↦ κ q * g q) univ :=
  IsSmoothAlongFibres.of_local fun q _ ↦ by
    by_cases hq : q ∈ tsupport κ
    · exact ⟨U, hU, hκU hq, HigherBord.isSmoothAlongFibres_smul hU (hκ.mono (subset_univ _)) hg⟩
    · exact ⟨(tsupport κ)ᶜ, (isClosed_tsupport κ).isOpen_compl, hq,
        (HigherBord.isSmoothAlongFibres_const (0 : ℝ)).congr (isClosed_tsupport κ).isOpen_compl
          fun p hp ↦ by simp [image_eq_zero_of_notMem_tsupport hp]⟩

/-- The three values of the Hessian read off an extension of the frame. -/
def orbitHessian (f : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N)
    (q : Coords N × TopologicalSimplex b.len) : ℝ × ℝ × ℝ :=
  (fderiv ℝ (fun z ↦ (f (z, q.2) 0).2 1) q.1 (f q 0),
    fderiv ℝ (fun z ↦ (f (z, q.2) 0).2 1) q.1 (f q 1), orbitSecond f q)

/-- At a critical point these are the values of the Hessian in a frame chart. -/
theorem hessValues_eq_orbitHessian (hN : IsChartBound x.family N) (hf : IsFrameExtension x W f)
    {q : Coords N × TopologicalSimplex b.len} (hq : q ∈ W) (hx : inclPoint N q ∈ x.family.total)
    (hcrit : ∀ i, ((value x ⟨_, hx⟩).1 i).2 1 = 0) {c : ℝ × ℝ → Ambient 2}
    (hc : IsFrameChart (fibre x.family.total (inclPoint N q).2) (inclPoint N q).1
      (value x ⟨_, hx⟩).1 c) (l : ℝ × ℝ) :
    hessValues (criticalData c l) = orbitHessian f q :=
  Prod.ext (hf.hessXX_eq hN hq hx hcrit hc l)
    (Prod.ext (hf.hessXV_eq hN hq hx hcrit hc l).2 (hf.hessVV_eq hN hq hx hcrit hc l))

/-- The values are smooth along the fibres. -/
theorem isSmoothAlongFibres_orbitHessian (hf : IsFrameExtension x W f) :
    IsSmoothAlongFibres (orbitHessian f) W := by
  have hv : ∀ i : Fin 2, IsSmoothAlongFibres (fun q ↦ f q i) W := fun i ↦
    hf.2.1.comp_left (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) i)
  have h : ∀ i j : Fin 2,
      IsSmoothAlongFibres (fun q ↦ fderiv ℝ (fun z ↦ (f (z, q.2) i).2 1) q.1 (f q j)) W :=
    fun i j ↦ isSmoothAlongFibres_clm_apply
      (((hv i).comp_left (lastTimeLinear N)).fibreDeriv hf.1) (hv j) hf.1
  exact (h 0 0).prodMk ((h 0 1).prodMk (h 1 1))

/-- **Frames and labels on the eigenline.** A rising family with an extended frame, whose labels
over the boundary are adapted, deforms with its members fixed, keeping the labels there adapted, to
one with a chart of positive lines which covers the critical points without adapted labels. -/
theorem exists_lineDeformation (hx : IsRising x.family) (hext : HasExtendedFrame x N)
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ l, s l = 0) →
      HasCriticalPointsIn IsLabelled (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      (∀ s r, (G.member s r).family = (atParam x s).family) ∧
      G.KeepsOver (HasCriticalPointsIn IsLabelled) {s | ∃ l, s l = 0} ∧
      ∃ (W : Set (Coords N × TopologicalSimplex b.len))
        (f : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N)
        (A O : Set (Coords N × TopologicalSimplex b.len))
        (slope slope' : Coords N × TopologicalSimplex b.len → ℝ),
        IsLineChart y W f A O slope slope' ∧
          criticalSet y N ⊆ labelledInterior y N ∪ O ∪ A := by
  classical
  obtain ⟨hN, W, f, hf, hW⟩ := hext
  have hH := isSmoothAlongFibres_orbitHessian hf
  let GA := W ∩ orbitHessian f ⁻¹' sndDomain
  let GB := W ∩ orbitHessian f ⁻¹' fstDomain
  have hGA : IsOpen GA := hH.continuousOn.isOpen_inter_preimage hf.1 isOpen_domains.1
  have hGB : IsOpen GB := hH.continuousOn.isOpen_inter_preimage hf.1 isOpen_domains.2
  -- the points to be treated
  let Z := criticalSet x N \ labelledInterior x N
  have hZ : IsCompact Z := (isCompact_criticalSet hN).diff isOpen_labelledInterior
  have hZG : Z ⊆ GA ∪ GB := fun q ⟨⟨hq, hcrit⟩, hnot⟩ ↦ by
    obtain ⟨c, hc, hcr, hcl⟩ : ∃ c, IsFrameChart (fibre x.family.total (inclPoint N q).2)
        (inclPoint N q).1 (value x ⟨_, hq⟩).1 c ∧ fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 ∧
        ¬ IsLabelled (criticalData c (value x ⟨_, hq⟩).2) := by
      by_contra h
      exact hnot (mem_labelledInterior hq fun c hc hcr ↦ by_contra fun hl ↦ h ⟨c, hc, hcr, hl⟩)
    have hp := (isRising_iff_hasCriticalPointsIn x).1 hx ⟨_, hq⟩ c hc hcr
    rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hp hcl
    have hs := isSplit_of_not_isLabelled (chartJet_fst_symm hc.contDiffAt_snd _) hp hcl
    rw [← criticalData_eq_ofJet hc.contDiffAt_snd,
      hessValues_eq_orbitHessian hN hf (hW ⟨hq, hcrit⟩) hq hcrit hc] at hs
    exact (mem_domain_of_isSplit hs).imp (⟨hW ⟨hq, hcrit⟩, ·⟩) (⟨hW ⟨hq, hcrit⟩, ·⟩)
  obtain ⟨KA, KB, hKA, hKB, hKAG, hKBG, hZK⟩ := hZ.binary_compact_cover hGA hGB hZG
  obtain ⟨LA, hLA, hKLA, hLAG⟩ := exists_compact_between hKA hGA hKAG
  obtain ⟨LB, hLB, hKLB, hLBG⟩ := exists_compact_between hKB hGB hKBG
  obtain ⟨κA, hκA, -, hκAU, hκA1⟩ := exists_cutoff_of_isCompact hLA hGA hLAG
  obtain ⟨κB, hκB, -, hκBU, hκB1⟩ := exists_cutoff_of_isCompact hLB hGB hLBG
  obtain ⟨κ, hκ, -, hκU, hκ1⟩ := exists_cutoff_of_isCompact (hLA.union hLB) (hGA.union hGB)
    (union_subset_union hLAG hLBG)
  let slope : Coords N × TopologicalSimplex b.len → ℝ := fun q ↦
    κA q * slopeOverSnd (orbitHessian f q)
  let slope' : Coords N × TopologicalSimplex b.len → ℝ := fun q ↦
    κB q * slopeOverFst (orbitHessian f q)
  have hslope : IsSmoothAlongFibres slope univ := isSmoothAlongFibres_cutoff_mul hGA hκA hκAU
    ((isSmoothAlongFibres_of_contDiffOn isOpen_domains.1 contDiffOn_slopes.1).comp
      (hH.mono inter_subset_left) hGA (isOpen_domains.1.prod isOpen_univ)
        fun _ hq ↦ ⟨hq.2, trivial⟩)
  have hslope' : IsSmoothAlongFibres slope' univ := isSmoothAlongFibres_cutoff_mul hGB hκB hκBU
    ((isSmoothAlongFibres_of_contDiffOn isOpen_domains.2 contDiffOn_slopes.2).comp
      (hH.mono inter_subset_left) hGB (isOpen_domains.2.prod isOpen_univ)
        fun _ hq ↦ ⟨hq.2, trivial⟩)
  let θ : Coords N × TopologicalSimplex b.len → ℝ := fun q ↦ max 0 (min 1 (κ q))
  have hθ01 : ∀ q, θ q ∈ Icc (0 : ℝ) 1 := fun q ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hsupp : ∀ {q}, q ∉ tsupport κ → θ q = 0 := fun {q} hq ↦ by
    simp [θ, image_eq_zero_of_notMem_tsupport hq]
  have hsplit : ∀ q ∈ GA ∪ GB, IsSplit (orbitHessian f q) := fun q hq ↦
    hq.elim (fun h ↦ h.2.1) fun h ↦ h.2.1
  let co : x.family.total → Coords N × TopologicalSimplex b.len := fun p ↦ familyCoords N p.1
  have hco : Continuous co := ((projLinear 2 N).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hco' : ∀ q (h : inclPoint N q ∈ x.family.total), co ⟨_, h⟩ = q := fun q _ ↦ by
    simp [co, familyCoords, inclPoint_eq, projLinear_inclLinear]
  have hl : Continuous fun p : x.family.total ↦ (value x p).2 :=
    ((x.str : TangentField labelType x.family.total).continuous_value :
      Continuous fun p ↦ ((value x p) : (Fin 2 → Ambient 2) × (ℝ × ℝ))).snd
  -- the part of the labels on the line
  let D : x.family.total → ℝ × ℝ := fun p ↦
    θ (co p) • lineComponent (orbitHessian f (co p)) (value x p).2
  have hD : Continuous D := by
    refine continuous_of_tsupport fun p hp ↦ ?_
    have hpG : co p ∈ GA ∪ GB := hκU (closure_minimal
      (fun p' hp' ↦ by_contra fun h ↦ Function.mem_support.1 hp' (by simp [D, hsupp h]))
      ((isClosed_tsupport κ).preimage hco) hp)
    have hpW : co p ∈ W := hpG.elim (fun h ↦ h.1) fun h ↦ h.1
    have hθ : Continuous θ :=
      continuous_const.max (continuous_const.min (continuousOn_univ.1 hκ.continuousOn))
    exact (hθ.comp hco).continuousAt.smul ((continuousAt_lineComponent (hsplit _ hpG) _).comp'
      (x := p) (f := fun p ↦ (orbitHessian f (co p), (value x p).2))
      (((hH.continuousOn.continuousAt (hf.1.mem_nhds hpW)).comp' (x := p) (f := co)
        hco.continuousAt).prodMk hl.continuousAt))
  let M : C(x.family.total × I, (ℝ × ℝ) × (ℝ × ℝ)) :=
    ⟨fun z ↦ ((1, 0), ((z.2 : ℝ) * slope (co z.1), 1)),
      continuous_const.prodMk (((continuous_subtype_val.comp continuous_snd).mul
        ((continuousOn_univ.1 hslope.continuousOn).comp (hco.comp continuous_fst))).prodMk
          continuous_const)⟩
  have hM : ∀ z, turnDet (M z) ≠ 0 := fun z ↦ by simp [M, turnDet]
  let lab : C(x.family.total × I, ℝ × ℝ) :=
    ⟨fun z ↦ turnLabel (M z) ((value x z.1).2 - (z.2 : ℝ) • D z.1), by
      have h₁ : Continuous fun z : x.family.total × I ↦ (value x z.1).2 - (z.2 : ℝ) • D z.1 :=
        (hl.comp continuous_fst).sub
          ((continuous_subtype_val.comp continuous_snd).smul (hD.comp continuous_fst))
      exact ((h₁.fst.mul M.continuous.fst.fst).add (h₁.snd.mul M.continuous.fst.snd)).prodMk
        ((h₁.fst.mul M.continuous.snd.fst).add (h₁.snd.mul M.continuous.snd.snd))⟩
  have hkeep : ∀ p (r : I), IsCriticalIn IsLabelled x p → ∀ c,
      IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 →
        IsLabelled (criticalData (fun ξ ↦ c (turnMap (M (p, r)) ξ)) (lab (p, r))) := by
    rintro ⟨p, hp⟩ r hlp c hc hcr
    obtain ⟨q, rfl⟩ := exists_inclPoint (hN.zero _ hp)
    refine isLabelled_turnChart hc hcr (hM _) ?_
    have hcrit := (Slices.fderiv_lastTime_eq_zero_iff hc).1 hcr
    have hL := hlp c hc hcr
    show IsLabelled (criticalData c (_ - (r : ℝ) • (θ (co _) • _)))
    rw [hco' q hp, smul_smul]
    rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hL ⊢
    by_cases hqG : q ∈ tsupport κ
    · have hqW : q ∈ W := hW ⟨hp, hcrit⟩
      have hv : hessValues (ofJet (chartJet c (value x ⟨_, hp⟩).2)) = orbitHessian f q := by
        rw [← criticalData_eq_ofJet hc.contDiffAt_snd]
        exact hessValues_eq_orbitHessian hN hf hqW hp hcrit hc _
      rw [← hv]
      exact isLabelled_sub_lineComponent (chartJet_fst_symm hc.contDiffAt_snd _)
        (hv ▸ hsplit q (hκU hqG)) hL ⟨mul_nonneg r.2.1 (hθ01 q).1,
          mul_le_one₀ r.2.2 (hθ01 q).1 (hθ01 q).2⟩
    · simpa [hsupp hqG] using hL
  obtain ⟨y, G, hy, hval, hfam, hclass⟩ := exists_frameDeformation x M lab hM
    (fun p ↦ by simp [M]) (fun p ↦ by simp [lab, M, turnLabel, labelValue])
  refine ⟨y, G, hfam, fun s hs r ↦ hclass _ s r fun p hp ↦
    hkeep p r (isCriticalIn_of_atParam (hbd _ (hp.symm ▸ hs))), ?_⟩
  -- the chart
  have hyN : IsChartBound y.family N := hy.symm ▸ hN
  have hcs : criticalSet y N = criticalSet x N := by
    rw [criticalSet_eq_image hyN, criticalSet_eq_image hN, hy]
  have hvq : ∀ q (h : inclPoint N q ∈ y.family.total), value y ⟨_, h⟩ =
      ((turnFrame ((1, 0), (slope q, 1)) (value x ⟨inclPoint N q, hy ▸ h⟩).1,
        turnLabel ((1, 0), (slope q, 1))
          ((value x ⟨inclPoint N q, hy ▸ h⟩).2 - D ⟨inclPoint N q, hy ▸ h⟩)) :
        (Fin 2 → Ambient 2) × (ℝ × ℝ)) := fun q h ↦ by
    rw [hval _ h]
    simp [M, lab, hco' q (hy ▸ h)]
    rfl
  let fA : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N := fun q ↦
    turnFrame ((1, 0), (slope q, 1)) (f q)
  have hfA : IsFrameExtension y W fA := isFrameExtension_turn hf
    (((HigherBord.isSmoothAlongFibres_const ((1 : ℝ), (0 : ℝ))).prodMk
      ((hslope.mono (subset_univ W)).prodMk (HigherBord.isSmoothAlongFibres_const (1 : ℝ)))))
    hy fun q _ h ↦ congrArg Prod.fst (hvq q h)
  have hLI : labelledInterior x N ⊆ labelledInterior y N := fun q hq ↦ by
    filter_upwards [hq] with p hp h
    refine isCriticalIn_turn (z := y) (q := ⟨_, h⟩)
      (p := (⟨inclPoint N p, hy ▸ h⟩ : x.family.total)) ?_ rfl
      (hM (⟨inclPoint N p, hy ▸ h⟩, 1)) (hval _ h) (hkeep _ 1 (hp _))
    exact congrArg (fun F : BordismFamily 2 m k _ ↦ fibre F.total _) hy
  have hAB : ∀ q ∈ LA ∪ LB, ∀ h : inclPoint N q ∈ y.family.total,
      D ⟨inclPoint N q, hy ▸ h⟩ = lineComponent (orbitHessian f q)
        (value x ⟨inclPoint N q, hy ▸ h⟩).2 := fun q hq h ↦ by
    simp [D, hco' q (hy ▸ h), θ, hκ1 q hq]
  -- the Hessian of the chart at a critical point
  have hline : ∀ q ∈ criticalSet x N, ∀ h : inclPoint N q ∈ y.family.total, ∀ c,
      IsFrameChart (fibre y.family.total (inclPoint N q).2) (inclPoint N q).1
        (value y ⟨_, h⟩).1 c → ∀ l w, ∃ z : CriticalJet, (∀ v v', z.1 v v' = z.1 v' v) ∧
          hessValues (ofJet z) = orbitHessian f q ∧
          (criticalData c l).hessian w w =
            z.1 (turnMap ((1, 0), (slope q, 1)) w) (turnMap ((1, 0), (slope q, 1)) w) :=
    fun q ⟨hq, hcrit⟩ h c hc l w ↦ by
    obtain ⟨M', -, hleft, hturn⟩ := exists_turnInverse (V := Ambient 2)
      (M := ((1, 0), (slope q, 1))) (by simp [turnDet])
    have hc' := isFrameChart_turn hc M'
    rw [hvq q h, hturn, show fibre y.family.total (inclPoint N q).2 =
      fibre x.family.total (inclPoint N q).2 by rw [hy]] at hc'
    have hcr := (Slices.fderiv_lastTime_eq_zero_iff hc').2 hcrit
    refine ⟨chartJet (fun ξ ↦ c (turnMap M' ξ)) l, chartJet_fst_symm hc'.contDiffAt_snd _, ?_, ?_⟩
    · rw [← criticalData_eq_ofJet hc'.contDiffAt_snd]
      exact hessValues_eq_orbitHessian hN hf (hW ⟨hq, hcrit⟩) hq hcrit hc' l
    · have e := hessian_turnChart hc' hcr ((1, 0), (slope q, 1)) l l w w
      rw [show (fun ξ ↦ c (turnMap M' (turnMap ((1, 0), (slope q, 1)) ξ))) = c from
        funext fun ξ ↦ congrArg c (hleft ξ)] at e
      rw [e, criticalData_eq_ofJet hc'.contDiffAt_snd]
      rfl
  have hslA : ∀ q ∈ LA, slope q = slopeOverSnd (orbitHessian f q) := fun q hq ↦ by
    simp [slope, hκA1 q hq]
  have hslB : ∀ q ∈ LB, slope' q = slopeOverFst (orbitHessian f q) := fun q hq ↦ by
    simp [slope', hκB1 q hq]
  refine ⟨W, fA, interior LA ∩ (W ∩ orbitSecond fA ⁻¹' Ioi 0), interior LB, slope, slope',
    ⟨hyN, hfA, hcs ▸ hW, isOpen_interior.inter
      (hfA.continuousOn_orbitSecond.2.isOpen_inter_preimage hf.1 isOpen_Ioi),
      fun q hq ↦ hq.2.1, isOpen_interior, hslope, hslope', fun q hq h ↦ ?_, fun q hq h ↦ ?_,
      fun q ⟨hqA, hqB⟩ ↦ ?_⟩, fun q hq ↦ ?_⟩
  · refine ⟨?_, hq.2.2⟩
    rw [hvq q h, hAB q (Or.inl (interior_subset hq.1)) h]
    have e := (labelValue_sub_lineComponent (h := orbitHessian f q)
      (value x ⟨inclPoint N q, hy ▸ h⟩).2).1 (hLAG (interior_subset hq.1)).2
    simpa [turnLabel, labelValue, hslA q (interior_subset hq.1)] using e
  · have hqB := interior_subset hq
    have hw : turnMap ((1, 0), (slope q, 1)) (markedVector slope slope' q) =
        (1, slopeOverFst (orbitHessian f q)) := by
      simp only [turnMap_apply, markedVector, hslB q hqB]
      ext <;> ring
    refine ⟨?_, fun c hc hcr ↦ ?_⟩
    · rw [hvq q h, hAB q (Or.inr hqB) h, labelValue_turnLabel, hw]
      exact (labelValue_sub_lineComponent _).2 (hLBG hqB).2
    · have hqc : q ∈ criticalSet x N := hcs ▸ ⟨h, (Slices.fderiv_lastTime_eq_zero_iff hc).1 hcr⟩
      obtain ⟨z, hz, hv, e⟩ :=
        hline q hqc h c hc (value y ⟨_, h⟩).2 (markedVector slope slope' q)
      refine lt_of_lt_of_eq ?_ e.symm
      rw [hw, ← hv]
      exact (hessian_line_pos hz).2 (hv.symm ▸ (hLBG hqB).2)
  · rw [hslA q (interior_subset hqA.1), hslB q (interior_subset hqB)]
    exact slope_mul_slope (hLAG (interior_subset hqA.1)).2 (hLBG (interior_subset hqB)).2
  · by_cases hql : q ∈ labelledInterior x N
    · exact Or.inl (Or.inl (hLI hql))
    rw [hcs] at hq
    rcases hZK.subset ⟨hq, hql⟩ with hqA | hqB
    · have hqA' := interior_subset (hKLA hqA)
      have hq' : q ∈ criticalSet y N := hcs.symm ▸ hq
      obtain ⟨c, hc⟩ := Slices.exists_isFrameChart y ⟨_, hq'.1⟩
      obtain ⟨z, hz, hv, e⟩ := hline q hq hq'.1 c hc (value y ⟨_, hq'.1⟩).2 (0, 1)
      refine Or.inr ⟨hKLA hqA, hW hq, ?_⟩
      show 0 < orbitSecond fA q
      rw [← hfA.hessVV_eq hyN (hW hq) hq'.1 hq'.2 hc (value y ⟨_, hq'.1⟩).2]
      refine lt_of_lt_of_eq ?_ e.symm
      rw [show turnMap ((1, 0), (slope q, 1)) (0, 1) = (slopeOverSnd (orbitHessian f q), 1) by
        simp [turnMap_apply, hslA q hqA'], ← hv]
      exact (hessian_line_pos hz).1 (hv.symm ▸ (hLAG hqA').2)
    · exact Or.inl (Or.inr (hKLB hqB))

end CobordismProgram.Noncompact
