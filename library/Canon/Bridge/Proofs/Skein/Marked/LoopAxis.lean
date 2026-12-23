/-
A trivial annulus beside good bands and its loop beside the axis.
-/
import Canon.Bridge.Proofs.Skein.InverseUnion
import Canon.Bridge.Proofs.Skein.Marked.Axis
import Canon.Bridge.Proofs.Skein.Marked.BallColumn
import Canon.Bridge.Proofs.Skein.Marked.LoopPicture
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Skein.TwoCores.Generic

/-!
# A trivial annulus beside good bands

The column chart contracted by three carries the standard ball into a column and the flat annulus
onto a band around the circle of the column.  Good bands which miss this ball stay good with the
annulus added, and their axis with the vertically framed circle added is an axis; the lowered
curves are the lowered axis with a trivial loop.  Good bands leave points free in every open set.

## Main definitions and results

* `Skein.MarkedBridge.trivialBall`: the ball in a column.
* `Skein.MarkedBridge.exists_loopAxis`: the enlarged bands, axis and tangle.
* `Skein.MarkedBridge.exists_mem_notMem_bandSystemSet`: free points.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein
open Canon.Skein.DiscCircle (planeCircle)
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

section Ball

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The column chart contracted by three: it takes the standard ball into the column. -/
def trivialBall {U : TopologicalSpace.Opens F} (ψ : EuclideanSpace ℝ (Fin 2) → U) (c r : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : F × ℝ :=
  columnChart ψ c r ((1 / 3 : ℝ) • q)

/-- A vertical chart contracted by three is an oriented ball. -/
theorem isOrientedBall_trivialBall (o : Manifold.Orientation (𝓡∂ 2) F)
    {U : TopologicalSpace.Opens F} {ψ : EuclideanSpace ℝ (Fin 2) → U} {c r : ℝ}
    (hχ : IsVerticalChart o (columnChart ψ c r)) :
    IsOrientedBall (thickenedOrientation o) (trivialBall ψ c r) := by
  refine OtherBridge.isOrientedBall_comp_smul_of_le ⟨hχ.1.2.1,
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_, hχ.1.1.injective.injOn⟩
    (by norm_num) (by norm_num)
  rw [Manifold.Orientation.toOther_euclidean]
  exact hχ.1.isOrientationPreserving

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A band family which misses a parametrised link may be added to its annuli. -/
theorem isMarkedLinkParam_append {B : Set F} {n k m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {g : Fin k → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (hg : IsBandFamily thickeningModel g)
    (hd : Disjoint (bandSystemSet c a) (bandSet g)) :
    IsMarkedLinkParam (𝓡∂ 2) B (Fin.append c g) a ∧
      bandSystemSet (Fin.append c g) a = bandSystemSet c a ∪ bandSet g := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hrest⟩ := h
  rw [bandSystemSet, disjoint_union_left] at hd
  refine ⟨⟨⟨h1.append hg hd.1, h2, h3, h4, h5, ?_⟩, hrest⟩, ?_⟩
  · rw [Skein.bandSet_append]
    exact disjoint_union_left.2 ⟨h6, hd.2.symm⟩
  · rw [bandSystemSet, bandSystemSet, Skein.bandSet_append, union_right_comm]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The bands of a parametrised link form a compact set. -/
theorem isCompact_bandSystemSet {B : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsMarkedLinkParam (𝓡∂ 2) B c a) :
    IsCompact (bandSystemSet c a) := by
  obtain ⟨⟨hc, ha, -⟩, -⟩ := h
  have e : bandSet c = ⋃ i, c i '' bandRect := by
    ext x
    simp only [bandSet, mem_ofPred_eq, mem_iUnion, mem_image]
    refine ⟨fun ⟨i, s, t, ht, e⟩ => ?_, fun ⟨i, p, hp, e⟩ => ⟨i, p.1, p.2, abs_le.2 hp.2, e⟩⟩
    refine ⟨i, (Int.fract s, t), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩
    rw [← e]
    have := Periodic.sub_int_mul_eq (f := fun u => c i (u, t)) (c := 1) (x := s)
      (fun u => hc.2.1 i u t) ⌊s⌋
    rwa [mul_one] at this
  have hK : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  rw [bandSystemSet, e]
  exact (isCompact_iUnion fun i => hK.image (hc.1 i).continuous).union
    (isCompact_iUnion fun j => hK.image_of_continuousOn (ha j).continuousOn)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Bands leave free points** in the image of every open set of space under an open embedding
into the interior with bijective differentials. -/
theorem exists_mem_notMem_bandSystemSet {B : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsMarkedLinkParam (𝓡∂ 2) B c a)
    {χ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hχ : ContMDiff (𝓡 3) thickeningModel ∞ χ)
    (hemb : Topology.IsOpenEmbedding χ)
    (hbij : ∀ v, Bijective (mfderiv (𝓡 3) thickeningModel χ v))
    (hint : ∀ v, χ v ∉ thickeningModel.boundary (F × ℝ))
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ v ∈ O, χ v ∉ bandSystemSet c a := by
  obtain ⟨⟨hc, ha, -, -, hbd, -⟩, -⟩ := h
  set f : Fin n ⊕ Fin m ⊕ Fin m × Bool → ℝ × ℝ → F × ℝ :=
    Sum.elim c (Sum.elim a fun k p => a k.1 (p.1, if k.2 then 1 else -1))
  set D : Fin n ⊕ Fin m ⊕ Fin m × Bool → Set (ℝ × ℝ) :=
    Sum.elim (fun _ => univ) (Sum.elim (fun _ => Ioo 0 1 ×ˢ Ioo (-1) 1) fun _ => Ioo 0 1 ×ˢ univ)
  have hD : ∀ k, IsOpen (D k) := by
    rintro (i | j | k)
    exacts [isOpen_univ, isOpen_Ioo.prod isOpen_Ioo, isOpen_Ioo.prod isOpen_univ]
  have hf : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (f k) (D k) := by
    rintro (i | j | ⟨j, b⟩)
    · exact (hc.1 i).contMDiffOn
    · exact (ha j).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    · refine (ha j).comp (contDiff_fst.prodMk contDiff_const).contMDiff.contMDiffOn fun p hp => ?_
      exact ⟨Ioo_subset_Icc_self hp.1, by cases b <;> norm_num⟩
  have hd := Skein.dense_compl_iUnion_image_of_contDiffOn
    (f := fun k p => invFun χ (f k p)) (D := fun k => D k ∩ f k ⁻¹' range χ)
    (fun k => (hf k).continuousOn.isOpen_inter_preimage (hD k) hemb.isOpen_range)
    (fun k p hp => by
      obtain ⟨v, hv⟩ := hp.2
      have h1 : ContMDiffAt thickeningModel (𝓡 3) ∞ (invFun χ) (f k p) :=
        hv ▸ contMDiffAt_invFun hχ hemb (hbij v)
      exact (((contMDiffAt_iff_contDiffAt.1
        (h1.comp p ((hf k).contMDiffAt ((hD k).mem_nhds hp.1)))).of_le (by simp))).contDiffWithinAt)
    (by simp)
  obtain ⟨v, hvO, hv⟩ := hd.inter_open_nonempty O hO hne
  refine ⟨v, hvO, fun hmem => hv ?_⟩
  suffices hk : ∃ k, ∃ p ∈ D k, f k p = χ v by
    obtain ⟨k, p, hp, e⟩ := hk
    exact mem_iUnion.2 ⟨k, p, ⟨hp, ⟨v, e.symm⟩⟩, by
      show invFun χ (f k p) = v
      rw [e, leftInverse_invFun hemb.injective v]⟩
  rcases hmem with ⟨i, s, t, -, e⟩ | hm
  · exact ⟨.inl i, (s, t), mem_univ _, e⟩
  obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hm
  have h01 : p.1 ≠ 0 ∧ p.1 ≠ 1 := by
    refine not_or.1 fun he => hint v ?_
    rw [← e]
    exact (hbd j p hp).2 he
  have h1 : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.1.lt_of_ne h01.1.symm, hp.1.2.lt_of_ne h01.2⟩
  rcases hp.2.1.lt_or_eq with h | h <;> rcases hp.2.2.lt_or_eq with h' | h'
  · exact ⟨.inr (.inl j), p, ⟨h1, h, h'⟩, e⟩
  · refine ⟨.inr (.inr (j, true)), p, ⟨h1, mem_univ _⟩, ?_⟩
    exact (congrArg (a j) (Prod.ext rfl h'.symm : ((p.1, 1) : ℝ × ℝ) = p)).trans e
  · refine ⟨.inr (.inr (j, false)), p, ⟨h1, mem_univ _⟩, ?_⟩
    exact (congrArg (a j) (Prod.ext rfl h : ((p.1, -1) : ℝ × ℝ) = p)).trans e
  · linarith

end Ball

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- A raised loop of a lowered system of curves is the loop. -/
theorem raisePoint_lowerLoop (hB : IsDual S B) (T : MarkedCurves S.carrier B) (i : Fin T.numLoops)
    (t : ℝ) : raisePoint (inclPoint ((T.toTangle hB).loop i t)) = T.loop i t :=
  injective_squashPoint ((squashPoint_raisePoint_inclPoint
    ((T.toTangle hB).isTangleBand.loop_height i t)).trans (T.inclPoint_lowerLoop hB i t))

/-- A raised arc of a lowered system of curves is the arc. -/
theorem raisePoint_lowerArc (hB : IsDual S B) (T : MarkedCurves S.carrier B) (j : Fin T.numArcs)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    raisePoint (inclPoint ((T.toTangle hB).arc j t)) = T.arc j t :=
  injective_squashPoint ((squashPoint_raisePoint_inclPoint
    ((T.toTangle hB).isTangleBand.arc_height j t ht)).trans (T.inclPoint_lowerArc hB j ht))

/-- The lowered axis lies under the bands: raised, its points are on them. -/
theorem mem_bandSystemSet_of_mem_image {T : MarkedCurves S.carrier B}
    {c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ} {a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ}
    (hB : IsDual S B) (hg : IsGoodParam B c a) (hax : IsAxis B c a T.loop T.arc)
    {y : S.carrier × ℝ} {z : S.punctured × ℝ} (hz : z ∈ (T.toTangle hB).image)
    (hyz : squashMap y = inclMap S.punctured z) : y ∈ bandSystemSet c a := by
  obtain ⟨w, hw, rfl⟩ := hz
  rcases hw with hw | hw
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
    have e : squashMap y = squashMap (T.loop i t).proj :=
      hyz.trans (congrArg Bundle.TotalSpace.proj (T.inclPoint_lowerLoop hB i t))
    exact .inl ⟨i, t, 0, by simp, ((injective_squashMap e).trans (hax.2.1 i t)).symm⟩
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
    have e : squashMap y = squashMap (T.arc j t).proj :=
      hyz.trans (congrArg Bundle.TotalSpace.proj (T.inclPoint_lowerArc hB j ht))
    exact .inr (mem_iUnion.2 ⟨j, (t, coreLevel B (a j) t), ⟨ht, coreLevel_mem hg.1 j ht⟩,
      ((injective_squashMap e).trans (hax.2.2.2.1 j t ht)).symm⟩)

/-- The column chart contracted by three lies over the punctured surface. -/
theorem notMem_boundary_columnChart {o : ManifoldOrientation (𝓡∂ 2) S.punctured}
    {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured} (hψ : IsPositivePlaneChart o ψ) (c r : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    columnChart ψ c r v ∉ thickeningModel.boundary (S.carrier × ℝ) := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact fun hb => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (hψ.isPlaneChartMap.isInteriorPoint _)) hb.1

/-- **The annulus beside good bands.**  Good bands which miss the ball of a column keep an axis
when the annulus is added; lowered, it is the old one with a trivial loop in the column. -/
theorem exists_loopAxis (hB : IsDual S B) (o : Manifold.Orientation (𝓡∂ 2) S.carrier)
    (ho : S.orientation = o.toOther) {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured}
    (hψ : IsPositivePlaneChart S.puncturedOrientation ψ) {c₀ r : ℝ} (hr : 0 < r)
    (h0 : 0 ≤ c₀ - r) (h1 : c₀ + r ≤ 1) (T : MarkedCurves S.carrier B)
    {c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ} {a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ}
    (hg : IsGoodParam B c a) (hax : IsAxis B c a T.loop T.arc)
    (hd : Disjoint (trivialBall ψ c₀ r '' standardBall) (bandSystemSet c a)) :
    IsColumn (ψ ∘ Canon.Skein.planePoint) modelBox c₀ (r / 5) (T.toTangle hB).support ∧
      ∃ (α : Canon.Skein.StatedTangle S.punctured) (T' : MarkedCurves S.carrier B)
        (c' : Fin T'.numLoops → ℝ × ℝ → S.carrier × ℝ)
        (a' : Fin T'.numArcs → ℝ × ℝ → S.carrier × ℝ),
        AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c₀ (r / 5) (T.toTangle hB).support
          (T.toTangle hB).statedEnds unknotModel ∅ α ∧
        IsGoodParam B c' a' ∧ IsAxis B c' a' T'.loop T'.arc ∧
        bandSystemSet c' a' = bandSystemSet c a ∪ trivialBall ψ c₀ r '' standardAnnulus ∧
        S.IsLink α ∧ (T'.toTangle hB).IsIsotopic α := by
  set β := T.toTangle hB
  set χ := trivialBall ψ c₀ r with hχdef
  have hchart : IsVerticalChart o (columnChart ψ c₀ r) := isVerticalChart_columnChart o
    (by rw [← ho]; exact hψ) hr h0 h1
  have hball := isOrientedBall_trivialBall o hchart
  have hc₀ : c₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the column misses the lowered axis
  have hcol : IsColumn (ψ ∘ Canon.Skein.planePoint) modelBox c₀ (r / 5) β.support := by
    refine ⟨by positivity, by linarith, by linarith, disjoint_left.2 ?_⟩
    rintro z hz ⟨p, hp, rfl⟩
    obtain ⟨hp1, hp2⟩ := abs_lt.1 (hp 2)
    have hh : c₀ + r / 5 * p 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> nlinarith
    let y : S.carrier × ℝ := ((ψ (Canon.Skein.planePoint p) : S.carrier),
      Real.log ((c₀ + r / 5 * p 2) / (1 - (c₀ + r / 5 * p 2))))
    have hy : squashMap y = inclMap S.punctured (column (ψ ∘ Canon.Skein.planePoint) c₀ (r / 5) p)
        :=
      Prod.ext rfl (sigmoid_log_div hh)
    refine hd.notMem_of_mem_left ?_ (mem_bandSystemSet_of_mem_image hB hg hax hz hy)
    refine ⟨(3 : ℝ) • (!₂[p 0, p 1, p 2 / 5] : EuclideanSpace ℝ (Fin 3)), fun i => ?_, ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
      have key : |(!₂[p 0, p 1, p 2 / 5] : EuclideanSpace ℝ (Fin 3)) i| ≤ 1 := by
        fin_cases i
        · simpa using (hp 0).le
        · simpa using (hp 1).le
        · simpa [abs_div] using (by linarith [hp 2] : |p 2| / 5 ≤ 1)
      norm_num
      linarith
    · simp only [hχdef, trivialBall, smul_smul]
      norm_num
      refine Prod.ext ?_ ?_
      · show ((ψ _ : S.punctured) : S.carrier) = ((ψ _ : S.punctured) : S.carrier)
        congr 2
      · simp only [columnChart, y]
        have : |p 2 / 5| < 1 / 4 := by rw [abs_lt]; constructor <;> linarith
        simp [StatedClosed.squeeze_eq_self this, show r / 5 * p 2 = r * (p 2 / 5) by ring]
  refine ⟨hcol, ?_⟩
  -- the loop beside the tangle
  set γ := unknotLoop ψ c₀ (r / 5) with hγ
  have hband := isFramedLinkBand_unknotLoop hψ.isPlaneChartMap c₀ (k := r / 5) (by positivity)
  have hγpiece : range γ =
      columnPiece (ψ ∘ Canon.Skein.planePoint) c₀ (r / 5) (unknotModel ∩ modelBox) :=
    range_unknotLoop ψ c₀ (r / 5)
  have hoff : ∀ t, (γ t).proj ∉ β.image := fun t ht => by
    obtain ⟨p, ⟨-, hp⟩, e⟩ := hγpiece.le ⟨t, rfl⟩
    exact hcol.2.2.2.notMem_of_mem_left ht ⟨p, hp, congrArg Bundle.TotalSpace.proj e⟩
  have hT := β.isTangle_withLoop hband (fun _ => hc₀) (fun t => hψ.isPlaneChartMap.isInteriorPoint
      _)
    hoff
  let α : Canon.Skein.StatedTangle S.punctured :=
    Canon.Skein.StatedTangle.ofStrands (β.withLoop γ) hT β.state
  obtain ⟨hsupp, hends⟩ := β.support_withLoop hT
  have hαB : EndsOver S B α := fun p => T.endsOver_toTangle hB p
  have hα : S.IsLink α := T.isLink_toTangle hB
  -- the annulus beside the bands
  set g : Fin 1 → ℝ × ℝ → S.carrier × ℝ := fun _ q => χ (tiltedBand 0 q)
  have hgfam : IsBandFamily thickeningModel g := SkeinModule.isBandFamily_comp_tiltedBand hball 0
  have hgset : bandSet g = χ '' standardAnnulus := by
    rw [Skein.bandSet_comp χ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  obtain ⟨hpar, hset⟩ := isMarkedLinkParam_append hg.1 hgfam
    (hgset ▸ (hd.mono_left (image_mono standardAnnulus_subset_standardBall)).symm)
  let T' := curvesOf hB α hαB
  let c' : Fin T'.numLoops → ℝ × ℝ → S.carrier × ℝ := Fin.append c g
  refine ⟨α, T', c', a, ⟨?_, ?_⟩, ⟨hpar, hg.2⟩, ?_, ?_, hα,
    .rel _ _ (isotopyStep_toTangle_curvesOf hB α hαB hα.1)⟩
  · exact hsupp.trans (congrArg _ hγpiece)
  · refine hends.trans ?_
    simp [columnEnds]
  swap
  · rw [hgset] at hset
    exact hset
  -- the axis
  obtain ⟨-, hlp, hli, hap, hnor⟩ := hax
  have hleft : ∀ (i : Fin T.numLoops) t, T'.loop (Fin.castAdd 1 i) t = T.loop i t := fun i t => by
    exact (congrArg (fun f => raisePoint (inclPoint (f t)))
      (Fin.append_left β.loop (fun _ => γ) i)).trans (raisePoint_lowerLoop hB T i t)
  have harc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc j t = T.arc j t := fun j t ht =>
    raisePoint_lowerArc hB T j ht
  set h₀ := Real.log (c₀ / (1 - c₀))
  have hplane : ∀ q, χ (tiltedBand 0 q) =
      ((χ (tiltedBand 0 q)).1, h₀) := fun q => Prod.ext rfl (by
    simp only [hχdef, trivialBall, columnChart, h₀]
    simp [tiltedBand, StatedClosed.squeeze_eq_self (x := 0) (by norm_num)])
  have hright : ∀ t, (T'.loop (Fin.natAdd T.numLoops 0) t).proj = g 0 (t, 0) ∧
      ∃ k : ℝ, k ≠ 0 ∧ (T'.loop (Fin.natAdd T.numLoops 0) t).vector = (0, k) := fun t => by
    have e : T'.loop (Fin.natAdd T.numLoops 0) t = raisePoint (inclPoint (γ t)) :=
      congrArg (fun f : ℝ → FramedPoint S.punctured => raisePoint (inclPoint (f t)))
        (Fin.append_right β.loop (fun _ => γ) 0)
    rw [e]
    refine ⟨?_, _, (div_ne_zero (by positivity : r / 5 ≠ 0) (squashSpeed_pos h₀).ne'), rfl⟩
    show ((ψ (planeCircle t) : S.carrier), h₀) = χ (tiltedBand 0 (t, 0))
    rw [hplane]
    refine Prod.ext ?_ rfl
    show ((ψ _ : S.punctured) : S.carrier) = ((ψ _ : S.punctured) : S.carrier)
    congr 2
    ext i
    fin_cases i <;> simp [Canon.Skein.planePoint, planeCircle, tiltedBand, Canon.planePoint] <;>
        ring
  refine ⟨T'.isMarkedCurves, fun i t => ?_, fun i t => ?_, fun j t ht => ?_, fun j => ?_⟩
  · revert i
    show ∀ i : Fin (T.numLoops + 1), (T'.loop i t).proj = c' i (t, 0)
    refine Fin.addCases (fun i => ?_) fun i => ?_
    · exact ((congrArg _ (hleft i t)).trans (hlp i t)).trans
        (congrFun (Fin.append_left c g i).symm _)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (hright t).1.trans (congrFun (Fin.append_right c g 0).symm _)
  · revert i
    show ∀ i : Fin (T.numLoops + 1), LinearIndependent ℝ
      ![loopVel (c' i) (t, 0), loopAcross (c' i) (t, 0), (T'.loop i t).vector]
    refine Fin.addCases (fun i => ?_) fun i => ?_
    · exact Eq.mpr (congrArg₂ (fun f (v : Vec3) => LinearIndependent ℝ
        ![loopVel f (t, 0), loopAcross f (t, 0), v]) (Fin.append_left c g i)
        (congrArg FramedPoint.vector (hleft i t))) (hli i t)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨-, k, hk, hv⟩ := hright t
      refine Eq.mpr (congrArg₂ (fun f (v : Vec3) => LinearIndependent ℝ
        ![loopVel f (t, 0), loopAcross f (t, 0), v]) (Fin.append_right c g 0) hv) ?_
      have hsnd : ∀ v : ℝ × ℝ,
          ((mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (g 0) (t, 0) v : Vec3)).2 = 0 := fun v => by
        have hX : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun q => (g 0 q).1 :=
          contMDiff_fst.comp (hgfam.1 0)
        rw [show g 0 = fun q => ((g 0 q).1, h₀) from funext hplane,
          mfderiv_prodMk (hX.mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
        rfl
      have hpair := linearIndependent_pair_of_injective (hgfam.2.2.1 0 t 0 (by simp))
        (v := ((1 : ℝ), (0 : ℝ))) (w := ((0 : ℝ), (1 : ℝ))) (by simp)
      refine Fintype.linearIndependent_iff.2 fun x hx => ?_
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        at hx
      have e2 := congrArg Prod.snd hx
      have hv₁ : (loopVel (g 0) (t, 0)).2 = 0 := hsnd (1, 0)
      have hv₂ : (loopAcross (g 0) (t, 0)).2 = 0 := hsnd (0, 1)
      simp only [Prod.snd_add, Prod.smul_snd, hv₁, hv₂, smul_eq_mul, mul_zero, zero_add,
        Prod.snd_zero, mul_eq_zero, hk, or_false] at e2
      rw [e2, zero_smul, add_zero] at hx
      obtain ⟨hx0, hx1⟩ := LinearIndependent.pair_iff.1 hpair _ _ hx
      intro i
      fin_cases i
      exacts [hx0, hx1, e2]
  · rw [harc j t ht]
    exact hap j t ht
  · obtain ⟨n1, n2, n3⟩ := hnor j
    refine ⟨n1.congr fun t ht => ?_, fun t ht => ?_, fun b => ?_⟩
    · show (⟨_, (T'.arc j t).vector⟩ : FramedPoint S.carrier) = ⟨_, (T.arc j t).vector⟩
      rw [harc j t ht]
    · show LinearIndependent ℝ ![_, _, (T'.arc j t).vector]
      rw [harc j t ht]
      exact n2 t ht
    · show ∃ k > (0 : ℝ), (T'.arc j (endTime b)).vector = (0, k)
      rw [harc j _ (endTime_mem_Icc b)]
      exact n3 b

end Skein.MarkedBridge
