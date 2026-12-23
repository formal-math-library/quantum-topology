/-
The crossing of a ribbon through the common face of two tetrahedra.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.ShownGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Crossing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FaceSplice
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.PushStep
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse

/-!
# The crossing of a common face

Two tetrahedra read together around the barycentre of their common face are, in the chart of the
graph, coordinates with a crease.  The ribbon through the barycentre is a framed curve that
crosses the crease and advances on both sides.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.sideEquiv`: from the coordinates across a face to
  those of one of its tetrahedra.
* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.crossCoord`: the two traces across the face.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_framedCrossing`
-/

open Set Filter Function Metric CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum
open FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

namespace FaceCoordinates

/-- The linear inverse of the coordinates at a face. -/
def faceInverse (j : Fin 4) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  fderiv ℝ (faceDiffeo j).symm (faceDiffeo j 0)

theorem hasFDerivAt_faceDiffeo (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    HasFDerivAt (faceDiffeo j) (faceVector j) w := by
  rw [show (⇑(faceDiffeo j) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = fun x => faceDiffeo j 0 + faceVector j x
    from funext (faceDiffeo_eq_add j)]
  exact (faceVector j).hasFDerivAt.const_add _

theorem faceInverse_faceVector (j : Fin 4) (x : ℝ × ℝ × ℝ) :
    faceInverse j (faceVector j x) = x := by
  have h := (((faceDiffeo j).symm.contMDiff.contDiff.differentiable (by simp)
    (faceDiffeo j 0)).hasFDerivAt).comp (0 : ℝ × ℝ × ℝ) (hasFDerivAt_faceDiffeo j 0)
  rw [show (⇑(faceDiffeo j).symm ∘ ⇑(faceDiffeo j)) = id from
    funext (faceDiffeo j).symm_apply_apply] at h
  exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L x) (h.unique (hasFDerivAt_id _))

theorem faceVector_faceInverse (j : Fin 4) (y : ℝ × ℝ × ℝ) :
    faceVector j (faceInverse j y) = y := by
  obtain ⟨x, rfl⟩ := (LinearMap.injective_iff_surjective
    (f := (faceVector j).toLinearMap)).1 (LeftInverse.injective (faceInverse_faceVector j)) y
  exact congrArg _ (faceInverse_faceVector j x)

theorem bijective_faceVector (j : Fin 4) : Bijective (faceVector j) :=
  ⟨LeftInverse.injective (faceInverse_faceVector j),
    RightInverse.surjective (faceVector_faceInverse j)⟩

theorem hasFDerivAt_faceDiffeo_symm (j : Fin 4) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (faceDiffeo j).symm (faceInverse j) p := by
  have e : (⇑(faceDiffeo j).symm : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =
      fun p => faceInverse j (p - faceDiffeo j 0) := funext fun p => by
    conv_rhs => rw [← (faceDiffeo j).apply_symm_apply p, faceDiffeo_eq_add, add_sub_cancel_left,
      faceInverse_faceVector]
  rw [e]
  exact (faceInverse j).hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const _)

/-- The coordinates across a face reflected in it. -/
def reflectEquiv : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))

theorem reflectEquiv_apply (x : ℝ × ℝ × ℝ) : reflectEquiv x = (x.1, x.2.1, -x.2.2) :=
  rfl

/-- From the coordinates across a face to those of the tetrahedron above it or below it. -/
def sideEquiv (up : Bool) : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  if up then .refl ℝ _ else reflectEquiv

theorem sideEquiv_self (up : Bool) (x : ℝ × ℝ × ℝ) : sideEquiv up (sideEquiv up x) = x := by
  cases up <;> simp [sideEquiv, reflectEquiv_apply]

theorem norm_sideEquiv (up : Bool) (x : ℝ × ℝ × ℝ) : ‖sideEquiv up x‖ = ‖x‖ := by
  cases up <;> simp [sideEquiv, reflectEquiv_apply, Prod.norm_def]

theorem sideEquiv_depth (up : Bool) (x : ℝ × ℝ × ℝ) :
    (sideEquiv up x).2.2 = outward up * x.2.2 := by
  cases up <;> simp [sideEquiv, reflectEquiv_apply, outward]

theorem depth_nonneg_iff (up : Bool) (x : ℝ × ℝ × ℝ) :
    0 ≤ (sideEquiv up x).2.2 ↔ x ∈ halfSpace up := by
  cases up <;> simp [sideEquiv, reflectEquiv_apply, halfSpace]

theorem det3_sideEquiv (up : Bool) (x y : ℝ × ℝ × ℝ) :
    det3 (sideEquiv up x) sheetDir (sideEquiv up y) = outward up * det3 x sheetDir y := by
  cases up <;> simp [sideEquiv, reflectEquiv_apply, outward, det3, sheetDir]
  ring

/-- The curves `za` up to `va` and `zb` up to `vb` read across their common face. -/
def crossCoord (ja jb : Fin 4) (za zb : ℝ → ℝ × ℝ × ℝ) (va vb s : ℝ) : ℝ × ℝ × ℝ :=
  if s ≤ 0 then sideEquiv false ((faceDiffeo ja).symm (za (va + s)))
  else sideEquiv true ((faceDiffeo jb).symm (zb (vb - s)))

end FaceCoordinates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {z n : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {μ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ}
  {P : W.carrier ≃ₜ W.carrier}
  {hP : P '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}

/-- The ribbon of a face `a`, counted from the crossing `va`. -/
def crossStrand (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
    (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (a : Fin (orbifoldSystem t).card × Fin 4) (va s : ℝ) : ℝ × ℝ × ℝ :=
  G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a (va + s))

/-- The framing of the ribbon of a face `a`, counted from the crossing `va`. -/
def crossFraming (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
    (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (a : Fin (orbifoldSystem t).card × Fin 4) (va s : ℝ) : ℝ × ℝ × ℝ :=
  G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a (va + s))

theorem contDiff_legParam (a : Fin (orbifoldSystem t).card × Fin 4) :
    ContDiff ℝ ∞ (legParam G ribbonAt a) := by
  unfold legParam
  fun_prop

theorem contDiff_crossStrand (a : Fin (orbifoldSystem t).card × Fin 4) (va : ℝ) :
    ContDiff ℝ ∞ (crossStrand G ribbonAt a va) ∧ ContDiff ℝ ∞ (crossFraming G ribbonAt a va) :=
  have h : ContDiff ℝ ∞ fun s => legParam G ribbonAt a (va + s) :=
    (contDiff_legParam a).comp (contDiff_const.add contDiff_id)
  ⟨(G.diagram.strand_contDiff _).comp h, (G.diagram.framing_contDiff _).comp h⟩

/-- A trace in the coordinates at its face falls and is framed by the middle sheet. -/
theorem IsLegTrace.faceCoord {K : Set (ℝ × ℝ × ℝ)} {j : Fin 4} {l : ℝ} {z n : ℝ → ℝ × ℝ × ℝ}
    (h : IsLegTrace K j l z n) :
    (∀ u ∈ Icc 0 l, HasDerivWithinAt (fun s => (faceDiffeo j).symm (z s))
        (faceInverse j (derivWithin z (Icc 0 l) u)) (Icc 0 l) u ∧
      (faceInverse j (derivWithin z (Icc 0 l) u)).2.2 < 0) ∧
    ∀ u ∈ Ico 0 l, det3 (faceInverse j (derivWithin z (Icc 0 l) u))
      FaceCoordinates.sheetDir (faceInverse j (n u)) < 0 := by
  have hz : ∀ u ∈ Icc 0 l, HasDerivWithinAt z (derivWithin z (Icc 0 l) u) (Icc 0 l) u :=
    fun u hu => ((h.contDiffOn.differentiableOn one_ne_zero) u hu).hasDerivWithinAt
  have hL : ∀ u ∈ Icc 0 l, derivWithin (fun s => legCoord j (z s)) (Icc 0 l) u =
      (legVector j).symm (faceVector j (faceInverse j (derivWithin z (Icc 0 l) u))) := fun u hu => by
    rw [faceVector_faceInverse]
    exact ((hasFDerivAt_legCoord j (z u)).comp_hasDerivWithinAt u (hz u hu)).derivWithin
      (uniqueDiffOn_Icc h.pos u hu)
  refine ⟨fun u hu => ⟨(hasFDerivAt_faceDiffeo_symm j (z u)).comp_hasDerivWithinAt u (hz u hu),
    ?_⟩, fun u hu => ?_⟩
  · have := h.approach u hu
    rw [hL u hu, legVector_symm_faceVector_depth] at this
    linarith
  · rw [← det3_faceVector j, ← hL u (Ico_subset_Icc_self hu), faceVector_faceInverse,
      ← ContinuousLinearEquiv.coe_coe, ← fderiv_legCoord j (z u)]
    exact h.framed u hu

/-- **The ribbon through a common face crosses a crease.** -/
theorem exists_framedCrossing (hG : IsDualShape t G ribbonAt couponAt)
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron)
    (hbij : ∀ a, ∀ p ∈ closedTetrahedron, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron p))
    (hT : IsTracedBy G ribbonAt couponAt ((orbifoldSystem t).map P hP).chart κ z n v μ)
    (hend : ∀ a, z a (v a) = faceDiffeo a.2 0) (hn : G.nhd.Nonempty)
    {a b : Fin (orbifoldSystem t).card × Fin 4} (hab : (orbifoldSystem t).mate a = some b)
    {r : ℝ} (hr : 0 < r) :
    ∃ R a₀, 0 < R ∧ R ≤ r ∧ R ≤ 1 / 12 ∧ a₀ < v a ∧ a₀ < v b ∧
      MapsTo (((orbifoldSystem t).map P hP).sew a b) (ball 0 R) (G.chart hn '' G.nhd) ∧
      IsFramedCrossing (invFunOn (G.chart hn) G.nhd ∘ ((orbifoldSystem t).map P hP).sew a b) R
        (crossStrand G ribbonAt a (v a)) (crossFraming G ribbonAt a (v a))
        (crossCoord a.2 b.2 (z a) (z b) (v a) (v b)) a₀ := by
  set T := (orbifoldSystem t).map P hP with hTdef
  set Γ := G.chart hn with hΓdef
  set N := G.nhd
  set σ := invFunOn Γ N ∘ T.sew a b with hσ
  set S := crossStrand G ribbonAt a (v a) with hS
  set zz := crossCoord a.2 b.2 (z a) (z b) (v a) (v b) with hzz
  have hab' : T.mate a = some b := hab
  obtain ⟨hsum, hva1⟩ := (hT.crossing a).2 b hab
  have hvb1 : v b < 1 := ((hT.crossing b).2 a ((orbifoldSystem t).mate_symm a b hab)).2
  have hva0 := (hT.isLegTrace a).pos
  have hvb0 := (hT.isLegTrace b).pos
  set c : Bool → Fin (orbifoldSystem t).card × Fin 4 := fun up => if up then b else a with hc
  have hmate : ∀ up, ∃ d, (orbifoldSystem t).mate (c up) = some d := fun up => by
    cases up
    exacts [⟨b, hab⟩, ⟨a, (orbifoldSystem t).mate_symm a b hab⟩]
  have hv1 : ∀ up, v (c up) < 1 := fun up => by cases up <;> assumption
  have hΓ := fun p (hp : p ∈ N) =>
    isLocalDiffeomorphAt_chart G.isOpen_nhd (G.contMDiffOn_chart hn) (G.preservesAt_chart hn) hp
  have hΓN : IsOpen (Γ '' N) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    exact (Canon.contMDiffAt_invFunOn_of_injOn G.isOpen_nhd (G.injOn_chart hn) hp (hΓ p hp).1).2
  have hinv : ∀ x ∈ Γ '' N, invFunOn Γ N x ∈ N ∧ Γ (invFunOn Γ N x) = x := fun x hx =>
    ⟨invFunOn_mem hx, invFunOn_eq hx⟩
  -- the two sides of the sewing
  have hsew : ∀ up, ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) ∩ halfSpace up,
      T.sew a b x = T.chart (c up).1 (faceDiffeo (c up).2 (sideEquiv up x)) := by
    rintro (_ | _) x ⟨hx, hx'⟩
    · exact T.sew_of_le a b hx'
    · rcases lt_or_eq_of_le (show (0 : ℝ) ≤ x.2.2 from hx') with h | h
      · exact T.sew_of_lt a b h
      · refine (T.sew_of_le a b h.symm.le).trans ?_
        rw [show (x.1, x.2.1, -x.2.2) = x from Prod.ext rfl (Prod.ext rfl (by simp [← h]))]
        exact T.faceMap_mate hab' hx h.symm
  have hside : ∀ up, ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12) ∩ halfSpace up,
      faceDiffeo (c up).2 (sideEquiv up x) ∈ closedTetrahedron := fun up x hx =>
    (faceDiffeo_mem_openStar _ (by rw [mem_ball_zero_iff, norm_sideEquiv, ← mem_ball_zero_iff]
                                   exact hx.1) ((depth_nonneg_iff up x).2 hx.2)).1
  -- the curve in the coordinates
  have hIcc : ∀ up, ∀ l ∈ Icc (0 : ℝ) (v (c up)), μ (c up) l = l ∧ T.chart (c up).1 (z (c up) l) =
      Γ (G.diagram.strand (legRibbon G ribbonAt (c up)) (legParam G ribbonAt (c up) l)) :=
    fun up l hl => by
    obtain ⟨d, hd⟩ := hmate up
    have hμ := hT.parameter_eq _ d hd l hl
    have := hT.point hn (c up) l hl (by rw [hμ]; exact hl.2.trans_lt (hv1 up))
    rw [hμ] at this
    exact ⟨hμ, this⟩
  have hparam : ∀ up s, legRibbon G ribbonAt (c up) = legRibbon G ribbonAt a ∧
      legParam G ribbonAt (c up) (v (c up) - outward up * s) =
        legParam G ribbonAt a (v a + s) := by
    rintro (_ | _) s
    · simp [hc, outward]
    · refine ⟨(legParam_mate hG.hasDualLegs hab 0).1,
        ((legParam_mate hG.hasDualLegs hab _).2).trans ?_⟩
      show legParam G ribbonAt a (1 - (v b - outward true * s)) = _
      congr 1
      simp [outward]
      linarith
  have hzz_eq : ∀ up, ∀ s, (if up then 0 ≤ s else s ≤ 0) →
      zz s = sideEquiv up ((faceDiffeo (c up).2).symm (z (c up) (v (c up) - outward up * s))) := by
    rintro (_ | _) s hs
    · simp [hzz, crossCoord, hc, outward, show s ≤ 0 from hs]
    · rcases (show (0 : ℝ) ≤ s from hs).eq_or_lt with rfl | h
      · simp [hzz, crossCoord, hc, outward, hend, sideEquiv]
      · simp [hzz, crossCoord, hc, outward, not_le.2 h]
  have hzz0 : zz 0 = 0 := by simp [hzz, crossCoord, hend]
  -- radii
  have hN0 : Γ (S 0) ∈ Γ '' N ∧ T.sew a b 0 = Γ (S 0) := by
    have hS0 : S 0 ∈ N := G.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _
      (legParam_mem a ⟨by linarith, by linarith⟩)⟩),
      strand_legParam_mem hG.hasDualLegs a ⟨by linarith, by linarith⟩ fun h => by simp [h] at hab⟩
    refine ⟨mem_image_of_mem _ hS0, ?_⟩
    rw [hsew false 0 ⟨mem_ball_self (by norm_num), zero_mem_halfSpace _⟩, map_zero]
    simp only [hS, crossStrand, add_zero]
    exact (congrArg _ (hend a).symm).trans (hIcc false (v a) ⟨hva0.le, le_rfl⟩).2
  obtain ⟨R₀, hR₀, hRsub⟩ := Metric.mem_nhds_iff.1
    (((T.continuousOn_sew hab').continuousAt (ball_mem_nhds _ (by norm_num))).eventually_mem
      (hΓN.mem_nhds (hN0.2 ▸ hN0.1)))
  set R := min (min R₀ r) (1 / 12) with hR
  have hRpos : 0 < R := lt_min (lt_min hR₀ hr) (by norm_num)
  have hR12 : R ≤ 1 / 12 := min_le_right _ _
  have hmaps : MapsTo (T.sew a b) (ball 0 R) (Γ '' N) := fun x hx =>
    hRsub (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx)
  have hball : ∀ up, ball (0 : ℝ × ℝ × ℝ) R ∩ halfSpace up ⊆
      ball (0 : ℝ × ℝ × ℝ) (1 / 12) ∩ halfSpace up := fun up =>
    inter_subset_inter_left _ (ball_subset_ball hR12)
  have hzc : ∀ up, ContinuousAt (fun s => sideEquiv up ((faceDiffeo (c up).2).symm
      (IccExtend (hT.isLegTrace (c up)).pos.le (fun l => z (c up) l)
        (v (c up) - outward up * s)))) 0 := fun up => by
    have h := ((hT.isLegTrace (c up)).contDiffOn.continuousOn.domRestrict).Icc_extend'
      (h := (hT.isLegTrace (c up)).pos.le)
    exact ((sideEquiv up).continuous.comp ((faceDiffeo (c up).2).symm.continuous.comp
      (h.comp (by fun_prop)))).continuousAt
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Ioo (-v a) (v b) ∧ s ∈ Ioo (-v b) (v a) ∧
      ∀ up : Bool, (if up then 0 ≤ s else s ≤ 0) → zz s ∈ ball (0 : ℝ × ℝ × ℝ) R := by
    refine .and (Ioo_mem_nhds (by linarith) hvb0) (.and (Ioo_mem_nhds (by linarith) hva0) ?_)
    rw [eventually_all]
    intro up
    filter_upwards [(hzc up).eventually_mem ((isOpen_ball (x := (0 : ℝ × ℝ × ℝ)) (ε := R)).mem_nhds (by
      simpa [hend] using hRpos)), Ioo_mem_nhds (show -v (c up) < (0 : ℝ) by
        linarith [(hT.isLegTrace (c up)).pos]) (hT.isLegTrace (c up)).pos] with s hs hs' hs''
    rw [hzz_eq up s hs'']
    have : v (c up) - outward up * s ∈ Icc 0 (v (c up)) := by
      cases up <;> simp [outward] at hs' hs'' ⊢ <;> exact ⟨by linarith, by linarith⟩
    rwa [IccExtend_of_mem _ _ this] at hs
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 hev
  set a₀ := δ / 2 with ha₀
  have hsI : ∀ s ∈ Icc (-a₀) a₀, s ∈ ball (0 : ℝ) δ := fun s hs => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hs.1, hs.2, ha₀]
  have ha₀a : a₀ < v a ∧ a₀ < v b := by
    obtain ⟨h1, h2, -⟩ := hδs (hsI a₀ ⟨by linarith, le_rfl⟩)
    exact ⟨h2.2, h1.2⟩
  have hsb : ∀ up, ∀ s ∈ sideInterval up a₀,
      (if up then 0 ≤ s else s ≤ 0) ∧ v (c up) - outward up * s ∈ Icc 0 (v (c up)) := by
    rintro (_ | _) s ⟨h1, h2⟩ <;> simp [hc, outward] <;>
      exact ⟨by linarith, by linarith [ha₀a.1, ha₀a.2], by linarith⟩
  have hcoord : ∀ up, ∀ s ∈ sideInterval up a₀,
      zz s ∈ ball (0 : ℝ × ℝ × ℝ) R ∩ halfSpace up := fun up s hs => by
    obtain ⟨hsgn, hl⟩ := hsb up s hs
    refine ⟨(hδs (hsI s (mem_sideInterval_iff.2 ⟨by linarith, up, hs⟩))).2.2 up hsgn, ?_⟩
    rw [← depth_nonneg_iff, hzz_eq up s hsgn, sideEquiv_self]
    show (0 : ℝ) ≤ 4 * bary _ _
    exact mul_nonneg zero_le_four (((hT.isLegTrace (c up)).mem_quarterRegion
      (fun m => by
        rw [hend]
        exact bary_faceDiffeo_succAbove_pos _ (mem_ball_self (by norm_num)) m) hl).2.1 _)
  have hσz : ∀ up, ∀ s ∈ sideInterval up a₀, T.sew a b (zz s) = Γ (S s) ∧ S s ∈ N ∧
      σ (zz s) = S s := fun up s hs => by
    obtain ⟨hsgn, hl⟩ := hsb up s hs
    have hl1 : v a + s ∈ Icc (0 : ℝ) 1 := by
      cases up <;> simp [hc, outward] at hl ⊢ <;> exact ⟨by linarith, by linarith⟩
    have hN : S s ∈ N := G.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _
      (legParam_mem a hl1)⟩), strand_legParam_mem hG.hasDualLegs a hl1 fun h => by simp [h] at hab⟩
    have e : T.sew a b (zz s) = Γ (S s) := by
      rw [hsew up _ (hball up (hcoord up s hs)), hzz_eq up s hsgn, sideEquiv_self,
        Diffeomorph.apply_symm_apply, (hIcc up _ hl).2, (hparam up s).1, (hparam up s).2]
      rfl
    refine ⟨e, hN, ?_⟩
    rw [hσ, Function.comp_apply, e]
    exact (G.injOn_chart hn).leftInvOn_invFunOn hN
  have hderiv : ∀ up, ∀ s ∈ sideInterval up a₀, HasDerivWithinAt zz (sideEquiv up
      (-outward up • faceInverse (c up).2
        (derivWithin (z (c up)) (Icc 0 (v (c up))) (v (c up) - outward up * s))))
      (sideInterval up a₀) s := fun up s hs => by
    have h1 := ((hT.isLegTrace (c up)).faceCoord.1 _ (hsb up s hs).2).1.scomp (h := fun s =>
      v (c up) - outward up * s) s
      ((((hasDerivWithinAt_id s (sideInterval up a₀)).const_mul (outward up)).const_sub
        (v (c up)))) fun x hx => (hsb up x hx).2
    have h2 := (sideEquiv up).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s h1
    simp only [mul_one] at h2
    exact h2.congr (fun x hx => hzz_eq up x (hsb up x hx).1) (hzz_eq up s (hsb up s hs).1)
  have huD : ∀ up, UniqueDiffOn ℝ (sideInterval up a₀) := fun up => by
    cases up <;> exact uniqueDiffOn_Icc (by linarith)
  refine ⟨R, a₀, hRpos, (min_le_left _ _).trans (min_le_right _ _), hR12, ha₀a.1, ha₀a.2, hmaps,
    hRpos, fun up => ?_, ?_, fun up x hx => ?_, (contDiff_crossStrand a (v a)).1,
    (contDiff_crossStrand a (v a)).2, by linarith, ?_, hzz0, fun up => ?_, hcoord,
    fun s hs => ?_, fun s hs h0 => ?_, fun up s hs => ?_, ?_, fun s hs h0 x hx => ?_⟩
  · -- once differentiable on each side
    intro x hx
    have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
        (T.chart (c up).1 ∘ fun x => faceDiffeo (c up).2 (sideEquiv up x))
        (ball 0 R ∩ halfSpace up) x :=
      ((hC1 _) _ (hside up x (hball up hx))).comp x
        ((((faceDiffeo (c up).2).contMDiff.contDiff.comp (sideEquiv up).contDiff).of_le
          (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contMDiff x).contMDiffWithinAt
        fun y hy => hside up y (hball up hy)
    have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (T.sew a b)
        (ball 0 R ∩ halfSpace up) x :=
      h1.congr (fun y hy => hsew up y (hball up hy)) (hsew up x (hball up hx))
    obtain ⟨p, hp, e⟩ := hmaps hx.1
    have h3 : ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (invFunOn Γ N) (T.sew a b x) :=
      e ▸ ((Canon.contMDiffAt_invFunOn_of_injOn G.isOpen_nhd (G.injOn_chart hn) hp
        (hΓ p hp).1).1.of_le (by simp))
    exact contMDiffWithinAt_iff_contDiffWithinAt.1 (h3.comp_contMDiffWithinAt x h2)
  · intro x hx y hy e
    refine T.injOn_sew hab' (ball_subset_ball hR12 hx) (ball_subset_ball hR12 hy) ?_
    rw [← (hinv _ (hmaps hx)).2, ← (hinv _ (hmaps hy)).2]
    exact congrArg Γ e
  · -- bijective differentials
    obtain ⟨p, hp, e⟩ := hmaps hx.1
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (ball 0 R ∩ halfSpace up) x :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_ball_inter up 0 R x hx)
    set F := fun x => faceDiffeo (c up).2 (sideEquiv up x)
    have hF : HasFDerivAt F ((faceVector (c up).2).comp
        (sideEquiv up : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) x :=
      (hasFDerivAt_faceDiffeo _ _).comp x (sideEquiv up).hasFDerivAt
    have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart (c up).1 ∘ F)
        (ball 0 R ∩ halfSpace up) x :=
      (((hC1 _) _ (hside up x (hball up hx))).mdifferentiableWithinAt one_ne_zero).comp x
        hF.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
        (show ball 0 R ∩ halfSpace up ⊆ F ⁻¹' closedTetrahedron from
          fun y hy => hside up y (hball up hy))
    have hd2 : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (invFunOn Γ N) (Γ p) :=
      ((Canon.contMDiffAt_invFunOn_of_injOn G.isOpen_nhd (G.injOn_chart hn) hp
        (hΓ p hp).1).1).mdifferentiableAt (by simp)
    have hinv' : Bijective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (invFunOn Γ N) (Γ p)) := by
      have hev : invFunOn Γ N ∘ Γ =ᶠ[𝓝 p] id := eventually_of_mem (G.isOpen_nhd.mem_nhds hp)
        fun q hq => (G.injOn_chart hn).leftInvOn_invFunOn hq
      have hcomp := mfderiv_comp p hd2
        (((G.contMDiffOn_chart hn).contMDiffAt (G.isOpen_nhd.mem_nhds hp)).mdifferentiableAt
          (by simp))
      rw [hev.mfderiv_eq, mfderiv_id] at hcomp
      have hb := (hΓ p hp).1.mfderivToContinuousLinearEquiv (by simp)
      have hbb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Γ p) :=
        ((hΓ p hp).1.mfderivToContinuousLinearEquiv (by simp)).bijective
      exact (Function.Bijective.of_comp_iff _ hbb).1 (by
        rw [← ContinuousLinearMap.coe_comp, ← hcomp]
        exact bijective_id)
    have hEq : EqOn σ (invFunOn Γ N ∘ (T.chart (c up).1 ∘ F)) (ball 0 R ∩ halfSpace up) :=
      fun y hy => congrArg (invFunOn Γ N) (hsew up y (hball up hy))
    have hx0 : (T.chart (c up).1 ∘ F) x = Γ p := (hsew up x (hball up hx)).symm.trans e.symm
    rw [← mfderivWithin_eq_fderivWithin, mfderivWithin_congr hEq (hEq hx),
      mfderiv_comp_mfderivWithin x (hx0 ▸ hd2) hd1 hu]
    erw [mfderivWithin_comp x (((hC1 _) _ (hside up x (hball up hx))).mdifferentiableWithinAt
        one_ne_zero) hF.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
        (show ball 0 R ∩ halfSpace up ⊆ F ⁻¹' closedTetrahedron from
          fun y hy => hside up y (hball up hy)) hu,
      mfderivWithin_eq_mfderiv hu hF.differentiableAt.mdifferentiableAt]
    rw [mfderiv_eq_fderiv, hF.fderiv]
    exact (hx0 ▸ hinv').comp ((hbij _ _ (hside up x (hball up hx))).comp
      ((bijective_faceVector _).comp (sideEquiv up).bijective))
  · -- the curve is simple
    intro s hs s' hs' e
    have hl : ∀ s ∈ Icc (-a₀) a₀, v a + s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
      ⟨by linarith [hs.1, ha₀a.1], by linarith [hs.2, ha₀a.2]⟩
    obtain ⟨-, he⟩ := G.diagram.strand_injective _ _ _ _
      (legParam_mem a (Ioo_subset_Icc_self (hl s hs)))
      (legParam_mem a (Ioo_subset_Icc_self (hl s' hs'))) e
    rcases he with he | ⟨-, he⟩
    · simp only [legParam] at he
      generalize (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a)
        = o at he
      cases o <;> simp [outward] at he <;> linarith
    · exfalso
      have h1 := hl s hs
      have h2 := hl s' hs'
      simp only [legParam] at he
      generalize (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a)
        = o at he
      cases o <;> simp [outward] at he <;> rw [abs_eq (by norm_num)] at he <;>
        rcases he with he | he <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · -- the coordinates of the curve
    have h : ContDiffOn ℝ 1 (fun s => sideEquiv up ((faceDiffeo (c up).2).symm
        (z (c up) (v (c up) - outward up * s)))) (sideInterval up a₀) :=
      (((sideEquiv up).contDiff.comp (faceDiffeo (c up).2).symm.contMDiff.contDiff).of_le
        (by simp)).comp_contDiffOn ((hT.isLegTrace (c up)).contDiffOn.comp
          (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn
          fun s hs => (hsb up s hs).2)
    exact h.congr fun s hs => hzz_eq up s (hsb up s hs).1
  · obtain ⟨-, up, hs'⟩ := mem_sideInterval_iff.1 hs
    exact (hσz up s hs').2.2
  · obtain ⟨-, up, hs'⟩ := mem_sideInterval_iff.1 (Ioo_subset_Icc_self hs)
    obtain ⟨hsgn, hl⟩ := hsb up s hs'
    have hlt : v (c up) - outward up * s < v (c up) := by
      cases up <;> simp [outward] at hsgn ⊢
      exacts [lt_of_le_of_ne hsgn h0, lt_of_le_of_ne hsgn (Ne.symm h0)]
    intro e
    have e' := congrArg (outward up * ·) e
    simp only [mul_zero] at e'
    rw [← sideEquiv_depth, hzz_eq up s hsgn, sideEquiv_self] at e'
    have := (hT.isLegTrace (c up)).mem _ ⟨hl.1, hlt⟩ (c up).2
    linarith [show (4 : ℝ) * bary (z (c up) (v (c up) - outward up * s)) (c up).2 = 0 from e']
  · rw [(hderiv up s hs).derivWithin (huD up s hs), sideEquiv_depth]
    have := ((hT.isLegTrace (c up)).faceCoord.1 _ (hsb up s hs).2).2
    cases up <;> simp [outward] at this ⊢ <;> linarith
  · -- independence
    have hd : deriv (crossStrand G ribbonAt a (v a)) 0 =
        -outward (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a) •
          deriv (G.diagram.strand (legRibbon G ribbonAt a)) (legParam G ribbonAt a (v a)) := by
      refine HasDerivAt.deriv ?_
      have h1 := ((G.diagram.strand_contDiff (legRibbon G ribbonAt a)).differentiable (by simp)
        (legParam G ribbonAt a (v a))).hasDerivAt
      have h2 := ((((hasDerivAt_id (0 : ℝ)).const_add (v a)).const_mul
        (outward (G.diagram.graph.dir (legRibbon G ribbonAt a) ==
          !(orbifoldSystem t).outgoing a))).const_sub
        (level (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a)))
      have h3 := h1.scomp_of_eq (0 : ℝ) h2 (by simp [legParam])
      rw [mul_one] at h3
      exact h3
    rw [hd, LinearIndependent.pair_iff]
    intro x y hxy
    have h := LinearIndependent.pair_iff.1 (G.diagram.framing_independent (legRibbon G ribbonAt a)
      (legParam G ribbonAt a (v a)) (legParam_mem a ⟨hva0.le, hva1.le⟩))
      (x * -outward (G.diagram.graph.dir (legRibbon G ribbonAt a) ==
        !(orbifoldSystem t).outgoing a)) y (by
      rw [smul_smul] at hxy
      simpa [crossFraming] using hxy)
    refine ⟨?_, h.2⟩
    generalize (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a)
      = o at h
    cases o <;> simpa [outward] using h.1
  · -- framed
    obtain ⟨-, up, hs'⟩ := mem_sideInterval_iff.1 (Ioo_subset_Icc_self hs)
    obtain ⟨hsgn, hl⟩ := hsb up s hs'
    have hlt : v (c up) - outward up * s < v (c up) := by
      cases up <;> simp [outward] at hsgn ⊢
      exacts [lt_of_le_of_ne hsgn h0, lt_of_le_of_ne hsgn (Ne.symm h0)]
    set l := v (c up) - outward up * s with hldef
    set p := z (c up) l with hpdef
    have hp : p ∈ openTetrahedron := (hT.isLegTrace (c up)).mem l ⟨hl.1, hlt⟩
    have hzR := hcoord up s hs'
    have hFz : faceDiffeo (c up).2 (sideEquiv up (zz s)) = p := by
      rw [hzz_eq up s hsgn, sideEquiv_self, Diffeomorph.apply_symm_apply]
    have hev : ∀ᶠ y in 𝓝 (zz s),
        Γ (σ y) = T.chart (c up).1 (faceDiffeo (c up).2 (sideEquiv up y)) := by
      filter_upwards [isOpen_ball.mem_nhds hzR.1, (((faceDiffeo (c up).2).continuous.comp
        (sideEquiv up).continuous).continuousAt).eventually_mem
          (isOpen_openTetrahedron.mem_nhds (show (faceDiffeo (c up).2 ∘ sideEquiv up) (zz s) ∈
            openTetrahedron by rw [Function.comp_apply, hFz]; exact hp))] with y hy hy'
      have hy2 : y ∈ halfSpace up := (depth_nonneg_iff up y).1 (by
        have := hy' (c up).2
        rw [Function.comp_apply, bary_faceDiffeo_self] at this
        linarith)
      exact ((hinv _ (hmaps hy)).2).trans (hsew up y (hball up ⟨hy, hy2⟩))
    have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart (c up).1) p :=
      ((hC1 _).contMDiffAt (mem_of_superset (isOpen_openTetrahedron.mem_nhds hp)
        fun q hq => ⟨fun i => (hq i).le, sum_bary q⟩)).mdifferentiableAt one_ne_zero
    have hσd : DifferentiableAt ℝ σ (zz s) := by
      by_contra hd
      rw [fderiv_zero_of_not_differentiableAt hd] at hx
      have h := LinearIndependent.pair_iff.1 (G.diagram.framing_independent
        (legRibbon G ribbonAt a) (legParam G ribbonAt a (v a + s)) (legParam_mem a
          ⟨by linarith [hs.1, ha₀a.1], by linarith [hs.2, ha₀a.2]⟩)) 0 1 (by
            simpa [crossFraming] using hx.symm)
      exact one_ne_zero h.2
    have hkey : faceVector (c up).2 (sideEquiv up x) = n (c up) l := by
      have hb := (hbij (c up).1 p ⟨fun i => (hp i).le, sum_bary p⟩).1
      have hnh : closedTetrahedron ∈ 𝓝 p := mem_of_superset (isOpen_openTetrahedron.mem_nhds hp)
        fun q hq => ⟨fun i => (hq i).le, sum_bary q⟩
      rw [mfderivWithin_of_mem_nhds hnh] at hb
      apply hb
      have hΓd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Γ (σ (zz s)) :=
        ((G.contMDiffOn_chart hn).contMDiffAt (G.isOpen_nhd.mem_nhds
          ((hinv _ (hmaps hzR.1)).1))).mdifferentiableAt (by simp)
      have h1 := (hΓd.hasMFDerivAt.comp (zz s) hσd.hasFDerivAt.hasMFDerivAt)
      have hFd : HasFDerivAt (fun y => faceDiffeo (c up).2 (sideEquiv up y))
          ((faceVector (c up).2).comp (sideEquiv up : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) (zz s) :=
        (hasFDerivAt_faceDiffeo _ _).comp _ (sideEquiv up).hasFDerivAt
      have h2 := (hFz ▸ hTd).hasMFDerivAt.comp (zz s) hFd.hasMFDerivAt
      have h3 := (h1.congr_of_eventuallyEq (hev.mono fun y hy => hy.symm)).mfderiv.symm.trans
        h2.mfderiv
      have h4 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L x) h3
      replace h4 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Γ (σ (zz s)) (fderiv ℝ σ (zz s) x) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart (c up).1)
            (faceDiffeo (c up).2 (sideEquiv up (zz s))) (faceVector (c up).2 (sideEquiv up x)) := h4
      erw [hFz, hx] at h4
      refine Eq.trans ?_ (hT.framing hn (c up) l ⟨hl.1, hlt⟩).symm
      rw [(hIcc up l hl).1]
      erw [(hparam up s).1, show legParam G ribbonAt (c up) l = legParam G ribbonAt a (v a + s) from
        (hparam up s).2]
      refine h4.symm.trans ?_
      rw [(hσz up s hs').2.2]
      rfl
    have h := (hT.isLegTrace (c up)).faceCoord.2 l ⟨hl.1, hlt⟩
    rw [← hkey, faceInverse_faceVector] at h
    have hd : deriv zz s = sideEquiv up (-outward up • faceInverse (c up).2
        (derivWithin (z (c up)) (Icc 0 (v (c up))) l)) := by
      rw [← derivWithin_of_mem_nhds (f := zz) (x := s) (s := sideInterval up a₀) ?_]
      · exact (hderiv up s hs').derivWithin (huD up s hs')
      · cases up <;> simp at hsgn
        · exact Icc_mem_nhds hs.1 (lt_of_le_of_ne hsgn h0)
        · exact Icc_mem_nhds (lt_of_le_of_ne hsgn (Ne.symm h0)) hs.2
    rw [hd]
    conv_rhs => rw [← sideEquiv_self up x]
    rw [det3_sideEquiv]
    revert h
    generalize faceInverse (c up).2 (derivWithin (z (c up)) (Icc 0 (v (c up))) l) = d
    intro h
    cases up <;> simp [det3, FaceCoordinates.sheetDir, outward] at h ⊢ <;> linarith

end FieldTheoryResults.Orbifold.Rigidity

end
