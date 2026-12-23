/-
A ribbon of a graph of dual shape near its free end.
-/
import Canon.Lemmas.DGGPR.Operations.Gluing.FaceGerms
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Ends
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.OriginalTrace

/-!
# A ribbon of a graph of dual shape near its free end

A ribbon to a free face ends along a collar.  Its end is the centre of a free face of its
tetrahedron, and as the ribbon is in the quarter of its own face, of that face.  So near the end
it is on the germ of the collar over this centre, which is once differentiable up to the face.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_germ_at_freeEnd`: the germ at the end of a free ribbon.
-/

open Set Filter Function CategoryTheory MonoidalCategory AbstractSimplicialComplex
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem RibbonGraphB BordismB Manifold
open DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold.Germs

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

/-- A positive function of the height that is monotone towards the level and takes small values
tends to zero there. -/
theorem tendsto_height {top : Bool} {η : ℝ} {κ : ℝ → ℝ}
    (hκ : ContDiffOn ℝ ∞ κ (CGP.nearLevel top η))
    (hpos : ∀ z ∈ CGP.nearLevel top η, 0 < κ z)
    (hd : ∀ z ∈ CGP.nearLevel top η, 0 < -(outward top * deriv κ z))
    (hsmall : ∀ e > 0, ∃ z ∈ CGP.nearLevel top η, κ z < e) :
    Tendsto κ (𝓝[CGP.nearLevel top η] (level top)) (𝓝 0) := by
  have hmono : StrictMonoOn (fun z => -outward top * κ z) (CGP.nearLevel top η) := by
    refine strictMonoOn_of_deriv_pos (CGP.convex_nearLevel top η)
      (continuousOn_const.mul hκ.continuousOn) fun z hz => ?_
    have hzn := interior_subset hz
    rw [deriv_const_mul_field]
    linarith [hd z hzn]
  refine Metric.tendsto_nhds.2 fun e he => ?_
  obtain ⟨z₀, hz₀, hlt⟩ := hsmall e he
  have hnb : {z | 0 < outward top * (z - z₀)} ∈ 𝓝 (level top) := by
    refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
    obtain ⟨h0, h1, -⟩ := CGP.mem_nearLevel_iff.1 hz₀
    show 0 < outward top * (level top - z₀)
    cases top <;> simp [outward, level] <;> linarith
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnb] with z hz hzz
  rw [Real.dist_eq, sub_zero, abs_of_pos (hpos z hz)]
  cases top
  · have hz' : z < z₀ := by simpa [outward] using hzz
    have := hmono hz hz₀ hz'
    simp [outward] at this
    linarith
  · have hz' : z₀ < z := by simpa [outward] using hzz
    have := hmono hz₀ hz hz'
    simp [outward] at this
    linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

section End

variable {Z : BordismB.ClosedOrientedManifold 2} {σ : OrderedTriangulation Z}
  {ι : Fin σ.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {c : EuclideanHalfSpace 1 × Z.carrier → W.carrier}

/-- A ribbon that runs straight into a product end of a collar over a marked point dual to a
triangle is on a germ at the centre of its own face. -/
theorem exists_germ_of_productEnd (hι : StrictMono ι)
    (happly : ∀ (y : σ.toTriangulation.complex.stdRealization)
      (y' : t.toTriangulation.complex.stdRealization),
      (∀ v, (y' : Fin t.toTriangulation.numVertices → ℝ) (ι v) =
        (y : Fin σ.toTriangulation.numVertices → ℝ) v) →
      t.toTriangulation.toHomeomorph y' = c (halfLineMk 0, σ.toTriangulation.toHomeomorph y))
    (hend : ∀ r : σ.toTriangulation.Simplex 2, r.1.image ι ∈ t.endFaces)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hinj : Function.Injective c)
    (hbd : ∀ q, c q ∈ (𝓡∂ (2 + 1)).boundary W.carrier → q.1.1 0 = 0)
    (hG : IsDualShape t G ribbonAt couponAt) (h : G.nhd.Nonempty)
    {a : Fin (orbifoldSystem t).card × Fin 4} (ha : (orbifoldSystem t).mate a = none)
    {top : Bool} {a₀ : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {r : σ.toTriangulation.Simplex 2}
    (hprod : IsProductEnd c G.nhd (G.chart h) top a₀ (D.dualMark σ r))
    (hpt : G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a 1) =
      (a₀.1.1, a₀.1.2, level top))
    (hvert : ∀ᶠ l in 𝓝[<] (1 : ℝ),
      (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)).1 = a₀.1.1 ∧
      (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)).2.1 = a₀.1.2) :
    ∃ (P : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier) (δ : ℝ),
      Dual.IsGerm t.toTriangulation (orbifoldTet t a.1) a.2.rev P δ ∧
      ∀ η > (0 : ℝ), ∀ᶠ l in 𝓝[<] (1 : ℝ), ∃ w ∈ Ioc 0 η,
        G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) =
          (P w).1 := by
  set ρ := legRibbon G ribbonAt a
  set s := orbifoldTet t a.1
  set x : ℝ → W.carrier := fun l => G.chart h (G.diagram.strand ρ (legParam G ribbonAt a l)) with hx
  have hcs : couponAt (couponAt.symm s) = s := couponAt.apply_symm_apply s
  obtain ⟨-, -, g, k, U, δ₀, hU, haU, hδ₀, hk, hk01, hklim, hg, -, hq⟩ := hprod
  obtain ⟨η₀, κ, hη₀, -, -, -, -, hκ, hκ0, hκd, hκs, hκp⟩ := CGP.exists_height_of_product hU haU
    hδ₀ hk hk01 hklim hq hc hinj G.isOpen_nhd (G.contMDiffOn_chart h)
    (fun z hz => (G.bijective_mfderiv_chart h hz).injective) (G.injOn_chart h) one_pos
  -- the ribbon short of the end
  have hin : ∀ᶠ l in 𝓝[<] (1 : ℝ), G.diagram.strand ρ (legParam G ribbonAt a l) ∈ openCube ∧
      x l ∈ t.toTriangulation.simplex s.1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with l hl
    have := freeLeg_mem hG h ha hcs l ⟨hl.1.le, hl.2⟩
    simp only [legPos] at this
    simp only [hx, legParam_eq_before (G := G)]
    exact ⟨this.1, this.2.1⟩
  have hz : Tendsto (fun l => (G.diagram.strand ρ (legParam G ribbonAt a l)).2.2) (𝓝[<] (1 : ℝ))
      (𝓝[CGP.nearLevel top η₀] (level top)) := by
    have h1 : Tendsto (fun l => (G.diagram.strand ρ (legParam G ribbonAt a l)).2.2) (𝓝[<] (1 : ℝ))
        (𝓝 (level top)) := by
      have hc' : Continuous fun l => (G.diagram.strand ρ (legParam G ribbonAt a l)).2.2 :=
        ((G.diagram.strand_contDiff ρ).continuous.comp (by unfold legParam; fun_prop)).snd.snd
      have := hc'.tendsto (1 : ℝ)
      rw [hpt] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
    have hnb : {z | outward top * (level top - z) < η₀} ∈ 𝓝 (level top) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hη₀.1)
    filter_upwards [hin, h1 hnb] with l hl hl'
    exact ⟨hl.1.2, hl'⟩
  have hu := (tendsto_height hκ hκ0 hκd hκs).comp hz
  have hcollar : ∀ᶠ l in 𝓝[<] (1 : ℝ), 0 < κ (G.diagram.strand ρ (legParam G ribbonAt a l)).2.2 ∧
      x l = c (halfLineMk (κ (G.diagram.strand ρ (legParam G ribbonAt a l)).2.2),
        triangleLine r 0) := by
    filter_upwards [hvert, (tendsto_nhdsWithin_iff.1 hz).2] with l hxy hl
    refine ⟨hκ0 _ hl, ?_⟩
    have e : G.diagram.strand ρ (legParam G ribbonAt a l) =
        (a₀.1.1, a₀.1.2, (G.diagram.strand ρ (legParam G ribbonAt a l)).2.2) :=
      Prod.ext hxy.1 (Prod.ext hxy.2 rfl)
    show G.chart h _ = _
    conv_lhs => rw [e]
    rw [(hκp a₀.1 haU _ hl).2, hg]
    rfl
  have hlim : Tendsto x (𝓝[<] (1 : ℝ)) (𝓝 (c (halfLineMk 0, triangleLine r 0))) := by
    refine (((hc.contMDiff.continuous.tendsto _).comp
      (((continuous_halfLineMk.tendsto 0).comp hu).prodMk_nhds tendsto_const_nhds))).congr' ?_
    filter_upwards [hcollar] with l hl
    exact hl.2.symm
  -- the end is the centre of a free face of the tetrahedron
  obtain ⟨b, -, hb⟩ := exists_free_face t (hend r) (by
    rw [Finset.card_image_of_injective _ hι.injective, r.2.2])
  have hfoot : c (halfLineMk 0, triangleLine r 0) =
      Dual.facePoint t.toTriangulation (orbifoldTet t b.1) b.2.rev :=
    Dual.collar_triangleLine_zero t hι happly hb
  have hclosed : IsClosed (t.toTriangulation.simplex s.1) := by
    rw [show t.toTriangulation.simplex s.1 = coordinates t.toTriangulation ⁻¹'
      closedFace s.1 from Set.ext fun _ => mem_simplex_iff]
    exact (isClosed_closedFace _).preimage continuous_coordinates
  have hmem : c (halfLineMk 0, triangleLine r 0) ∈ t.toTriangulation.simplex s.1 :=
    hclosed.mem_of_tendsto hlim (hin.mono fun l hl => hl.2)
  have hsub : r.1.image ι ⊆ s.1 := fun v hv => by
    by_contra hvs
    have h0 := (EulerVect.carrier_subset_iff.1
      (EulerVect.mem_simplex_iff_carrier_subset.1 hmem)).2 v hvs
    change coordinates t.toTriangulation _ v = 0 at h0
    rw [hfoot, Dual.coordinates_facePoint, if_pos (hb ▸ hv)] at h0
    norm_num at h0
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (s := s)
    (t := (orbifoldTet t b.1).face b.2.rev) (hb ▸ hsub)
  -- it is that of the ribbon, whose quarter excludes the others
  have hcoord : ∀ m, Tendsto (fun l => tetraCoord t s (x l) m) (𝓝[<] (1 : ℝ))
      (𝓝 (Dual.bary (Dual.faceCentre i) m)) := fun m => by
    have := ((continuous_apply (s.vertex m)).comp
      (continuous_coordinates (T := t.toTriangulation))).tendsto _ |>.comp hlim
    rw [hfoot] at this
    refine (congrArg (fun y => Tendsto (fun l => tetraCoord t s (x l) m) (𝓝[<] (1 : ℝ)) (𝓝 y))
      ?_).mp this
    show coordinates t.toTriangulation _ (s.vertex m) = _
    rw [← Dual.facePoint_eq (T := t.toTriangulation) hi, Dual.facePoint,
      Dual.coordinates_cellPoint s (Dual.faceCentre_mem i)]
  have hface : s.face a.2.rev = ribbonAt ρ := (ribbonAt.apply_symm_apply _).symm
  have hquarter : ∀ m, m = a.2.rev + 2 ∨ m = a.2.rev.rev →
      Dual.bary (Dual.faceCentre i) a.2.rev + Dual.bary (Dual.faceCentre i) m ≤ 1 / 2 := by
    intro m hm
    refine le_of_tendsto ((hcoord a.2.rev).add (hcoord m)) ?_
    filter_upwards [hin, Ioo_mem_nhdsLT zero_lt_one] with l hl hl'
    have hu' : legParam G ribbonAt a l ∈ Icc (0 : ℝ) 1 := by
      rw [legParam_eq_before (G := G)]
      exact before_mem ⟨hl'.1.le, hl'.2.le⟩
    obtain ⟨-, -, hpt'⟩ := hG.isDualPoint h ρ hu' hl.1
    obtain ⟨-, ⟨h1, h2, -⟩, -, -⟩ := hpt' s a.2.rev hface hl.2
    rcases hm with rfl | rfl
    · exact h1.le
    · exact h2.le
  obtain rfl : i = a.2.rev := by
    have h1 := hquarter _ (Or.inl rfl)
    have h2 := hquarter _ (Or.inr rfl)
    revert h1 h2
    generalize a.2.rev = j
    fin_cases i <;> fin_cases j <;>
      norm_num [Dual.bary_apply, Dual.faceCentre, Fin.rev, Fin.ext_iff, Fin.add_def,
        Matrix.cons_val_two, Matrix.vecTail, Matrix.vecHead]
  have hbase : c (halfLineMk 0, triangleLine r 0) =
      Dual.facePoint t.toTriangulation s a.2.rev := hfoot.trans (Dual.facePoint_eq hi).symm
  have hb' : ((orbifoldTet t a.1).face a.2.rev).1 = r.1.image ι :=
    (congrArg Subtype.val hi).trans hb
  obtain ⟨δ, hδ⟩ := Dual.exists_isGerm_collar t.isOfClass hc hbd
    (Dual.partner_of_mate_eq_none t ha) hbase
    (Dual.mfderiv_collar_triangleLine t hι happly hb' hc)
  refine ⟨_, δ, hδ, fun η hη => ?_⟩
  filter_upwards [hcollar, hu.eventually (eventually_lt_nhds hη)] with l hl hl'
  exact ⟨_, ⟨hl.1, hl'.le⟩, hl.2⟩

end End

/-- **Near its free end a ribbon is on a germ at the centre of its face**, as near to that centre
as one likes. -/
theorem exists_germ_at_freeEnd (hG : IsDualShape t G ribbonAt couponAt) (h : G.nhd.Nonempty)
    {a : Fin (orbifoldSystem t).card × Fin 4} (ha : (orbifoldSystem t).mate a = none) :
    ∃ (P : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier) (δ : ℝ),
      Dual.IsGerm t.toTriangulation (orbifoldTet t a.1) a.2.rev P δ ∧
      ∀ η > (0 : ℝ), ∀ᶠ l in 𝓝[<] (1 : ℝ), ∃ w ∈ Ioc 0 η,
        G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) =
          (P w).1 := by
  have hfree := isFree_of_mate_eq_none hG.hasDualLegs ha
  set e := G.diagram.graph.dir (legRibbon G ribbonAt a) == (orbifoldSystem t).outgoing a with he
  obtain ⟨top, a₀, ha₀, -, -, hpt, -, hev⟩ := G.diagram.free_end _ hfree
  have hflip : (G.diagram.graph.dir (legRibbon G ribbonAt a) ==
      !(orbifoldSystem t).outgoing a) = !e := by
    rw [he]
    cases G.diagram.graph.dir (legRibbon G ribbonAt a) <;>
      cases (orbifoldSystem t).outgoing a <;> rfl
  have hone : legParam G ribbonAt a 1 = level e := by
    unfold legParam
    rw [hflip]
    cases e <;> simp [level, outward]
  have hvert : ∀ᶠ l in 𝓝[<] (1 : ℝ),
      (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)).1 = a₀.1.1 ∧
      (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)).2.1 = a₀.1.2 := by
    have hc : Continuous fun l => legParam G ribbonAt a l := by unfold legParam; fun_prop
    have ht : Tendsto (fun l => legParam G ribbonAt a l) (𝓝[<] (1 : ℝ))
        (𝓝[Icc 0 1] (level e)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hone ▸ hc.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with l hl
      rw [legParam_eq_before (G := G)]
      exact before_mem ⟨hl.1.le, hl.2.le⟩
    exact (ht.eventually hev).mono fun l hl => ⟨hl.1, hl.2.1⟩
  have hpt' : G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a 1) =
      (a₀.1.1, a₀.1.2, level top) := hone ▸ hpt
  cases top
  · obtain ⟨p, ⟨r, rfl⟩, _, hprod⟩ := G.bottom_end a₀ ha₀
    exact exists_germ_of_productEnd t.strictMono_inVertex
      (fun y y' hy => t.inVertex_apply y y' _ (halfLineCoord_mk_of_nonneg le_rfl) hy)
      (fun r => Or.inl ⟨r.1, r.2.1, rfl⟩) W.isLocalDiffeomorph_inCollar W.injective_inCollar
      (fun q => Dual.inCollar_mem_boundary) hG h ha hprod hpt' hvert
  · obtain ⟨p, ⟨r, rfl⟩, _, hprod⟩ := G.top_end a₀ ha₀
    exact exists_germ_of_productEnd t.strictMono_outVertex
      (fun y y' hy => t.outVertex_apply y y' _ (halfLineCoord_mk_of_nonneg le_rfl) hy)
      (fun r => Or.inr ⟨r.1, r.2.1, rfl⟩) W.isLocalDiffeomorph_outCollar W.injective_outCollar
      (fun q => Dual.outCollar_mem_boundary) hG h ha hprod hpt' hvert

end FieldTheoryResults.Orbifold.Rigidity

end
