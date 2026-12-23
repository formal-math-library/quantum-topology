/-
A free ribbon in its collar.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeEnd

/-!
# A free ribbon in its collar

Short of its end a ribbon to a free face runs along a segment of a collar over a marked point dual
to a triangle, and its framing is the vector of that point pushed along the collar.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_ribbon_in_collar`: the segment.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem RibbonGraphB BordismB Manifold
open DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold.Germs

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- A ribbon that ends straight in a product end runs along the segment of the collar over the
marked point, framed by its vector. -/
theorem exists_segment_of_productEnd {F : BordismB.ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Function.Injective c)
    (h : G.nhd.Nonempty) {top : Bool} {a₀ : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    (hprod : IsProductEnd c G.nhd (G.chart h) top a₀ p) {S₁ N₁ : ℝ → ℝ × ℝ × ℝ}
    (hS : Continuous S₁) (hpt : S₁ 1 = (a₀.1.1, a₀.1.2, level top))
    (hopen : ∀ᶠ l in 𝓝[<] (1 : ℝ), S₁ l ∈ openCube)
    (hvert : ∀ᶠ l in 𝓝[<] (1 : ℝ), (S₁ l).1 = a₀.1.1 ∧ (S₁ l).2.1 = a₀.1.2 ∧
      N₁ l = (a₀.2.1.1, a₀.2.1.2, 0)) :
    ∃ s : ℝ → ℝ, Tendsto s (𝓝[<] (1 : ℝ)) (𝓝 0) ∧ ∀ᶠ l in 𝓝[<] (1 : ℝ), 0 < s l ∧
      G.chart h (S₁ l) = c (halfLineMk (s l), p.pt) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (S₁ l) (N₁ l) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (halfLineMk (s l), y)) p.pt p.vec := by
  obtain ⟨-, -, g, k, U, δ₀, hU, haU, hδ₀, hk, hk01, hklim, hg, hdg, hq⟩ := hprod
  obtain ⟨η₀, κ, hη₀, -, hgs, -, -, hκ, hκ0, hκd, hκs, hκp⟩ := CGP.exists_height_of_product hU haU
    hδ₀ hk hk01 hklim hq hc hinj G.isOpen_nhd (G.contMDiffOn_chart h)
    (fun z hz => (G.bijective_mfderiv_chart h hz).injective) (G.injOn_chart h) one_pos
  have hz : Tendsto (fun l => (S₁ l).2.2) (𝓝[<] (1 : ℝ))
      (𝓝[CGP.nearLevel top η₀] (level top)) := by
    have h1 : Tendsto (fun l => (S₁ l).2.2) (𝓝[<] (1 : ℝ)) (𝓝 (level top)) := by
      have := hS.snd.snd.tendsto (1 : ℝ)
      rw [hpt] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
    have hnb : {z | outward top * (level top - z) < η₀} ∈ 𝓝 (level top) :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hη₀.1)
    filter_upwards [hopen, h1 hnb] with l hl hl'
    exact ⟨hl.2, hl'⟩
  have hu : Tendsto (fun l => κ (S₁ l).2.2) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    (tendsto_height hκ hκ0 hκd hκs).comp hz
  refine ⟨_, hu, ?_⟩
  filter_upwards [hz.eventually self_mem_nhdsWithin, hvert] with l hl ⟨hx, hy, hn⟩
  have e : S₁ l = (a₀.1.1, a₀.1.2, (S₁ l).2.2) := Prod.ext hx (Prod.ext hy rfl)
  refine ⟨hκ0 _ hl, ?_, ?_⟩
  · rw [e, (hκp a₀.1 haU _ hl).2, hg]
  set z := (S₁ l).2.2
  -- the chart on the slice at this height
  set sl : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2, z)
  have hsl : HasFDerivAt sl ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ))) a₀.1 :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const z a₀.1))
  have hGd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (sl a₀.1) :=
    ((G.contMDiffOn_chart h).contMDiffAt (G.isOpen_nhd.mem_nhds (hκp a₀.1 haU z hl).1)
      ).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a₀.1 :=
    (hgs.contMDiffAt (hU.mem_nhds haU)).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (halfLineMk (κ z), y))
      (g a₀.1) :=
    (hc.mdifferentiable (by simp) _).comp (g a₀.1)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hev : G.chart h ∘ sl =ᶠ[𝓝 a₀.1] (fun y => c (halfLineMk (κ z), y)) ∘ g :=
    eventually_of_mem (hU.mem_nhds haU) fun q hq' => (hκp q hq' z hl).2
  have hd := congrArg
    (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L a₀.2.1)
    ((hGd.hasMFDerivAt.comp a₀.1 hsl.hasMFDerivAt).mfderiv.symm.trans
      (hev.mfderiv_eq.trans (mfderiv_comp a₀.1 hcd hgd)))
  rw [e, hn]
  refine hd.trans ?_
  show mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (halfLineMk (κ z), y)) (g a₀.1)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a₀.1 a₀.2.1) = _
  rw [hdg, hg]

/-- **A free ribbon runs along a collar** over a point dual to a triangle of an end, framed by
the vector of that point. -/
theorem exists_ribbon_in_collar (hG : IsDualShape t G ribbonAt couponAt) (h : G.nhd.Nonempty)
    {a : Fin (orbifoldSystem t).card × Fin 4} (ha : (orbifoldSystem t).mate a = none) :
    (∃ (r : τ.toTriangulation.Simplex 2) (s : ℝ → ℝ), Tendsto s (𝓝[<] (1 : ℝ)) (𝓝 0) ∧
      ∀ᶠ l in 𝓝[<] (1 : ℝ), 0 < s l ∧
        G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) =
          W.inCollar (halfLineMk (s l), (D.dualMark τ r).pt) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
          (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
          (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => W.inCollar (halfLineMk (s l), y))
            (D.dualMark τ r).pt (D.dualMark τ r).vec) ∨
    ∃ (r : τ'.toTriangulation.Simplex 2) (s : ℝ → ℝ), Tendsto s (𝓝[<] (1 : ℝ)) (𝓝 0) ∧
      ∀ᶠ l in 𝓝[<] (1 : ℝ), 0 < s l ∧
        G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) =
          W.outCollar (halfLineMk (s l), (D.dualMark τ' r).pt) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
          (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
          (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => W.outCollar (halfLineMk (s l), y))
            (D.dualMark τ' r).pt (D.dualMark τ' r).vec := by
  have hfree := isFree_of_mate_eq_none hG.hasDualLegs ha
  set e := G.diagram.graph.dir (legRibbon G ribbonAt a) == (orbifoldSystem t).outgoing a with he
  obtain ⟨top, a₀, ha₀, -, -, hpt, hfr, hev⟩ := G.diagram.free_end _ hfree
  have hflip : (G.diagram.graph.dir (legRibbon G ribbonAt a) ==
      !(orbifoldSystem t).outgoing a) = !e := by
    rw [he]
    cases G.diagram.graph.dir (legRibbon G ribbonAt a) <;>
      cases (orbifoldSystem t).outgoing a <;> rfl
  have hone : legParam G ribbonAt a 1 = level e := by
    unfold legParam
    rw [hflip]
    cases e <;> simp [level, outward]
  have hc : Continuous fun l => legParam G ribbonAt a l := by unfold legParam; fun_prop
  have hopen : ∀ᶠ l in 𝓝[<] (1 : ℝ),
      G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l) ∈ openCube := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with l hl
    have := freeLeg_mem hG h ha (couponAt.apply_symm_apply (orbifoldTet t a.1)) l ⟨hl.1.le, hl.2⟩
    simp only [legPos] at this
    rw [legParam_eq_before (G := G)]
    exact this.1
  have hvert : ∀ᶠ l in 𝓝[<] (1 : ℝ),
      (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)).1 = a₀.1.1 ∧
      (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)).2.1 = a₀.1.2 ∧
      G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a l) =
        (a₀.2.1.1, a₀.2.1.2, 0) := by
    have ht : Tendsto (fun l => legParam G ribbonAt a l) (𝓝[<] (1 : ℝ))
        (𝓝[Icc 0 1] (level e)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hone ▸ hc.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with l hl
      rw [legParam_eq_before (G := G)]
      exact before_mem ⟨hl.1.le, hl.2.le⟩
    exact (ht.eventually hev).mono fun l hl => ⟨hl.1, hl.2.1, hl.2.2.trans hfr⟩
  have hS : Continuous fun l =>
      G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l) :=
    (G.diagram.strand_contDiff _).continuous.comp hc
  have hpt' : G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a 1) =
      (a₀.1.1, a₀.1.2, level top) := hone ▸ hpt
  cases top
  · obtain ⟨p, ⟨r, rfl⟩, _, hprod⟩ := G.bottom_end a₀ ha₀
    exact Or.inl ⟨r, exists_segment_of_productEnd W.isLocalDiffeomorph_inCollar W.injective_inCollar
      h hprod hS hpt' hopen hvert⟩
  · obtain ⟨p, ⟨r, rfl⟩, _, hprod⟩ := G.top_end a₀ ha₀
    exact Or.inr ⟨r, exists_segment_of_productEnd W.isLocalDiffeomorph_outCollar
      W.injective_outCollar h hprod hS hpt' hopen hvert⟩

end FieldTheoryResults.Orbifold.Rigidity

end
