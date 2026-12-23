/-
Embedded diagrams as stated tangles of vertical bands.
-/
import Canon.Lemmas.Skein.MullerBasisProof.Class.Heights
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ShadowIsotopy

/-!
# Embedded diagrams as tangles of vertical bands

A tangle of the other part of the library whose framing is vertical and whose projection has no double point
is carried to the stated tangle of the vertical bands over its shadow, at its heights and of a
width small enough to keep the ends over one boundary edge apart.  The isotopy class of this
tangle only depends on the shadow, on the signs and on the order of the ends over each edge.

## Main results

* `Export.isLoopArcSystem_shadow`: the shadow of an embedded diagram.
* `Export.exists_diagramLift`: the tangle of vertical bands exists.
* `Export.isotopicB_of_isDiagramLift`: it is unique up to isotopy for given shadow, signs and
  orders of the ends.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Export

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The shadow of a loop of a tangle. -/
def loopShadow (T : Canon.Skein.Tangle F) (i : Fin T.numLoops) (t : ℝ) : F := (T.loop i t).proj.1

/-- The shadow of an arc of a tangle. -/
def arcShadow (T : Canon.Skein.Tangle F) (j : Fin T.numArcs) (t : ℝ) : F := (T.arc j t).proj.1

/-- The vertical bands of half-width `ρ` over the shadow of a tangle, at heights given along the
loops and along the arcs, with the signs of its ends. -/
def IsBandLift (α : Canon.Skein.StatedTangle F) (ζ : Fin α.numLoops → ℝ → ℝ)
    (η : Fin α.numArcs → ℝ → ℝ) (ρ : ℝ) (T : Skein.StatedSurfaceTangle (𝓡∂ 2) F) : Prop :=
  ∃ h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F)
      (fun i => Skein.verticalBand (loopShadow α.toTangle i) (ζ i) ρ)
      (fun j => Skein.verticalBand (arcShadow α.toTangle j) (η j) ρ),
    T = Skein.StatedTangle.ofParam h fun j b => α.state (j, b)

/-- A stated tangle is a vertical lift of an embedded diagram when it consists of vertical bands
over its shadow at its own heights, with its signs. -/
def IsDiagramLift (α : Canon.Skein.StatedTangle F) (T : Skein.StatedSurfaceTangle (𝓡∂ 2) F) :
    Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧
    IsBandLift α (fun i t => (α.loop i t).height) (fun j t => (α.arc j t).height) ρ T

/-- The shadow of an embedded diagram is a system of disjoint simple curves and arcs. -/
theorem isLoopArcSystem_shadow {T : Canon.Skein.Tangle F} (hT : T.IsEmbeddedDiagram) :
    Skein.IsLoopArcSystem (loopShadow T) (arcShadow T) := by
  obtain ⟨hl, ha, h₁, h₂, h₃⟩ := hT
  have hx : ∀ i, ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (loopShadow T i) := fun i =>
    Canon.Skein.contMDiff_shadow.comp (T.isTangleBand.loops.smooth i)
  have hy : ∀ j, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (arcShadow T j) (Icc 0 1) := fun j =>
    Canon.Skein.contMDiff_shadow.comp_contMDiffOn (T.isTangleBand.smooth j)
  have hh : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t => (T.loop i t).height := fun i =>
    Canon.Skein.contMDiff_height.comp (T.isTangleBand.loops.smooth i)
  have hk : ∀ j, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => (T.arc j t).height) (Icc 0 1) := fun j =>
    Canon.Skein.contMDiff_height.comp_contMDiffOn (T.isTangleBand.smooth j)
  refine ⟨⟨hx, fun i t => ?_, fun i t he => ?_, fun i j s t e => h₁ i j s t e,
    fun i t => T.isTangleBand.loop_interior i t⟩, hy, fun j t ht he => ?_,
    fun j t ht => ⟨fun hb => ?_, ?_⟩, fun j j' t ht t' ht' e => h₃ j j' t ht t' ht' e,
    fun j i s t ht e => h₂ i j s t ht e.symm⟩
  · simp only [loopShadow, T.isTangleBand.loops.periodic i t]
  · obtain ⟨c, hc, e⟩ := hl i t
    have h := T.isTangleBand.loops.independent i t
    have hv := Canon.Skein.curveVelocity_prodMk_fst ((hx i).mdifferentiableAt (x := t) (by simp))
      ((hh i).mdifferentiableAt (x := t) (by simp))
    refine Canon.Skein.fst_ne_zero_of_linearIndependent hc.ne' (e ▸ h) (hv.trans ?_)
    exact congrArg (fun f => f (1 : ℝ)) he
  · obtain ⟨c, hc, e⟩ := ha j t ht
    have hv := Canon.Skein.arcVelocity_prodMk_fst ht ((hy j t ht).mdifferentiableWithinAt (by simp))
      ((hk j t ht).mdifferentiableWithinAt (by simp))
    refine Canon.Skein.fst_ne_zero_of_linearIndependent hc.ne'
      (e ▸ T.isTangleBand.independent j t ht) (hv.trans ?_)
    exact congrArg (fun f => f (1 : ℝ)) he
  · obtain ⟨b, rfl⟩ := T.mem_endTimes_of_boundary j ht hb
    cases b
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact T.isTangleBand.end_boundary j false
    · exact T.isTangleBand.end_boundary j true

/-- Finitely many numbers with different values at distinguished pairs are further apart than
some positive width at these pairs. -/
theorem exists_width {ι : Type*} [Finite ι] (h : ι → ℝ) (R : ι → ι → Prop)
    (hR : ∀ p q, p ≠ q → R p q → h p ≠ h q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ σ, 0 < σ → σ ≤ ρ → ∀ p q, p ≠ q → R p q → 2 * σ < |h p - h q| := by
  classical
  cases nonempty_fintype ι
  obtain ⟨m, hm, hle⟩ : ∃ m : ℝ, 0 < m ∧
      ∀ p q, p ≠ q → R p q → m ≤ |h p - h q| := by
    let s := (Finset.univ : Finset (ι × ι)).filter fun z => z.1 ≠ z.2 ∧ R z.1 z.2
    rcases s.eq_empty_or_nonempty with hs | hs
    · exact ⟨1, one_pos, fun p q hne hr => absurd (Finset.mem_filter.2
        ⟨Finset.mem_univ (p, q), hne, hr⟩) (hs ▸ Finset.notMem_empty _)⟩
    · obtain ⟨z, hz, hmin⟩ := s.exists_min_image (fun z => |h z.1 - h z.2|) hs
      obtain ⟨-, hne, hr⟩ := Finset.mem_filter.1 hz
      exact ⟨_, abs_pos.2 (sub_ne_zero.2 (hR _ _ hne hr)), fun p q hne' hr' =>
        hmin (p, q) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne', hr'⟩)⟩
  exact ⟨m / 3, by linarith, fun σ hσ hσρ p q hne hr => by linarith [hle p q hne hr]⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Points whose boundary edges agree lie on one boundary edge. -/
theorem sameBoundaryEdge_of_eq {x y : F} (hy : y ∈ (𝓡∂ 2).boundary F)
    (e : connectedComponentIn ((𝓡∂ 2).boundary F) x = connectedComponentIn ((𝓡∂ 2).boundary F) y) :
    Canon.Skein.SameBoundaryEdge x y :=
  show y ∈ connectedComponentIn _ x from e.symm ▸ mem_connectedComponentIn hy

/-- The ends of a tangle over one boundary edge, at the heights of the tangle, are further apart
than every small width. -/
theorem exists_width_height (α : Canon.Skein.StatedTangle F) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ σ, 0 < σ → σ ≤ ρ → ∀ p q : α.End, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint p).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint q).proj.1 →
      2 * σ < |(α.endPoint p).height - (α.endPoint q).height| :=
  exists_width _ _ fun p q hne e => α.isTangleBand.heights_ne p q hne
    (sameBoundaryEdge_of_eq (α.isTangleBand.end_boundary q.1 q.2) e)

/-- Bands over the shadow of an embedded diagram form a stated tangle as soon as they keep the
ends over each boundary edge apart. -/
theorem exists_isBandLift {α : Canon.Skein.StatedTangle F} (hα : α.IsEmbeddedDiagram)
    {ζ : Fin α.numLoops → ℝ → ℝ} {η : Fin α.numArcs → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i)) (hζp : ∀ i, Function.Periodic (ζ i) 1)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    (hgap : ∀ p q : α.End, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint p).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint q).proj.1 →
      2 * ρ < |η p.1 (Canon.Skein.endTime p.2) - η q.1 (Canon.Skein.endTime q.2)|) :
    ∃ T, IsBandLift α ζ η ρ T :=
  ⟨_, (isLoopArcSystem_shadow hα).isTangleParam hρ hζ hζp hη hgap, rfl⟩

/-- Every embedded diagram has a vertical lift. -/
theorem exists_diagramLift {α : Canon.Skein.StatedTangle F} (hα : α.IsEmbeddedDiagram) :
    ∃ T, IsDiagramLift α T := by
  obtain ⟨ρ, hρ, hgap⟩ := exists_width_height α
  obtain ⟨T, hT⟩ := exists_isBandLift hα hρ
    (fun i => contMDiff_iff_contDiff.1
      (Canon.Skein.contMDiff_height.comp (α.isTangleBand.loops.smooth i)))
    (fun i t => congrArg Canon.Skein.FramedPoint.height (α.isTangleBand.loops.periodic i t))
    (fun j => contMDiffOn_iff_contDiffOn.1
      (Canon.Skein.contMDiff_height.comp_contMDiffOn (α.isTangleBand.smooth j)))
    (hgap ρ hρ le_rfl)
  exact ⟨T, ρ, hρ, hT⟩

/-- Over one shadow the isotopy class of the bands only depends on the orders of the ends. -/
theorem IsBandLift.isotopicB {α : Canon.Skein.StatedTangle F} (hα : α.IsEmbeddedDiagram)
    {ζ ζ' : Fin α.numLoops → ℝ → ℝ} {η η' : Fin α.numArcs → ℝ → ℝ} {ρ ρ' : ℝ}
    {T T' : Skein.StatedSurfaceTangle (𝓡∂ 2) F} (h : IsBandLift α ζ η ρ T)
    (h' : IsBandLift α ζ' η' ρ' T') (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hζ : ∀ i, ContDiff ℝ ∞ (ζ i)) (hζp : ∀ i, Function.Periodic (ζ i) 1)
    (hζ' : ∀ i, ContDiff ℝ ∞ (ζ' i)) (hζp' : ∀ i, Function.Periodic (ζ' i) 1)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    (hord : ∀ p q : α.End,
      connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint p).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint q).proj.1 →
      η p.1 (Canon.Skein.endTime p.2) < η q.1 (Canon.Skein.endTime q.2) →
      η' p.1 (Canon.Skein.endTime p.2) < η' q.1 (Canon.Skein.endTime q.2)) :
    T.IsotopicB T' := by
  obtain ⟨hp, rfl⟩ := h
  obtain ⟨hp', rfl⟩ := h'
  exact (isLoopArcSystem_shadow hα).isotopicB hρ hρ' hζ hζp hζ' hζp' hη hη' hp hp' hord _

/-- Points of bands whose heights are read off a function on the surface. -/
theorem bandSystemSet_eq_graph (T : Canon.Skein.Tangle F) (f : F → ℝ) (ρ : ℝ) :
    Skein.bandSystemSet (fun i => Skein.verticalBand (loopShadow T i) (f ∘ loopShadow T i) ρ)
        (fun j => Skein.verticalBand (arcShadow T j) (f ∘ arcShadow T j) ρ) =
      (fun z : F × ℝ => ((z.1, f z.1 + ρ * z.2) : F × ℝ)) ''
        ((Prod.fst '' T.image) ×ˢ Icc (-1) 1) := by
  rw [← Canon.Skein.Tangle.range_shadow]
  ext z
  constructor
  · rintro (⟨i, s, t, ht, rfl⟩ | hz)
    · exact ⟨(loopShadow T i s, t), ⟨⟨.inl (i, s), rfl⟩, abs_le.1 ht⟩, rfl⟩
    · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hz
      exact ⟨(arcShadow T j u.1, u.2), ⟨⟨.inr (j, ⟨u.1, hu.1⟩), rfl⟩, hu.2⟩, rfl⟩
  · rintro ⟨⟨x, t⟩, ⟨⟨w, rfl⟩, ht⟩, rfl⟩
    rcases w with ⟨i, s⟩ | ⟨j, s, hs⟩
    · exact .inl ⟨i, s, t, abs_le.2 ht, rfl⟩
    · exact .inr (mem_iUnion.2 ⟨j, (s, t), ⟨hs, ht⟩, rfl⟩)

/-- Ends of bands whose heights are read off a function on the surface. -/
theorem bandEnds_eq_graph (α : Canon.Skein.StatedTangle F) (f : F → ℝ) (ρ : ℝ) (l : ℤˣ) :
    Skein.bandEnds (fun j => Skein.verticalBand (arcShadow α.toTangle j)
        (f ∘ arcShadow α.toTangle j) ρ) (fun j b => α.state (j, b)) l =
      (fun z : F × ℝ => ((z.1, f z.1 + ρ * z.2) : F × ℝ)) ''
        ({x | ∃ p, α.state p = l ∧ (α.endPoint p).proj.1 = x} ×ˢ Icc (-1) 1) := by
  ext z
  constructor
  · rintro ⟨j, s, hs, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
    · exact ⟨((α.endPoint (j, false)).proj.1, s), ⟨⟨(j, false), e, rfl⟩, hs⟩, rfl⟩
    · exact ⟨((α.endPoint (j, true)).proj.1, s), ⟨⟨(j, true), e, rfl⟩, hs⟩, rfl⟩
  · rintro ⟨⟨x, t⟩, ⟨⟨⟨j, b⟩, e, rfl⟩, ht⟩, rfl⟩
    cases b
    · exact ⟨j, t, ht, .inl ⟨e, rfl⟩⟩
    · exact ⟨j, t, ht, .inr ⟨e, rfl⟩⟩

/-- A smooth function on the surface with given values at finitely many points. -/
theorem exists_contMDiff_apply_eq [T2Space F] [SigmaCompactSpace F] {ι : Type*} [Finite ι]
    {x : ι → F} (hx : Injective x) (v : ι → ℝ) :
    ∃ f : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ f ∧ ∀ i, f (x i) = v i := by
  classical
  have ht : ∀ y, Convex ℝ {h : ℝ | ∀ i, x i = y → h = v i} := fun y =>
    convex_iff_forall_pos.2 fun a ha b hb u w _ _ huw i hi => by
      rw [ha i hi, hb i hi, ← add_smul, huw, one_smul]
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡∂ 2) (n := (⊤ : ℕ∞)) ht
    fun y => by
      by_cases h : ∃ i, x i = y
      · obtain ⟨i, rfl⟩ := h
        refine ⟨v i, ?_⟩
        filter_upwards [((toFinite (x '' {i}ᶜ)).isClosed.isOpen_compl.mem_nhds
          fun ⟨j, hj, e⟩ => hj (hx e))] with z hz j e
        rcases eq_or_ne j i with rfl | hne
        · rfl
        · exact absurd ⟨j, hne, e⟩ hz
      · refine ⟨0, ?_⟩
        filter_upwards [(finite_range x).isClosed.isOpen_compl.mem_nhds
          fun ⟨i, e⟩ => h ⟨i, e⟩] with z hz i e using absurd ⟨i, e⟩ hz
  exact ⟨f, f.contMDiff, fun i => hf (x i) i rfl⟩

/-- Two embedded diagrams with one shadow, equal signs and the same order of the ends over each
boundary edge have isotopic vertical lifts. -/
theorem isotopicB_of_isDiagramLift [T2Space F] [SigmaCompactSpace F]
    {α β : Canon.Skein.StatedTangle F} (hα : α.IsEmbeddedDiagram) (hβ : β.IsEmbeddedDiagram)
    (himg : Prod.fst '' α.image = Prod.fst '' β.image)
    (hstate : ∀ p q, (α.endPoint p).proj.1 = (β.endPoint q).proj.1 → β.state q = α.state p)
    (hord : ∀ p p' q q', (α.endPoint p).proj.1 = (β.endPoint q).proj.1 →
      (α.endPoint p').proj.1 = (β.endPoint q').proj.1 →
      Canon.Skein.SameBoundaryEdge (α.endPoint p).proj.1 (α.endPoint p').proj.1 →
      (α.endPoint p).height < (α.endPoint p').height →
      (β.endPoint q).height < (β.endPoint q').height)
    {T T' : Skein.StatedSurfaceTangle (𝓡∂ 2) F} (hT : IsDiagramLift α T)
    (hT' : IsDiagramLift β T') : T.IsotopicB T' := by
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hT
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hT'
  -- the ends of the two diagrams lie at the same places
  have match' : ∀ (γ δ : Canon.Skein.StatedTangle F),
      Prod.fst '' γ.image = Prod.fst '' δ.image →
      ∀ p, ∃ q, (γ.endPoint p).proj.1 = (δ.endPoint q).proj.1 := by
    intro γ δ himg' p
    rw [← Canon.Skein.Tangle.range_shadow, ← Canon.Skein.Tangle.range_shadow] at himg'
    obtain ⟨w, hw⟩ := himg'.subset ⟨γ.toTangle.endParam p, rfl⟩
    obtain ⟨q, hq⟩ := δ.toTangle.exists_endPoint_of_mem_support
      (δ.toTangle.range_pointAt ▸ mem_range_self w)
      ((congrArg (𝓡∂ 2).IsBoundaryPoint hw).mpr (γ.isTangleBand.end_boundary p.1 p.2))
    exact ⟨q, hw.symm.trans (congrArg (fun z : Canon.Skein.FramedPoint F => z.proj.1) hq).symm⟩
  have hinjβ : Injective fun q : β.End => (β.endPoint q).proj.1 := fun q q' e =>
    β.toTangle.endPoint_injective
      (hβ.proj_eq (p := β.toTangle.endParam q) (q := β.toTangle.endParam q') e)
  obtain ⟨f, hf, hfv⟩ := exists_contMDiff_apply_eq hinjβ fun q => (β.endPoint q).height
  have hfl : ∀ (γ : Canon.Skein.StatedTangle F) i, ContDiff ℝ ∞ (f ∘ loopShadow γ.toTangle i) :=
    fun γ i => contMDiff_iff_contDiff.1
      (hf.comp (Canon.Skein.contMDiff_shadow.comp (γ.isTangleBand.loops.smooth i)))
  have hfa : ∀ (γ : Canon.Skein.StatedTangle F) j,
      ContDiffOn ℝ ∞ (f ∘ arcShadow γ.toTangle j) (Icc 0 1) := fun γ j =>
    contMDiffOn_iff_contDiffOn.1
      (hf.comp_contMDiffOn
        (Canon.Skein.contMDiff_shadow.comp_contMDiffOn (γ.isTangleBand.smooth j)))
  have hfp : ∀ (γ : Canon.Skein.StatedTangle F) i,
      Function.Periodic (f ∘ loopShadow γ.toTangle i) 1 := fun γ i t => by
    simp only [Function.comp_apply, loopShadow, γ.isTangleBand.loops.periodic i t]
  have hcc : ∀ (γ : Canon.Skein.StatedTangle F) (p q : γ.End),
      connectedComponentIn ((𝓡∂ 2).boundary F) (γ.endPoint p).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (γ.endPoint q).proj.1 →
      Canon.Skein.SameBoundaryEdge (γ.endPoint p).proj.1 (γ.endPoint q).proj.1 := fun γ p q e =>
    sameBoundaryEdge_of_eq (γ.isTangleBand.end_boundary q.1 q.2) e
  -- the orders of the ends under `f`
  have hmonoα : ∀ p q : α.End,
      connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint p).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint q).proj.1 →
      (α.endPoint p).height < (α.endPoint q).height →
      f (α.endPoint p).proj.1 < f (α.endPoint q).proj.1 := fun p q e hlt => by
    obtain ⟨p', hp'⟩ := match' α β himg p
    obtain ⟨q', hq'⟩ := match' α β himg q
    have := hord p q p' q' hp' hq' (hcc α p q e) hlt
    rw [hp', hq']
    exact (hfv p').le.trans_lt (this.trans_eq (hfv q').symm)
  have hne : ∀ p q : α.End, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint p).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary F) (α.endPoint q).proj.1 →
      f (α.endPoint p).proj.1 ≠ f (α.endPoint q).proj.1 := fun p q hpq e => by
    rcases lt_or_gt_of_ne (α.isTangleBand.heights_ne p q hpq (hcc α p q e)) with h | h
    · exact (hmonoα p q e h).ne
    · exact (hmonoα q p e.symm h).ne'
  obtain ⟨ρa, hρa, hgapa⟩ := exists_width (fun p : α.End => f (α.endPoint p).proj.1) _ hne
  obtain ⟨ρb, hρb, hgapb⟩ := exists_width_height β
  set ρ := min ρa ρb
  have hρ : 0 < ρ := lt_min hρa hρb
  obtain ⟨A, hA⟩ := exists_isBandLift hα hρ (hfl α) (hfp α) (hfa α)
    (hgapa ρ hρ (min_le_left _ _))
  obtain ⟨B, hB⟩ := exists_isBandLift hβ hρ (hfl β) (hfp β) (hfa β) fun p q hpq e => by
    show 2 * ρ < |f (β.endPoint p).proj.1 - f (β.endPoint q).proj.1|
    rw [hfv, hfv]
    exact hgapb ρ hρ (min_le_right _ _) p q hpq e
  have hAB : A = B := by
    obtain ⟨hA₀, rfl⟩ := hA
    obtain ⟨hB₀, rfl⟩ := hB
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · exact (bandSystemSet_eq_graph α.toTangle f ρ).trans
        ((congrArg (fun X => _ '' (X ×ˢ Icc (-1 : ℝ) 1)) himg).trans
          (bandSystemSet_eq_graph β.toTangle f ρ).symm)
    · refine (bandEnds_eq_graph α f ρ l).trans (Eq.trans ?_ (bandEnds_eq_graph β f ρ l).symm)
      refine congrArg (fun X => _ '' (X ×ˢ Icc (-1 : ℝ) 1)) (Set.ext fun x => ⟨?_, ?_⟩)
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨q, hq⟩ := match' α β himg p
        exact ⟨q, (hstate p q hq).trans hp, hq.symm⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨p, hp⟩ := match' β α himg.symm q
        exact ⟨p, (hstate p q hp.symm).symm.trans hq, hp.symm⟩
  have hsm : ∀ (γ : Canon.Skein.StatedTangle F) i, ContDiff ℝ ∞ fun t => (γ.loop i t).height :=
    fun γ i => contMDiff_iff_contDiff.1
      (Canon.Skein.contMDiff_height.comp (γ.isTangleBand.loops.smooth i))
  have hsa : ∀ (γ : Canon.Skein.StatedTangle F) j,
      ContDiffOn ℝ ∞ (fun t => (γ.arc j t).height) (Icc 0 1) := fun γ j =>
    contMDiffOn_iff_contDiffOn.1
      (Canon.Skein.contMDiff_height.comp_contMDiffOn (γ.isTangleBand.smooth j))
  have hsp : ∀ (γ : Canon.Skein.StatedTangle F) i,
      Function.Periodic (fun t => (γ.loop i t).height) 1 := fun γ i t => by
    simp only [γ.isTangleBand.loops.periodic i t]
  have s₁ : T.IsotopicB A := h₁.isotopicB hα hA hρ₁ hρ (hsm α) (hsp α) (hfl α) (hfp α)
    (hsa α) (hfa α) fun p q e hlt => hmonoα p q e hlt
  have s₂ : B.IsotopicB T' := hB.isotopicB hβ h₂ hρ hρ₂ (hfl β) (hfp β) (hsm β) (hsp β)
    (hfa β) (hsa β) fun p q _ hlt => by
      have h : f (β.endPoint p).proj.1 < f (β.endPoint q).proj.1 := hlt
      rwa [hfv, hfv] at h
  exact s₁.trans (hAB ▸ s₂)

end Export

end
