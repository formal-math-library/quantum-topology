/-
A graph of dual shape in the coordinates of the triangulation.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Velocity
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.Crossing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.PortRows
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Shown
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.ShapeClauses

/-!
# A graph of dual shape in the coordinates of the triangulation

Before any change of coordinates, a tetrahedron of the system of a triangulation is read in the
model through the barycentric coordinates, in reversed order.  There a coupon of a graph of dual
shape is an upright square of class `C¹`, and the ribbon from it is a trace of a leg of class
`C¹` as long as it stays in the tetrahedron.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.modelPoint`: a point of a tetrahedron in the model.
* `FieldTheoryResults.Orbifold.Rigidity.originalTrace`, `FieldTheoryResults.Orbifold.Rigidity.originalFraming`,
  `FieldTheoryResults.Orbifold.Rigidity.originalSquare`: ribbons and coupons in the model.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.originalSquare_spec`: the coupons.
* `FieldTheoryResults.Orbifold.Rigidity.hasDerivWithinAt_originalTrace`: their velocities.
* `FieldTheoryResults.Orbifold.Rigidity.originalTrace_clauses`: the ribbons inside a tetrahedron.
* `FieldTheoryResults.Orbifold.Rigidity.exists_isLegTrace`: a trace up to the crossing of a common face.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold.Germs

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

/-- A velocity in the coordinates of the vertices `1, 2, 3` of a tetrahedron, in the model of the
reversed order. -/
def modelVector : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => (c.1 + 2 * c.2.1 + c.2.2, c.1 - c.2.2, 2 * c.1 + 2 * c.2.2)
      map_add' := fun a b => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
      map_smul' := fun r a => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring }

/-- A point given by its coordinates at the vertices `1, 2, 3` of a tetrahedron, in the model of
the reversed order. -/
def modelPoint (c : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  modelVector c + (-1, 0, -1)

/-- The values of the linear part. -/
theorem modelVector_apply (c : ℝ × ℝ × ℝ) :
    modelVector c = (c.1 + 2 * c.2.1 + c.2.2, c.1 - c.2.2, 2 * c.1 + 2 * c.2.2) :=
  rfl

/-- Velocities are read back. -/
theorem revVector_modelVector (c : ℝ × ℝ × ℝ) : revVector (modelVector c) = c := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [revVector, modelVector_apply] <;> ring

/-- The barycentric coordinates of the point in the model are those of the tetrahedron in the
reversed order. -/
theorem bary_modelPoint (c : ℝ × ℝ × ℝ) (i : Fin 4) :
    DualModel.bary (modelPoint c) i.rev = Dual.bary c i := by
  fin_cases i <;>
    simp [DualModel.bary, modelPoint, modelVector_apply, Dual.bary_apply, Fin.rev] <;> ring

/-- The derivative of the point in the model. -/
theorem hasFDerivAt_modelPoint (c : ℝ × ℝ × ℝ) : HasFDerivAt modelPoint modelVector c :=
  modelVector.hasFDerivAt.add_const _

/-- Points in the model are smooth in the coordinates. -/
theorem contDiff_modelPoint : ContDiff ℝ ∞ modelPoint :=
  modelVector.contDiff.add contDiff_const

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}

/-- The system reads the point of the model at the point of the tetrahedron. -/
theorem chart_modelPoint (k : Fin (orbifoldSystem t).card) {x : W.carrier}
    (hx : x ∈ t.toTriangulation.simplex (orbifoldTet t k).1) :
    (orbifoldSystem t).chart k
      (modelPoint (Dual.cellCoord t.toTriangulation (orbifoldTet t k) x)) = x := by
  set c := Dual.cellCoord t.toTriangulation (orbifoldTet t k) x with hc
  have hcl := Dual.cellCoord_mem hx
  have hsum : ∑ i, DualModel.bary (modelPoint c) i = 1 := DualModel.sum_bary _
  have hm : DualModel.bary (modelPoint c) ∈ stdSimplex ℝ (Fin 4) := ⟨fun i => by
    rw [← Fin.rev_rev i, bary_modelPoint]
    exact hcl _, hsum⟩
  rw [(orbifoldSystem t).chart_of_mem hm, orbifoldSystem_cell]
  have e : stdSimplex.map Fin.rev (⟨_, hm⟩ : stdSimplex ℝ (Fin 4)) =
      ⟨Dual.bary c, Dual.bary_mem_stdSimplex hcl⟩ := by
    refine Subtype.ext (funext fun i => ?_)
    show FunOnFinite.linearMap ℝ ℝ Fin.rev (DualModel.bary (modelPoint c)) i = Dual.bary c i
    rw [FunOnFinite.linearMap_apply_apply]
    rw [Finset.sum_eq_single i.rev (fun j hj hne => absurd
      (Fin.rev_injective ((Finset.mem_filter.1 hj).2.trans (Fin.rev_rev i).symm)) hne) (by simp)]
    exact bary_modelPoint c i
  rw [e]
  have h := Dual.cellPoint_cellCoord hx
  rwa [Dual.cellPoint, dif_pos hcl] at h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
  (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
  (couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3) (h : G.nhd.Nonempty)

/-- The ribbon to a face, read in the model of its tetrahedron at the distance `l` from the
coupon. -/
def originalTrace (a : Fin (orbifoldSystem t).card × Fin 4) (l : ℝ) : ℝ × ℝ × ℝ :=
  modelPoint (Dual.cellCoord t.toTriangulation (orbifoldTet t a.1)
    (G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))))

/-- The framing of the ribbon to a face, read in the model of its tetrahedron. -/
def originalFraming (a : Fin (orbifoldSystem t).card × Fin 4) (l : ℝ) : ℝ × ℝ × ℝ :=
  modelVector (Dual.cellVelocity t.toTriangulation (orbifoldTet t a.1)
    ⟨G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
        (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a l))⟩)

/-- The coupon of a tetrahedron in its model, upside down where the system is negative. -/
def originalSquare (j : Fin (orbifoldSystem t).card) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  modelPoint (Dual.cellCoord t.toTriangulation (orbifoldTet t j)
    (G.chart h (G.diagram.plaque (couponAt.symm (orbifoldTet t j))
      (q.1, if (orbifoldSystem t).positive j then q.2 else 1 - q.2))))

variable {G ribbonAt couponAt}

/-- **A coupon is an upright square of class `C¹`** in the coordinates of the triangulation. -/
theorem originalSquare_spec (hG : IsDualShape t G ribbonAt couponAt)
    (j : Fin (orbifoldSystem t).card) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    originalSquare G couponAt h j q ∈ openTetrahedron ∧
    (orbifoldSystem t).chart j (originalSquare G couponAt h j q) =
      G.chart h (G.diagram.plaque (couponAt.symm (orbifoldTet t j))
        (q.1, if (orbifoldSystem t).positive j then q.2 else 1 - q.2)) ∧
    ContDiffAt ℝ 1 (originalSquare G couponAt h j) q ∧
    ∀ z : ℝ × ℝ, z ≠ 0 →
      0 < z.1 * (frontView (fderiv ℝ (originalSquare G couponAt h j) q z)).1 +
        z.2 * (frontView (fderiv ℝ (originalSquare G couponAt h j) q z)).2 := by
  set s := orbifoldTet t j
  set c := couponAt.symm s
  have hcs : couponAt c = s := couponAt.apply_symm_apply s
  set σ : ℝ × ℝ → ℝ × ℝ := fun q =>
    (q.1, if t.sign s == -1 then q.2 else 1 - q.2) with hσ
  set P : ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    modelPoint (Dual.cellCoord t.toTriangulation s (G.chart h (G.diagram.plaque c q))) with hP
  have hσq : σ q ∈ unitSquare := by
    simp only [hσ]
    split
    · exact hq
    · exact ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
  have hac := hG.across h c (σ q) hσq
  rw [hcs] at hac
  have hint : G.chart h (G.diagram.plaque c (σ q)) ∈
      Dual.cellInterior (T := t.toTriangulation) s := fun i => hac.1 i
  have hx := Dual.cellInterior_subset s hint
  have hPd : ContDiffAt ℝ 1 P (σ q) := by
    refine (contDiff_modelPoint.of_le (by simp)).contDiffAt.comp (σ q) ?_
    have hcell : ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 (Dual.cellCoord t.toTriangulation s)
        (G.chart h (G.diagram.plaque c (σ q))) := Dual.contMDiffAt_cellCoord t.isOfClass hint
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := Dual.cellCoord t.toTriangulation s)
      (f := fun q' => G.chart h (G.diagram.plaque c q')) (σ q) hcell ?_)
    exact ((((G.contMDiffOn_chart h).contMDiffAt
      (G.isOpen_nhd.mem_nhds (plaque_mem_nhd G c hσq))).comp (σ q)
        (G.diagram.plaque_contDiff c).contMDiff.contMDiffAt).of_le (by simp))
  have hev : ∀ᶠ q' in 𝓝 (σ q), ∀ i,
      D.localCoord t G h s i (G.diagram.plaque c q') = DualModel.bary (P q') i.rev := by
    have hc : ContinuousAt (fun q' => G.chart h (G.diagram.plaque c q')) (σ q) :=
      ((G.mdifferentiableAt_chart h (plaque_mem_nhd G c hσq)).continuousAt).comp_of_eq
        (G.diagram.plaque_contDiff c).continuous.continuousAt rfl
    filter_upwards [hc.preimage_mem_nhds
      ((Dual.isOpen_cellInterior s).mem_nhds hint)] with q' hq' i
    simp only [hP, bary_modelPoint]
    rw [Dual.bary_cellCoord (Dual.cellInterior_subset s hq')]
    rfl
  have e : originalSquare G couponAt h j = P ∘ σ := by
    funext q
    simp [originalSquare, hP, hσ, orbifoldSystem_positive, s, c]
  have hPq : DualModel.bary (P (σ q)) = fun i => D.localCoord t G h s i.rev
      (G.diagram.plaque c (σ q)) := funext fun i => by
    rw [(hev.self_of_nhds) i.rev, Fin.rev_rev]
  refine ⟨fun i => ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [e, Function.comp_apply, hPq]
    exact hac.1 i.rev
  · rw [e, Function.comp_apply]
    simp only [hP]
    exact (chart_modelPoint j hx).trans (by simp [hσ, orbifoldSystem_positive, s])
  · rw [e]
    refine hPd.comp q (ContDiff.contDiffAt ?_)
    simp only [hσ]
    split <;> fun_prop
  · have hsum : ∀ i m : Fin 4, fderiv ℝ (fun q' => D.localCoord t G h s i (G.diagram.plaque c q') +
          D.localCoord t G h s m (G.diagram.plaque c q')) (σ q) =
        fderiv ℝ (fun q' => DualModel.bary (P q') i.rev + DualModel.bary (P q') m.rev) (σ q) :=
      fun i m => Filter.EventuallyEq.fderiv_eq (hev.mono fun q' hq' => by simp [hq'])
    rw [e]
    exact upright_of_isAcross (hPd.differentiableAt one_ne_zero) (fun z hz => lt_of_lt_of_eq
      (hac.2 z hz) (by rw [hsum 1 2, hsum 0 2])) hz

/-- The depth of a velocity along a leg is its rate at the vertex opposite the face. -/
theorem rate_revVector_legVector (i : Fin 4) (d : ℝ × ℝ × ℝ) :
    Dual.rate (revVector (legVector i d)) i.rev = d.2.2 := by
  fin_cases i <;> simp [Dual.rate_apply, revVector, legVector_apply, DualModel.side, faceSide,
    isUpper, outward, Fin.rev] <;> ring

/-- **The velocity of a ribbon in the model** where it is in the tetrahedron of its coupon. -/
theorem hasDerivWithinAt_originalTrace (a : Fin (orbifoldSystem t).card × Fin 4) {r : ℝ}
    (hr : r ≤ 1)
    (hin : ∀ l ∈ Icc 0 r,
      G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l) ∈ openCube ∧
      G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) ∈
        t.toTriangulation.simplex (orbifoldTet t a.1).1) {l : ℝ} (hl : l ∈ Icc 0 r) :
    HasDerivWithinAt (originalTrace G ribbonAt h a)
      (modelVector (Dual.cellVelocity t.toTriangulation (orbifoldTet t a.1)
        ⟨G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
            (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
            (deriv (fun v => G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a v))
              l)⟩)) (Icc 0 r) l := by
  set ρ := legRibbon G ribbonAt a
  have hu : legParam G ribbonAt a l ∈ Icc (0 : ℝ) 1 := by
    rw [legParam_eq_before (G := G)]
    exact before_mem ⟨hl.1, hl.2.trans hr⟩
  have hd : DifferentiableAt ℝ (fun v => G.diagram.strand ρ (legParam G ribbonAt a v)) l := by
    refine ((G.diagram.strand_contDiff ρ).differentiable (by simp) _).comp l ?_
    unfold legParam
    fun_prop
  have h1 := ((G.mdifferentiableAt_chart h (strand_mem_nhd G ρ hu (hin l hl).1)).hasMFDerivAt.comp l
    hd.hasDerivAt.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt (s := Icc 0 r)
  have h2 := Dual.hasDerivWithinAt_cellCoord t.isOfClass h1 (fun l' hl' => (hin l' hl').2)
    (hin l hl).2
  refine ((hasFDerivAt_modelPoint _).comp_hasDerivWithinAt l h2).congr_deriv ?_
  exact congrArg (fun w => modelVector (Dual.cellVelocity t.toTriangulation (orbifoldTet t a.1)
    ⟨G.chart h (G.diagram.strand ρ (legParam G ribbonAt a l)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand ρ (legParam G ribbonAt a l)) w⟩)) (one_smul ℝ _)

/-- **A ribbon inside the tetrahedron of its coupon** is, in the model, of class `C¹`, in its
quarter, approaching its face, beside the coupon, and framed by the sheets. -/
theorem originalTrace_clauses (hG : IsDualShape t G ribbonAt couponAt)
    (a : Fin (orbifoldSystem t).card × Fin 4) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hin : ∀ l ∈ Icc 0 r,
      G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l) ∈ openCube ∧
      G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) ∈
        t.toTriangulation.simplex (orbifoldTet t a.1).1) :
    let z := originalTrace G ribbonAt h a
    let n := originalFraming G ribbonAt h a
    let K := originalSquare G couponAt h a.1 '' unitSquare
    ContDiffOn ℝ 1 z (Icc 0 r) ∧ ContinuousOn n (Icc 0 r) ∧ z 0 ∈ K ∧
    ∀ l ∈ Icc 0 r,
      (orbifoldSystem t).chart a.1 (z l) =
        G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) ∧
      (∀ i, 0 ≤ DualModel.bary (z l) i) ∧ (∀ i, i ≠ a.2 → 0 < DualModel.bary (z l) i) ∧
      (0 < (legCoord a.2 (z l)).1 ∧ 0 < (legCoord a.2 (z l)).2.1) ∧
      (derivWithin (fun v => legCoord a.2 (z v)) (Icc 0 r) l).2.2 < 0 ∧
      (∀ p ∈ K, frontView (z l) = frontView p → l = 0 ∧ p = z 0) ∧
      (0 < DualModel.bary (z l) a.2 →
        outward (isUpper a.2) * det3 (derivWithin (fun v => legCoord a.2 (z v)) (Icc 0 r) l)
          (sheet a.2) (fderiv ℝ (legCoord a.2) (z l) (n l)) < 0 ∧
        (l = 0 → outward (isUpper a.2) *
          det3 (derivWithin (fun v => legCoord a.2 (z v)) (Icc 0 r) l) (sheet a.2)
            (0, 0, faceSide a.2 / 4) < 0)) := by
  intro z n K
  obtain ⟨j, i⟩ := a
  set s := orbifoldTet t j with hs
  set ρ := legRibbon G ribbonAt (j, i) with hρ
  set e := G.diagram.graph.dir ρ == !(orbifoldSystem t).outgoing (j, i) with he
  set c := couponAt.symm s
  have hcs : couponAt c = s := couponAt.apply_symm_apply s
  have hb : (ρ, e) ∈ G.diagram.graph.legs c ((orbifoldSystem t).outgoing (j, i)) :=
    mem_legs_of_face hG.hasDualLegs hcs
  have hface : s.face i.rev = ribbonAt ρ := (ribbonAt.apply_symm_apply _).symm
  have hu : ∀ l ∈ Icc 0 r, before e l ∈ Icc (0 : ℝ) 1 := fun l hl =>
    before_mem ⟨hl.1, hl.2.trans hr.2⟩
  have hin' : ∀ l ∈ Icc 0 r, G.diagram.strand ρ (before e l) ∈ openCube ∧
      G.chart h (G.diagram.strand ρ (before e l)) ∈ t.toTriangulation.simplex s.1 := fun l hl => by
    rw [← legParam_eq_before (G := G)]
    exact hin l hl
  set x : ℝ → W.carrier := fun l => G.chart h (G.diagram.strand ρ (before e l)) with hx
  set V : ∀ l, TangentSpace (𝓡∂ (2 + 1)) (x l) := fun l =>
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (before e l))
      ((-outward e) • deriv (G.diagram.strand ρ) (before e l)) with hV
  have hz : z = fun l => modelPoint (Dual.cellCoord t.toTriangulation s (x l)) := by
    funext l
    simp [z, originalTrace, x, ρ, e, s, legParam_eq_before (G := G)]
  have hn : n = fun l => modelVector (Dual.cellVelocity t.toTriangulation s ⟨x l,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (before e l))
        (G.diagram.framing ρ (before e l))⟩) := by
    funext l
    exact congrArg (fun u => modelVector (Dual.cellVelocity t.toTriangulation s
      ⟨G.chart h (G.diagram.strand ρ u), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand ρ u) (G.diagram.framing ρ u)⟩)) (legParam_eq_before (j, i) l)
  -- the velocity and the continuity of vectors
  have hder : ∀ l ∈ Icc 0 r, HasDerivWithinAt z
      (modelVector (Dual.cellVelocity t.toTriangulation s ⟨x l, V l⟩)) (Icc 0 r) l := by
    intro l hl
    have hd : deriv (fun v => G.diagram.strand ρ (legParam G ribbonAt (j, i) v)) l =
        (-outward e) • deriv (G.diagram.strand ρ) (before e l) := by
      rw [show (fun v => G.diagram.strand ρ (legParam G ribbonAt (j, i) v)) =
        fun v => G.diagram.strand ρ (before e v) from
          funext fun v => by rw [legParam_eq_before (G := G)]]
      exact (((G.diagram.strand_contDiff ρ).differentiable (by simp) _).hasDerivAt.scomp l
        (hasDerivAt_before e l)).deriv
    refine (hasDerivWithinAt_originalTrace h (j, i) hr.2 hin hl).congr_deriv ?_
    refine (congrArg (fun u => modelVector (Dual.cellVelocity t.toTriangulation s
      ⟨G.chart h (G.diagram.strand ρ u), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand ρ u)
          (deriv (fun v => G.diagram.strand ρ (legParam G ribbonAt (j, i) v)) l)⟩))
      (legParam_eq_before (j, i) l)).trans ?_
    exact congrArg (fun w => modelVector (Dual.cellVelocity t.toTriangulation s
      ⟨x l, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (before e l)) w⟩))
      hd
  have hvec : ∀ w : ℝ → ℝ × ℝ × ℝ, Continuous w → ContinuousOn (fun l => modelVector
      (Dual.cellVelocity t.toTriangulation s ⟨x l,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (before e l))
          (w l)⟩)) (Icc 0 r) := by
    intro w hw
    refine modelVector.continuous.comp_continuousOn
      ((Dual.continuousOn_cellVelocity t.isOfClass s).comp ?_ fun l hl => (hin' l hl).2)
    have hT := (G.contMDiffOn_chart h).continuousOn_tangentMapWithin (by simp)
      G.isOpen_nhd.uniqueMDiffOn
    have hc : Continuous fun l => (Bundle.TotalSpace.mk (G.diagram.strand ρ (before e l)) (w l) :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).symm.continuous.comp
        (((G.diagram.strand_contDiff ρ).continuous.comp
          (continuous_iff_continuousAt.2 fun v => (hasDerivAt_before e v).continuousAt)).prodMk hw)
    refine (hT.comp hc.continuousOn fun l hl =>
      strand_mem_nhd G ρ (hu l hl) (hin' l hl).1).congr fun l hl => ?_
    rw [Function.comp_apply, tangentMapWithin_eq_tangentMap (G.isOpen_nhd.uniqueMDiffWithinAt
      (strand_mem_nhd G ρ (hu l hl) (hin' l hl).1))
      (G.mdifferentiableAt_chart h (strand_mem_nhd G ρ (hu l hl) (hin' l hl).1))]
    rfl
  have hbefore : Continuous (before e) :=
    continuous_iff_continuousAt.2 fun v => (hasDerivAt_before e v).continuousAt
  have hud := uniqueDiffOn_Icc hr.1
  have hC1 : ContDiffOn ℝ 1 z (Icc 0 r) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
    refine ⟨fun l hl => (hder l hl).differentiableWithinAt, by simp, contDiffOn_zero.2 ?_⟩
    refine (hvec (fun l => (-outward e) • deriv (G.diagram.strand ρ) (before e l))
      ((((G.diagram.strand_contDiff ρ).continuous_deriv (by simp)).comp hbefore).const_smul
        (-outward e))).congr fun l hl => ?_
    rw [(hder l hl).derivWithin (hud l hl)]
  refine ⟨hC1, hn ▸ hvec (fun l => G.diagram.framing ρ (before e l))
    ((G.diagram.framing_contDiff ρ).continuous.comp hbefore), ?_, fun l hl => ?_⟩
  · obtain ⟨q, hq, hq0⟩ := legPos_zero_mem hb
    have hq0' : G.diagram.strand ρ (before e 0) = G.diagram.plaque c q := hq0
    refine ⟨(q.1, if (orbifoldSystem t).positive j then q.2 else 1 - q.2),
      ⟨hq.1, ?_⟩, ?_⟩
    · split
      · exact hq.2
      · exact ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
    · simp only [originalSquare, hz, hx, hq0']
      cases (orbifoldSystem t).positive j <;> simp [c, s]
  have hm := strand_mem_nhd G ρ (hu l hl) (hin' l hl).1
  have hxs := (hin' l hl).2
  have hzl : z l = modelPoint (Dual.cellCoord t.toTriangulation s (x l)) := congrFun hz l
  have hbary : ∀ m, DualModel.bary (z l) m =
      DefectTQFT.coordinates t.toTriangulation (x l) (s.vertex m.rev) := fun m => by
    rw [hzl, ← Fin.rev_rev m, bary_modelPoint, Fin.rev_rev, Dual.bary_cellCoord hxs]
  obtain ⟨hstar, -, hpt⟩ := hG.isDualPoint h ρ (hu l hl) (hin' l hl).1
  obtain ⟨-, htow, hbes, hfr⟩ := hpt s i.rev hface hxs
  -- the velocity in the coordinates along the leg
  set δ := derivWithin (fun v => legCoord i (z v)) (Icc 0 r) l with hδdef
  have hδ : δ = (legVector i).symm
      (modelVector (Dual.cellVelocity t.toTriangulation s ⟨x l, V l⟩)) :=
    ((hasFDerivAt_legCoord i (z l)).comp_hasDerivWithinAt l (hder l hl)).derivWithin (hud l hl)
  set v₀ : TangentSpace (𝓡∂ (2 + 1)) (x l) :=
    outward (G.diagram.graph.dir ρ) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
      (G.diagram.strand ρ (before e l)) (deriv (G.diagram.strand ρ) (before e l)) with hv₀
  have hsign : -outward e = legSign (t.sign s) i * outward (G.diagram.graph.dir ρ) := by
    obtain ⟨-, h2⟩ := outward_base hG hcs hb hface
    simp only [TetraSystem.outgoing, orbifoldSystem_positive] at h2
    simp only [legSign]
    linarith
  have hsq : legSign (t.sign s) i * legSign (t.sign s) i = 1 := by
    simp only [legSign]
    cases (t.sign s == -1) == isUpper i <;> simp [outward]
  have hVv : Dual.cellVelocity t.toTriangulation s ⟨x l, V l⟩ =
      legSign (t.sign s) i • Dual.cellVelocity t.toTriangulation s ⟨x l, v₀⟩ := by
    have hVeq : V l = legSign (t.sign s) i • v₀ := by
      simp only [hV, hv₀]
      exact (ContinuousLinearMap.map_smul _ _ _).trans (by rw [hsign, mul_smul]; rfl)
    exact (congrArg (fun w => Dual.cellVelocity t.toTriangulation s ⟨x l, w⟩) hVeq).trans
      (Dual.cellVelocity_smul s (x l) _ v₀)
  have hcell : ∀ w : TangentSpace (𝓡∂ (2 + 1)) (x l),
      (tetraDeriv t s (x l) w 1, tetraDeriv t s (x l) w 2, tetraDeriv t s (x l) w 3) =
        Dual.cellVelocity t.toTriangulation s ⟨x l, w⟩ := fun w => rfl
  have hrev : revVector (legVector i δ) =
      legSign (t.sign s) i • Dual.cellVelocity t.toTriangulation s ⟨x l, v₀⟩ := by
    rw [hδ, ContinuousLinearEquiv.apply_symm_apply, revVector_modelVector, hVv]
  have hrate : tetraDeriv t s (x l) v₀ i.rev = legSign (t.sign s) i * δ.2.2 := by
    have h1 : tetraDeriv t s (x l) v₀ i.rev =
        Dual.rate (Dual.cellVelocity t.toTriangulation s ⟨x l, v₀⟩) i.rev :=
      (congrFun (Dual.rate_cellVelocity t.isOfClass s (p := ⟨x l, v₀⟩) hxs) i.rev).symm
    rw [← rate_revVector_legVector i δ, hrev, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      hsq, one_mul, h1]
  have htow' : IsTowardsFace (t.sign s) i.rev (fun m => DualModel.bary (z l) m.rev)
      (legSign (t.sign s) i * δ.2.2) := by
    have e1 : (fun m => DualModel.bary (z l) m.rev) = tetraCoord t s (x l) := funext fun m => by
      rw [hbary, Fin.rev_rev]
      rfl
    rw [e1, ← hrate]
    exact htow
  obtain ⟨hqa, hqb, hneg⟩ := (isTowardsFace_iff (z l) δ.2.2).1 htow'
  refine ⟨?_, fun m => ?_, fun m hm' => ?_, ⟨hqa, hqb⟩, hneg, ?_, fun hpos => ?_⟩
  · rw [hzl]
    exact (chart_modelPoint j hxs).trans (congrArg (fun u => G.chart h (G.diagram.strand ρ u))
      (legParam_eq_before (j, i) l).symm)
  · rw [hbary]
    exact (mem_simplex_iff.1 hxs).1.1 _
  · rw [hbary]
    refine hstar _ ?_
    rw [← hface]
    exact Finset.mem_erase.2 ⟨fun e' => hm' (Fin.rev_injective
      (s.vertex.injective e')), Finset.orderEmbOfFin_mem _ _ _⟩
  · rintro _ ⟨q, hq, rfl⟩ hfv
    obtain ⟨-, hchart, -, -⟩ := originalSquare_spec h hG j hq
    set q' : ℝ × ℝ := (q.1, if (orbifoldSystem t).positive j then q.2 else 1 - q.2)
    have hq' : q' ∈ unitSquare := by
      simp only [q']
      split
      · exact hq
      · exact ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
    have hmeet : x l = G.chart h (G.diagram.plaque c q') := by
      have h3 := (hG.across h c q' hq').1
      rw [hcs] at h3
      have h4 := hbes _ ⟨c, hcs, _, mem_image_of_mem _ hq', rfl⟩
      have e1 : tetraCoord t s (x l) = fun m => DualModel.bary (z l) m.rev := funext fun m => by
        rw [hbary, Fin.rev_rev]
        rfl
      have e2 : tetraCoord t s (G.chart h (G.diagram.plaque c q')) =
          fun m => DualModel.bary (originalSquare G couponAt h j q) m.rev := funext fun m => by
        rw [originalSquare, bary_modelPoint, Dual.bary_cellCoord (Dual.cellInterior_subset s h3)]
        rfl
      rw [e1, e2, isBesideCoupon_iff] at h4
      exact h4 hfv
    have hstrand := G.injOn_chart h hm (plaque_mem_nhd G c hq') hmeet
    obtain ⟨e', top', hmem, hlev, -⟩ := G.diagram.strand_plaque ρ c _ q' (hu l hl) hq' hstrand
    have hl0 : l = 0 := by
      have hee : e' = e := by
        by_contra hne
        obtain rfl : e' = !e := Bool.eq_not.2 hne
        have hcross := hG.legs c top'
        have hcross' := hG.legs c ((orbifoldSystem t).outgoing (j, i))
        have hu1 := hcross.2 _ hmem
        have hu2 := hcross'.2 _ hb
        by_cases htop : top' = (orbifoldSystem t).outgoing (j, i)
        · subst htop
          revert hu1 hu2
          simp only [RibbonGraphB.upward]
          cases G.diagram.graph.dir ρ <;> cases e <;>
            cases (orbifoldSystem t).outgoing (j, i) <;> simp
        · have m1 := List.mem_map_of_mem (f := fun b => ribbonAt b.1) hmem
          have m2 := List.mem_map_of_mem (f := fun b => ribbonAt b.1) hb
          rw [hcross.1, List.mem_map] at m1
          rw [hcross'.1, List.mem_map] at m2
          obtain ⟨i₁, hi₁, f₁⟩ := m1
          obtain ⟨i₂, hi₂, f₂⟩ := m2
          obtain rfl : i₁ = i₂ := (couponAt c).face_injective (f₁.trans f₂.symm)
          revert hi₁ hi₂ htop
          rcases Int.units_eq_one_or (t.sign (couponAt c)) with hsg | hsg <;> cases top' <;>
            cases (orbifoldSystem t).outgoing (j, i) <;> simp [legFaces, hsg] <;>
            (rintro (rfl | rfl) <;> simp)
      rw [hee, before_eq] at hlev
      have : outward e * l = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by cases e <;> simp [outward])
    refine ⟨hl0, ?_⟩
    subst hl0
    rw [hzl, originalSquare, hmeet]
  · have hstar' : IsInStar Finset.univ (tetraCoord t s (x l)) := fun m _ => by
      show 0 < DefectTQFT.coordinates t.toTriangulation (x l) (s.vertex m)
      by_cases hm' : m = i.rev
      · rw [hm', ← hbary]
        exact hpos
      · refine hstar _ ?_
        rw [← hface]
        exact Finset.mem_erase.2 ⟨fun e' => hm' (s.vertex.injective e'),
          Finset.orderEmbOfFin_mem _ _ _⟩
    have hfr' := hfr hstar'
    rw [hcell, hcell] at hfr'
    have ev : Dual.cellVelocity t.toTriangulation s ⟨x l, v₀⟩ =
        legSign (t.sign s) i • revVector (legVector i δ) := by
      rw [hrev, smul_smul, hsq, one_smul]
    have efr : Dual.cellVelocity t.toTriangulation s ⟨x l,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (before e l))
          (G.diagram.framing ρ (before e l))⟩ =
        revVector (legVector i (fderiv ℝ (legCoord i) (z l) (n l))) := by
      rw [fderiv_legCoord, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
        congrFun hn l, revVector_modelVector]
    rw [ev, efr] at hfr'
    refine ⟨?_, fun hl0 => (IsFramedBySheets.framed hneg hfr').2 ?_⟩
    · obtain ⟨h5, -⟩ := hfr'
      rw [det3_revVector_legVector] at h5
      have h6 := sign_mul_legSign (t.sign s) i
      rw [show ∀ a b c : ℝ, a * (b / 4 * c) = a * b * c / 4 from fun a b c => by ring, h6] at h5
      show outward (isUpper i) * det3 δ (sheet i) (fderiv ℝ (legCoord i) (z l) (n l)) < 0
      linarith
    · subst hl0
      obtain ⟨q, hq, hq0⟩ := legPos_zero_mem hb
      exact ⟨s, c, hcs, _, mem_image_of_mem _ hq, congrArg (G.chart h) hq0.symm⟩

/-- **Up to the crossing of a common face a ribbon is a trace of a leg.** -/
theorem exists_isLegTrace (hG : IsDualShape t G ribbonAt couponAt)
    {a a' : Fin (orbifoldSystem t).card × Fin 4} (ha : (orbifoldSystem t).mate a = some a') :
    ∃ v ∈ Ioo (0 : ℝ) 1,
      (∀ l ∈ Icc (0 : ℝ) 1,
        G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l) ∈ openCube ∧
        (G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) ∈
          t.toTriangulation.simplex (orbifoldTet t a.1).1 ↔ l ≤ v) ∧
        (G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) ∈
          t.toTriangulation.simplex (orbifoldTet t a'.1).1 ↔ v ≤ l)) ∧
      IsLegTrace (originalSquare G couponAt h a.1 '' unitSquare) a.2 v
        (originalTrace G ribbonAt h a) (originalFraming G ribbonAt h a) := by
  obtain ⟨-, v, hv, hmem, hanti, hzero⟩ := exists_crossing hG h ha
    (couponAt.apply_symm_apply (orbifoldTet t a.1)) (couponAt.apply_symm_apply (orbifoldTet t a'.1))
  simp only [legPos] at hmem hanti hzero
  simp only [legParam_eq_before (G := G)]
  refine ⟨v, hv, hmem, ?_⟩
  have hr : v ∈ Ioc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
  have hsub : ∀ l ∈ Icc 0 v, l ∈ Icc (0 : ℝ) 1 := fun l hl => ⟨hl.1, hl.2.trans hv.2.le⟩
  have hin : ∀ l ∈ Icc 0 v,
      G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l) ∈ openCube ∧
      G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) ∈
        t.toTriangulation.simplex (orbifoldTet t a.1).1 := fun l hl => by
    rw [legParam_eq_before (G := G)]
    exact ⟨(hmem l (hsub l hl)).1, (hmem l (hsub l hl)).2.1.2 hl.2⟩
  obtain ⟨hC, hn, hstart, hall⟩ := originalTrace_clauses h hG a hr hin
  have hbary : ∀ l ∈ Icc 0 v, DualModel.bary (originalTrace G ribbonAt h a l) a.2 =
      D.localCoord t G h (orbifoldTet t a.1) a.2.rev (G.diagram.strand (legRibbon G ribbonAt a)
        (legParam G ribbonAt a l)) := fun l hl => by
    rw [originalTrace, ← Fin.rev_rev a.2, bary_modelPoint, Fin.rev_rev,
      Dual.bary_cellCoord (hin l hl).2]
    rfl
  have hpos : ∀ l ∈ Ico 0 v, 0 < DualModel.bary (originalTrace G ribbonAt h a l) a.2 := by
    intro l hl
    rw [hbary l (Ico_subset_Icc_self hl), legParam_eq_before (G := G)]
    have := hanti (Ico_subset_Icc_self hl) (right_mem_Icc.2 hv.1.le) hl.2
    exact hzero.symm.le.trans_lt this
  refine ⟨hv.1, hC, hn.mono Ico_subset_Icc_self, fun l hl m => ?_, hstart, ?_, fun l hl => ?_,
    fun l hl => (hall l hl).2.2.2.2.1, fun l hl => ?_, ?_, fun l hl p hp e => ?_⟩
  · obtain ⟨-, -, h2, -⟩ := hall l (Ico_subset_Icc_self hl)
    by_cases hm : m = a.2
    · exact hm ▸ hpos l hl
    · exact h2 m hm
  · rw [hbary v (right_mem_Icc.2 hv.1.le), legParam_eq_before (G := G)]
    exact hzero
  · exact (hall l hl).2.2.2.1
  · exact ((hall l (Ico_subset_Icc_self hl)).2.2.2.2.2.2 (hpos l hl)).1
  · exact ((hall 0 (left_mem_Icc.2 hv.1.le)).2.2.2.2.2.2 (hpos 0 ⟨le_rfl, hv.1⟩)).2 rfl
  · exact Or.inl ((hall l hl).2.2.2.2.2.1 p hp e)

end FieldTheoryResults.Orbifold.Rigidity

end
