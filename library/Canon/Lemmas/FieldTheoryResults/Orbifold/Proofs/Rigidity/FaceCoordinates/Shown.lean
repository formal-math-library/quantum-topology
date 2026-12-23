/-
What a graph of dual shape shows in coordinates of the tetrahedra.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.GraphReading
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.Legs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.LegVectors
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Upright

/-!
# A graph shown in coordinates

A ribbon of a graph of dual shape is read from the coupon of a tetrahedron towards the face that
it crosses.  In coordinates of the tetrahedron it is a trace of a leg: it stays in its quarter,
approaches the face, passes beside the coupon and is framed by the sheets.  With its end the leg
of the model and its start straight in the prism a smooth trace is a leg of a piece.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.legRibbon`, `FieldTheoryResults.Orbifold.Rigidity.legParam`: the ribbon to a
  face, read from the coupon.
* `FieldTheoryResults.Orbifold.Rigidity.IsLegTrace`: the conditions on it in coordinates.
* `FieldTheoryResults.Orbifold.Rigidity.IsShownBy`: a graph shown by squares and legs.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.isPieceLeg_of_trace`: traces of legs of pieces.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The curve `z` with framing `n` runs from the set `K` towards the face opposite `j` and reaches
it at `l`: in the quarter of the face, approaching it, beside `K` and framed by the sheets. -/
structure IsLegTrace (K : Set (ℝ × ℝ × ℝ)) (j : Fin 4) (l : ℝ) (z n : ℝ → ℝ × ℝ × ℝ) : Prop where
  /-- The trace is not trivial. -/
  pos : 0 < l
  /-- The trace is differentiable. -/
  contDiffOn : ContDiffOn ℝ 1 z (Icc 0 l)
  /-- The framing is continuous. -/
  continuousOn_framing : ContinuousOn n (Ico 0 l)
  /-- The trace stays in the open tetrahedron until its end. -/
  mem : ∀ u ∈ Ico (0 : ℝ) l, z u ∈ openTetrahedron
  /-- The trace starts in the set. -/
  start : z 0 ∈ K
  /-- The trace ends in the face. -/
  finish : bary (z l) j = 0
  /-- The trace stays in its quarter. -/
  quarter : ∀ u ∈ Icc (0 : ℝ) l, 0 < (legCoord j (z u)).1 ∧ 0 < (legCoord j (z u)).2.1
  /-- The trace approaches the face with no turning back. -/
  approach : ∀ u ∈ Icc (0 : ℝ) l,
    (derivWithin (fun v => legCoord j (z v)) (Icc 0 l) u).2.2 < 0
  /-- The trace is framed by the sheets. -/
  framed : ∀ u ∈ Ico (0 : ℝ) l,
    outward (isUpper j) * det3 (derivWithin (fun v => legCoord j (z v)) (Icc 0 l) u) (sheet j)
      (fderiv ℝ (legCoord j) (z u) (n u)) < 0
  /-- At the start the front is up. -/
  frontUp : outward (isUpper j) * det3 (derivWithin (fun v => legCoord j (z v)) (Icc 0 l) 0)
    (sheet j) (0, 0, faceSide j / 4) < 0
  /-- Where the trace is seen on the set it starts there or is nearer to the face. -/
  beside : ∀ u ∈ Icc (0 : ℝ) l, ∀ p ∈ K, frontView (z u) = frontView p →
    (u = 0 ∧ p = z 0) ∨ ∀ p' ∈ K, (legCoord j (z u)).2.2 < (legCoord j p').2.2

section Shape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {F F' : BordismB.ClosedOrientedManifold 2} {X : BordismB F F'} {τ : OrderedTriangulation F}
  {τ' : OrderedTriangulation F'} {t : BordismTriangulation X τ τ'}
  (G : CobordismGraph (S := R) (S' := R') W)
  (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)

/-- The ribbon to a face of the system. -/
def legRibbon (a : Fin (orbifoldSystem t).card × Fin 4) : Fin G.diagram.graph.ribbons :=
  ribbonAt.symm (triangleAt a)

/-- The parameter on the ribbon to a face that is `l` away from the base at the coupon of the
tetrahedron of the face. -/
def legParam (a : Fin (orbifoldSystem t).card × Fin 4) (l : ℝ) : ℝ :=
  level (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a) -
    outward (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a) * l

/-- **The graph `G` is shown by the squares `κ` and the framed legs `γ`, `f`** in the charts of
`T`, the crossing of each ribbon being `v a` away from the coupon. -/
structure IsShownBy (couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
    (T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier)
    (κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ)
    (γ f : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ)
    (v : Fin (orbifoldSystem t).card × Fin 4 → ℝ) : Prop where
  /-- The squares are upright. -/
  upright : ∀ a, IsUprightSquare (κ a)
  /-- The squares are the coupons. -/
  coupon : ∀ (h : G.nhd.Nonempty) a, ∀ q ∈ unitSquare,
    G.chart h (G.diagram.plaque (couponAt.symm (orbifoldTet t a)) q) =
      T a (κ a (q.1, if (orbifoldSystem t).positive a then q.2 else 1 - q.2))
  /-- The legs are smooth. -/
  contDiff : ∀ a j, ContDiff ℝ ∞ (γ a j) ∧ ContDiff ℝ ∞ (f a j)
  /-- The legs are traces from the squares to the faces. -/
  isLegTrace : ∀ a j, IsLegTrace (κ a '' unitSquare) j 1 (γ a j) (f a j)
  /-- The legs end as those of the model. -/
  finish : ∀ a j, ∀ᶠ u in 𝓝[≤] (1 : ℝ), γ a j u = leg j u ∧ f a j u = legFraming j u
  /-- The crossings are inside the ribbons, where the two sides meet. -/
  crossing : ∀ a, v a ∈ Ioc (0 : ℝ) 1 ∧ ∀ b, (orbifoldSystem t).mate a = some b → v a + v b = 1
  /-- The crossing of a free face is the free end. -/
  free : ∀ a, (orbifoldSystem t).mate a = none → v a = 1
  /-- A leg is the ribbon from the coupon to the crossing with its directions. -/
  shown : ∀ (h : G.nhd.Nonempty) (a : Fin (orbifoldSystem t).card) (j : Fin 4), ∃ θ : ℝ → ℝ,
    ContinuousOn θ (Icc 0 1) ∧ StrictMonoOn θ (Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = v (a, j) ∧
    ∀ u ∈ Ico (0 : ℝ) 1,
      pointRays (G.chart h) (G.diagram.strand (legRibbon G ribbonAt (a, j))
            (legParam G ribbonAt (a, j) (θ u)))
          (outward (G.diagram.graph.dir (legRibbon G ribbonAt (a, j))) •
            deriv (G.diagram.strand (legRibbon G ribbonAt (a, j)))
              (legParam G ribbonAt (a, j) (θ u)))
          (G.diagram.framing (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) (θ u)))
          () =
        pointRays (T a) (γ a j u)
          (outward ((orbifoldSystem t).positive a == isUpper j) • deriv (γ a j) u) (f a j u) ()

end Shape

/-- The linear part of the coordinates along a leg. -/
theorem fderiv_legCoord (j : Fin 4) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (legCoord j) p = ((legVector j).symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) := by
  have e : legCoord j = fun x => (legVector j).symm (x - legPoint j 0) := funext fun x => by
    conv_rhs => rw [← legPoint_legCoord j x, legPoint_eq_legVector]
    simp
  rw [e]
  exact (((legVector j).symm.hasFDerivAt).comp p ((hasFDerivAt_id p).sub_const _)).fderiv

/-- The framing of the model at the end of a leg is that at the face. -/
theorem fderiv_legCoord_legFraming (j : Fin 4) :
    fderiv ℝ (legCoord j) (leg j 1) (legFraming j 1) = faceFraming j := by
  have hb : blend (height j 1) = 1 := blend_eq_one (by rw [abs_height zero_le_one]; norm_num)
  have h := fderiv_legPoint_faceFraming j 0
  rw [legPoint_eq_legVector, zero_add, add_sub_cancel_left] at h
  rw [fderiv_legCoord, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_eq,
    legFraming, hb, h]
  simp

/-- Signed determinants of one sign mean independence along the segment of framings. -/
theorem linearIndependent_of_det3_neg {ε : ℝ} {d s a b : ℝ × ℝ × ℝ} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (ha : ε * det3 d s a < 0) (hb : ε * det3 d s b < 0) :
    LinearIndependent ℝ ![d, (1 - r) • a + r • b] := by
  have key : ε * det3 d s ((1 - r) • a + r • b) < 0 := by
    have e : det3 d s ((1 - r) • a + r • b) = (1 - r) * det3 d s a + r * det3 d s b := by
      simp [det3]
      ring
    rw [e]
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]
      simpa using ha
    · nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (neg_nonneg.2 ha.le), mul_pos h (neg_pos.2 hb)]
  have hd : d ≠ 0 := fun e => by simp [e, det3] at key
  rw [LinearIndependent.pair_iff' hd]
  intro c hc
  rw [← hc] at key
  have : det3 d s (c • d) = 0 := by simp [det3]; ring
  simp [this] at key

/-- **A smooth trace from a square with the leg of the model at its end is a leg of a piece**
when it starts straight in the prism. -/
theorem isPieceLeg_of_trace {β : ℝ × ℝ → ℝ × ℝ × ℝ} {j : Fin 4} {γ f : ℝ → ℝ × ℝ × ℝ}
    (hinj : InjOn β unitSquare) (hγ : ContDiff ℝ ∞ γ) (hf : ContDiff ℝ ∞ f)
    (h : IsLegTrace (β '' unitSquare) j 1 γ f) (hport : γ 0 = β (portPoint j))
    (hstart : ∀ᶠ u in 𝓝[≥] (0 : ℝ), γ u = prism β (portLine j u) ∧ f u = front 0)
    (hend : ∀ᶠ u in 𝓝[≤] (1 : ℝ), γ u = leg j u ∧ f u = legFraming j u) :
    IsPieceLeg β j γ f := by
  have hc : ContDiff ℝ ∞ fun v => legCoord j (γ v) := (contDiff_legCoord j).comp hγ
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, derivWithin (fun v => legCoord j (γ v)) (Icc 0 1) u =
      deriv (fun v => legCoord j (γ v)) u := fun u hu =>
    (hc.differentiable (by simp) u).derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
  have happ : ∀ u ∈ Icc (0 : ℝ) 1, deriv (fun v => legCoord j (γ v)) u =
      derivWithin (fun v => legCoord j (γ v)) (Icc 0 1) u ∧
      (deriv (fun v => legCoord j (γ v)) u).2.2 < 0 :=
    fun u hu => ⟨(hderiv u hu).symm, hderiv u hu ▸ h.approach u hu⟩
  have hfr1 : f 1 = legFraming j 1 := (hend.self_of_nhdsWithin self_mem_Iic).2
  refine ⟨hγ, hf, hstart, hend, h.mem, h.quarter, fun u hu => ?_, fun u hu q hq e => ?_,
    fun u hu r hr => ?_, ?_⟩
  · have hd : HasDerivAt (fun v => (legCoord j (γ v)).2.2)
        (deriv (fun v => legCoord j (γ v)) u).2.2 u :=
      (hc.differentiable (by simp) u).hasDerivAt.snd.snd
    rw [hd.deriv]
    exact (happ u hu).2
  · rcases h.beside u hu _ (mem_image_of_mem β hq) e with ⟨h0, hp⟩ | hlt
    · exact Or.inl ⟨h0, hinj hq (portPoint_mem j) (hp.trans hport)⟩
    · exact Or.inr fun q' hq' => hlt _ (mem_image_of_mem β hq')
  · have hb : outward (isUpper j) * det3 (deriv (fun v => legCoord j (γ v)) u) (sheet j)
        (faceFraming j) < 0 := det3_sheet_faceFraming j (happ u hu).2
    refine linearIndependent_of_det3_neg hr ?_ hb
    rcases lt_or_eq_of_le hu.2 with h1 | rfl
    · rw [(happ u hu).1]
      exact h.framed u ⟨hu.1, h1⟩
    · rw [hfr1, (hend.self_of_nhdsWithin self_mem_Iic).1, fderiv_legCoord_legFraming]
      exact hb
  · rw [(happ 0 (left_mem_Icc.2 zero_le_one)).1]
    exact h.frontUp

end FieldTheoryResults.Orbifold.Rigidity

end
