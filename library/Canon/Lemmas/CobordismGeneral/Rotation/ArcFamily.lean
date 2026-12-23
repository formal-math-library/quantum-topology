import Canon.Bordism.Higher.FramedAction
import Canon.CobordismGeneral.Rotation
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Tangle.Higher.Colimit.Family
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Families of thickened arcs with turning frames

A smooth family of embedded open arcs in `ℝ^r × ℝ`, the last coordinate being the first box
coordinate, gives after multiplication with the box in the other coordinates a family of framed
bordisms: the velocity of the arc and the coordinates across it are turned by an angle given along
the arc in the plane of the first two coordinates.

## Main definitions

* `CobordismGeneral.Rotation.ArcFamily I r`: the arcs, with their conditions over intervals `I`.
* `CobordismGeneral.Rotation.ArcFamily.graph`: the graph of the framed bordisms it gives.
* `CobordismGeneral.Rotation.ArcFamily.tuple`: disjoint families as tuples of bordisms.
-/

open CategoryTheory Bundle HigherBord

open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Rotation

variable {n r l m : ℕ} {k : Fin (n + 2) → ℕ}

/-- A smooth family of open arcs in `ℝ^r × ℝ` over the intervals `I`, with angles along them. -/
structure ArcFamily (I : ∀ i, IntSimplex (k i) l) (r : ℕ) where
  /-- The parameters of the arcs. -/
  window : Set ℝ
  /-- The position in `ℝ^r` of a parameter at a point of the extended simplex. -/
  pos : ℝ × (Fin (l + 1) → ℝ) → Fin r → ℝ
  /-- The first box coordinate of a parameter. -/
  height : ℝ × (Fin (l + 1) → ℝ) → ℝ
  /-- The angle by which the frame is turned. -/
  angle : C(ℝ × ExtSimplex l, ℝ)
  isOpen_window : IsOpen window
  contDiff_pos : ContDiff ℝ ∞ pos
  contDiff_height : ContDiff ℝ ∞ height
  bounded_pos : ∃ C : ℝ, ∀ a ∈ window, ∀ s : ExtSimplex l,
    (∃ t, t 0 = height (a, s.1) ∧ (t, s) ∈ boxFamily I) → ∀ i, |pos (a, s.1) i| ≤ C
  bounded_parameter : ∀ R : ℝ, ∃ C : ℝ, ∀ a ∈ window, ∀ s : ExtSimplex l, ‖s.1‖ ≤ R →
    (∃ t, t 0 = height (a, s.1) ∧ (t, s) ∈ boxFamily I) → |a| ≤ C
  mem_window : ∀ a ∈ closure window, ∀ s : ExtSimplex l,
    (∃ t, t 0 = height (a, s.1) ∧ (t, s) ∈ boxFamily I) → a ∈ window
  injOn : ∀ a ∈ window, ∀ b ∈ window, ∀ s : ExtSimplex l,
    pos (a, s.1) = pos (b, s.1) → height (a, s.1) = height (b, s.1) → a = b
  immersion : ∀ a ∈ window, ∀ s : ExtSimplex l,
    (deriv (fun b => pos (b, s.1)) a, deriv (fun b => height (b, s.1)) a) ≠ 0
  cut : ∀ j, ∀ a ∈ window, ∀ s : ExtSimplex l, (I 0).a j s ≤ height (a, s.1) →
    height (a, s.1) ≤ (I 0).b j s → deriv (fun b => height (b, s.1)) a ≠ 0

namespace ArcFamily

variable {I : ∀ i, IntSimplex (k i) l}

/-- The graph: over the parameter `a` a tangent vector is the multiple `τ` of the velocity plus
a vector `w` across the arc, and its value is `τ` and `w` turned by the angle. -/
def graph (A : ArcFamily I r) : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 2)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) l) :=
  {z | ∃ a ∈ A.window, ∃ (t w : Fin (n + 2) → ℝ) (s : ExtSimplex l) (τ : ℝ),
    (t, s) ∈ boxFamily I ∧ t 0 = A.height (a, s.1) ∧
      w 0 = τ * deriv (fun b => A.height (b, s.1)) a ∧
      z = (((extendZero r (A.pos (a, s.1)), t, s),
          (extendZero r (τ • deriv (fun b => A.pos (b, s.1)) a), w)),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 2))) PUnit.unit
          (orthogonalLinearEquiv (planeRotation n (A.angle (a, s)))
            (WithLp.toLp 2 (Function.update w 0 τ))))}

/-- Families of arcs are disjoint when no two of their points coincide. -/
def AreDisjoint (A : Fin m → ArcFamily I r) : Prop :=
  Pairwise fun i j => ∀ a ∈ (A i).window, ∀ b ∈ (A j).window, ∀ s : ExtSimplex l,
    (∃ t, t 0 = (A i).height (a, s.1) ∧ (t, s) ∈ boxFamily I) →
      (A i).height (a, s.1) = (A j).height (b, s.1) → (A i).pos (a, s.1) ≠ (A j).pos (b, s.1)

/-! ### The manifold under a family of arcs -/

/-- The velocity of an arc in `ℝ^r`. -/
def posSlope (A : ArcFamily I r) (z : ℝ × (Fin (l + 1) → ℝ)) : Fin r → ℝ :=
  deriv (fun b => A.pos (b, z.2)) z.1

/-- The velocity of an arc in the first box coordinate. -/
def heightSlope (A : ArcFamily I r) (z : ℝ × (Fin (l + 1) → ℝ)) : ℝ :=
  deriv (fun b => A.height (b, z.2)) z.1

/-- The velocity in `ℝ^r` is a partial derivative. -/
theorem posSlope_eq (A : ArcFamily I r) (z : ℝ × (Fin (l + 1) → ℝ)) :
    A.posSlope z = fderiv ℝ A.pos z (1, 0) :=
  ((A.contDiff_pos.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

/-- The velocity in the first box coordinate is a partial derivative. -/
theorem heightSlope_eq (A : ArcFamily I r) (z : ℝ × (Fin (l + 1) → ℝ)) :
    A.heightSlope z = fderiv ℝ A.height z (1, 0) :=
  ((A.contDiff_height.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

/-- The velocity depends continuously on the parameter and the simplex coordinates. -/
theorem continuous_slopes (A : ArcFamily I r) :
    Continuous A.posSlope ∧ Continuous A.heightSlope := by
  constructor
  · exact ((A.contDiff_pos.continuous_fderiv (by simp)).clm_apply continuous_const).congr
      fun z => (A.posSlope_eq z).symm
  · exact ((A.contDiff_height.continuous_fderiv (by simp)).clm_apply continuous_const).congr
      fun z => (A.heightSlope_eq z).symm

/-- The parameter and the simplex coordinates of a point of the source of an arc family. -/
def sourceCoords (n l : ℕ) :
    ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] ℝ × (Fin (l + 1) → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) _).comp (ContinuousLinearMap.snd ℝ ℝ _))

/-- The parametrisation of the thickened arcs. -/
def param (A : ArcFamily I r) (z : ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    Ambient r (n + 2) l :=
  (A.pos (z.1, z.2.2), Fin.cons (A.height (z.1, z.2.2)) z.2.1, z.2.2)

/-- The parametrisation is smooth. -/
theorem contDiff_param (A : ArcFamily I r) : ContDiff ℝ ∞ A.param := by
  refine (A.contDiff_pos.comp (sourceCoords n l).contDiff).prodMk
    (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_snd.snd)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact A.contDiff_height.comp (sourceCoords n l).contDiff
  · simp only [Fin.cons_succ]
    fun_prop

/-- The derivative of the parametrisation. -/
theorem fderiv_param (A : ArcFamily I r)
    (z e : ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    fderiv ℝ A.param z e =
      (fderiv ℝ A.pos (z.1, z.2.2) (e.1, e.2.2),
        Fin.cons (fderiv ℝ A.height (z.1, z.2.2) (e.1, e.2.2)) e.2.1, e.2.2) := by
  let D : ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] Ambient r (n + 2) l :=
    ((fderiv ℝ A.pos (z.1, z.2.2)).comp (sourceCoords n l)).prod
      ((ContinuousLinearMap.pi (Fin.cons
          ((fderiv ℝ A.height (z.1, z.2.2)).comp (sourceCoords n l))
          fun j => (ContinuousLinearMap.proj j).comp
            ((ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) _).comp
              (ContinuousLinearMap.snd ℝ ℝ _)))).prod
        ((ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) _).comp (ContinuousLinearMap.snd ℝ ℝ _)))
  have hD : HasFDerivAt A.param D z := by
    refine ((A.contDiff_pos.differentiable (by simp) _).hasFDerivAt.comp z
      (sourceCoords n l).hasFDerivAt).prodMk (HasFDerivAt.prodMk (hasFDerivAt_pi'.2 fun i => ?_)
        hasFDerivAt_snd.snd)
    rw [ContinuousLinearMap.proj_pi]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact (A.contDiff_height.differentiable (by simp) _).hasFDerivAt.comp z
        (sourceCoords n l).hasFDerivAt
    · simp only [Fin.cons_succ]
      let P : ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj j).comp
          ((ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (Fin (l + 1) → ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))))
      exact P.hasFDerivAt
  rw [hD.fderiv]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- A derivative along a pair splits into the velocity and the derivative along the simplex. -/
theorem fderiv_pos_pair (A : ArcFamily I r) (z : ℝ × (Fin (l + 1) → ℝ)) (α : ℝ) :
    fderiv ℝ A.pos z (α, 0) = α • A.posSlope z := by
  rw [posSlope_eq, ← map_smul, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]

/-- The derivative of the height along a parameter vector. -/
theorem fderiv_height_pair (A : ArcFamily I r) (z : ℝ × (Fin (l + 1) → ℝ)) (α : ℝ) :
    fderiv ℝ A.height z (α, 0) = α * A.heightSlope z := by
  rw [heightSlope_eq, ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]

/-- The velocity does not vanish on the window. -/
theorem slope_sq_pos (A : ArcFamily I r) {a : ℝ} (ha : a ∈ A.window) (s : ExtSimplex l) :
    0 < ∑ i, A.posSlope (a, s.1) i ^ 2 + A.heightSlope (a, s.1) ^ 2 := by
  have hp : (0 : ℝ) ≤ ∑ i, A.posSlope (a, s.1) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine lt_of_le_of_ne (add_nonneg hp (sq_nonneg _)) fun h0 => A.immersion a ha s ?_
  have h1 : ∑ i, A.posSlope (a, s.1) i ^ 2 = 0 := by
    linarith [sq_nonneg (A.heightSlope (a, s.1))]
  have h2 : A.heightSlope (a, s.1) = 0 := sq_eq_zero_iff.1 (by linarith)
  refine Prod.ext (funext fun i => ?_) h2
  exact sq_eq_zero_iff.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1 i (Finset.mem_univ i))

/-- The manifold under a family of arcs. -/
def arcSet (A : ArcFamily I r) : Set (HigherBord.Total r (n + 2) l) :=
  {x | (∃ a ∈ A.window, A.pos (a, x.2.2.1) = x.1 ∧ A.height (a, x.2.2.1) = x.2.1 0) ∧
    x.2 ∈ boxFamily I}

/-- The parameter of a point of the manifold. -/
def parameter (A : ArcFamily I r) (x : A.arcSet) : ℝ :=
  x.2.1.choose

/-- The parameter lies in the window and gives the point. -/
theorem parameter_spec (A : ArcFamily I r) (x : A.arcSet) :
    A.parameter x ∈ A.window ∧ A.pos (A.parameter x, x.1.2.2.1) = x.1.1 ∧
      A.height (A.parameter x, x.1.2.2.1) = x.1.2.1 0 :=
  x.2.1.choose_spec

/-- The parameter is unique. -/
theorem eq_parameter (A : ArcFamily I r) (x : A.arcSet) {a : ℝ} (ha : a ∈ A.window)
    (hp : A.pos (a, x.1.2.2.1) = x.1.1) (hh : A.height (a, x.1.2.2.1) = x.1.2.1 0) :
    a = A.parameter x :=
  A.injOn a ha _ (A.parameter_spec x).1 x.1.2.2 (hp.trans (A.parameter_spec x).2.1.symm)
    (hh.trans (A.parameter_spec x).2.2.symm)

/-- The manifold is compact over compact parts of the boxes. -/
theorem isCompact_arcSet_inter (A : ArcFamily I r) {K : Set ((Fin (n + 2) → ℝ) × ExtSimplex l)}
    (hK : K ⊆ boxFamily I) (hKc : IsCompact K) : IsCompact (A.arcSet ∩ Prod.snd ⁻¹' K) := by
  obtain ⟨R, hR⟩ := (hKc.image (continuous_subtype_val.comp continuous_snd)).isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := A.bounded_parameter R
  let Z : Set (ℝ × (Fin (n + 2) → ℝ) × ExtSimplex l) :=
    ((Metric.closedBall 0 C ∩ closure A.window) ×ˢ K) ∩
      {z | A.height (z.1, z.2.2.1) = z.2.1 0}
  have hsc : Continuous fun z : ℝ × (Fin (n + 2) → ℝ) × ExtSimplex l => (z.1, z.2.2.1) :=
    continuous_fst.prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hZ : IsCompact Z :=
    (((isCompact_closedBall 0 C).inter_right isClosed_closure).prod hKc).inter_right
      (isClosed_eq (A.contDiff_height.continuous.comp hsc)
        ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)))
  have him : A.arcSet ∩ Prod.snd ⁻¹' K =
      (fun z : ℝ × (Fin (n + 2) → ℝ) × ExtSimplex l =>
        ((A.pos (z.1, z.2.2.1), z.2) : HigherBord.Total r (n + 2) l)) '' Z := by
    ext x
    constructor
    · rintro ⟨⟨⟨a, ha, hp, hh⟩, hbox⟩, hxK⟩
      have ha' : |a| ≤ C := hC a ha x.2.2 (hR _ ⟨x.2, hxK, rfl⟩) ⟨x.2.1, hh.symm, hbox⟩
      exact ⟨(a, x.2), ⟨⟨⟨by simpa using ha', subset_closure ha⟩, hxK⟩, hh⟩, Prod.ext hp rfl⟩
    · rintro ⟨z, ⟨⟨⟨-, ha⟩, hzK⟩, hh⟩, rfl⟩
      exact ⟨⟨⟨z.1, A.mem_window z.1 ha z.2.2 ⟨z.2.1, hh.symm, hK hzK⟩, rfl, hh⟩, hK hzK⟩, hzK⟩
  rw [him]
  exact hZ.image ((A.contDiff_pos.continuous.comp hsc).prodMk continuous_snd)

/-- The manifold is closed over the boxes. -/
theorem mem_arcSet_of_mem_closure (A : ArcFamily I r) {x : HigherBord.Total r (n + 2) l}
    (hx : x ∈ closure A.arcSet) (hbox : x.2 ∈ boxFamily I) : x ∈ A.arcSet := by
  have hcl : IsClosed {v : Fin (l + 1) → ℝ | ∑ i, v i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have : LocallyCompactSpace (ExtSimplex l) := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨K, hK, hKI, hKc⟩ := local_compact_nhds ((isOpen_boxes I).mem_nhds hbox)
  have hnhds : Prod.snd ⁻¹' K ∈ nhds x := continuous_snd.continuousAt.preimage_mem_nhds hK
  have hx' : x ∈ closure (A.arcSet ∩ Prod.snd ⁻¹' K) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro U hU
    obtain ⟨y, ⟨hyU, hyK⟩, hyA⟩ := hx _ (Filter.inter_mem hU hnhds)
    exact ⟨y, hyU, hyA, hyK⟩
  exact ((A.isCompact_arcSet_inter hKI hKc).isClosed.closure_subset hx').1

/-- The manifold is bounded in `ℝ^r`. -/
theorem isBounded_fst_arcSet (A : ArcFamily I r) :
    Bornology.IsBounded (Prod.fst '' A.arcSet) := by
  obtain ⟨C, hC⟩ := A.bounded_pos
  refine (Metric.isBounded_closedBall (x := (0 : Fin r → ℝ)) (r := max C 0)).subset ?_
  rintro v ⟨x, ⟨⟨a, ha, hp, hh⟩, hbox⟩, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  rw [Real.norm_eq_abs, ← hp]
  exact (hC a ha x.2.2 ⟨x.2.1, hh.symm, hbox⟩ i).trans (le_max_left _ _)

/-- The source of the parametrisation: parameters in the window over the extended simplex. -/
def source (A : ArcFamily I r) : Set (ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :=
  {z | z.1 ∈ A.window ∧ ∑ i, z.2.2 i = 1}

/-- The parametrisation, near the source of a point, lands in the manifold. -/
theorem eventually_param_mem (A : ArcFamily I r) (x : A.arcSet) :
    ∀ᶠ z in nhds (A.parameter x, Fin.tail x.1.2.1, x.1.2.2.1),
      z ∈ A.source → A.param z ∈ Total.toAmbient '' A.arcSet := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box r I
  have h0 : A.param (A.parameter x, Fin.tail x.1.2.1, x.1.2.2.1) = x.1.toAmbient := by
    refine Prod.ext (A.parameter_spec x).2.1 (Prod.ext ?_ rfl)
    show Fin.cons (A.height (A.parameter x, x.1.2.2.1)) (Fin.tail x.1.2.1) = x.1.2.1
    rw [(A.parameter_spec x).2.2, Fin.cons_self_tail]
  filter_upwards [A.contDiff_param.continuous.continuousAt.preimage_mem_nhds
      (hW.mem_nhds (h0 ▸ (hWI x.1).2 x.2.2))] with z hzW hz
  obtain ⟨hza, hz⟩ := hz
  let y : HigherBord.Total r (n + 2) l :=
    (A.pos (z.1, z.2.2), Fin.cons (A.height (z.1, z.2.2)) z.2.1, ⟨z.2.2, hz⟩)
  exact ⟨y, ⟨⟨z.1, hza, rfl, rfl⟩, (hWI y).1 hzW⟩, rfl⟩

/-- Points of the manifold near a point have sources near its source. -/
theorem eventually_mem_param_image (A : ArcFamily I r) (x : A.arcSet)
    (W : Set (ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
    (hW : W ∈ nhds (A.parameter x, Fin.tail x.1.2.1, x.1.2.2.1)) :
    ∀ᶠ y in nhds x.1.toAmbient, y ∈ Total.toAmbient '' A.arcSet →
      y ∈ A.param '' (A.source ∩ W) := by
  obtain ⟨C, hC⟩ := A.bounded_parameter (‖x.1.2.2.1‖ + 1)
  let Q : Set (ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :=
    (Metric.closedBall 0 C ∩ closure A.window) ×ˢ
      (Metric.closedBall (Fin.tail x.1.2.1) 1 ×ˢ
        (Metric.closedBall x.1.2.2.1 1 ∩ {v | ∑ i, v i = 1})) ∩ (interior W)ᶜ
  have hQ : IsCompact Q :=
    (((isCompact_closedBall 0 C).inter_right isClosed_closure).prod
      ((isCompact_closedBall _ 1).prod ((isCompact_closedBall _ 1).inter_right
        (isClosed_eq (by fun_prop) continuous_const)))).inter_right isOpen_interior.isClosed_compl
  have hnot : x.1.toAmbient ∉ A.param '' Q := by
    rintro ⟨z, ⟨⟨⟨-, hzc⟩, -, -, -⟩, hzW⟩, hzx⟩
    have hs : z.2.2 = x.1.2.2.1 := congrArg (fun e => e.2.2) hzx
    have hp : A.pos (z.1, z.2.2) = x.1.1 := congrArg Prod.fst hzx
    have ht : Fin.cons (A.height (z.1, z.2.2)) z.2.1 = x.1.2.1 := congrArg (fun e => e.2.1) hzx
    rw [hs] at hp ht
    have hh : A.height (z.1, x.1.2.2.1) = x.1.2.1 0 := by rw [← ht, Fin.cons_zero]
    have ha := A.eq_parameter x
      (A.mem_window z.1 hzc x.1.2.2 ⟨x.1.2.1, hh.symm, x.2.2⟩) hp hh
    refine hzW ?_
    have ht' : z.2.1 = Fin.tail x.1.2.1 := by rw [← ht, Fin.tail_cons]
    have : z = (A.parameter x, Fin.tail x.1.2.1, x.1.2.2.1) := Prod.ext ha (Prod.ext ht' hs)
    exact this ▸ mem_interior_iff_mem_nhds.2 hW
  have htail : Continuous fun y : Ambient r (n + 2) l => Fin.tail y.2.1 :=
    continuous_pi fun i => (continuous_apply i.succ).comp (continuous_fst.comp continuous_snd)
  filter_upwards [(hQ.image A.contDiff_param.continuous).isClosed.isOpen_compl.mem_nhds hnot,
    htail.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ one_pos),
    (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ one_pos)] with y hyQ hyt hys
  rintro ⟨w, hw, rfl⟩
  let a := A.parameter ⟨w, hw⟩
  obtain ⟨ha, hap, hah⟩ := A.parameter_spec ⟨w, hw⟩
  have haC : |a| ≤ C := by
    refine hC a ha w.2.2 ?_ ⟨w.2.1, hah.symm, hw.2⟩
    have h1 : ‖w.2.2.1 - x.1.2.2.1‖ ≤ 1 := mem_closedBall_iff_norm.1 hys
    linarith [norm_le_norm_add_norm_sub' w.2.2.1 x.1.2.2.1]
  have he : A.param (a, Fin.tail w.2.1, w.2.2.1) = w.toAmbient := by
    refine Prod.ext hap (Prod.ext ?_ rfl)
    show Fin.cons (A.height (a, w.2.2.1)) (Fin.tail w.2.1) = w.2.1
    rw [hah, Fin.cons_self_tail]
  refine ⟨_, ⟨⟨ha, w.2.2.2⟩, ?_⟩, he⟩
  by_contra hnW
  have hyt' : Fin.tail w.2.1 ∈ Metric.closedBall (Fin.tail x.1.2.1) 1 := hyt
  have hys' : w.2.2.1 ∈ Metric.closedBall x.1.2.2.1 1 := hys
  exact hyQ ⟨(a, Fin.tail w.2.1, w.2.2.1),
    ⟨⟨⟨by simpa using haC, subset_closure ha⟩, hyt', hys', w.2.2.2⟩,
    fun h => hnW (interior_subset h)⟩, he⟩

/-- The parameter is continuous. -/
theorem continuous_parameter (A : ArcFamily I r) : Continuous A.parameter := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  intro U hU
  rw [Filter.mem_map]
  have h := A.eventually_mem_param_image x (Prod.fst ⁻¹' U)
    (continuous_fst.continuousAt.preimage_mem_nhds hU)
  filter_upwards [(Total.continuous_toAmbient.comp continuous_subtype_val).continuousAt.eventually
    h] with y hy
  obtain ⟨z, ⟨⟨hza, -⟩, hzU⟩, hz⟩ := hy ⟨y.1, y.2, rfl⟩
  have hs : z.2.2 = y.1.2.2.1 := congrArg (fun e => e.2.2) hz
  have hp : A.pos (z.1, z.2.2) = y.1.1 := congrArg Prod.fst hz
  have hh : A.height (z.1, z.2.2) = y.1.2.1 0 := by
    have := congrArg (fun e : Ambient r (n + 2) l => e.2.1 0) hz
    simpa [param, Total.toAmbient] using this
  rw [hs] at hp hh
  rw [Set.mem_preimage, ← A.eq_parameter y hza hp hh]
  exact hzU

/-- The sum of the simplex coordinates minus one, as the equation of the source. -/
def sourceEquation (z : ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) (_ : Fin 1) : ℝ :=
  ∑ i, z.2.2 i - 1

/-- The derivative of the equation of the source. -/
theorem fderiv_sourceEquation (z e : ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    fderiv ℝ (sourceEquation (n := n) (l := l)) z e = fun _ => ∑ i, e.2.2 i := by
  let S : ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ =>
      (∑ i : Fin (l + 1), (ContinuousLinearMap.proj i : (Fin (l + 1) → ℝ) →L[ℝ] ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) (Fin (l + 1) → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))))
  have hS : ∀ v, S v = fun _ => ∑ i, v.2.2 i := fun v => by
    funext j
    simp [S]
  have he : sourceEquation (n := n) (l := l) = fun v => S v - fun _ => (1 : ℝ) := by
    funext v j
    simp [sourceEquation, hS]
  rw [he, (S.hasFDerivAt.sub_const _).fderiv, hS]

/-- The equation of the source is a local equation at its points. -/
theorem isLocalEquation_source (A : ArcFamily I r)
    {z : ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)} (hz : z ∈ A.source) :
    IsLocalEquation A.source z sourceEquation := by
  refine ⟨?_, fun y => ⟨(0, 0, Pi.single 0 (y 0)), ?_⟩, {w | w.1 ∈ A.window},
    A.isOpen_window.preimage continuous_fst, hz.1, ?_⟩
  · unfold sourceEquation
    fun_prop
  · rw [fderiv_sourceEquation]
    funext j
    simp [Fin.fin_one_eq_zero j]
  · ext w
    constructor
    · rintro ⟨⟨-, h⟩, hw⟩
      exact ⟨funext fun _ => sub_eq_zero.2 h, hw⟩
    · rintro ⟨h, hw⟩
      exact ⟨⟨hw, sub_eq_zero.1 (congrFun h 0)⟩, hw⟩

/-- The source of a point lies in the source and goes to the point. -/
theorem param_parameter (A : ArcFamily I r) (x : A.arcSet) :
    ((A.parameter x, Fin.tail x.1.2.1, x.1.2.2.1) :
        ℝ × (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) ∈ A.source ∧
      A.param (A.parameter x, Fin.tail x.1.2.1, x.1.2.2.1) = x.1.toAmbient := by
  refine ⟨⟨(A.parameter_spec x).1, x.1.2.2.2⟩,
    Prod.ext (A.parameter_spec x).2.1 (Prod.ext ?_ rfl)⟩
  show Fin.cons (A.height (A.parameter x, x.1.2.2.1)) (Fin.tail x.1.2.1) = x.1.2.1
  rw [(A.parameter_spec x).2.2, Fin.cons_self_tail]

/-- At the source of a point the derivative of the parametrisation is injective. -/
theorem injective_fderiv_param (A : ArcFamily I r) (x : A.arcSet) :
    Function.Injective
      (fderiv ℝ A.param (A.parameter x, Fin.tail x.1.2.1, x.1.2.2.1)) := by
  refine (injective_iff_map_eq_zero _).2 fun e he => ?_
  rw [A.fderiv_param] at he
  have h2 : e.2.2 = 0 := congrArg (fun v : Ambient r (n + 2) l => v.2.2) he
  have h1 : e.2.1 = 0 := funext fun j => by
    simpa using congrArg (fun v : Ambient r (n + 2) l => v.2.1 j.succ) he
  have hp : e.1 • A.posSlope (A.parameter x, x.1.2.2.1) = 0 := by
    rw [← A.fderiv_pos_pair]
    simpa [h2] using congrArg Prod.fst he
  have hh : e.1 * A.heightSlope (A.parameter x, x.1.2.2.1) = 0 := by
    rw [← A.fderiv_height_pair]
    simpa [h2] using congrArg (fun v : Ambient r (n + 2) l => v.2.1 0) he
  by_cases h0 : e.1 = 0
  · exact Prod.ext h0 (Prod.ext h1 h2)
  · have := A.slope_sq_pos (A.parameter_spec x).1 x.1.2.2
    rw [(smul_eq_zero.1 hp).resolve_left h0, (mul_eq_zero.1 hh).resolve_left h0] at this
    simp at this

/-- A projection is submersive on the manifold when its pullback is on the source. -/
theorem isSubmersiveOnAt_arcSet (A : ArcFamily I r) (x : A.arcSet) {V : Type*} [AddCommGroup V]
    [Module ℝ V] (p : Ambient r (n + 2) l →ₗ[ℝ] V) (T : Submodule ℝ V)
    (hmaps : ∀ e, ∑ i, e.2.2 i = 0 →
      p (fderiv ℝ A.param (A.parameter x, Fin.tail x.1.2.1, x.1.2.2.1) e) ∈ T)
    (hsurj : ∀ w ∈ T, ∃ e, ∑ i, e.2.2 i = 0 ∧
      p (fderiv ℝ A.param (A.parameter x, Fin.tail x.1.2.1, x.1.2.2.1) e) = w) :
    IsSubmersiveOnAt (n + 2 + l) (Total.toAmbient '' A.arcSet) p T x.1.toAmbient := by
  obtain ⟨hz, hx⟩ := A.param_parameter x
  have hsrc : IsSubmersiveOnAt (n + 2 + l) A.source
      (p.comp (fderiv ℝ A.param
        (A.parameter x, Fin.tail x.1.2.1, x.1.2.2.1)).toLinearMap) T
      (A.parameter x, Fin.tail x.1.2.1, x.1.2.2.1) := by
    refine ⟨hz, 1, sourceEquation, ?_, A.isLocalEquation_source hz, fun e he => ?_, fun w hw => ?_⟩
    · simp [Module.finrank_prod]
      ring
    · rw [fderiv_sourceEquation] at he
      exact hmaps e (congrFun he 0)
    · obtain ⟨e, he, hew⟩ := hsurj w hw
      exact ⟨e, by rw [fderiv_sourceEquation, he]; rfl, hew⟩
  rw [← hx]
  exact hsrc.image A.contDiff_param (A.injective_fderiv_param x) (A.eventually_param_mem x)
    (fun W hW => hx ▸ A.eventually_mem_param_image x W hW) fun e => rfl

/-- The bordisms under a family of arcs. -/
def toPBordSimplex (A : ArcFamily I r) : PBordSimplex r (n + 2) (n + 2) k l where
  I := I
  M := A.arcSet
  subset_box _ hx := hx.2
  isBounded := A.isBounded_fst_arcSet
  isClosed _ hx hbox := A.mem_arcSet_of_mem_closure hx hbox
  proper _ hK hKc := A.isCompact_arcSet_inter hK hKc
  submersion x hx := by
    refine A.isSubmersiveOnAt_arcSet ⟨x, hx⟩ _ _ (fun e he => ?_) fun w hw =>
      ⟨(0, 0, w), (mem_simplexDirection w).1 hw, ?_⟩
    · rw [A.fderiv_param]
      exact (mem_simplexDirection _).2 he
    · rw [A.fderiv_param]
      rfl
  cut_submersive i j x hx h1 h2 := by
    refine A.isSubmersiveOnAt_arcSet ⟨x, hx⟩ _ _ (fun e he => ?_) fun w hw => ?_
    · rw [A.fderiv_param]
      exact ⟨trivial, (mem_simplexDirection _).2 he⟩
    · let t : Fin (n + 2) → ℝ := fun m => if hm : i ≤ m then w.1 ⟨m, hm⟩ else 0
      let z := (A.parameter ⟨x, hx⟩, x.2.2.1)
      have hα : ∃ α : ℝ, i = 0 → fderiv ℝ A.height z (α, w.2) = t 0 := by
        rcases eq_or_ne i 0 with rfl | hi
        · have hh := (A.parameter_spec ⟨x, hx⟩).2.2
          have hne : A.heightSlope z ≠ 0 := A.cut j _ (A.parameter_spec ⟨x, hx⟩).1 x.2.2
            (by rw [hh]; exact h1) (by rw [hh]; exact h2)
          refine ⟨(t 0 - fderiv ℝ A.height z (0, w.2)) / A.heightSlope z, fun _ => ?_⟩
          have hsplit : ((((t 0 - fderiv ℝ A.height z (0, w.2)) / A.heightSlope z : ℝ), w.2) :
              ℝ × (Fin (l + 1) → ℝ)) =
              ((t 0 - fderiv ℝ A.height z (0, w.2)) / A.heightSlope z, 0) + (0, w.2) := by simp
          rw [hsplit, map_add, A.fderiv_height_pair, div_mul_cancel₀ _ hne, sub_add_cancel]
        · exact ⟨0, fun h => absurd h hi⟩
      obtain ⟨α, hα⟩ := hα
      refine ⟨(α, Fin.tail t, w.2), (mem_simplexDirection _).1 hw.2, ?_⟩
      rw [A.fderiv_param]
      refine Prod.ext (funext fun m => ?_) rfl
      show (Fin.cons (fderiv ℝ A.height z (α, w.2)) (Fin.tail t) : Fin (n + 2) → ℝ) m.1 = _
      obtain ⟨m, hm⟩ := m
      revert hm
      refine Fin.cases (fun hm => ?_) (fun q hm => ?_) m
      · rw [Fin.cons_zero, hα (Fin.le_zero_iff.1 hm)]
        exact dif_pos hm
      · rw [Fin.cons_succ]
        exact dif_pos hm

/-- A vertical tangent vector is a multiple of the velocity plus a vector across the arc. -/
theorem mem_verticalSpace (A : ArcFamily I r) (x : A.arcSet)
    (u : (Fin r → ℝ) × (Fin (n + 2) → ℝ)) :
    u ∈ verticalSpace A.arcSet x.1 ↔
      ∃ τ : ℝ, u.1 = τ • A.posSlope (A.parameter x, x.1.2.2.1) ∧
        u.2 0 = τ * A.heightSlope (A.parameter x, x.1.2.2.1) := by
  obtain ⟨hz, hx⟩ := A.param_parameter x
  change (u.1, u.2, (0 : Fin (l + 1) → ℝ)) ∈
    tangentSpace (Total.toAmbient '' A.arcSet) x.1.toAmbient ↔ _
  rw [← hx, tangentSpace_image (A.isLocalEquation_source hz) hz A.contDiff_param
    (A.injective_fderiv_param x) (A.eventually_param_mem x)
    (fun W hW => hx ▸ A.eventually_mem_param_image x W hW), Submodule.mem_map]
  constructor
  · rintro ⟨e, -, he⟩
    rw [ContinuousLinearMap.coe_coe, A.fderiv_param] at he
    have h2 : e.2.2 = 0 := congrArg (fun v : Ambient r (n + 2) l => v.2.2) he
    refine ⟨e.1, ?_, ?_⟩
    · rw [← A.fderiv_pos_pair, ← h2]
      exact (congrArg Prod.fst he).symm
    · rw [← A.fderiv_height_pair, ← h2]
      exact (congrArg (fun v : Ambient r (n + 2) l => v.2.1 0) he).symm
  · rintro ⟨τ, h1, h2⟩
    refine ⟨(τ, Fin.tail u.2, 0), ?_, ?_⟩
    · rw [tangentSpace_eq_ker (A.isLocalEquation_source hz) hz, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, fderiv_sourceEquation]
      simp
      rfl
    · rw [ContinuousLinearMap.coe_coe, A.fderiv_param, A.fderiv_pos_pair, A.fderiv_height_pair,
        ← h1, ← h2, Fin.cons_self_tail]

/-- The multiple of the velocity in a vector, by orthogonal projection. -/
def speedCoeff (A : ArcFamily I r) (x : A.arcSet) :
    ((Fin r → ℝ) × (Fin (n + 2) → ℝ)) →ₗ[ℝ] ℝ where
  toFun u := (∑ i, u.1 i * A.posSlope (A.parameter x, x.1.2.2.1) i +
      u.2 0 * A.heightSlope (A.parameter x, x.1.2.2.1)) /
    (∑ i, A.posSlope (A.parameter x, x.1.2.2.1) i ^ 2 +
      A.heightSlope (A.parameter x, x.1.2.2.1) ^ 2)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, ← Finset.mul_sum, ← mul_add, mul_div_assoc]

/-- On a vertical vector the coefficient is the multiple of the velocity. -/
theorem speedCoeff_eq (A : ArcFamily I r) (x : A.arcSet)
    {u : (Fin r → ℝ) × (Fin (n + 2) → ℝ)} {τ : ℝ}
    (h1 : u.1 = τ • A.posSlope (A.parameter x, x.1.2.2.1))
    (h2 : u.2 0 = τ * A.heightSlope (A.parameter x, x.1.2.2.1)) : A.speedCoeff x u = τ := by
  show _ / _ = τ
  rw [div_eq_iff (A.slope_sq_pos (A.parameter_spec x).1 x.1.2.2).ne', h1, h2, mul_add,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  · ring

/-- The map to `ℝ^(n+2)` of a point: the coefficient of the velocity and the coordinates across
the arc, turned by the angle. -/
def frame (A : ArcFamily I r) (x : A.arcSet) :
    ((Fin r → ℝ) × (Fin (n + 2) → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toFun u := orthogonalLinearEquiv (planeRotation n (A.angle (A.parameter x, x.1.2.2)))
    (WithLp.toLp 2 (Function.update u.2 0 (A.speedCoeff x u)))
  map_add' u v := by
    rw [← map_add, ← WithLp.toLp_add]
    congr 2
    funext i
    rcases eq_or_ne i 0 with rfl | hi <;> simp [*]
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul, ← WithLp.toLp_smul]
    congr 2
    funext i
    rcases eq_or_ne i 0 with rfl | hi <;> simp [*]

/-- The frame is injective on the vertical tangent spaces. -/
theorem frame_injective (A : ArcFamily I r) (x : A.arcSet)
    {u : (Fin r → ℝ) × (Fin (n + 2) → ℝ)} (hu : u ∈ verticalSpace A.arcSet x.1)
    (h0 : A.frame x u = 0) : u = 0 := by
  obtain ⟨τ, h1, h2⟩ := (A.mem_verticalSpace x u).1 hu
  have hw : WithLp.toLp 2 (Function.update u.2 0 (A.speedCoeff x u)) =
      (0 : EuclideanSpace ℝ (Fin (n + 2))) :=
    (orthogonalLinearEquiv
      (planeRotation n (A.angle (A.parameter x, x.1.2.2)))).map_eq_zero_iff.1 h0
  have hc : ∀ i, Function.update u.2 0 τ i = 0 := fun i => by
    rw [← A.speedCoeff_eq x h1 h2]
    exact congrFun (congrArg WithLp.ofLp hw) i
  have hτ : τ = 0 := by simpa using hc 0
  refine Prod.ext (by rw [h1, hτ, zero_smul]; rfl) (funext fun i => ?_)
  rcases eq_or_ne i 0 with rfl | hi
  · rw [h2, hτ, zero_mul]
    rfl
  · simpa [hi] using hc i

/-- The frame is an isomorphism from each vertical tangent space. -/
def frameEquiv (A : ArcFamily I r) (x : A.arcSet) :
    verticalSpace A.arcSet x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  LinearMap.linearEquivOfInjective ((A.frame x).comp (Submodule.subtype _))
    (by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun u hu => Subtype.ext (A.frame_injective x u.2 hu))
    ((A.toPBordSimplex.finrank_verticalSpace x.2).trans finrank_euclideanSpace_fin.symm)

/-- The frame depends continuously on the point and the vector. -/
theorem continuous_frame (A : ArcFamily I r) :
    Continuous fun q : verticalBundle A.arcSet => A.frame ⟨q.1.1, q.2.1⟩ q.1.2 := by
  have ha : Continuous fun q : verticalBundle A.arcSet => A.parameter ⟨q.1.1, q.2.1⟩ :=
    A.continuous_parameter.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  have hs : Continuous fun q : verticalBundle A.arcSet => q.1.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
  have has : Continuous fun q : verticalBundle A.arcSet =>
      (A.parameter ⟨q.1.1, q.2.1⟩, q.1.1.2.2.1) :=
    ha.prodMk (continuous_subtype_val.comp hs)
  have hu1 : Continuous fun q : verticalBundle A.arcSet => q.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hu2 : Continuous fun q : verticalBundle A.arcSet => q.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hP := fun i => (continuous_apply i).comp (A.continuous_slopes.1.comp has)
  have hH := A.continuous_slopes.2.comp has
  have hτ : Continuous fun q : verticalBundle A.arcSet =>
      A.speedCoeff ⟨q.1.1, q.2.1⟩ q.1.2 := by
    refine Continuous.div ?_ ?_ fun q =>
      (A.slope_sq_pos (A.parameter_spec ⟨q.1.1, q.2.1⟩).1 q.1.1.2.2).ne'
    · exact (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hu1).mul (hP i)).add (((continuous_apply 0).comp hu2).mul hH)
    · exact (continuous_finsetSum _ fun i _ => (hP i).pow 2).add (hH.pow 2)
  have hM : Continuous fun q : verticalBundle A.arcSet =>
      (planeRotation n (A.angle (A.parameter ⟨q.1.1, q.2.1⟩, q.1.1.2.2)) :
        Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :=
    continuous_subtype_val.comp
      ((continuous_planeRotation n).comp (A.angle.continuous.comp (ha.prodMk hs)))
  show Continuous fun q : verticalBundle A.arcSet =>
    WithLp.toLp 2 (Matrix.mulVec
      (planeRotation n (A.angle (A.parameter ⟨q.1.1, q.2.1⟩, q.1.1.2.2)) :
        Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
      (WithLp.ofLp (WithLp.toLp 2
        (Function.update q.1.2.2 0 (A.speedCoeff ⟨q.1.1, q.2.1⟩ q.1.2)))))
  exact (PiLp.continuous_toLp 2 _).comp
    (hM.matrix_mulVec (hu2.update 0 hτ))

/-- A family of arcs is a family of framed bordisms with that graph. -/
theorem exists_strSimplex (A : ArcFamily I r) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) r (n + 2) (n + 2) k l,
      σ.I = I ∧ σ.graphInf = A.graph := by
  refine ⟨StrSimplex.ofContinuous A.toPBordSimplex (fun _ => PUnit.unit) continuous_const
    (fun x => A.frameEquiv x)
    ((Bundle.Trivial.isInducing_toProd PUnit.{1}
      (EuclideanSpace ℝ (Fin (n + 2)))).continuous_iff.2
        (continuous_const.prodMk A.continuous_frame)), rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨τ, h1, h2⟩ := (A.mem_verticalSpace ⟨q.1.1, q.2.1⟩ q.1.2).1 q.2.2
    obtain ⟨ha, hp, hh⟩ := A.parameter_spec ⟨q.1.1, q.2.1⟩
    refine ⟨_, ha, q.1.1.2.1, q.1.2.2, q.1.1.2.2, τ, q.2.1.2, hh.symm, h2, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
    · exact congrArg (extendZero r) hp.symm
    · exact congrArg (extendZero r) h1
    · show (⟨PUnit.unit, A.frame ⟨q.1.1, q.2.1⟩ q.1.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 2)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2))))) = _
      rw [← A.speedCoeff_eq ⟨q.1.1, q.2.1⟩ h1 h2]
      rfl
  · rintro ⟨a, ha, t, w, s, τ, hbox, ht, hw, rfl⟩
    let x : A.arcSet := ⟨(A.pos (a, s.1), t, s), ⟨a, ha, rfl, ht.symm⟩, hbox⟩
    have hax : a = A.parameter x := A.eq_parameter x ha rfl ht.symm
    have hv : ((τ • A.posSlope (a, s.1), w) : (Fin r → ℝ) × (Fin (n + 2) → ℝ)) ∈
        verticalSpace A.arcSet x.1 := (A.mem_verticalSpace x _).2 ⟨τ, by rw [← hax], by
          rw [← hax]; exact hw⟩
    refine ⟨⟨(x.1, (τ • A.posSlope (a, s.1), w)), x.2, hv⟩, ?_⟩
    refine Prod.ext rfl ?_
    have hτ : A.speedCoeff x (τ • A.posSlope (a, s.1), w) = τ :=
      A.speedCoeff_eq x (by rw [← hax]) (by rw [← hax]; exact hw)
    show (⟨PUnit.unit, orthogonalLinearEquiv (planeRotation n (A.angle (A.parameter x, s)))
      (WithLp.toLp 2 (Function.update w 0 (A.speedCoeff x (τ • A.posSlope (a, s.1), w))))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (n + 2)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2))))) = _
    rw [hτ, ← hax]

/-- Disjoint families of arcs satisfy the conditions of a tuple of framed bordisms. -/
theorem tuple_property (A : Fin m → ArcFamily I r) (h : AreDisjoint A) :
    (∃ r' : ℕ, ∀ i : Fin m, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 2)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) r' (n + 2) (n + 2) k l,
      σ.I = I ∧ σ.graphInf = (A i).graph) ∧
    Pairwise (Function.onFun Disjoint fun i => GraphInf.support (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (A i).graph) := by
  refine ⟨⟨r, fun i => (A i).exists_strSimplex⟩, fun i j hij => Set.disjoint_left.2 ?_⟩
  rintro y ⟨z, ⟨a, ha, t, w, s, τ, hbox, ht, -, rfl⟩, rfl⟩
    ⟨z', ⟨b, hb, t', w', s', τ', -, ht', -, rfl⟩, hy⟩
  simp only [Prod.mk.injEq] at hy
  obtain ⟨hv, rfl, rfl⟩ := hy
  exact h hij a ha b hb s' ⟨t', ht, hbox⟩ (ht.symm.trans ht') (extendZero_injective r hv).symm

/-- Disjoint families of arcs as a tuple of framed bordisms. -/
def tuple (A : Fin m → ArcFamily I r) (h : AreDisjoint A) :
    StableStrTuple (EuclideanSpace ℝ (Fin (n + 2)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 2)))) (n + 2) (n + 2) m k l :=
  ⟨(I, fun i => (A i).graph), tuple_property A h⟩

end ArcFamily

end CobordismGeneral.Rotation
