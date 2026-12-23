import Canon.Lemmas.Bordism.WindowAnnulus

/-!
# The torus as a closed surface with quadrant charts

The torus `S¹ × S¹`, with the circle `ℝ / ℤ`, as a surface with quadrant charts: each of the two
angles is read in an interval of length one on the positive half-line, so that the changes of
charts are translations. The torus has no boundary; as a `⟨2⟩`-manifold both of its faces are
empty. With its standard orientation it is an open-closed cobordism without black and without
coloured boundary, a representative of a morphism from the empty object to the empty object.

* `FlatTorus.Tor`, `FlatTorus.isManifold`: the torus and its smooth structure.
* `FlatTorus.janichStructure`, `FlatTorus.orientation`: its faces and its orientation.
* `FlatTorus.torus`, `FlatTorus.torusHomRep`: the cobordism and the representative.
-/

open Set Topology Manifold ChartedSpace SquareTwoBordism ColouredUnitSquare Filter
open scoped ContDiff
open WindowAnnulus (angle base angleChart base_pos ne_coe_base angle_mem angle_mem_Ioo coe_angle
  angle_coe angleChart_source angleChart_apply angleChart_symm_apply)

noncomputable section

namespace FlatTorus

/-- The torus `S¹ × S¹`, as a type of its own so that it can carry quadrant charts; the circle
is `ℝ / ℤ`. -/
def Tor : Type := UnitAddCircle × UnitAddCircle

/-- The product topology of the torus. -/
instance : TopologicalSpace Tor :=
  inferInstanceAs (TopologicalSpace (UnitAddCircle × UnitAddCircle))

/-- The torus is compact. -/
instance : CompactSpace Tor := inferInstanceAs (CompactSpace (UnitAddCircle × UnitAddCircle))

/-- The torus is Hausdorff. -/
instance : T2Space Tor := inferInstanceAs (T2Space (UnitAddCircle × UnitAddCircle))

/-- The torus is second countable. -/
instance : SecondCountableTopology Tor :=
  inferInstanceAs (SecondCountableTopology (UnitAddCircle × UnitAddCircle))

/-- The torus is connected. -/
instance : ConnectedSpace Tor := inferInstanceAs (ConnectedSpace (UnitAddCircle × UnitAddCircle))

/-- The point `(z, w)` of the torus. -/
def pt (z w : UnitAddCircle) : Tor := (z, w)

/-- The first angle of a point of the torus. -/
def ua (p : Tor) : UnitAddCircle := Prod.fst (α := UnitAddCircle) (β := UnitAddCircle) p

/-- The second angle of a point of the torus. -/
def va (p : Tor) : UnitAddCircle := Prod.snd (α := UnitAddCircle) (β := UnitAddCircle) p

/-- Two points of the torus with the same angles are equal. -/
theorem ext_coord {p q : Tor} (h1 : ua p = ua q) (h2 : va p = va q) : p = q :=
  Prod.ext (α := UnitAddCircle) (β := UnitAddCircle) h1 h2

/-- The chart of the torus at `p`: the product of the angle charts at the two angles of `p`,
read in the quadrant. -/
def chart (p : Tor) : OpenPartialHomeomorph Tor (EuclideanQuadrant 2) :=
  ((angleChart (base (ua p))).prod (angleChart (base (va p)))).trans
    quadEquiv.toOpenPartialHomeomorph

/-- The torus is charted on the quadrant. -/
instance : ChartedSpace (EuclideanQuadrant 2) Tor where
  atlas := range chart
  chartAt := chart
  mem_chart_source p := ⟨⟨by
    rw [angleChart_source (base_pos _)]
    exact ne_coe_base _, by
    rw [angleChart_source (base_pos _)]
    exact ne_coe_base _⟩, trivial⟩
  chart_mem_atlas p := ⟨p, rfl⟩

/-- The source of the chart of the torus at `x`. -/
theorem mem_chart_source_iff (x q : Tor) :
    q ∈ (chartAt (EuclideanQuadrant 2) x).source ↔
      ua q ≠ (base (ua x) : UnitAddCircle) ∧ va q ≠ (base (va x) : UnitAddCircle) := by
  show q ∈ (chart x).source ↔ _
  simp only [chart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  rw [angleChart_source (base_pos _), angleChart_source (base_pos _)]
  exact Iff.rfl

/-- The chart of the torus at `x`, extended to `ℝ²`, sends `p` to its two angles, read in the
intervals of the chart. -/
theorem extend_chartAt_apply (x p : Tor) :
    (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) p =
      WithLp.toLp 2 ![angle (base (ua x)) (ua p), angle (base (va x)) (va p)] := by
  ext i
  fin_cases i
  · show ((angleChart (base (ua x))) (ua p)).1 0 = _
    exact angleChart_apply (base_pos _) _
  · show ((angleChart (base (va x))) (va p)).1 0 = _
    exact angleChart_apply (base_pos _) _

/-- On the quadrant the inverse of the extended chart at `x` takes the classes of the two
coordinates. -/
theorem extend_chartAt_symm_apply (x : Tor) (w : EuclideanSpace ℝ (Fin 2)) (h0 : 0 ≤ w 0)
    (h1 : 0 ≤ w 1) :
    ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)).symm w =
      pt (w 0 : UnitAddCircle) (w 1 : UnitAddCircle) := by
  refine ext_coord ?_ ?_
  · show (angleChart (base (ua x))).symm
      (⟨WithLp.toLp 2 fun _ => ((modelWithCornersEuclideanQuadrant 2).symm w).1 0,
        ((modelWithCornersEuclideanQuadrant 2).symm w).2 0⟩ : EuclideanHalfSpace 1) = _
    rw [angleChart_symm_apply]
    simp [pt, ua, modelWithCornersEuclideanQuadrant, h0]
  · show (angleChart (base (va x))).symm
      (⟨WithLp.toLp 2 fun _ => ((modelWithCornersEuclideanQuadrant 2).symm w).1 1,
        ((modelWithCornersEuclideanQuadrant 2).symm w).2 1⟩ : EuclideanHalfSpace 1) = _
    rw [angleChart_symm_apply]
    simp [pt, va, modelWithCornersEuclideanQuadrant, h1]

/-- Near the image of a point `q` of both chart domains, within the quadrant, the change of
chart from the chart at `x` to the chart at `x₀` is a translation. -/
theorem transition_eventuallyEq (x₀ x q : Tor)
    (hq₀ : q ∈ (chartAt (EuclideanQuadrant 2) x₀).source) :
    ((chartAt (EuclideanQuadrant 2) x₀).extend (modelWithCornersEuclideanQuadrant 2) ∘
      ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)).symm)
      =ᶠ[𝓝[range (modelWithCornersEuclideanQuadrant 2)]
        ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) q)]
      fun w => w + WithLp.toLp 2
        ![angle (base (ua x₀)) (ua q) - angle (base (ua x)) (ua q),
          angle (base (va x₀)) (va q) - angle (base (va x)) (va q)] := by
  have hr : range (modelWithCornersEuclideanQuadrant 2) =
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ y i} := by
    change range (Subtype.val : EuclideanQuadrant 2 → _) = _
    exact range_euclideanQuadrant 2
  set a := base (ua x) with ha
  set a₀ := base (ua x₀) with ha₀
  set c := angle a₀ (ua q) - angle a (ua q) with hc
  set b := base (va x) with hb
  set b₀ := base (va x₀) with hb₀
  set d := angle b₀ (va q) - angle b (va q) with hd
  have hθ₀ : angle a₀ (ua q) ∈ Ioo a₀ (a₀ + 1) :=
    angle_mem_Ioo ((mem_chart_source_iff x₀ q).1 hq₀).1
  have hφ₀ : angle b₀ (va q) ∈ Ioo b₀ (b₀ + 1) :=
    angle_mem_Ioo ((mem_chart_source_iff x₀ q).1 hq₀).2
  have hcz : ((c : ℝ) : UnitAddCircle) = 0 := by
    rw [hc, AddCircle.coe_sub, coe_angle, coe_angle, sub_self]
  have hdz : ((d : ℝ) : UnitAddCircle) = 0 := by
    rw [hd, AddCircle.coe_sub, coe_angle, coe_angle, sub_self]
  have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 2) | (a₀ < w 0 + c ∧ w 0 + c < a₀ + 1) ∧
      (b₀ < w 1 + d ∧ w 1 + d < b₀ + 1)} :=
    ((isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).add continuous_const)).inter
      (isOpen_lt ((PiLp.continuous_apply 2 _ 0).add continuous_const) continuous_const)).inter
      ((isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).add continuous_const)).inter
        (isOpen_lt ((PiLp.continuous_apply 2 _ 1).add continuous_const) continuous_const))
  have hz : (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) q ∈
      {w : EuclideanSpace ℝ (Fin 2) | (a₀ < w 0 + c ∧ w 0 + c < a₀ + 1) ∧
        (b₀ < w 1 + d ∧ w 1 + d < b₀ + 1)} := by
    rw [extend_chartAt_apply]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show a₀ < angle a (ua q) + c
      rw [hc, add_sub_cancel]
      exact hθ₀.1
    · show angle a (ua q) + c < a₀ + 1
      rw [hc, add_sub_cancel]
      exact hθ₀.2
    · show b₀ < angle b (va q) + d
      rw [hd, add_sub_cancel]
      exact hφ₀.1
    · show angle b (va q) + d < b₀ + 1
      rw [hd, add_sub_cancel]
      exact hφ₀.2
  filter_upwards [inter_mem_nhdsWithin (range (modelWithCornersEuclideanQuadrant 2))
    (hopen.mem_nhds hz), self_mem_nhdsWithin] with w hw hwr
  rw [hr] at hwr
  simp only [Function.comp_apply]
  rw [extend_chartAt_symm_apply x w (hwr 0) (hwr 1), extend_chartAt_apply]
  have hang : angle a₀ ((w 0 : ℝ) : UnitAddCircle) = w 0 + c := by
    have h1 : ((w 0 : ℝ) : UnitAddCircle) = ((w 0 + c : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_add, hcz, add_zero]
    rw [h1]
    exact angle_coe ⟨hw.2.1.1.le, hw.2.1.2⟩
  have hang' : angle b₀ ((w 1 : ℝ) : UnitAddCircle) = w 1 + d := by
    have h1 : ((w 1 : ℝ) : UnitAddCircle) = ((w 1 + d : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_add, hdz, add_zero]
    rw [h1]
    exact angle_coe ⟨hw.2.2.1.le, hw.2.2.2⟩
  ext i
  fin_cases i
  · simp only [ua, pt]
    simp
    exact hang
  · simp only [va, pt]
    simp
    exact hang'

/-- The torus is a smooth manifold: its changes of charts are locally translations. -/
instance isManifold : IsManifold (modelWithCornersEuclideanQuadrant 2) ∞ Tor := by
  refine isManifold_of_contDiffOn (modelWithCornersEuclideanQuadrant 2) ∞ Tor ?_
  rintro _ _ ⟨x, rfl⟩ ⟨x₀, rfl⟩
  rintro w ⟨⟨hw1, hw2⟩, hw3⟩
  set q : Tor := (chart x).symm ((modelWithCornersEuclideanQuadrant 2).symm w) with hqdef
  have hqx₀ : q ∈ (chartAt (EuclideanQuadrant 2) x₀).source := hw2
  have hwq : (chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) q =
      w := by
    show (modelWithCornersEuclideanQuadrant 2) ((chart x) q) = w
    rw [hqdef, (chart x).right_inv hw1]
    exact (modelWithCornersEuclideanQuadrant 2).right_inv hw3
  have hev := transition_eventuallyEq x₀ x q hqx₀
  rw [hwq] at hev
  have haff : ContDiffWithinAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) => w +
      WithLp.toLp 2 ![angle (base (ua x₀)) (ua q) - angle (base (ua x)) (ua q),
        angle (base (va x₀)) (va q) - angle (base (va x)) (va q)])
      ((modelWithCornersEuclideanQuadrant 2).symm ⁻¹' ((chart x).symm.trans (chart x₀)).source ∩
        range (modelWithCornersEuclideanQuadrant 2)) w :=
    (contDiff_id.add contDiff_const).contDiffWithinAt
  exact haff.congr_of_eventuallyEq (hev.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (hev.self_of_nhdsWithin hw3)

/-- Both coordinates of a chart of the torus at its own point are positive. -/
theorem chart_self_pos (p : Tor) (i : Fin 2) : 0 < (chart p p).1 i := by
  fin_cases i
  · have h : (chart p p).1 0 = angle (base (ua p)) (ua p) := angleChart_apply (base_pos _) _
    show 0 < (chart p p).1 0
    rw [h]
    exact lt_of_lt_of_le (base_pos _) (angle_mem _ _).1
  · have h : (chart p p).1 1 = angle (base (va p)) (va p) := angleChart_apply (base_pos _) _
    show 0 < (chart p p).1 1
    rw [h]
    exact lt_of_lt_of_le (base_pos _) (angle_mem _ _).1

/-- Every point of the torus has corner index `0`. -/
theorem cornerIndex_eq (p : Tor) : cornerIndex (m := 2) p = 0 := by
  change (Finset.univ.filter fun i : Fin 2 => (chart p p).1 i = 0).card = _
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact (chart_self_pos p i).ne'

/-- The torus has no boundary. -/
theorem boundary_eq : (modelWithCornersEuclideanQuadrant 2).boundary Tor = ∅ := by
  ext x
  have hI : (modelWithCornersEuclideanQuadrant 2).IsInteriorPoint x := by
    rw [ModelWithCorners.IsInteriorPoint]
    change (chart x x).1 ∈ interior (range (Subtype.val : EuclideanQuadrant 2 → _))
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
    exact chart_self_pos x
  simp only [mem_empty_iff_false, iff_false]
  change ¬ (modelWithCornersEuclideanQuadrant 2).IsBoundaryPoint x
  rwa [← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]

/-- The torus has no connected faces. -/
theorem connectedFaces_eq : connectedFaces (m := 2) Tor = ∅ := by
  ext F
  simp only [connectedFaces, mem_empty_iff_false, iff_false]
  rintro ⟨x, hx, -⟩
  rw [cornerIndex_eq] at hx
  exact absurd hx (by norm_num)

/-- The torus as a `⟨2⟩`-manifold: both faces are empty. -/
def janichStructure : JanichStructure (m := 2) Tor 2 :=
  JanichStructure.ofNotSubsetInter
    (face := fun _ => ∅)
    (encard_connectedFaces := fun x => by
      rw [connectedFaces_eq, cornerIndex_eq]
      simp)
    (isFace := fun _ => ⟨∅, empty_subset _, pairwiseDisjoint_empty, sUnion_empty.symm⟩)
    (iUnion_face := by
      rw [boundary_eq]
      simp)
    (not_subset_inter := fun i j hij F hF => by
      rw [connectedFaces_eq] at hF
      exact absurd hF (notMem_empty F))

/-- The derivative of the change of chart from the chart at `x` to the chart at `x₀`, at the
image of a point `x` of the domain of the chart at `x₀`, is the identity. -/
theorem fderivWithin_transition (x₀ x : Tor)
    (hx : x ∈ (chartAt (EuclideanQuadrant 2) x₀).source) :
    fderivWithin ℝ
        ((chartAt (EuclideanQuadrant 2) x₀).extend (modelWithCornersEuclideanQuadrant 2) ∘
          ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2)).symm)
        (range (modelWithCornersEuclideanQuadrant 2))
        ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hc := transition_eventuallyEq x₀ x x hx
  have hf : HasFDerivWithinAt (fun w : EuclideanSpace ℝ (Fin 2) => w + WithLp.toLp 2
        ![angle (base (ua x₀)) (ua x) - angle (base (ua x)) (ua x),
          angle (base (va x₀)) (va x) - angle (base (va x)) (va x)])
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (range (modelWithCornersEuclideanQuadrant 2))
      ((chartAt (EuclideanQuadrant 2) x).extend (modelWithCornersEuclideanQuadrant 2) x) :=
    ((hasFDerivAt_id _).add_const _).hasFDerivWithinAt
  exact (hf.congr_of_eventuallyEq hc (hc.eq_of_nhdsWithin (mem_range_self _))).fderivWithin
    ((modelWithCornersEuclideanQuadrant 2).uniqueDiffOn _ (mem_range_self _))

/-- The standard orientation of the torus: at every point the two coordinate vectors, in this
order, are a positive basis. In every chart they read `e₀`, `e₁`. -/
def orientation : TangentOrientation (modelWithCornersEuclideanQuadrant 2) Tor 2 where
  toFun _ := stdBasis.orientation
  exists_frame x₀ := by
    set T := trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (modelWithCornersEuclideanQuadrant 2)) x₀
    have hB : T.baseSet = (chartAt (EuclideanQuadrant 2) x₀).source := rfl
    refine ⟨T.baseSet, hB ▸ (chartAt (EuclideanQuadrant 2) x₀).open_source.mem_nhds
      (mem_chart_source _ x₀), fun i x => ⟨x, T.symm x (stdBasis i)⟩, fun i => ?_,
      true, fun x hx => ?_⟩
    · refine (T.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn fun x hx => T.mem_target.2 hx).congr
        fun x hx => (T.mk_symm hx (stdBasis i))
    · have hD := fderivWithin_transition x₀ x (hB ▸ hx)
      have hsymm : ∀ w, T.symm x w = w := by
        intro w
        have h2 : (T ⟨x, w⟩).2 = w := by
          rw [TangentBundle.trivializationAt_apply]
          rw [show fderivWithin ℝ _ _ _ =
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) from hD]
          rfl
        conv_lhs => rw [← h2]
        exact T.symm_apply_apply_mk hx _
      let b : Module.Basis (Fin 2) ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 2) x) :=
        stdBasis.map (T.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv
      have hb : ∀ i, b i = stdBasis i := fun i => by
        show (T.continuousLinearEquivAt ℝ x hx).symm (stdBasis i) = _
        rw [congrFun (T.symm_continuousLinearEquivAt_eq (R := ℝ) hx) _, T.symmL_apply, hsymm]
        all_goals exact hx
      refine ⟨b, fun i => ⟨rfl, by rw [hb]; exact (hsymm _).symm⟩, ?_⟩
      have hbc : b = stdBasis := Module.Basis.eq_of_apply_eq hb
      change b.orientation = stdBasis.orientation ↔ _
      rw [hbc]
      exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ### The torus as a cobordism -/

/-- The torus as an `S`-coloured open-closed cobordism: a closed surface, without black and
without coloured boundary. -/
def torus (S : Type) : OpenClosedCobordism.{0} S where
  carrier := Tor
  faces := janichStructure
  orientation := orientation
  colouring c := ((Set.isEmpty_coe_sort.2 (rfl : janichStructure.face 1 = ∅)).false c.out).elim

/-- The torus as a representative of a morphism between objects of length `0` (the empty
object): a connected, non-empty closed surface. -/
def torusHomRep (S : Type) (x y : OpenClosedObject S) (hx : x.length = 0)
    (hy : y.length = 0) : OpenClosedObject.HomRep.{0} x y :=
  haveI := WindowAnnulus.isEmpty_blackBoundary hx hy
  { cob := torus S
    chart := isEmptyElim
    isBoundaryChart := ⟨Subset.rfl, by
        convert isClopen_empty
        ext p
        exact (show p.1 ∈ (∅ : Set Tor) from p.2).elim,
      by
        ext p
        exact iff_of_false (fun ⟨q, _⟩ => isEmptyElim q) (notMem_empty p),
      ⟨fun _ => 0, fun p hp => absurd hp (notMem_empty p), isEmptyElim⟩, isEmptyElim⟩
    equips_source := fun j => (hx ▸ j).elim0
    equips_target := fun j => (hy ▸ j).elim0 }

end FlatTorus
