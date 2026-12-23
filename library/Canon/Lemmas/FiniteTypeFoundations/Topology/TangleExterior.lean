/-
The exterior of a bottom-top tangle is a manifold.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Loops
import Canon.Lemmas.FiniteTypeFoundations.Topology.HalfSpaceInvariance
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamOrientable
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.Basic

/-!
# The exterior of a bottom-top tangle

Digging along the components of a bottom-top tangle leaves a compact connected orientable
3-manifold, whose boundary consists of what is left of the boundary and the sides of the tubes.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.isTopologicalManifold_exterior`.
* `FiniteTypeFoundations.BottomTopTangle.boundary_exterior`.
* `FiniteTypeFoundations.BottomTopTangle.nonempty_orientation_exterior`.
-/

open Set Topology TopManifold Metric
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- A manifold injected in an oriented manifold of the same dimension is orientable. -/
theorem nonempty_orientation_of_injective {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    (hX : IsTopologicalManifold 3 X) (hM : IsTopologicalManifold 3 M)
    (o : TopManifold.Orientation 3 M) {i : X → M} (hi : Continuous i)
    (hinj : Function.Injective i) : Nonempty (TopManifold.Orientation 3 X) := by
  have := hX.t2Space
  have := hM.t2Space
  have := LocalDegree.regularSpace_of_manifold hM
  let U := ↥(manifoldInterior 3 X)
  have hU := LocalDegree.isOpen_manifoldInterior hX
  have hch : ∀ x : U, ∃ e : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin 3)), x ∈ e.source :=
    fun x => by
    rcases hX.exists_chart x.1 with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
    · have : Nonempty U := ⟨x⟩
      exact ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Φ, trivial, hΦ⟩
    · exact absurd ((mem_boundary_iff_of_mem_source Φ hΦ).2 h0) x.2
  obtain ⟨he, heI⟩ := isOpenEmbedding_interior_of_injective hM hch
    (hi.comp continuous_subtype_val) (hinj.comp Subtype.val_injective)
  obtain ⟨μ, hμ⟩ := exists_isFamilyOn_pullback (LocalDegree.isFamilyOn_localClass o hM) he heI
  have hval : IsOpenEmbedding ((univ : Set U).domRestrict (Subtype.val : U → X)) :=
    hU.isOpenEmbedding_subtypeVal.comp isOpen_univ.isOpenEmbedding_subtypeVal
  obtain ⟨ν, hν⟩ := LocalDegree.exists_carries isOpen_univ hval μ
  have hν' := hμ.image hval hν
  rw [image_univ, Subtype.range_coe] at hν'
  obtain ⟨o', -⟩ := LocalDegree.exists_orientation hX hν'
  exact ⟨o'⟩

namespace BottomTopTangle

variable {g f : ℕ} (T : BottomTopTangle g f)

instance : T2Space T.carrier :=
  T.isTopologicalManifold.t2Space

instance : CompactSpace T.carrier :=
  T.compactSpace

/-- A parameter in the open tube of radius `2`, as a parameter. -/
def margin (q : I × ball (0 : ℂ) 2) : TubeDomain :=
  (q.1, ⟨q.2, ball_subset_closedBall q.2.2⟩)

theorem continuous_margin : Continuous margin := by
  unfold margin; fun_prop

/-- A point of the open disc of radius `2` has a chart. -/
theorem exists_chart_ball (w : ball (0 : ℂ) 2) :
    ∃ φ : OpenPartialHomeomorph (ball (0 : ℂ) 2) (EuclideanSpace ℝ (Fin 2)), w ∈ φ.source := by
  have : Nonempty (ball (0 : ℂ) 2) := ⟨w⟩
  exact ⟨((isOpen_ball (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).transHomeomorph
    Complex.orthonormalBasisOneI.repr.toHomeomorph, trivial⟩

/-- An end of a component is on the boundary and the rest of its cylinder is not. -/
theorem tube_mem_boundary_iff (a : ArcIndex g f) (p : TubeDomain) :
    T.tube a p ∈ boundary 3 T.carrier ↔ p.1 = 0 ∨ p.1 = 1 := by
  show T.tube a p ∈ manifoldBoundary 3 T.carrier ↔ _
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact T.tube_notMem a p.1 p.2 hc.1 hc.2 h
  · obtain ⟨t, w⟩ := p
    rw [← T.range_param]
    rintro (h | h)
    · exact ⟨_, (show T.tube a (t, w) = _ by rw [show t = 0 from h, T.tube_zero]).symm⟩
    · exact ⟨_, (show T.tube a (t, w) = _ by rw [show t = 1 from h, T.tube_one]).symm⟩

/-- The open cylinders of radius `2` are open. -/
theorem isOpenMap_margin (a : ArcIndex g f) : IsOpenMap (T.tube a ∘ margin) := by
  refine isOpenMap_of_injective_of_boundary (n := 3) ?_ T.isTopologicalManifold.exists_halfSpace_chart
    ((T.tube a).continuous.comp continuous_margin) (fun p q e => ?_) fun q => ?_
  · exact fun q => by
      obtain ⟨ψ, hψ⟩ := exists_halfSpaceChart_unitInterval q.1
      obtain ⟨φ, hφ⟩ := exists_chart_ball q.2
      exact ⟨(ψ.prod φ).trans (halfSpaceAppend 1 2).toOpenPartialHomeomorph, by simp [hψ, hφ]⟩
  · obtain ⟨-, h⟩ := Prod.mk.inj (T.isEmbedding_tube.injective (a₁ := (a, margin p))
      (a₂ := (a, margin q)) e)
    exact Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg (fun r : TubeDomain => (r.2 : ℂ)) h :))
  · rw [Function.comp_apply, tube_mem_boundary_iff]
    have h := mem_boundary_prod_iff (k := 1) (m := 2) (y := q.1) (x := q.2)
      (exists_halfSpaceChart_unitInterval q.1) (exists_chart_ball q.2)
    change (q.1, q.2) ∈ boundary 3 (I × ball (0 : ℂ) 2) ↔ _ at h
    rw [h, boundary_unitInterval]
    rfl

/-- The open tubes are open. -/
theorem isOpen_openTube (a : ArcIndex g f) : IsOpen (T.openTube a) := by
  have e : T.openTube a = (T.tube a ∘ margin) '' {q | ‖(q.2 : ℂ)‖ < 1} := by
    ext y
    constructor
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      exact ⟨(t, ⟨w, mem_ball_zero_iff.2 (lt_trans (show ‖(w : ℂ)‖ < 1 from hw) one_lt_two)⟩), hw, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨margin q, hq, rfl⟩
  rw [e]
  exact T.isOpenMap_margin a _ (isOpen_lt (by fun_prop) continuous_const)

/-- The exterior is closed. -/
theorem isClosed_exterior : IsClosed T.exterior :=
  (isOpen_iUnion T.isOpen_openTube).isClosed_compl

instance compactSpace_exterior : CompactSpace T.exterior :=
  isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact

/-- A point of a cylinder lies in the exterior exactly off the open unit disc. -/
theorem tube_mem_exterior_iff (a : ArcIndex g f) (p : TubeDomain) :
    T.tube a p ∈ T.exterior ↔ 1 ≤ ‖(p.2 : ℂ)‖ :=
  ⟨fun h => not_lt.1 fun hlt => h (mem_iUnion.2 ⟨a, p, hlt, rfl⟩), T.tube_mem_exterior a p⟩

/-- The side of the tube around a component. -/
def tubeSide (a : ArcIndex g f) : Set T.carrier :=
  T.tube a '' {p | ‖(p.2 : ℂ)‖ = 1}

/-- The part of the boundary of the exterior. -/
def exteriorBoundary : Set T.exterior :=
  Subtype.val ⁻¹' (manifoldBoundary 3 T.carrier ∪ ⋃ a, T.tubeSide a)

/-- The collar of the side of a tube in the exterior. -/
def sideCollar (a : ArcIndex g f) (q : {q : (Circle × I) × I | (q.1.2 : ℝ) < 1}) : T.exterior :=
  ⟨T.tube a (q.1.2, ⟨(1 + (q.1.1.2 : ℝ)) • (q.1.1.1 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [q.1.1.2.2.1])]
      linarith [q.1.1.2.2.2]⟩),
    T.tube_mem_exterior a _ (by
      show 1 ≤ ‖(1 + (q.1.1.2 : ℝ)) • (q.1.1.1 : ℂ)‖
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [q.1.1.2.2.1])]
      linarith [q.1.1.2.2.1])⟩

theorem isOpenEmbedding_sideCollar (a : ArcIndex g f) : IsOpenEmbedding (T.sideCollar a) := by
  let D := {q : (Circle × I) × I | (q.1.2 : ℝ) < 1}
  let h : D → I × ball (0 : ℂ) 2 := fun q => (q.1.2, ⟨(1 + (q.1.1.2 : ℝ)) • (q.1.1.1 : ℂ), by
    rw [mem_ball_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [q.1.1.2.2.1])]
    linarith [show (q.1.1.2 : ℝ) < 1 from q.2]⟩)
  let S : Set (I × ball (0 : ℂ) 2) := {r | 1 ≤ ‖(r.2 : ℂ)‖}
  let k : S → D := fun r => ⟨((⟨(r.1.2 : ℂ) / ‖(r.1.2 : ℂ)‖, by
      have hr : (0 : ℝ) < ‖(r.1.2 : ℂ)‖ := lt_of_lt_of_le one_pos r.2
      simp [Submonoid.unitSphere, hr.ne']⟩,
      ⟨‖(r.1.2 : ℂ)‖ - 1, sub_nonneg.2 r.2,
        by linarith [mem_ball_zero_iff.1 r.1.2.2]⟩), r.1.1), by
      show ‖(r.1.2 : ℂ)‖ - 1 < 1
      linarith [mem_ball_zero_iff.1 r.1.2.2]⟩
  have hk : Continuous k := by
    refine Continuous.subtype_mk ((Continuous.prodMk ?_ (Continuous.subtype_mk (by fun_prop) _)).prodMk
      (by fun_prop)) _
    refine Continuous.subtype_mk ?_ _
    exact (by fun_prop : Continuous fun r : S => (r.1.2 : ℂ)).div (by fun_prop) fun r =>
      Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos r.2).ne'
  have hn : ∀ q : D, ‖((h q).2 : ℂ)‖ = 1 + (q.1.1.2 : ℝ) := fun q => by
    show ‖(1 + (q.1.1.2 : ℝ)) • (q.1.1.1 : ℂ)‖ = _
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [q.1.1.2.2.1])]
  let h' : D → S := fun q => ⟨h q, show 1 ≤ ‖((h q).2 : ℂ)‖ by rw [hn]; linarith [q.1.1.2.2.1]⟩
  let e : D ≃ₜ S :=
    { toFun := h'
      invFun := k
      left_inv := fun q => by
        have hpos : (0 : ℝ) < 1 + (q.1.1.2 : ℝ) := by linarith [q.1.1.2.2.1]
        refine Subtype.ext (Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) rfl)
        · show ((1 + (q.1.1.2 : ℝ)) • (q.1.1.1 : ℂ)) / ‖((h q).2 : ℂ)‖ = _
          rw [hn, Complex.real_smul]
          rw [mul_comm, mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 hpos.ne'), mul_one]
        · show ‖((h q).2 : ℂ)‖ - 1 = _
          rw [hn]; ring
      right_inv := fun r => by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        show (1 + (‖(r.1.2 : ℂ)‖ - 1)) • ((r.1.2 : ℂ) / ‖(r.1.2 : ℂ)‖) = _
        rw [add_sub_cancel, Complex.real_smul, mul_div_cancel₀]
        exact Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos r.2).ne'
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)) _
        fun_prop
      continuous_invFun := hk }
  have hG : IsOpenEmbedding (T.tube a ∘ margin) := by
    refine .of_continuous_injective_isOpenMap ((T.tube a).continuous.comp continuous_margin)
      (fun p q e => ?_) (T.isOpenMap_margin a)
    obtain ⟨-, h⟩ := Prod.mk.inj (T.isEmbedding_tube.injective (a₁ := (a, margin p))
      (a₂ := (a, margin q)) e)
    exact Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg (fun r : TubeDomain => (r.2 : ℂ)) h :))
  have hS : S = (T.tube a ∘ margin) ⁻¹' T.exterior := by
    ext r; exact (T.tube_mem_exterior_iff a (margin r)).symm
  have := (hG.restrictPreimage T.exterior).comp
    ((Homeomorph.setCongr hS).isOpenEmbedding.comp e.isOpenEmbedding)
  exact this

/-- Every point of the exterior has a chart, and the boundary is where it should be. -/
theorem exists_chart_exterior (y : T.exterior) :
    (∃ Φ : OpenPartialHomeomorph T.exterior (EuclideanHalfSpace 3), y ∈ Φ.source) ∧
      (y ∈ boundary 3 T.exterior ↔ y ∈ T.exteriorBoundary) := by
  by_cases hs : (y : T.carrier) ∈ ⋃ a, T.tubeSide a
  · obtain ⟨a, ⟨t, w⟩, hw, hy⟩ := mem_iUnion.1 hs
    have hw1 : ‖(w : ℂ)‖ = 1 := hw
    let q : {q : (Circle × I) × I | (q.1.2 : ℝ) < 1} :=
      ⟨((⟨(w : ℂ), by simpa [Submonoid.unitSphere] using hw1⟩, 0), t), by simp⟩
    have hq : T.sideCollar a q = y := Subtype.ext (hy ▸ congrArg (T.tube a)
      (Prod.ext rfl (Subtype.ext (by simp [q]))))
    have hop := T.isOpenEmbedding_sideCollar a
    have hD : IsOpen {q : (Circle × I) × I | (q.1.2 : ℝ) < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    constructor
    · obtain ⟨ψ, hψ⟩ := exists_halfSpaceChart_prod' (k := 1) (m := 1) (exists_chart_circle q.1.1.1)
        (exists_halfSpaceChart_unitInterval q.1.1.2)
      obtain ⟨φ, hφ⟩ := exists_halfSpaceChart_unitInterval q.1.2
      obtain ⟨Φ, hΦ, -⟩ := exists_chart_prod_of_halfSpace_charts ψ hψ φ hφ
      have : Nonempty {q : (Circle × I) × I | (q.1.2 : ℝ) < 1} := ⟨q⟩
      refine ⟨(hop.toOpenPartialHomeomorph _).symm.trans
        ((hD.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Φ), ?_⟩
      rw [OpenPartialHomeomorph.trans_source, ← hq]
      refine ⟨by simp, ?_⟩
      rw [mem_preimage, hop.toOpenPartialHomeomorph_left_inv]
      exact ⟨trivial, hΦ⟩
    · refine iff_of_true ?_ (Or.inr hs)
      rw [← hq, mem_boundary_iff_of_isOpenEmbedding hop,
        boundary_subtype_of_isOpen hD, mem_preimage, boundary_annulus_prod_unitInterval]
      exact Or.inl rfl
  · let U : Set T.carrier := (⋃ a, T.tube a '' {p | ‖(p.2 : ℂ)‖ ≤ 1})ᶜ
    have hU : IsOpen U := (isClosed_iUnion_of_finite fun a => (IsCompact.image
      (isClosed_le (by fun_prop) continuous_const).isCompact (T.tube a).continuous).isClosed).isOpen_compl
    have hUE : U ⊆ T.exterior := fun z hz hz' => hz (by
      obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hz'
      exact mem_iUnion.2 ⟨a, p, (show ‖(p.2 : ℂ)‖ < 1 from hp).le, rfl⟩)
    have hyU : (y : T.carrier) ∈ U := fun h => by
      obtain ⟨a, p, hp, hpy⟩ := mem_iUnion.1 h
      rcases (show ‖(p.2 : ℂ)‖ ≤ 1 from hp).lt_or_eq with h' | h'
      · exact y.2 (mem_iUnion.2 ⟨a, p, h', hpy⟩)
      · exact hs (mem_iUnion.2 ⟨a, p, h', hpy⟩)
    have hin : IsOpenEmbedding (inclusion hUE) :=
      IsOpenEmbedding.inclusion hUE (hU.preimage continuous_subtype_val)
    constructor
    · exact (T.isTopologicalManifold.of_isOpen hU).exists_halfSpace_chart_apply hin ⟨y, hyU⟩
    · rw [show y = inclusion hUE ⟨y, hyU⟩ from rfl, mem_boundary_iff_of_isOpenEmbedding hin,
        boundary_subtype_of_isOpen hU]
      exact ⟨fun h => Or.inl h, fun h => h.resolve_right hs⟩

/-- **The exterior of a tangle is a 3-manifold.** -/
theorem isTopologicalManifold_exterior : IsTopologicalManifold 3 T.exterior := by
  have := T.isTopologicalManifold.secondCountableTopology
  exact isTopologicalManifold_of_forall_exists_chart fun y => (T.exists_chart_exterior y).1

/-- Its boundary is the boundary left and the sides of the tubes. -/
theorem boundary_exterior : boundary 3 T.exterior = T.exteriorBoundary :=
  Set.ext fun y => (T.exists_chart_exterior y).2

/-- It is orientable. -/
theorem nonempty_orientation_exterior : Nonempty (TopManifold.Orientation 3 T.exterior) :=
  nonempty_orientation_of_injective T.isTopologicalManifold_exterior T.isTopologicalManifold
    T.orientation continuous_subtype_val Subtype.val_injective

/-- It is connected. -/
instance connectedSpace_exterior : ConnectedSpace T.exterior := by
  have hne : Nonempty T.exterior :=
    ⟨⟨T.param (facePoint true 0 (-1)), T.param_mem_exterior _ le_rfl (by norm_num)⟩⟩
  let side : ArcIndex g f → I × Circle → T.exterior := fun a p =>
    ⟨T.tube a (TubeDomain.of p.1 p.2 (by rw [Circle.norm_coe]; norm_num)),
      T.tube_mem_exterior a _ (Circle.norm_coe _).ge⟩
  have hside : ∀ a, Continuous (side a) := fun a =>
    ((T.tube a).continuous.comp (continuous_fst.prodMk
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _))).subtype_mk _
  let C : ArcIndex g f → Set T.carrier := fun a => T.tube a '' {p | ‖(p.2 : ℂ)‖ ≤ 1}
  have hC : ∀ a, IsClosed (C a) := fun a => (IsCompact.image
    (isClosed_le (by fun_prop) continuous_const).isCompact (T.tube a).continuous).isClosed
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun A hA => ?_, toNonempty := hne }
  by_contra hc
  push Not at hc
  obtain ⟨hA0, hA1⟩ := hc
  have hconn : ∀ a, range (side a) ⊆ A ∨ range (side a) ⊆ Aᶜ := fun a => by
    have : PreconnectedSpace Circle := inferInstance
    have hp : IsPreconnected (range (side a)) := isPreconnected_range (hside a)
    by_cases h : (range (side a) ∩ A).Nonempty
    · exact Or.inl (hp.subset_isClopen hA h)
    · exact Or.inr fun z hz hzA => h ⟨z, hz, hzA⟩
  let P : Set T.carrier := Subtype.val '' A ∪ ⋃ (a) (_ : range (side a) ⊆ A), C a
  let Q : Set T.carrier := Subtype.val '' Aᶜ ∪ ⋃ (a) (_ : range (side a) ⊆ Aᶜ), C a
  have hcl : ∀ B : Set T.exterior, IsClosed B →
      IsClosed (Subtype.val '' B ∪ ⋃ (a) (_ : range (side a) ⊆ B), C a) := fun B hB =>
    ((T.isClosed_exterior.isClosedEmbedding_subtypeVal).isClosedMap _ hB).union
      (isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun _ => hC a)
  have hcov : P ∪ Q = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ T.exterior
    · by_cases hzA : (⟨z, hz⟩ : T.exterior) ∈ A
      · exact Or.inl (Or.inl ⟨_, hzA, rfl⟩)
      · exact Or.inr (Or.inl ⟨_, hzA, rfl⟩)
    · obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hz)
      have hmem : T.tube a p ∈ C a := ⟨p, (show ‖(p.2 : ℂ)‖ < 1 from hp).le, rfl⟩
      rcases hconn a with h | h
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨a, h, hmem⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨a, h, hmem⟩))
  have key : ∀ (B : Set T.exterior) (a : ArcIndex g f), range (side a) ⊆ Bᶜ →
      ∀ z ∈ Subtype.val '' B, z ∉ C a := by
    rintro B a ha _ ⟨z, hz, rfl⟩ ⟨⟨t, w⟩, hp, e⟩
    have hw : ‖(w : ℂ)‖ = 1 := le_antisymm hp
      ((T.tube_mem_exterior_iff a (t, w)).1 (e ▸ z.2))
    refine ha ⟨(t, ⟨(w : ℂ), by simpa [Submonoid.unitSphere] using hw⟩), ?_⟩ hz
    exact Subtype.ext (Eq.trans rfl e)
  have hdisj : P ∩ Q = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzP | hzP, hzQ | hzQ⟩
    · obtain ⟨⟨x, hx, rfl⟩, y, hy, e⟩ := hzP, hzQ
      exact hy (Subtype.ext e ▸ hx)
    · obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hzQ
      exact key A a ha z hzP hza
    · obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hzP
      exact key Aᶜ a (by rwa [compl_compl]) z hzQ hza
    · obtain ⟨a, ha, ⟨t, w⟩, -, rfl⟩ := mem_iUnion₂.1 hzP
      obtain ⟨b, hb, p, -, e⟩ := mem_iUnion₂.1 hzQ
      obtain ⟨rfl, -⟩ := Prod.mk.inj (T.isEmbedding_tube.injective (a₁ := (b, p)) (a₂ := (a, (t, w))) e)
      exact hb (mem_range_self (t, (1 : Circle))) (ha (mem_range_self _))
  have hPo : IsClopen P := ⟨hcl A hA.1, by
    have e : P = Qᶜ := by
      rw [eq_compl_iff_isCompl, isCompl_iff, disjoint_iff_inter_eq_empty, codisjoint_iff]
      exact ⟨hdisj, hcov⟩
    rw [e]; exact (hcl Aᶜ hA.compl.1).isOpen_compl⟩
  have := T.connectedSpace
  rcases isClopen_iff.1 hPo with h | h
  · obtain ⟨x, hx⟩ := hA0
    exact notMem_empty x.val (h ▸ (Or.inl ⟨x, hx, rfl⟩ : x.val ∈ P))
  · obtain ⟨x, hx⟩ := nonempty_compl.2 hA1
    exact notMem_empty x.val (hdisj ▸ ⟨h.symm ▸ mem_univ _, (Or.inl ⟨x, hx, rfl⟩ : x.val ∈ Q)⟩)

end BottomTopTangle

end FiniteTypeFoundations
