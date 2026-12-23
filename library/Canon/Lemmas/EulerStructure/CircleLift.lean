/-
Euler chains of the circle given by lifts of points to the line.
-/
import Canon.Lemmas.CWComplex.CircleSubdivision
import Canon.Lemmas.EulerStructure.SubdivisionImage
import Canon.Lemmas.EulerStructure.TriangulatedCircleUnique
import Canon.Lemmas.EulerStructure.UnitCircleChain

/-!
# Euler chains of the circle given by lifts to the line

For a finite CW structure on the circle `ℝ / ℤ` with as many cells of even as of odd dimension,
real numbers whose classes lie in the open cells determine an Euler chain: the projection of the
spider of the line with a leg from a centre to each of these numbers.

## Main results

* `UnitAddCircle.liftEulerChain`: the Euler chain.
* `UnitAddCircle.mk_liftEulerChain_eq_of_shift`: its Euler structure does not depend on the
  centre, nor on the position of a lift inside the lift of its open cell, and is unchanged by
  integer translations of the lifts with alternating sum zero.
* `UnitAddCircle.mk_eq_mk_liftEulerChain_of_notMem`: an Euler chain carried by the complement of
  a point defines the Euler structure of the lifts of its points to an interval of length one.
* `UnitAddCircle.isSubdivisionImage_liftEulerChain`: under a cellular subdivision, lifts that
  stay in the lifts of the open cells of the coarser structure give corresponding Euler
  structures.
* `UnitAddCircle.mk_spiderEulerChain_eq`: the Euler structure of `spiderEulerChain` in this form.
-/

open Set Topology Metric

namespace UnitAddCircle

open Topology.CWComplex Topology.RelCWComplex AlgebraicTopology

/-- The straight path of the line from `a` to `b` stays between `a` and `b`. -/
theorem segment_mem_uIcc (a b : ℝ) (s : stdSimplex ℝ (Fin 2)) : segment a b s ∈ uIcc a b := by
  have ht := (stdSimplexHomeomorphUnitInterval s).2
  show a + (stdSimplexHomeomorphUnitInterval s : ℝ) * (b - a) ∈ uIcc a b
  rw [mem_uIcc]
  rcases le_total a b with h | h
  · left
    constructor <;> nlinarith [ht.1, ht.2]
  · right
    constructor <;> nlinarith [ht.1, ht.2]

/-- The projection to the circle of the straight path from `a` to `b` stays in the image of the
interval between `a` and `b`. -/
theorem range_coeMap_comp_segment (a b : ℝ) :
    range (coeMap.comp (segment a b)) ⊆ ((↑) : ℝ → UnitAddCircle) '' uIcc a b := by
  rintro _ ⟨s, rfl⟩
  exact ⟨segment a b s, segment_mem_uIcc a b s, rfl⟩

/-- The projection to the circle of the straight path from `a` to `b` starts at the class of
`a`. -/
theorem coeMap_comp_segment_vertex_zero (a b : ℝ) :
    coeMap.comp (segment a b) (stdSimplex.vertex 0) = (a : UnitAddCircle) := by
  rw [ContinuousMap.comp_apply, segment_vertex_zero, coeMap_apply]

/-- The projection to the circle of the straight path from `a` to `b` ends at the class of
`b`. -/
theorem coeMap_comp_segment_vertex_one (a b : ℝ) :
    coeMap.comp (segment a b) (stdSimplex.vertex 1) = (b : UnitAddCircle) := by
  rw [ContinuousMap.comp_apply, segment_vertex_one, coeMap_apply]

/-- The class of a real number does not change when an integer is subtracted. -/
theorem coe_sub_intCast (t : ℝ) (k : ℤ) : ((t - k : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  have h := coeMap_add_intCast (t - k) k
  rw [sub_add_cancel] at h
  exact h.symm

/-- The projections to the circle of the legs `b → x` and `b' → x'` of two spiders of the line
differ, up to a boundary, by the projections of the paths `x → y → x'` and `b' → b`. -/
theorem exists_d_eq_coeMap_legs (b b' x y x' : ℝ) :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 2 1).hom w =
        simplexChain (coeMap.comp (segment b x)) - simplexChain (coeMap.comp (segment b' x')) +
          simplexChain (coeMap.comp (segment x y)) + simplexChain (coeMap.comp (segment y x')) +
          simplexChain (coeMap.comp (segment b' b)) := by
  obtain ⟨w1, hw1⟩ := exists_d_eq_coeMap_triangle b x y
  obtain ⟨w2, hw2⟩ := exists_d_eq_coeMap_triangle b' b y
  obtain ⟨w3, hw3⟩ := exists_d_eq_coeMap_triangle b' y x'
  refine ⟨-(w1 + w2 + w3), ?_⟩
  rw [map_neg, map_add, map_add, hw1, hw2, hw3]
  abel

/-- The class of a real number strictly between `p` and `p + 1` is not the class of `p`. -/
theorem coe_ne_coe_of_mem_Ioo {p t : ℝ} (ht : t ∈ Ioo p (p + 1)) :
    (t : UnitAddCircle) ≠ (p : UnitAddCircle) := fun h =>
  ht.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := p) ⟨ht.1.le, ht.2⟩
    ⟨le_rfl, lt_add_one p⟩).1 h)

/-- The complement of a point of the circle `ℝ / ℤ` is contractible: it is an open interval. -/
theorem contractibleSpace_compl_singleton (q : UnitAddCircle) :
    ContractibleSpace ↥({q}ᶜ : Set UnitAddCircle) :=
  haveI := Manifold.FlatTorus.contractibleSpace_compl_singleton (toFlatTorus q)
  (toFlatTorus.subtype (p := fun y => y ∈ ({q}ᶜ : Set UnitAddCircle))
    (q := fun y => y ∈ ({toFlatTorus q}ᶜ : Set (Manifold.FlatTorus 1)))
    fun _ => not_congr toFlatTorus.injective.eq_iff.symm).contractibleSpace

section Lift

variable [cw : Topology.CWComplex (univ : Set UnitAddCircle)]
  [fin : Topology.RelCWComplex.Finite (univ : Set UnitAddCircle)]

/-- The Euler chain of a finite CW structure on the circle `ℝ / ℤ` given by real numbers `x c`
whose classes lie in the open cells `c`: the projection of the spider of the line with centre
`b` and with a leg to each `x c`. -/
noncomputable def liftEulerChain (b : ℝ) (x : (Σ n, cell (univ : Set UnitAddCircle) n) → ℝ)
    (hx : ∀ c, ((x c : ℝ) : UnitAddCircle) ∈ openCell c.1 c.2)
    (hχ : signedCellSum (fun _ : Σ n, cell (univ : Set UnitAddCircle) n => (1 : ℤ)) = 0) :
    EulerChain UnitAddCircle where
  chain := signedCellSum fun c => simplexChain (coeMap.comp (segment b (x c)))
  point c := ((x c : ℝ) : UnitAddCircle)
  point_mem := hx
  d_chain := by
    have h0 : signedCellSum (fun _ : Σ n, cell (univ : Set UnitAddCircle) n => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1)) ((b : ℝ) : UnitAddCircle))) = 0 := by
      rw [signedCellSum_const, hχ, zero_smul]
    have hA : signedCellSum (fun c : Σ n, cell (univ : Set UnitAddCircle) n => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1))
          (coeMap.comp (segment b (x c)) (stdSimplex.vertex 1)))) =
        signedCellSum fun c => simplexChain
          (ContinuousMap.const (stdSimplex ℝ (Fin 1)) ((x c : ℝ) : UnitAddCircle)) :=
      congrArg signedCellSum (funext fun c => congrArg
        (fun y => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) y))
        (coeMap_comp_segment_vertex_one b (x c)))
    have hB : signedCellSum (fun c : Σ n, cell (univ : Set UnitAddCircle) n => simplexChain
        (ContinuousMap.const (stdSimplex ℝ (Fin 1))
          (coeMap.comp (segment b (x c)) (stdSimplex.vertex 0)))) = 0 :=
      (congrArg signedCellSum (funext fun c => congrArg
        (fun y => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) y))
        (coeMap_comp_segment_vertex_zero b (x c)))).trans h0
    exact (d_signedCellSum_simplexChain fun c => coeMap.comp (segment b (x c))).trans
      ((congrArg₂ (· - ·) hA hB).trans (sub_zero _))

/-- The Euler structure of `liftEulerChain` does not change when the centre is moved, when each
lift is moved along a segment whose projection stays in its open cell, and when the lifts are
translated by integers `k c` whose alternating sum over the cells vanishes. -/
theorem mk_liftEulerChain_eq_of_shift (b b' : ℝ)
    (x x' : (Σ n, cell (univ : Set UnitAddCircle) n) → ℝ)
    (hx : ∀ c, ((x c : ℝ) : UnitAddCircle) ∈ openCell c.1 c.2)
    (hx' : ∀ c, ((x' c : ℝ) : UnitAddCircle) ∈ openCell c.1 c.2)
    (hχ : signedCellSum (fun _ : Σ n, cell (univ : Set UnitAddCircle) n => (1 : ℤ)) = 0)
    (k : (Σ n, cell (univ : Set UnitAddCircle) n) → ℤ) (hk : signedCellSum k = 0)
    (hseg : ∀ c, ((↑) : ℝ → UnitAddCircle) '' uIcc (x c) (x' c - k c) ⊆ openCell c.1 c.2) :
    EulerStructure.mk (liftEulerChain b x hx hχ) =
      EulerStructure.mk (liftEulerChain b' x' hx' hχ) := by
  rw [EulerStructure.mk_eq_mk_iff]
  -- the paths inside the cells are the projections of the segments from `x c` to `x' c - k c`
  have hv0 : ∀ c, coeMap.comp (segment (x c) (x' c - k c)) (stdSimplex.vertex 0) =
      (liftEulerChain b x hx hχ).point c := fun c => coeMap_comp_segment_vertex_zero _ _
  have hv1 : ∀ c, coeMap.comp (segment (x c) (x' c - k c)) (stdSimplex.vertex 1) =
      (liftEulerChain b' x' hx' hχ).point c := fun c =>
    (coeMap_comp_segment_vertex_one _ _).trans (coe_sub_intCast _ _)
  obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _
    ((liftEulerChain b x hx hχ).d_sub_add_signedCellSum (liftEulerChain b' x' hx' hχ) _ hv0 hv1)
  refine ⟨fun c => coeMap.comp (segment (x c) (x' c - k c)),
    fun c => (range_coeMap_comp_segment _ _).trans (hseg c), hv0, hv1, z, hz, ?_⟩
  -- the projections of the segments from `x' c - k c` to `x' c` are cycles of class `k c`
  choose zk hzk hzk' using fun c => exists_cycles_coeMap_comp (segment (x' c - k c) (x' c)) (k c)
    (by rw [segment_vertex_zero, segment_vertex_one, sub_add_cancel])
  -- their alternating sum is homologous to zero
  have hW : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom
        (signedCellSum zk) = 0 := by
    apply homologyOneEquiv.injective
    have h := map_signedCellSum (homologyOneEquiv.toLinearMap ∘ₗ
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ
          1).hom).toAddMonoidHom zk
    exact (h.trans ((congrArg signedCellSum (funext hzk')).trans hk)).trans
      (map_zero homologyOneEquiv).symm
  -- the sum of the two cycles is a boundary
  have hzW : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom
        (z + signedCellSum zk) = 0 := by
    rw [Torsion.homologyπ_eq_zero_iff]
    have hi := map_signedCellSum ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles
        1).hom.toAddMonoidHom zk
    have hT : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom
          (z + signedCellSum zk) =
        signedCellSum fun c => simplexChain (coeMap.comp (segment b (x c))) -
          simplexChain (coeMap.comp (segment b' (x' c))) +
          simplexChain (coeMap.comp (segment (x c) (x' c - k c))) +
          simplexChain (coeMap.comp (segment (x' c - k c) (x' c))) +
          simplexChain (coeMap.comp (segment b' b)) := by
      rw [signedCellSum_add, signedCellSum_add, signedCellSum_add, signedCellSum_sub,
        signedCellSum_const, hχ, zero_smul, add_zero, map_add, hz]
      congr 1
      exact hi.trans (congrArg signedCellSum (funext hzk))
    rw [hT]
    exact signedCellSum_mem_range_d _ fun c => exists_d_eq_coeMap_legs _ _ _ _ _
  rw [map_add, hW, add_zero] at hzW
  exact hzW

/-- An alternating sum over the cells of chains of singular 1-simplices which all lie in a subset
`U` of the circle is the image of a singular chain of `U`. -/
theorem exists_map_eq_signedCellSum_simplexChain (U : Set UnitAddCircle)
    (σ : (Σ n, cell (univ : Set UnitAddCircle) n) → C(stdSimplex ℝ (Fin 2), UnitAddCircle))
    (h : ∀ c, range (σ c) ⊆ U) :
    ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥U)).X 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, UnitAddCircle)))).f 1).hom ζ =
        signedCellSum fun c => simplexChain (σ c) := by
  refine ⟨signedCellSum fun c => simplexChain
    (⟨fun w => ⟨σ c w, h c ⟨w, rfl⟩⟩, by fun_prop⟩ : C(stdSimplex ℝ (Fin 2), U)), ?_⟩
  refine (map_signedCellSum ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, UnitAddCircle)))).f 1).hom.toAddMonoidHom
        _).trans (congrArg signedCellSum (funext fun c => ?_))
  exact map_simplexChain _ _

/-- An Euler chain carried by a set that misses the class of `p`, whose points have the lifts
`x c` in the interval from `p` to `p + 1`, defines the Euler structure of these lifts. -/
theorem mk_eq_mk_liftEulerChain_of_notMem (ξ : EulerChain UnitAddCircle) {A : Set UnitAddCircle}
    (hξ : ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥A)).X 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, UnitAddCircle)))).f 1).hom ζ =
        ξ.chain)
    (p : ℝ) (hp : ((p : ℝ) : UnitAddCircle) ∉ A) (b : ℝ) (hb : b ∈ Ioo p (p + 1))
    (x : (Σ n, cell (univ : Set UnitAddCircle) n) → ℝ) (hxI : ∀ c, x c ∈ Ioo p (p + 1))
    (hxp : ∀ c, ξ.point c = ((x c : ℝ) : UnitAddCircle))
    (hx : ∀ c, ((x c : ℝ) : UnitAddCircle) ∈ openCell c.1 c.2)
    (hχ : signedCellSum (fun _ : Σ n, cell (univ : Set UnitAddCircle) n => (1 : ℤ)) = 0) :
    EulerStructure.mk ξ = EulerStructure.mk (liftEulerChain b x hx hχ) := by
  have hpt : ξ.point = (liftEulerChain b x hx hχ).point := funext hxp
  refine Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range hpt ?_)
  have := contractibleSpace_compl_singleton ((p : ℝ) : UnitAddCircle)
  obtain ⟨ζ, hζ⟩ := hξ
  obtain ⟨ζ', hζ'⟩ := exists_map_eq_of_subset
    (U := ({((p : ℝ) : UnitAddCircle)}ᶜ : Set UnitAddCircle))
    (fun q hq => fun h => hp (mem_singleton_iff.1 h ▸ hq)) ζ
  obtain ⟨η, hη⟩ := exists_map_eq_signedCellSum_simplexChain
    ({((p : ℝ) : UnitAddCircle)}ᶜ : Set UnitAddCircle) (fun c => coeMap.comp (segment b (x c)))
    (fun c => by
      rintro _ ⟨s, rfl⟩
      exact coe_ne_coe_of_mem_Ioo
        (ordConnected_Ioo.uIcc_subset hb (hxI c) (segment_mem_uIcc b (x c) s)))
  have hchain : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥({((p : ℝ) : UnitAddCircle)}ᶜ : Set UnitAddCircle), UnitAddCircle)))).f 1).hom
          (ζ' - η) = ξ.chain - (liftEulerChain b x hx hχ).chain := by
    rw [map_sub, hζ', hζ, hη]
    rfl
  obtain ⟨w, hw⟩ := exists_d_eq_map_of_d_map_eq_zero
    ({((p : ℝ) : UnitAddCircle)}ᶜ : Set UnitAddCircle) (ζ' - η)
    (by rw [hchain, map_sub, ξ.d_chain, (liftEulerChain b x hx hχ).d_chain, hpt, sub_self])
  exact ⟨w, hw.trans hchain⟩

end Lift

/-- For a cellular subdivision `cw'` of `cw`, the Euler structure of lifts `x'` for `cw'` is the
image of the Euler structure of lifts `x` for `cw`, when every lift `x' c'` is joined to a lift
`x c` by a segment of the line whose projection stays in the open cell `c` of `cw`. -/
theorem isSubdivisionImage_liftEulerChain
    {cw' cw : Topology.CWComplex (univ : Set UnitAddCircle)}
    {fin' : @Topology.RelCWComplex.Finite _ _ (univ : Set UnitAddCircle) ∅
      (@Topology.CWComplex.instRelCWComplex _ _ _ cw')}
    {fin : @Topology.RelCWComplex.Finite _ _ (univ : Set UnitAddCircle) ∅
      (@Topology.CWComplex.instRelCWComplex _ _ _ cw)}
    (hsub : IsSubdivision cw' cw) (b b' : ℝ)
    (x : (Σ n, cw.cell n) → ℝ) (x' : (Σ n, cw'.cell n) → ℝ)
    (hx : ∀ c : Σ n, cw.cell n, ((x c : ℝ) : UnitAddCircle) ∈ cw.map c.1 c.2 '' ball 0 1)
    (hχ : @signedCellSum _ _ cw _ _ (fun _ : Σ n, cw.cell n => (1 : ℤ)) = 0)
    (hx' : ∀ c : Σ n, cw'.cell n, ((x' c : ℝ) : UnitAddCircle) ∈ cw'.map c.1 c.2 '' ball 0 1)
    (hχ' : @signedCellSum _ _ cw' _ _ (fun _ : Σ n, cw'.cell n => (1 : ℤ)) = 0)
    (hseg : ∀ c' : Σ n, cw'.cell n, ∃ c : Σ n, cw.cell n,
      ((↑) : ℝ → UnitAddCircle) '' uIcc (x c) (x' c') ⊆ cw.map c.1 c.2 '' ball 0 1) :
    EulerStructure.IsSubdivisionImage
      (EulerStructure.mk (cw := cw) (fin := fin)
        (liftEulerChain (cw := cw) (fin := fin) b x hx hχ))
      (EulerStructure.mk (cw := cw') (fin := fin')
        (liftEulerChain (cw := cw') (fin := fin') b' x' hx' hχ')) := by
  -- an Euler chain of the subdivision with the points of `x'`, image of the chain of `x`
  obtain ⟨ξ₀, γ, hp₀, hγ, hc₀⟩ := @EulerChain.exists_subdivision UnitAddCircle _ _ cw' cw fin' fin
    hsub (liftEulerChain (cw := cw) (fin := fin) b x hx hχ)
    (fun c' => ((x' c' : ℝ) : UnitAddCircle)) hx'
  refine ⟨hsub, liftEulerChain (cw := cw) (fin := fin) b x hx hχ, ξ₀, γ, rfl, ?_, hγ, hc₀⟩
  choose par hγr hγ0 hγ1 using hγ
  -- the segment from the lift of the cell that carries the path `γ c'` stays in that cell
  have hpar : ∀ c' : Σ n, cw'.cell n, ((↑) : ℝ → UnitAddCircle) '' uIcc (x (par c')) (x' c') ⊆
      cw.map (par c').1 (par c').2 '' ball 0 1 := by
    intro c'
    obtain ⟨c, hc⟩ := hseg c'
    have e1 : c = par c' := by
      by_contra hne
      have hd := @RelCWComplex.disjoint_openCell_of_ne UnitAddCircle _ univ ∅
        (@instRelCWComplex UnitAddCircle _ univ cw) _ _ _ _ hne
      refine Set.disjoint_left.1 hd (hc ⟨x' c', right_mem_uIcc, rfl⟩) ?_
      rw [← hp₀ c', ← hγ1]
      exact hγr c' ⟨_, rfl⟩
    exact e1 ▸ hc
  -- the two Euler chains of the subdivision have the same points; their difference bounds
  refine Quot.sound (@EulerChain.isQuotient_zero_of_sub_mem_range UnitAddCircle _ cw' fin'
    (liftEulerChain (cw := cw') (fin := fin') b' x' hx' hχ') ξ₀
    (funext fun c' => (hp₀ c').symm) ?_)
  have htri : ∀ c' : Σ n, cw'.cell n,
      simplexChain (coeMap.comp (segment b' (x' c'))) -
        simplexChain (coeMap.comp (segment b (x (par c')))) - simplexChain (γ c') -
        simplexChain (coeMap.comp (segment b' b)) ∈
      LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).d 2 1).hom := by
    intro c'
    have hU := @RelCWComplex.contractibleSpace_openCell UnitAddCircle _ univ ∅
      (@instRelCWComplex UnitAddCircle _ univ cw) (par c').1 (par c').2
    obtain ⟨w0, hw0⟩ := exists_d_eq_simplexChain_sub
      (@RelCWComplex.openCell UnitAddCircle _ univ ∅ (@instRelCWComplex UnitAddCircle _ univ cw)
        (par c').1 (par c').2) (γ c') (coeMap.comp (segment (x (par c')) (x' c'))) (hγr c')
      ((range_coeMap_comp_segment _ _).trans (hpar c'))
      ((hγ0 c').trans (coeMap_comp_segment_vertex_zero _ _).symm)
      (((hγ1 c').trans (hp₀ c')).trans (coeMap_comp_segment_vertex_one _ _).symm)
    obtain ⟨w1, hw1⟩ := exists_d_eq_coeMap_triangle b (x (par c')) (x' c')
    obtain ⟨w2, hw2⟩ := exists_d_eq_coeMap_triangle b' b (x' c')
    refine ⟨w1 + w2 - w0, ?_⟩
    rw [map_sub, map_add, hw0, hw1, hw2]
    abel
  have hsum := @signedCellSum_mem_range_d UnitAddCircle _ cw' _ htri
  have hA := EulerChain.signedCellSum_eq_of_chain_eq
    (liftEulerChain (cw := cw) (fin := fin) b x hx hχ) ξ₀ γ par hγ0 hγ1 hc₀
    (fun c => simplexChain (coeMap.comp (segment b (x c))))
  have h0 : @signedCellSum UnitAddCircle _ cw' _ _
      (fun _ => simplexChain (coeMap.comp (segment b' b))) = 0 :=
    (@signedCellSum_const UnitAddCircle _ cw' fin' _ _ _).trans
      ((congrArg (fun n : ℤ => n • simplexChain (coeMap.comp (segment b' b))) hχ').trans
        (zero_smul ℤ _))
  have hgoal : @EulerChain.chain UnitAddCircle _ cw' fin'
      (liftEulerChain (cw := cw') (fin := fin') b' x' hx' hχ') -
        @EulerChain.chain UnitAddCircle _ cw' fin' ξ₀ =
      @signedCellSum UnitAddCircle _ cw' _ _ (fun c' =>
        simplexChain (coeMap.comp (segment b' (x' c'))) -
          simplexChain (coeMap.comp (segment b (x (par c')))) - simplexChain (γ c') -
          simplexChain (coeMap.comp (segment b' b))) := by
    rw [@signedCellSum_sub UnitAddCircle _ cw' fin', @signedCellSum_sub UnitAddCircle _ cw' fin',
      @signedCellSum_sub UnitAddCircle _ cw' fin', h0, sub_zero, hc₀, sub_sub]
    exact congrArg₂ (· - ·) rfl (congrArg₂ (· + ·) hA rfl)
  rw [hgoal]
  exact hsum

/-- On the circle with one vertex and one edge, the Euler structure of the spider of the line
with centre `1` is that of the lifts `1` of the vertex and `1 / 2` of the edge. -/
theorem mk_spiderEulerChain_eq (b : ℝ)
    (hx : ∀ c : Σ n, cwComplex.cell n, (((if c.1 = 0 then 1 else 2⁻¹ : ℝ) : ℝ) : UnitAddCircle) ∈
      cwComplex.map c.1 c.2 '' ball 0 1)
    (hχ : @signedCellSum _ _ cwComplex _ _ (fun _ : Σ n, cwComplex.cell n => (1 : ℤ)) = 0) :
    EulerStructure.mk (cw := cwComplex) (fin := finite_cwComplex) spiderEulerChain =
      EulerStructure.mk (cw := cwComplex) (fin := finite_cwComplex)
        (liftEulerChain (cw := cwComplex) (fin := finite_cwComplex) b
          (fun c => if c.1 = 0 then 1 else 2⁻¹) hx hχ) := by
  have h1 : spiderEulerChain = liftEulerChain (cw := cwComplex) (fin := finite_cwComplex) 1
      (fun c => if c.1 = 0 then 1 else 2⁻¹) hx hχ := by
    apply @EulerChain.eq_of_chain_eq UnitAddCircle _ cwComplex finite_cwComplex
    exact (signedCellSum_eq (fun c : Σ n, cwComplex.cell n =>
      simplexChain (coeMap.comp (segment 1 (if c.1 = 0 then 1 else 2⁻¹))))).symm
  rw [h1]
  exact @mk_liftEulerChain_eq_of_shift cwComplex finite_cwComplex 1 b _ _ hx hx hχ (fun _ => 0)
    (@signedCellSum_zero UnitAddCircle _ cwComplex ℤ _) (fun c => by
      rintro _ ⟨t, ht, rfl⟩
      rw [Int.cast_zero, sub_zero, uIcc_self, mem_singleton_iff] at ht
      rw [ht]
      exact hx c)

end UnitAddCircle
