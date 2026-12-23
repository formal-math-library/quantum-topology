/-
The standard diagrams of the Hopf link and the extreme states of their cubes.
-/
import Canon.Lemmas.BarNatan.CubeGrading

/-!
# The Hopf link: the extreme states of its cube

The standard diagram of the Hopf link has two crossings; its smoothings at the bottom and at the
top of the cube have two loops and the two smoothings in between have one loop, so that the
four edge cobordisms are saddles of degree `-1`.  For the complex of abelian groups that
Khovanov's topological field theory makes of its cube this gives:

* `BarNatan.hopfLink_top`: at the top of the cube the state in which both loops carry `v₊`, of
  degree `2`, is not a boundary;
* `BarNatan.hopfLink_bottom`: at the bottom of the cube the state in which both loops carry
  `v₋`, of degree `-2`, is a nonzero cycle;
* `BarNatan.hopfLink_eq_zero`: no nonzero chain is homogeneous of a degree beyond `±2`;
* `BarNatan.hopfLink_eq_zero_of_d_eq_zero`: at the bottom of the cube no nonzero multiple of the
  state in which both loops carry `v₊` is a cycle.

For the homology this gives the classes of the homogeneous cycles at the two ends of the cube:
`BarNatan.hopfLink_map_comap_top`, `BarNatan.hopfLink_map_comap_bottom`,
`BarNatan.hopfLink_map_comap_eq_bot` and `BarNatan.hopfLink_map_comap_bottom_eq_bot`.
-/

open CategoryTheory

namespace BarNatan

/-- The standard diagram of the Hopf link: two closed curves that cross twice, each passing over
the other once.  The first curve runs through the darts `0` and `2` of both crossings, the second
through the darts `1` and `3`.  The four regions are bigons, and the base point of the disk lies
in the region `0`. -/
def hopfCode : TangleDiagram 0 :=
  TangleDiagram.ofTable 0 2 ![6, 5, 4, 7, 2, 1, 0, 3] ![false, true] 4 ![0, 1, 2, 3, 3, 2, 1, 0] 0

/-- The standard diagram of the Hopf link, directed so that both crossings are positive
(`true`) or, with the second curve reversed, so that both crossings are negative (`false`). -/
def hopfLink (b : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram := hopfCode
  start := Sum.elim (fun q => q.elim0) (fun y =>
    (if b then ![![false, false, true, true], ![false, true, true, false]]
      else ![![false, true, true, false], ![false, false, true, true]]) y.1 y.2)
  start_pair := by revert b; decide
  start_opp := by revert b; decide
  start_outer := by revert b; decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The positive Hopf diagram has two positive crossings and the negative one two negative
crossings. -/
theorem hopfLink_numPositive : (hopfLink true).numPositive = 2 ∧
    (hopfLink true).numNegative = 0 ∧ (hopfLink false).numPositive = 0 ∧
    (hopfLink false).numNegative = 2 := by
  decide

set_option maxRecDepth 100000 in
/-- The smoothings of the Hopf diagram: two loops at the bottom and at the top of the cube, at
most two loops everywhere. -/
theorem hopfCode_card_loop : ∀ t : hopfCode.State,
    Fintype.card (hopfCode.smoothing t).Loop ≤ 2 ∧
      (cubeHeight t ≠ 1 → Fintype.card (hopfCode.smoothing t).Loop = 2) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The edge cobordisms of the Hopf diagram are saddles between one loop and two loops. -/
theorem hopfCode_degree : ∀ t t' : hopfCode.State, IsCubeEdge t t' →
    (Fintype.card (hopfCode.smoothing t).Loop : ℤ) + (hopfCode.cubeCob t t').degree < 2 ∧
      (Fintype.card (hopfCode.smoothing t').Loop : ℤ) + (hopfCode.cubeCob t t').degree < 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The two saddles out of the bottom smoothing of the Hopf diagram merge its two loops: the
state in which both carry `v₊` goes to the state in which the loop carries `v₊`. -/
theorem hopfCode_khovanovEntry_bottom : ∀ t : hopfCode.State,
    IsCubeEdge (fun _ => false) t →
      (hopfCode.cubeCob (fun _ => false) t).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- The bottom of the cube of the Hopf diagram is a single state, and it has an edge to the
state in which the first crossing is smoothed the other way. -/
theorem hopfCode_bottom : (∀ u : hopfCode.State, cubeHeight u = 0 → ∀ c, u c = false) ∧
    IsCubeEdge (fun _ => false : hopfCode.State) (fun c => decide ((c : ℕ) = 0)) := by
  decide

variable (b : Bool) (h : IsCommCube (hopfLink b).cubeEdgeMap)
  (lo : LinearOrder (hopfLink b).Crossing) (so : LinearOrder (hopfLink b).State)

/-- The Hopf diagram has two crossings. -/
theorem hopfLink_card_crossing : (Fintype.card (hopfLink b).Crossing : ℤ) = 2 := by
  exact_mod_cast Fintype.card_fin 2

/-- The height of a state of the Hopf diagram in the layer of degree `i`. -/
theorem hopfLink_cubeHeight_of_mem {shift i : ℤ} {t : (hopfLink b).State}
    (ht : t ∈ cubeLayer (hopfLink b).Crossing shift i) : (cubeHeight t : ℤ) = i + shift :=
  (Finset.mem_filter.1 ht).2

/-- **The top of the Hopf cube.**  In the degree `i` of the top of the cube the state in which
both loops carry `v₊` is homogeneous of degree `2` and is not a boundary. -/
theorem hopfLink_top (shift j i : ℤ) (hji : j + 1 = i) (hi : i + shift = 2) :
    ∃ z : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).X i,
      (∀ p, (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))) p).hom z ∈
        (khovanovTQFT.obj (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))).part
          2) ∧
      z ∉ LinearMap.range ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)
        ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).d j i).hom := by
  subst hji
  refine exists_chain_notMem_range_d (hopfLink b) h lo so shift j 2 ⟨fun _ => true, ?_⟩
    (fun t ht => ?_) fun t t' _ he => (hopfCode_degree t t' he).1
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hi]
    rfl
  · have h1 : cubeHeight t = 2 := by
      exact_mod_cast (hopfLink_cubeHeight_of_mem b ht).trans hi
    have h2 := (hopfCode_card_loop t).2 (h1.trans_ne (by decide))
    exact_mod_cast h2

/-- **The bottom of the Hopf cube.**  In the degree `i` of the bottom of the cube the state in
which both loops carry `v₋` is a nonzero cycle that is homogeneous of degree `-2`. -/
theorem hopfLink_bottom (shift i : ℤ) (hi : i + shift = 0) :
    ∃ z : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).X i,
      z ≠ 0 ∧
      (∀ p, (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))) p).hom z ∈
        (khovanovTQFT.obj (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))).part
          (-2)) ∧
      ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).d i
          (i + 1)).hom z = 0 := by
  refine exists_chain_d_eq_zero (hopfLink b) h lo so shift i 2 ⟨fun _ => false, ?_⟩
    (fun t ht => ?_) fun t _ t' he => (hopfCode_degree t t' he).2
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hi]
    rfl
  · have h1 : cubeHeight t = 0 := by
      exact_mod_cast (hopfLink_cubeHeight_of_mem b ht).trans hi
    have h2 := (hopfCode_card_loop t).2 (h1.trans_ne (by decide))
    exact_mod_cast h2

/-- **Nothing beyond the degrees `±2`.**  A chain of the Hopf cube all of whose components are
homogeneous of a degree `q` with `|q| > 2` vanishes. -/
theorem hopfLink_eq_zero (shift i q : ℤ) (hq : 2 < |q|)
    (z : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).X i)
    (hz : ∀ p, (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))) p).hom z ∈
      (khovanovTQFT.obj (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))).part q) :
    z = 0 :=
  eq_zero_of_forall_π_mem_part (hopfLink b) h lo so shift i q
    (fun t _ => lt_of_le_of_lt (by exact_mod_cast (hopfCode_card_loop t).1) hq) z hz

/-- **The bottom of the Hopf cube, highest degree.**  In the degree `i` of the bottom of the cube
a cycle all of whose components are homogeneous of degree `2` vanishes: the state in which both
loops carry `v₊` is merged to the state in which the one loop carries `v₊`. -/
theorem hopfLink_eq_zero_of_d_eq_zero (shift i : ℤ) (hi : i + shift = 0)
    (z : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).X i)
    (hz : ∀ p, (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))) p).hom z ∈
      (khovanovTQFT.obj (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))).part 2)
    (hd : ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).d i
        (i + 1)).hom z = 0) : z = 0 := by
  have h2 : ((Fintype.card ((hopfLink b).smoothing fun _ => false).Loop : ℕ) : ℤ) = 2 := by
    exact_mod_cast (hopfCode_card_loop fun _ => false).2 (by decide)
  refine eq_zero_of_d_eq_zero_of_forall_π_mem_part (hopfLink b) h lo so shift i
    (fun _ => false) (fun c => decide ((c : ℕ) = 0))
    (fun u hu => funext fun c => hopfCode_bottom.1 u ?_ c) hopfCode_bottom.2
    ((hopfCode_khovanovEntry_bottom _ hopfCode_bottom.2).trans_ne one_ne_zero) z
    (fun p => ?_) hd
  · exact_mod_cast (hopfLink_cubeHeight_of_mem b hu).trans hi
  · rw [h2]
    exact hz p

/-- **The top of the Hopf cube, in homology.**  In the degree `i` of the top of the cube the
classes of the cycles that are homogeneous of degree `2` do not all vanish. -/
theorem hopfLink_map_comap_top (shift j i : ℤ) (hji : j + 1 = i) (hi : i + shift = 2) :
    ((⨅ p : Fin (cubeLayer (hopfLink b).Crossing shift i).card, Submodule.comap
        (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))) p).hom
        ((khovanovTQFT.obj (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))).part
          2)).comap
      ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).iCycles i).hom).map
      ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).homologyπ i).hom ≠ ⊥ := by
  obtain ⟨z, hz, hr⟩ := hopfLink_top b h lo so shift j i hji hi
  have hc := hopfLink_card_crossing b
  exact map_comap_ne_bot_of_notMem_range _ j i hji
    (cubeComplex_d_eq_zero_of_tgt (hopfLink b) h lo so shift i (i + 1) (Or.inr (by omega))) _ z
    ((mem_iInf_comap_π_iff _ _ _).2 hz) hr

/-- **The bottom of the Hopf cube, in homology.**  In the degree `i` of the bottom of the cube
the classes of the cycles that are homogeneous of degree `-2` do not all vanish. -/
theorem hopfLink_map_comap_bottom (shift i : ℤ) (hi : i + shift = 0) :
    ((⨅ p : Fin (cubeLayer (hopfLink b).Crossing shift i).card, Submodule.comap
        (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))) p).hom
        ((khovanovTQFT.obj (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))).part
          (-2))).comap
      ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).iCycles i).hom).map
      ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).homologyπ i).hom ≠ ⊥ := by
  obtain ⟨z, hz0, hz, hd⟩ := hopfLink_bottom b h lo so shift i hi
  exact map_comap_ne_bot_of_d_eq_zero _ (i - 1) i (by omega)
    (cubeComplex_d_eq_zero_of_src (hopfLink b) h lo so shift (i - 1) i (Or.inl (by omega))) _ z
    ((mem_iInf_comap_π_iff _ _ _).2 hz) hz0 hd

/-- **Nothing beyond the degrees `±2`, in homology.**  No nonzero class of the homology of the
Hopf cube is the class of a cycle that is homogeneous of a degree `q` with `|q| > 2`. -/
theorem hopfLink_map_comap_eq_bot (shift i q : ℤ) (hq : 2 < |q|) :
    ((⨅ p : Fin (cubeLayer (hopfLink b).Crossing shift i).card, Submodule.comap
        (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))) p).hom
        ((khovanovTQFT.obj (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))).part
          q)).comap
      ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).iCycles i).hom).map
      ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).homologyπ i).hom = ⊥ :=
  map_comap_eq_bot _ i _ fun z hz =>
    hopfLink_eq_zero b h lo so shift i q hq z ((mem_iInf_comap_π_iff _ _ _).1 hz)

/-- **The bottom of the Hopf cube, highest degree, in homology.**  In the degree `i` of the
bottom of the cube no nonzero class is the class of a cycle that is homogeneous of degree `2`:
the state in which both loops carry `v₊` is not a cycle. -/
theorem hopfLink_map_comap_bottom_eq_bot (shift i : ℤ) (hi : i + shift = 0) :
    ((⨅ p : Fin (cubeLayer (hopfLink b).Crossing shift i).card, Submodule.comap
        (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))) p).hom
        ((khovanovTQFT.obj (Cob3l.of ((hopfLink b).smoothing (cubeVertex so shift i p)))).part
          2)).comap
      ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).iCycles i).hom).map
      ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (cubeComplex (hopfLink b).cubeEdgeMap h lo so shift)).homologyπ i).hom = ⊥ :=
  map_comap_eq_bot_of_d_eq_zero _ i _ fun z hz hd =>
    hopfLink_eq_zero_of_d_eq_zero b h lo so shift i hi z ((mem_iInf_comap_π_iff _ _ _).1 hz) hd

end BarNatan
