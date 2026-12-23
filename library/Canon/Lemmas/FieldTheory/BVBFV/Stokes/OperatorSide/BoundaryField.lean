/-
The graphs with one boundary field differentiated.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.GraphTransport
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.Local

/-!
# A boundary field differentiated

On the list of variables with one composite field replaced by its signed differential the graphs
are those of the list itself, and the integrand of a graph, with the sign of the derivation, is
the term of the differential of the integrand at that boundary vertex.

## Main definitions

* `BVBFV.setPositions`: the positions of a list with one entry changed.

## Main results

* `BVBFV.extDeriv_mem_sideForms`
* `BVBFV.graphIntegrand_set_raised`, `BVBFV.graphIntegrand_set_differential`

This file contains lemmas and auxiliary definitions only.
-/

open Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The differential of a form supported on a closed part is supported there. -/
theorem extDeriv_mem_sideForms {s : Set N} (hs : IsClosed s) {q : ℕ} (α : sideForms n N s q) :
    Manifold.extDeriv (𝓡 n) α.1 ∈ sideForms n N s (q + 1) :=
  ⟨α.2.1.extDeriv, fun y hy => by
    rw [extDeriv_congr_of_eqOn hs.isOpen_compl
      (η' := (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)) α.2.2 hy]
    exact congrFun (map_zero (extDerivLinear (𝓡 n) N q)) y⟩

/-- The signed differential, as a function on the boundary. -/
theorem signedDerivative_apply {s : Set N} (hs : IsClosed s) (r : ℤ) {q : ℕ}
    (α : sideForms n N s q) (y : N) :
    (signedDerivative s r q α).1 y =
      (((r.negOnePow : ℤˣ) : ℤ) : ℝ) • Manifold.extDeriv (𝓡 n) α.1 y := by
  rw [signedDerivative, dif_pos (extDeriv_mem_sideForms hs α)]
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {l : List (G.variables ι).Point}

/-- The positions of a list with one entry changed. -/
def setPositions (l : List (G.variables ι).Point) (a : ℕ) (z : (G.variables ι).Point) :
    Fin l.length ≃ Fin (l.set a z).length :=
  finCongr List.length_set.symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The entries of the changed list. -/
theorem get_setPositions (a c : Fin l.length) (z : (G.variables ι).Point) :
    (l.set a.1 z).get (setPositions l a.1 z c) = if c = a then z else l.get c := by
  simp [setPositions, List.getElem_set, Fin.ext_iff, eq_comm]

variable {a : Fin l.length} {z : (G.variables ι).Point}
  (hz : CompositeIndex.block? z.1 = CompositeIndex.block? (l.get a).1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hz in
/-- An entry keeps its word. -/
theorem block_setPositions (c : Fin l.length) :
    CompositeIndex.block? ((l.set a.1 z).get (setPositions l a.1 z c)).1 =
      CompositeIndex.block? (l.get c).1 := by
  rw [get_setPositions]
  split
  next h => rw [hz, h]
  next => rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hz in
/-- The boundary vertices keep their places. -/
theorem boundaryPositions_setPositions :
    boundaryPositions G (l.set a.1 z) = (boundaryPositions G l).map (setPositions l a.1 z) := by
  have hfin : List.finRange (l.set a.1 z).length =
      (List.finRange l.length).map (setPositions l a.1 z) := by
    apply List.ext_getElem <;> simp [setPositions]
  rw [boundaryPositions, boundaryPositions, hfin, List.filter_map]
  refine congrArg (List.map _) (List.filter_congr fun c _ => ?_)
  exact congrArg Option.isSome (block_setPositions hz c)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hz in
/-- The residual coordinates stay. -/
theorem residual_setPositions (ha : (CompositeIndex.block? (l.get a).1).isSome) (c : Fin l.length)
    (j : Bool × ι × G.Res) :
    ((l.set a.1 z).get (setPositions l a.1 z c)).1 = Sum.inl j ↔ (l.get c).1 = Sum.inl j := by
  rw [get_setPositions]
  split
  next h =>
    subst h
    refine ⟨fun h₁ => ?_, fun h₁ => ?_⟩
    · rw [h₁] at hz; rw [← hz] at ha; simp [CompositeIndex.block?] at ha
    · rw [h₁] at ha; simp [CompositeIndex.block?] at ha
  next => rfl

/-- The differential of the boundary field at a boundary vertex. -/
theorem slotDifferentialHom_boundary {k : ℕ} {τ : Fin k → V.Monomial}
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (b : Fin (boundaryCount G l))
    {inA : Bool} {I : {I : List ι // I ≠ []}} {q : ℕ}
    {α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q}
    (hla : l.get ((boundaryPositions G l).get b) = ⟨Sum.inr (inA, I, q), α⟩) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) :
    slotDifferentialHom P x y (Sum.inl (Sum.inr b)) =
      HomForm.comp (⟨q + 1, show EuclideanSpace ℝ (Fin n) [⋀^Fin (q + 1)]→L[ℝ] ℝ from
        Manifold.extDeriv (𝓡 n) α.1 (y b)⟩ : HomForm (EuclideanSpace ℝ (Fin n)))
        (boundaryProjection n b) := by
  suffices key : ∀ (Q : ℕ) (f : N → HomForm (EuclideanSpace ℝ (Fin n))) (hQ : ∀ y, (f y).1 = Q),
      (f = fun y => (⟨q, show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from α.1 y⟩ :
        HomForm (EuclideanSpace ℝ (Fin n)))) →
      (⟨Q + 1, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (Q + 1)]→L[ℝ] ℝ from
        Manifold.extDeriv (𝓡 n) (fun y => show EuclideanSpace ℝ (Fin n) [⋀^Fin Q]→L[ℝ] ℝ from
          castDegree (hQ y) (f y).2) (y b)).compContinuousLinearMap (boundaryProjection n b)⟩ :
        HomForm (ConfigurationVector n k (boundaryCount G l))) =
      HomForm.comp (⟨q + 1, show EuclideanSpace ℝ (Fin n) [⋀^Fin (q + 1)]→L[ℝ] ℝ from
        Manifold.extDeriv (𝓡 n) α.1 (y b)⟩ : HomForm (EuclideanSpace ℝ (Fin n)))
        (boundaryProjection n b) from
    key _ _ (boundaryForm_degree (isSome_block_boundaryPositions b))
      (funext fun y => by unfold boundaryForm; rw [hla])
  rintro Q f hQ rfl
  obtain rfl : q = Q := hQ (y b)
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degrees of the parameters of a graph add up to that of the list. -/
theorem degreeTotal_dataItems_graphSlots {k : ℕ} {τ : Fin k → V.Monomial}
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P) :
    degreeTotal (dataItems ((graphSlots V G τ l P).map (slotData P))) =
      (G.variables ι).listDegree l := by
  rw [degreeTotal_perm (perm_dataItems_graphSlots hP), degreeTotal, List.map_map,
    GradedSpace.listDegree]
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
  simp [parameterDegree]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degrees of the parameters before a position. -/
theorem degreeTotal_filter_lt {k : ℕ} {τ : Fin k → V.Monomial}
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    (a : ℕ) :
    degreeTotal ((dataItems ((graphSlots V G τ l P).map (slotData P))).filter fun p => p.2 < a) =
      (G.variables ι).listDegree (l.take a) := by
  rw [degreeTotal_perm ((perm_dataItems_graphSlots hP).filter _), List.filter_map]
  have hfilter : ((List.finRange l.length).filter
      ((fun p : ℤ × ℕ => decide (p.2 < a)) ∘ fun c : Fin l.length =>
        (parameterDegree l (some c), c.1))) = (List.finRange l.length).take a := by
    conv_lhs => rw [← List.take_append_drop a (List.finRange l.length)]
    rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      simp
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      rw [List.length_take] at hi
      simp
      omega
  rw [hfilter, degreeTotal, List.map_map, GradedSpace.listDegree]
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
  simp [parameterDegree]

variable {k : ℕ} {τ : Fin k → V.Monomial}

/-- **The factor of one variable differentiated**: if on the list with `z` at the position `a` the
factor of this variable is its differential times the sign of the parameter, the integrand of a
graph times the sign of the derivation is the term of the differential at that factor. -/
theorem graphIntegrand_set_raised
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    (hP' : IsGraph V G τ (l.set a.1 z)
      (graphTransport V (boundaryPositions_setPositions hz) (block_setPositions hz) τ P))
    (i : Fin (graphSlots V G τ l P).length) {s : GraphSlot V G τ l}
    (hi : (graphSlots V G τ l P).get i = s) (hsa : slotPosition P s = some a) {q : ℕ} {D : ℤ}
    (hdata0 : slotData P s = ((q : ℤ), some (D, a.1)))
    (hdata1 : slotData
        (graphTransport V (boundaryPositions_setPositions hz) (block_setPositions hz) τ P)
        (slotTransport V (boundaryPositions_setPositions hz) (block_setPositions hz) τ s) =
      ((q : ℤ) + 1, some (D - 1, a.1)))
    (x : Fin k → M) (y : Fin (boundaryCount G (l.set a.1 z)) → N)
    {T : ConfigurationVector n k (boundaryCount G l) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hd : slotDifferentialHom P x
      (y ∘ Fin.cast (boundaryCount_relabel (boundaryPositions_setPositions hz)).symm) s =
        ⟨q + 1, T⟩)
    (hs : slotHom (graphTransport V (boundaryPositions_setPositions hz) (block_setPositions hz) τ P)
        x y (slotTransport V (boundaryPositions_setPositions hz) (block_setPositions hz) τ s) =
      ⟨q + 1, ((D.negOnePow : ℤ) : ℝ) • T.compContinuousLinearMap
        (configurationCast n k (boundaryCount_relabel (boundaryPositions_setPositions hz)))⟩)
    (w : Fin (k * (n + 1) + boundaryCount G (l.set a.1 z) * n) →
      ConfigurationVector n k (boundaryCount G (l.set a.1 z))) :
    ((((G.variables ι).listDegree (l.take a.1)).negOnePow : ℤ) : ℂ) *
        graphIntegrand V G τ (l.set a.1 z)
          (graphTransport V (boundaryPositions_setPositions hz) (block_setPositions hz) τ P) x y w =
      differentialTerm P i x
        (y ∘ Fin.cast (boundaryCount_relabel (boundaryPositions_setPositions hz)).symm)
        (configurationCast n k (boundaryCount_relabel (boundaryPositions_setPositions hz)) ∘ w ∘
          Fin.cast (by rw [boundaryCount_relabel (boundaryPositions_setPositions hz)])) := by
  set hf := boundaryPositions_setPositions hz
  set hbl := block_setPositions hz
  set P' := graphTransport V hf hbl τ P with hP'def
  -- the slots before and after the one differentiated
  set pre := (graphSlots V G τ l P).take i.1 with hpre
  set post := (graphSlots V G τ l P).drop (i.1 + 1) with hpost
  have hsplit : graphSlots V G τ l P = pre ++ s :: post := by
    rw [← hi, hpre, hpost, List.get_eq_getElem, ← List.drop_eq_getElem_cons i.2,
      List.take_append_drop]
  have hne : ∀ u ∈ pre ++ post, ∀ c, slotPosition P u = some c → c ≠ a := by
    intro u hu c hc hca
    have hnd := nodup_slotPositions hP
    rw [hsplit] at hnd
    subst hca
    have hmem : c ∈ (pre ++ post).filterMap (slotPosition P) := List.mem_filterMap.mpr ⟨u, hu, hc⟩
    have hperm : ((pre ++ s :: post).filterMap (slotPosition P)).Perm
        (c :: (pre ++ post).filterMap (slotPosition P)) := by
      refine ((List.perm_middle).filterMap _).trans ?_
      simp [hsa]
    exact (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).1 hmem
  have hkeep : ∀ u ∈ pre ++ post, ∀ c, slotPosition P u = some c →
      (l.set a.1 z).get (setPositions l a.1 z c) = l.get c := fun u hu c hc => by
    rw [get_setPositions, if_neg (hne u hu c hc)]
  -- the data of the two products
  have hdata : ∀ u ∈ pre ++ post,
      slotData P' (slotTransport V hf hbl τ u) = slotData P u := fun u hu => by
    rw [slotData_relabel hf hbl u (fun h _ => graphTransport_apply hf hbl P h)
      fun c hc => congrArg Sigma.fst (hkeep u hu c hc)]
    rfl
  have hsign : graphSign P' = graphSign P *
      (((pre.map (slotData P)).map Prod.fst).sum + (G.variables ι).listDegree l - D +
          configurationDimension n k (boundaryCount G l) +
            (G.variables ι).listDegree (l.take a.1)).negOnePow := by
    rw [graphSign, graphSign, actionOrder_graphTransport hf hbl,
      graphSlots_graphTransport hf hbl, boundaryCount_relabel hf, hsplit, List.map_append,
      List.map_append, List.map_cons, List.map_cons, List.map_append, List.map_cons, List.map_map,
      List.map_map]
    rw [List.map_congr_left (l := pre) (f := slotData P' ∘ slotTransport V hf hbl τ)
        fun u hu => hdata u (List.mem_append_left _ hu),
      List.map_congr_left (l := post) (f := slotData P' ∘ slotTransport V hf hbl τ)
        fun u hu => hdata u (List.mem_append_right _ hu), hdata1,
      hdata0, dataSign_raise _ _ _ _ _ a.1 ?_]
    · rw [mul_assoc (sortingSign _), mul_comm (dataSign _ _) (Int.negOnePow _)]
      congr 3
      have htot := degreeTotal_dataItems_graphSlots hP
      have hlt := degreeTotal_filter_lt hP a.1
      rw [hsplit, List.map_append, List.map_cons, hdata0, dataItems_append, dataItems_cons]
        at htot hlt
      simp only [Option.toList_some, List.singleton_append, degreeTotal_append,
        List.filter_append, List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true,
        if_false] at htot hlt
      simp only [dataItems_append, List.filter_append, degreeTotal_append]
      simp only [degreeTotal, List.map_cons, List.sum_cons] at htot hlt ⊢
      linarith
    · intro p hp he
      obtain ⟨d, hd, hdp⟩ := List.mem_filterMap.mp hp
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
      simp only [slotData] at hdp
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hdp
      exact hne u (List.mem_append_left _ hu) c hc (Fin.ext he)
  -- the two products
  have hform : ((graphSlots V G τ (l.set a.1 z) P').map (slotHom P' x y)) =
      (pre.map fun u => (slotHom P x (y ∘ Fin.cast (boundaryCount_relabel hf).symm) u).comp
          (configurationCast n k (boundaryCount_relabel hf))) ++
        ⟨q + 1, ((D.negOnePow : ℤ) : ℝ) • T.compContinuousLinearMap
            (configurationCast n k (boundaryCount_relabel hf))⟩ ::
        (post.map fun u => (slotHom P x (y ∘ Fin.cast (boundaryCount_relabel hf).symm) u).comp
          (configurationCast n k (boundaryCount_relabel hf))) := by
    rw [graphSlots_graphTransport hf hbl, hsplit, List.map_append, List.map_cons,
      List.map_append, List.map_cons, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun u hu =>
        slotHom_relabel hf hbl (block_eq_none_of_isGraph hP) u
          (fun h _ => graphTransport_apply hf hbl P h) (hkeep u (List.mem_append_left _ hu)) x y
    congr 1
    exact List.map_congr_left fun u hu =>
      slotHom_relabel hf hbl (block_eq_none_of_isGraph hP) u
        (fun h _ => graphTransport_apply hf hbl P h) (hkeep u (List.mem_append_right _ hu)) x y
  rw [graphIntegrand_eq_graphSign P' hP', hform, wedgeValue_smul, hsign]
  simp only [differentialTerm]
  rw [hi, hd]
  have hwedge : wedgeValue ((pre.map fun u => (slotHom P x
          (y ∘ Fin.cast (boundaryCount_relabel hf).symm) u).comp
            (configurationCast n k (boundaryCount_relabel hf))) ++
          ⟨q + 1, T.compContinuousLinearMap (configurationCast n k (boundaryCount_relabel hf))⟩ ::
          (post.map fun u => (slotHom P x (y ∘ Fin.cast (boundaryCount_relabel hf).symm) u).comp
            (configurationCast n k (boundaryCount_relabel hf)))) w =
        wedgeValue (((graphSlots V G τ l P).map
          (slotHom P x (y ∘ Fin.cast (boundaryCount_relabel hf).symm))).set i.1 ⟨q + 1, T⟩)
          (configurationCast n k (boundaryCount_relabel hf) ∘ w ∘
            Fin.cast (by rw [boundaryCount_relabel hf])) := by
    have hlist : ((graphSlots V G τ l P).map
        (slotHom P x (y ∘ Fin.cast (boundaryCount_relabel hf).symm))).set i.1 ⟨q + 1, T⟩ =
        pre.map (slotHom P x (y ∘ Fin.cast (boundaryCount_relabel hf).symm)) ++
          ⟨q + 1, T⟩ :: post.map (slotHom P x (y ∘ Fin.cast (boundaryCount_relabel hf).symm)) := by
      refine (congrArg (fun T' => (List.map (slotHom P x
        (y ∘ Fin.cast (boundaryCount_relabel hf).symm)) T').set i.1 ⟨q + 1, T⟩) hsplit).trans ?_
      rw [List.map_append, List.map_cons]
      rw [List.set_append, if_neg (by simp [pre]), List.length_map,
        show i.1 - pre.length = 0 by simp [pre], List.set_cons_zero]
    rw [hlist, wedgeValue_congr_cast _ (show k * (n + 1) + boundaryCount G l * n =
      k * (n + 1) + boundaryCount G (l.set a.1 z) * n by rw [boundaryCount_relabel hf]) w,
      ← wedgeValue_map_comp, List.map_append, List.map_cons, List.map_map, List.map_map]
    rfl
  rw [hwedge]
  rw [Complex.ofReal_mul, ← mul_assoc (((_ : ℤˣ) : ℤ) : ℂ), ← mul_assoc]
  congr 1
  rw [Complex.ofReal_intCast, ← Int.cast_mul, ← Int.cast_mul]
  norm_cast
  rw [mul_left_comm, mul_assoc (graphSign P), ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 1
  rw [Int.negOnePow_eq_iff, List.map_map]
  refine ⟨(G.variables ι).listDegree (l.take a.1), ?_⟩
  simp only [pre, slotData, Function.comp_def]
  ring

/-- **A boundary field differentiated**: on the list with the field at `a` replaced by `z`, its
signed differential, the integrand of a graph times the sign of the derivation is the term of the
differential of the integrand at the boundary vertex of `a`. -/
theorem graphIntegrand_set_differential
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    (i : Fin (graphSlots V G τ l P).length) (b : Fin (boundaryCount G l))
    (hi : (graphSlots V G τ l P).get i = Sum.inl (Sum.inr b))
    (hb : (boundaryPositions G l).get b = a)
    {inA : Bool} {I : {I : List ι // I ≠ []}} {q : ℕ}
    {α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q}
    (hla : l.get a = ⟨Sum.inr (inA, I, q), α⟩)
    (hclosed : IsClosed (bif inA then G.aPart else G.aPartᶜ))
    (hzdef : z = ⟨Sum.inr (inA, I, q + 1), signedDerivative (bif inA then G.aPart else G.aPartᶜ)
      (compositeDegree n inA I.1.length - q) q α⟩)
    (x : Fin k → M) (y : Fin (boundaryCount G (l.set a.1 z)) → N)
    (w : Fin (k * (n + 1) + boundaryCount G (l.set a.1 z) * n) →
      ConfigurationVector n k (boundaryCount G (l.set a.1 z))) :
    ((((G.variables ι).listDegree (l.take a.1)).negOnePow : ℤ) : ℂ) *
        graphIntegrand V G τ (l.set a.1 z)
          (graphTransport V (boundaryPositions_setPositions hz) (block_setPositions hz) τ P) x y w =
      differentialTerm P i x
        (y ∘ Fin.cast (boundaryCount_relabel (boundaryPositions_setPositions hz)).symm)
        (configurationCast n k (boundaryCount_relabel (boundaryPositions_setPositions hz)) ∘ w ∘
          Fin.cast (by rw [boundaryCount_relabel (boundaryPositions_setPositions hz)])) := by
  set hf := boundaryPositions_setPositions hz
  set hbl := block_setPositions hz
  have hasome : (CompositeIndex.block? (l.get a).1).isSome :=
    hb ▸ isSome_block_boundaryPositions b
  have hget : (boundaryPositions G (l.set a.1 z)).get (Fin.cast (boundaryCount_relabel hf).symm b) =
      setPositions l a.1 z a := (boundaryPositions_get_relabel hf b).trans (congrArg _ hb)
  have hzget : (l.set a.1 z).get (setPositions l a.1 z a) = z := by
    rw [get_setPositions, if_pos rfl]
  refine graphIntegrand_set_raised hz hP
    ((isGraph_graphTransport hf hbl (residual_setPositions hz hasome) P).mpr hP) i hi
    (q := q) (D := compositeDegree n inA I.1.length - q) (by rw [← hb]; rfl) ?_ ?_ x y
    (slotDifferentialHom_boundary P b (hb ▸ hla) x _) ?_ w
  · simp only [slotData, slotDegree, slotPosition, Option.map_some, parameterDegree, hb, hla,
      variableFormDegree]
    rfl
  · refine (congrArg (fun c => ((variableFormDegree G ((l.set a.1 z).get c).1 : ℤ),
      some ((G.variables ι).degree ((l.set a.1 z).get c).1, c.1))) hget).trans ?_
    rw [hzget, hzdef]
    simp only [variableFormDegree, setPositions]
    rw [show (G.variables ι).degree (Sum.inr (inA, I, q + 1)) =
      compositeDegree n inA I.1.length - ((q + 1 : ℕ) : ℤ) from rfl]
    push_cast
    simp [sub_sub]
  · rw [show slotTransport V hf hbl τ (Sum.inl (Sum.inr b)) =
      Sum.inl (Sum.inr (Fin.cast (boundaryCount_relabel hf).symm b)) from rfl, slotHom_boundary]
    refine (congrArg (fun c => (boundaryForm c _).comp _) hget).trans ?_
    have hforma : ∀ yb : N, boundaryForm (G := G) (setPositions l a.1 z a) yb =
        (⟨q + 1, show EuclideanSpace ℝ (Fin n) [⋀^Fin (q + 1)]→L[ℝ] ℝ from
          (signedDerivative (bif inA then G.aPart else G.aPartᶜ)
            (compositeDegree n inA I.1.length - q) q α).1 yb⟩ :
              HomForm (EuclideanSpace ℝ (Fin n))) := fun yb => by
      unfold boundaryForm
      rw [hzget, hzdef]
    rw [hforma]
    refine congrArg (Sigma.mk (β := fun p =>
      ConfigurationVector n k (boundaryCount G (l.set a.1 z)) [⋀^Fin p]→L[ℝ] ℝ) (q + 1)) ?_
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact congrArg (fun T : EuclideanSpace ℝ (Fin n) [⋀^Fin (q + 1)]→L[ℝ] ℝ => T _)
      (signedDerivative_apply hclosed _ α _)

end BVBFV
