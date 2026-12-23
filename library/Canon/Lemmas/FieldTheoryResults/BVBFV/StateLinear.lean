/-
The state is linear in each of its variables.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DeRham

/-!
# The state is linear in each variable

Every variable of a graph is carried by exactly one factor of its integrand, a residual field at a
leaf or a composite field at a boundary vertex, and this factor is linear in the variable.  So the
weights of graphs and the coefficients of the state are linear in each variable, additivity using
the absolute convergence of the integrals.

## Main definitions

* `FieldTheoryResults.BVBFV.slotVariableForm`: the factor of a variable at a slot, as a function of it.

## Main results

* `FieldTheoryResults.BVBFV.feynmanState_add_entry`, `FieldTheoryResults.BVBFV.feynmanState_smul_entry`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The form that the variable `z` puts at a slot: its residual field at an insertion, its
composite field at a boundary vertex, none at a bulk vertex. -/
def slotVariableForm (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (z : (G.variables ι).Point) :
    GraphSlot V G τ l → HomForm (ConfigurationVector n k (boundaryCount G l))
  | Sum.inl (Sum.inl _) => ⟨0, 0⟩
  | Sum.inl (Sum.inr b) =>
      (boundaryForm (G := G) (l := [z]) 0 (y b)).comp (boundaryProjection n b)
  | Sum.inr h => (residualForm (G := G) (l := [z]) 0 (h.point x y)).comp (h.pointDeriv y)

/-- The integrand of a graph with the variable at one slot left free. -/
def entryIntegrand (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (pre post : List (GraphSlot V G τ l)) (s : GraphSlot V G τ l) (z : (G.variables ι).Point)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℂ :=
  ((graphSign P : ℤ) : ℂ) * (wedgeValue (pre.map (slotHom P x y) ++
    slotVariableForm x y z s :: post.map (slotHom P x y)) w : ℂ)

variable {a : Fin l.length} {z : (G.variables ι).Point} (hi : z.1 = (l.get a).1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hi in
/-- Replacing a variable by one with the same index keeps the graphs. -/
theorem isGraph_setEntry (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsGraph V G τ (l.set a.1 z)
      (graphTransport V (boundaryPositions_setPositions (congrArg CompositeIndex.block? hi))
        (block_setPositions (congrArg CompositeIndex.block? hi)) τ P) ↔ IsGraph V G τ l P := by
  refine isGraph_graphTransport _ _ (fun c j => ?_) P
  rw [get_setPositions]
  split
  next h => rw [hi, h]
  next => rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The integrand on the changed list is the one with the variable put at its slot. -/
theorem graphIntegrand_setEntry {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) {s : GraphSlot V G τ l} {pre post : List (GraphSlot V G τ l)}
    (hsplit : graphSlots V G τ l P = pre ++ s :: post) (hs : slotPosition P s = some a)
    (x : Fin k → M) (y : Fin (boundaryCount G (l.set a.1 z)) → N)
    (w : Fin (k * (n + 1) + boundaryCount G (l.set a.1 z) * n) →
      ConfigurationVector n k (boundaryCount G (l.set a.1 z))) :
    graphIntegrand V G τ (l.set a.1 z)
        (graphTransport V (boundaryPositions_setPositions (congrArg CompositeIndex.block? hi))
          (block_setPositions (congrArg CompositeIndex.block? hi)) τ P) x y w =
      entryIntegrand P pre post s z x
        (y ∘ Fin.cast (boundaryCount_relabel
          (boundaryPositions_setPositions (congrArg CompositeIndex.block? hi))).symm)
        (configurationCast n k (boundaryCount_relabel
            (boundaryPositions_setPositions (congrArg CompositeIndex.block? hi))) ∘ w ∘
          Fin.cast (by rw [boundaryCount_relabel
            (boundaryPositions_setPositions (congrArg CompositeIndex.block? hi))])) := by
  set hf := boundaryPositions_setPositions (congrArg CompositeIndex.block? hi)
  set hbl := block_setPositions (congrArg CompositeIndex.block? hi)
  set P' := graphTransport V hf hbl τ P
  set y₀ := y ∘ Fin.cast (boundaryCount_relabel hf).symm with hy₀
  -- the variables at the other slots stay
  have hne : ∀ u ∈ pre ++ post, ∀ c, slotPosition P u = some c →
      (l.set a.1 z).get (setPositions l a.1 z c) = l.get c := by
    intro u hu c hc
    rw [get_setPositions, if_neg]
    intro hca
    subst hca
    have hnd := nodup_slotPositions hP
    rw [hsplit] at hnd
    have hperm : ((pre ++ s :: post).filterMap (slotPosition P)).Perm
        (c :: (pre ++ post).filterMap (slotPosition P)) := by
      refine ((List.perm_middle).filterMap _).trans ?_
      simp [hs]
    exact (List.nodup_cons.mp (hperm.nodup_iff.mp hnd)).1 (List.mem_filterMap.mpr ⟨u, hu, hc⟩)
  have hsign : graphSign P' = graphSign P := by
    rw [graphSign, graphSign, actionOrder_graphTransport hf hbl, graphSlots_graphTransport hf hbl,
      boundaryCount_relabel hf, List.map_map]
    refine congrArg (fun d => _ * dataSign _ d) (List.map_congr_left fun u _ => ?_)
    refine (slotData_relabel hf hbl u (fun h _ => graphTransport_apply hf hbl P h)
      fun c _ => ?_).trans rfl
    rw [get_setPositions]
    split
    next h => rw [hi, h]
    next => rfl
  have hget : (l.set a.1 z).get (setPositions l a.1 z a) = ([z] : List _).get 0 := by
    rw [get_setPositions, if_pos rfl]; rfl
  -- the form at the slot of the variable
  have hone : slotHom P' x y (slotTransport V hf hbl τ s) =
      (slotVariableForm x y₀ z s).comp (configurationCast n k (boundaryCount_relabel hf)) := by
    rcases s with (v | b) | h
    · simp [slotPosition] at hs
    · have hb : (boundaryPositions G l).get b = a := Option.some.inj hs
      rw [show slotTransport V hf hbl τ (Sum.inl (Sum.inr b)) =
        Sum.inl (Sum.inr (Fin.cast (boundaryCount_relabel hf).symm b)) from rfl, slotHom_boundary]
      refine (congrArg (fun c => (boundaryForm c _).comp _)
        ((boundaryPositions_get_relabel hf b).trans (congrArg _ hb))).trans ?_
      rw [boundaryForm_congr (l := [z]) (a := 0) hget]
      rfl
    · have ha : P h = Sum.inr a := by
        cases hPh : P h with
        | inl h' => simp [slotPosition, hPh] at hs
        | inr c => simpa [slotPosition, hPh] using hs
      rw [show slotTransport V hf hbl τ (Sum.inr h) = Sum.inr (relabel V hf hbl τ h) from rfl,
        slotHom_leaf (a := setPositions l a.1 z a)
          ((graphTransport_apply hf hbl P h).trans (by rw [ha]; rfl))
          ((hbl a).trans (block_eq_none_of_isGraph hP h a ha)),
        residualForm_congr (l := [z]) (a := 0) hget, point_relabel hf hbl,
        pointDeriv_relabel hf hbl]
      rfl
  have hform : (graphSlots V G τ (l.set a.1 z) P').map (slotHom P' x y) =
      (pre.map (slotHom P x y₀) ++ slotVariableForm x y₀ z s :: post.map (slotHom P x y₀)).map
        (·.comp (configurationCast n k (boundaryCount_relabel hf))) := by
    rw [graphSlots_graphTransport hf hbl, hsplit, List.map_map, List.map_append, List.map_cons,
      List.map_append, List.map_cons, List.map_map, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun u hu => ?_)
      (congrArg₂ List.cons hone (List.map_congr_left fun u hu => ?_))
    · exact slotHom_relabel hf hbl (block_eq_none_of_isGraph hP) u
        (fun h _ => graphTransport_apply hf hbl P h) (hne u (List.mem_append_left _ hu)) x y
    · exact slotHom_relabel hf hbl (block_eq_none_of_isGraph hP) u
        (fun h _ => graphTransport_apply hf hbl P h) (hne u (List.mem_append_right _ hu)) x y
  rw [graphIntegrand_eq_graphSign P' ((isGraph_setEntry hi P).mpr hP), hsign, hform,
    wedgeValue_map_comp, wedgeValue_congr_cast _ (show k * (n + 1) + boundaryCount G l * n =
      k * (n + 1) + boundaryCount G (l.set a.1 z) * n by rw [boundaryCount_relabel hf])]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Every variable of a graph stands at one of its slots. -/
theorem exists_slot_of_position {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (a : Fin l.length) :
    ∃ s ∈ graphSlots V G τ l P, slotPosition P s = some a := by
  have hmem : (parameterDegree l (some a), a.1) ∈
      dataItems ((graphSlots V G τ l P).map (slotData P)) :=
    (perm_dataItems_graphSlots hP).mem_iff.mpr (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)
  simp only [dataItems, List.filterMap_map, List.mem_filterMap, Function.comp_apply, slotData,
    Option.map_eq_some_iff] at hmem
  obtain ⟨s, hs, c, hc, he⟩ := hmem
  exact ⟨s, hs, hc.trans (congrArg some (Fin.ext (congrArg Prod.snd he)))⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form of a variable at a slot is additive in it. -/
theorem slotVariableForm_add (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (s : GraphSlot V G τ l) (i : (G.variables ι).Index) (v v' : (G.variables ι).space i) :
    ∃ q : ℕ, ∃ A B : ConfigurationVector n k (boundaryCount G l) [⋀^Fin q]→L[ℝ] ℝ,
      slotVariableForm x y ⟨i, v + v'⟩ s = ⟨q, A + B⟩ ∧
        slotVariableForm x y ⟨i, v⟩ s = ⟨q, A⟩ ∧ slotVariableForm x y ⟨i, v'⟩ s = ⟨q, B⟩ := by
  rcases s with (w | b) | h
  · exact ⟨0, 0, 0, by simp [slotVariableForm], rfl, rfl⟩
  · rcases i with ⟨_ | _, i, r⟩ | ⟨inA, I, q⟩
    · refine ⟨0, 0, 0, ?_, ?_, ?_⟩ <;> (try rw [add_zero]) <;>
        exact congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl)
    · refine ⟨0, 0, 0, ?_, ?_, ?_⟩ <;> (try rw [add_zero]) <;>
        exact congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl)
    · exact ⟨q, _, _, congrArg (Sigma.mk q) (ContinuousAlternatingMap.ext fun _ => rfl), rfl, rfl⟩
  · rcases i with ⟨_ | _, i, r⟩ | ⟨inA, I, q⟩
    · refine ⟨n + 1 - G.deg r, _, _, congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun u => ?_),
        rfl, rfl⟩
      exact add_mul (show ℝ from v) (show ℝ from v') _
    · refine ⟨G.deg r, _, _, congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun u => ?_),
        rfl, rfl⟩
      exact add_mul (show ℝ from v) (show ℝ from v') _
    · refine ⟨0, 0, 0, ?_, ?_, ?_⟩ <;> (try rw [add_zero]) <;>
        exact congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form of a variable at a slot is homogeneous in it. -/
theorem slotVariableForm_smul (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (s : GraphSlot V G τ l) (i : (G.variables ι).Index) (c : ℝ) (v : (G.variables ι).space i) :
    ∃ q : ℕ, ∃ A : ConfigurationVector n k (boundaryCount G l) [⋀^Fin q]→L[ℝ] ℝ,
      slotVariableForm x y ⟨i, c • v⟩ s = ⟨q, c • A⟩ ∧
        slotVariableForm x y ⟨i, v⟩ s = ⟨q, A⟩ := by
  rcases s with (w | b) | h
  · exact ⟨0, 0, by simp [slotVariableForm], rfl⟩
  · rcases i with ⟨_ | _, i, r⟩ | ⟨inA, I, q⟩
    · refine ⟨0, 0, ?_, ?_⟩ <;> (try rw [smul_zero]) <;>
        exact congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl)
    · refine ⟨0, 0, ?_, ?_⟩ <;> (try rw [smul_zero]) <;>
        exact congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl)
    · exact ⟨q, _, congrArg (Sigma.mk q) (ContinuousAlternatingMap.ext fun _ => rfl), rfl⟩
  · rcases i with ⟨_ | _, i, r⟩ | ⟨inA, I, q⟩
    · refine ⟨n + 1 - G.deg r, _, congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun u => ?_),
        rfl⟩
      exact mul_assoc c (show ℝ from v) _
    · refine ⟨G.deg r, _, congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun u => ?_), rfl⟩
      exact mul_assoc c (show ℝ from v) _
    · refine ⟨0, 0, ?_, ?_⟩ <;> (try rw [smul_zero]) <;>
        exact congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl)

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

include hi in
/-- The weight on the changed list, and the integrability it comes with. -/
theorem graphWeight_setEntry {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) {s : GraphSlot V G τ l} {pre post : List (GraphSlot V G τ l)}
    (hsplit : graphSlots V G τ l P = pre ++ s :: post) (hs : slotPosition P s = some a) :
    graphWeight V G oM oN τ (l.set a.1 z)
        (graphTransport V (boundaryPositions_setPositions (congrArg CompositeIndex.block? hi))
          (block_setPositions (congrArg CompositeIndex.block? hi)) τ P) =
      hbarMonomial (graphConstant P *
          configurationIntegral oM oN (entryIntegrand P pre post s z)) (graphExponent P) ∧
    (FeynmanStateConverges V G oM oN →
      IsConfigurationIntegrable oM oN (entryIntegrand P pre post s z)) := by
  set hf := boundaryPositions_setPositions (congrArg CompositeIndex.block? hi)
  set hbl := block_setPositions (congrArg CompositeIndex.block? hi)
  have heq := funext fun x => funext fun y => funext fun w =>
    graphIntegrand_setEntry hi hP hsplit hs x y w
  refine ⟨?_, fun hconv => ?_⟩
  · obtain ⟨hprod, hsum⟩ := prod_blockConstant_relabel hf hbl
    rw [graphWeight_eq, heq, configurationIntegral_cast oM oN (boundaryCount_relabel hf),
      graphConstant, graphConstant, graphExponent, graphExponent,
      edgeCount_graphTransport hf hbl, hprod, hsum]
  · have h := hconv k τ _ _ ((isGraph_setEntry hi P).mpr hP)
    rwa [heq, isConfigurationIntegrable_cast oM oN (boundaryCount_relabel hf)] at h

omit τ in
open Classical in
/-- The coefficients on the changed list as sums over the graphs of the list. -/
theorem coeff_feynmanState_setEntry {a : Fin l.length} {z : (G.variables ι).Point}
    (hi : z.1 = (l.get a).1) (K : ℕ) :
    PowerSeries.coeff K (feynmanState V G oM oN (l.set a.1 z)) = (K.factorial : ℂ)⁻¹ •
      ∑ τ : Fin K → V.Monomial, ∑ P ∈ Finset.univ.filter (IsGraph V G τ l),
        graphWeight V G oM oN τ (l.set a.1 z)
          (graphTransport V (boundaryPositions_setPositions (congrArg CompositeIndex.block? hi))
            (block_setPositions (congrArg CompositeIndex.block? hi)) τ P) := by
  rw [coeff_feynmanState]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => (Finset.sum_equiv (graphTransport V
    (boundaryPositions_setPositions (congrArg CompositeIndex.block? hi))
    (block_setPositions (congrArg CompositeIndex.block? hi)) τ)
    (fun P => by simp [isGraph_setEntry hi P]) fun P _ => rfl).symm

omit τ l in
/-- **The state is additive in each variable.** -/
theorem feynmanState_add_entry (hconv : FeynmanStateConverges V G oM oN)
    (pre post : List (G.variables ι).Point) (i : (G.variables ι).Index)
    (v v' : (G.variables ι).space i) :
    feynmanState V G oM oN (pre ++ ⟨i, v + v'⟩ :: post) =
      feynmanState V G oM oN (pre ++ ⟨i, v⟩ :: post) +
        feynmanState V G oM oN (pre ++ ⟨i, v'⟩ :: post) := by
  classical
  set l := pre ++ (⟨i, 0⟩ : (G.variables ι).Point) :: post
  let a : Fin l.length := ⟨pre.length, by simp [l]⟩
  have hla : (l.get a).1 = i := by simp [l, a]
  have hset : ∀ z : (G.variables ι).Point, l.set a.1 z = pre ++ z :: post := fun z => by
    simp [l, a]
  ext1 K
  rw [← hset, ← hset, ← hset, map_add, coeff_feynmanState_setEntry hla.symm,
    coeff_feynmanState_setEntry hla.symm, coeff_feynmanState_setEntry hla.symm, ← smul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hP := (Finset.mem_filter.1 hP).2
  obtain ⟨s, hs, hsa⟩ := exists_slot_of_position hP a
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hs
  obtain ⟨h₀, -⟩ := graphWeight_setEntry (oM := oM) (oN := oN)
    (z := (⟨i, v + v'⟩ : (G.variables ι).Point)) hla.symm hP hAB hsa
  obtain ⟨h₁, i₁⟩ := graphWeight_setEntry (oM := oM) (oN := oN)
    (z := (⟨i, v⟩ : (G.variables ι).Point)) hla.symm hP hAB hsa
  obtain ⟨h₂, i₂⟩ := graphWeight_setEntry (oM := oM) (oN := oN)
    (z := (⟨i, v'⟩ : (G.variables ι).Point)) hla.symm hP hAB hsa
  have hI : entryIntegrand P A B s ⟨i, v + v'⟩ = fun x y w =>
      entryIntegrand P A B s ⟨i, v⟩ x y w + entryIntegrand P A B s ⟨i, v'⟩ x y w := by
    funext x y w
    obtain ⟨q, F, F', e₀, e₁, e₂⟩ := slotVariableForm_add x y s i v v'
    simp only [entryIntegrand, e₀, e₁, e₂, wedgeValue_add]
    push_cast
    ring
  rw [h₀, h₁, h₂, hI, configurationIntegral_add (i₁ hconv) (i₂ hconv)]
  simp only [hbarMonomial, mul_add, map_add, add_mul]

omit τ l in
/-- **The state is homogeneous in each variable.** -/
theorem feynmanState_smul_entry (pre post : List (G.variables ι).Point)
    (i : (G.variables ι).Index) (c : ℝ) (v : (G.variables ι).space i) :
    feynmanState V G oM oN (pre ++ ⟨i, c • v⟩ :: post) =
      c • feynmanState V G oM oN (pre ++ ⟨i, v⟩ :: post) := by
  classical
  set l := pre ++ (⟨i, 0⟩ : (G.variables ι).Point) :: post
  let a : Fin l.length := ⟨pre.length, by simp [l]⟩
  have hla : (l.get a).1 = i := by simp [l, a]
  have hset : ∀ z : (G.variables ι).Point, l.set a.1 z = pre ++ z :: post := fun z => by
    simp [l, a]
  ext1 K
  rw [← hset, ← hset, LinearMap.map_smul_of_tower, coeff_feynmanState_setEntry hla.symm,
    coeff_feynmanState_setEntry hla.symm, smul_comm, Finset.smul_sum, Finset.smul_sum]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun P hP => congrArg _ ?_
  have hP := (Finset.mem_filter.1 hP).2
  obtain ⟨s, hs, hsa⟩ := exists_slot_of_position hP a
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hs
  obtain ⟨h₀, -⟩ := graphWeight_setEntry (oM := oM) (oN := oN)
    (z := (⟨i, c • v⟩ : (G.variables ι).Point)) hla.symm hP hAB hsa
  obtain ⟨h₁, -⟩ := graphWeight_setEntry (oM := oM) (oN := oN)
    (z := (⟨i, v⟩ : (G.variables ι).Point)) hla.symm hP hAB hsa
  have hI : entryIntegrand P A B s ⟨i, c • v⟩ = fun x y w =>
      (c : ℂ) * entryIntegrand P A B s ⟨i, v⟩ x y w := by
    funext x y w
    obtain ⟨q, F, e₀, e₁⟩ := slotVariableForm_smul x y s i c v
    simp only [entryIntegrand, e₀, e₁, wedgeValue_smul]
    push_cast
    ring
  rw [h₀, h₁, hI, BVBFV.configurationIntegral_mul_left, ← Complex.coe_smul, smul_hbarMonomial]
  congr 1
  ring

end FieldTheoryResults.BVBFV
