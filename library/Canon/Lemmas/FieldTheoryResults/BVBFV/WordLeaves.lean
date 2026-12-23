/-
The state without bulk vertices on one composite field and test coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Isolation
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Probe.Data
import Canon.Lemmas.FieldTheory.BVBFV.OneBoundaryPoint
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DataSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SignedProduct
import Canon.Lemmas.FieldTheoryResults.BVBFV.ProbeDifferential

/-!
# A composite field and test coordinates without bulk vertices

On a composite field followed by test coordinates the graphs without bulk vertices join each letter
of the word to a test coordinate of that component on that side.  So the word is, up to the order,
the word of the test coordinates, and the factors of each such graph are the same.

## Main definitions

* `FieldTheoryResults.BVBFV.testList`: the list of test coordinates.
* `FieldTheoryResults.BVBFV.testFactor`: the factors.

## Main results

* `FieldTheoryResults.BVBFV.exists_leaves`: the shape of the graphs.
* `FieldTheoryResults.BVBFV.coeff_zero_eq_zero_of_not_perm`, `FieldTheoryResults.BVBFV.coeff_zero_eq_zero_of_degree`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

/-- The degree of a product is the sum of the degrees. -/
theorem degreeSum_eq_sum_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : List (HomForm E)) : degreeSum L = (L.map Sigma.fst).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [degreeSum, ih, List.map_cons, List.sum_cons]

section General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N}

/-- The component of a field. -/
def letter : ι ⊕ ι → ι :=
  Sum.elim id id

variable {inA : Bool} {J : {I : List ι // I ≠ []}} {q : ℕ}
  {α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q}
  {Ts : List (G.variables ι).Point} (hTs : ∀ x ∈ Ts, CompositeIndex.block? x.1 = none)

include hTs

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The composite field alone is a boundary vertex. -/
theorem boundaryPositions_wordPoint_cons :
    boundaryPositions G (wordPoint inA J q α :: Ts) = [⟨0, Nat.succ_pos _⟩] := by
  show (List.finRange (Ts.length + 1)).filter
    (fun a => (CompositeIndex.block? ((wordPoint inA J q α :: Ts).get a).1).isSome) = [0]
  rw [List.finRange_succ, List.filter_cons_of_pos (by rfl), List.filter_map,
    List.filter_eq_nil_iff.2 fun a _ => ?_, List.map_nil]
  simp [hTs _ (List.getElem_mem a.2)]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- There is one boundary vertex. -/
theorem boundaryCount_wordPoint_cons : boundaryCount G (wordPoint inA J q α :: Ts) = 1 := by
  rw [boundaryCount, boundaryPositions_wordPoint_cons hTs, List.length_singleton]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The vertex stands at the first position. -/
theorem boundaryPositions_get_wordPoint_cons
    (b : Fin (boundaryCount G (wordPoint inA J q α :: Ts))) :
    (boundaryPositions G (wordPoint inA J q α :: Ts)).get b = ⟨0, Nat.succ_pos _⟩ :=
  List.mem_singleton.1 (boundaryPositions_wordPoint_cons hTs ▸ List.get_mem _ _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Its word is that of the composite field. -/
theorem blockAt_wordPoint_cons (b : Fin (boundaryCount G (wordPoint inA J q α :: Ts))) :
    blockAt G (wordPoint inA J q α :: Ts) b = (inA, J.1) := by
  rw [blockAt, boundaryPositions_get_wordPoint_cons hTs]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- All vertices are this one. -/
theorem eq_of_wordPoint_cons (b b' : Fin (boundaryCount G (wordPoint inA J q α :: Ts))) :
    b = b' := by
  have := boundaryCount_wordPoint_cons (G := G) (inA := inA) (J := J) (q := q) (α := α) hTs
  exact Fin.ext (by omega)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Without bulk vertices all fields are at this vertex, of one kind. -/
theorem field_wordPoint_cons {V : Interaction n M ι} {τ : Fin 0 → V.Monomial}
    (h : HalfEdge V G τ (wordPoint inA J q α :: Ts)) :
    h.field = if inA then Sum.inr (letter h.field) else Sum.inl (letter h.field) := by
  rcases h with ⟨v, -⟩ | ⟨b, p⟩
  · exact v.elim0
  · simp only [HalfEdge.field]
    rw [show (blockAt G (wordPoint inA J q α :: Ts) b).1 = inA by rw [blockAt_wordPoint_cons hTs]]
    cases inA <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The letters in the order of the insertions. -/
theorem map_letter_insertionList {V : Interaction n M ι} (τ : Fin 0 → V.Monomial) :
    (insertionList V G τ (wordPoint inA J q α :: Ts)).map (fun h => letter h.field) = J.1 := by
  let b : Fin (boundaryCount G (wordPoint inA J q α :: Ts)) :=
    ⟨0, by rw [boundaryCount_wordPoint_cons hTs]; exact Nat.one_pos⟩
  have hfin : List.finRange (boundaryCount G (wordPoint inA J q α :: Ts)) = [b] := by
    refine List.ext_getElem (by simp [boundaryCount_wordPoint_cons hTs]) fun i _ _ => ?_
    exact eq_of_wordPoint_cons hTs _ _
  have key : ∀ z : Bool × List ι, ((List.finRange z.2.length).map fun p => letter
      (if z.1 then Sum.inr (z.2.get p) else Sum.inl (z.2.get p) : ι ⊕ ι)) = z.2 := by
    rintro ⟨_ | _, z⟩ <;> exact List.map_get_finRange z
  simp only [insertionList, List.finRange_zero, List.flatMap_nil, List.nil_append, hfin,
    List.flatMap_cons, List.append_nil, boundaryInsertions, List.map_map]
  refine Eq.trans (key (blockAt G (wordPoint inA J q α :: Ts) b)) ?_
  rw [blockAt_wordPoint_cons hTs]

end General

section Probe

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)
  {m : ℕ} {p : Fin m → ℕ} (inA : Bool) (hp : ∀ t, p t ≤ n)
  (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)
  {ι : Type} (R : Fin m → ι)

/-- The gauge data with test coordinates on one side. -/
abbrev testData : GaugeData n P.M P.N :=
  probeData c (fun _ => inA) hp β

/-- The test coordinate of the form `β t` and the component `R t`, for each `t`. -/
def testList : List ((testData c inA hp β).variables ι).Point :=
  List.ofFn fun t => ⟨Sum.inl (!inA, R t, Sum.inr (t, false)), (1 : ℝ)⟩

/-- The test coordinates are residual. -/
theorem block_testList :
    ∀ x ∈ testList c inA hp β R, CompositeIndex.block? x.1 = none := by
  intro x hx
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hx
  rfl

variable {inA' : Bool} {J : {I : List ι // I ≠ []}} {q' : ℕ}
  (α : sideForms n P.N (bif inA' then P.aPart else P.aPartᶜ) q')

/-- A composite field followed by the test coordinates. -/
abbrev wordList : List ((testData c inA hp β).variables ι).Point :=
  wordPoint (G := testData c inA hp β) inA' J q' α :: testList c inA hp β R

/-- The position of a test coordinate. -/
def testPosition (t : Fin m) : Fin (wordList c inA hp β R (J := J) α).length :=
  ⟨t.1 + 1, by simp [testList]⟩

/-- The variable at the position of a test coordinate. -/
theorem get_testPosition (t : Fin m) :
    (wordList c inA hp β R (J := J) α).get (testPosition c inA hp β R α t) =
      ⟨Sum.inl (!inA, R t, Sum.inr (t, false)), (1 : ℝ)⟩ := by
  show (testList c inA hp β R)[t.1]'(by simp [testList]) = _
  exact List.getElem_ofFn _

/-- A word with test coordinates has one boundary vertex. -/
theorem boundaryCount_wordList :
    boundaryCount (testData c inA hp β) (wordList c inA hp β R (J := J) α) = 1 :=
  boundaryCount_wordPoint_cons (block_testList c inA hp β R)

/-- The word of the vertex. -/
theorem blockAt_wordList
    (b : Fin (boundaryCount (testData c inA hp β) (wordList c inA hp β R (J := J) α))) :
    blockAt (testData c inA hp β) (wordList c inA hp β R (J := J) α) b = (inA', J.1) :=
  blockAt_wordPoint_cons (block_testList c inA hp β R) b

/-- All vertices are one. -/
theorem eq_of_wordList
    (b b' : Fin (boundaryCount (testData c inA hp β) (wordList c inA hp β R (J := J) α))) :
    b = b' :=
  eq_of_wordPoint_cons (block_testList c inA hp β R) b b'

variable {V : Interaction n P.M ι} {τ : Fin 0 → V.Monomial}

/-- **The shape of the graphs**: each insertion carries a test coordinate of its component and
side, and each test coordinate is carried once. -/
theorem exists_leaves
    {Γ : HalfEdge V (testData c inA hp β) τ (wordList c inA hp β R (J := J) α) →
      HalfEdge V (testData c inA hp β) τ (wordList c inA hp β R (J := J) α) ⊕
        Fin (wordList c inA hp β R (J := J) α).length}
    (hΓ : IsGraph V (testData c inA hp β) τ (wordList c inA hp β R (J := J) α) Γ) :
    inA' = inA ∧ ∃ t : HalfEdge V (testData c inA hp β) τ (wordList c inA hp β R (J := J) α) →
        Fin m,
      (∀ h, Γ h = Sum.inr (testPosition c inA hp β R α (t h)) ∧ R (t h) = letter h.field) ∧
        ((insertionList V (testData c inA hp β) τ (wordList c inA hp β R (J := J) α)).map t).Perm
          (List.finRange m) := by
  have hTs := block_testList c inA hp β R
  have hleaf : ∀ h, ∃ s, Γ h = Sum.inr (testPosition c inA hp β R α s) ∧
      R s = letter h.field ∧ inA' = inA := by
    intro h
    rcases hu : Γ h with u | a
    · obtain ⟨hj, -⟩ := (hΓ.1 h u hu).2
      rw [field_wordPoint_cons hTs h, field_wordPoint_cons hTs u] at hj
      cases inA' <;> simp at hj
    · obtain ⟨i, r, hc⟩ := hΓ.2.1 h a hu
      rcases a with ⟨_ | s, hs⟩
      · rcases hc with ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
      · have hsm : s < m := by simpa [testList] using hs
        refine ⟨⟨s, hsm⟩, rfl, ?_⟩
        rw [show (⟨s + 1, hs⟩ : Fin (wordList c inA hp β R (J := J) α).length) =
          testPosition c inA hp β R α ⟨s, hsm⟩ from rfl, get_testPosition] at hc
        rcases hc with ⟨hf, e⟩ | ⟨hf, e⟩ <;>
          refine ⟨(congrArg (fun z => z.2.1) (Sum.inl.inj e)).trans (by rw [hf]; rfl), ?_⟩ <;>
          have e₁ := congrArg Prod.fst (Sum.inl.inj e) <;>
          have hk := hf.symm.trans (field_wordPoint_cons hTs h) <;>
          cases inA' <;> cases inA <;>
          first
            | rfl
            | exact Bool.noConfusion e₁
            | simp at hk
  choose t ht hR hside using hleaf
  have hins := map_letter_insertionList (G := testData c inA hp β) (inA := inA') (J := J) (α := α)
    hTs τ
  have hne : insertionList V (testData c inA hp β) τ (wordList c inA hp β R (J := J) α) ≠ [] :=
    fun e => J.2 (by rw [← hins, e, List.map_nil])
  refine ⟨hside (List.head _ hne), t, fun h => ⟨ht h, hR h⟩, ?_⟩
  have hres : ∀ s, CompositeIndex.block?
      ((wordList c inA hp β R (J := J) α).get (testPosition c inA hp β R α s)).1 = none :=
    fun s => by rw [get_testPosition]; rfl
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange m)).2 fun s =>
    ⟨fun _ => List.mem_finRange s, fun _ => ?_⟩
  · refine nodup_insertionList.map_on fun h _ h' _ e => ?_
    exact (hΓ.2.2 _ (hres (t h))).unique (ht h) (e ▸ ht h')
  · obtain ⟨h, hh, -⟩ := hΓ.2.2 _ (hres s)
    refine List.mem_map.2 ⟨h, mem_insertionList h, Fin.ext ?_⟩
    exact Nat.succ.inj (congrArg Fin.val (Sum.inr.inj ((ht h).symm.trans hh)))

/-- **A word that is not that of the test coordinates sees nothing.** -/
theorem coeff_zero_eq_zero_of_not_perm (h : ¬(inA' = inA ∧ J.1.Perm (List.ofFn R))) :
    PowerSeries.coeff 0 (feynmanState V (testData c inA hp β) P.orientation P.boundaryOrientation
      (wordList c inA hp β R (J := J) α)) = 0 := by
  classical
  rw [coeff_feynmanState]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Γ hΓ => ?_)
  obtain ⟨hside, t, ht, hperm⟩ := exists_leaves c inA hp β R α (Finset.mem_filter.1 hΓ).2
  refine absurd ⟨hside, ?_⟩ h
  have h' := hperm.map R
  rwa [List.map_map, ← List.ofFn_eq_map,
    show R ∘ t = fun h => letter h.field from funext fun h => (ht h).2,
    show List.map (fun h => letter h.field) (insertionList V (testData c inA hp β) τ
        (wordList c inA hp β R (J := J) α)) = J.1 from
      map_letter_insertionList (block_testList c inA hp β R) τ] at h'

/-- The data of the factors: the composite field, and the test form at the vertex for each test
coordinate. -/
def testFactor (y : Fin (boundaryCount (testData c inA hp β)
      (wordList c inA hp β R (J := J) α)) → P.N)
    (b : Fin (boundaryCount (testData c inA hp β) (wordList c inA hp β R (J := J) α))) :
    Option (Fin m) → Factor n 0 (boundaryCount (testData c inA hp β)
      (wordList c inA hp β R (J := J) α)) (wordList c inA hp β R (J := J) α).length
  | none => (⟨q', (show EuclideanSpace ℝ (Fin n) [⋀^Fin q']→L[ℝ] ℝ from
      α.1 (y b)).compContinuousLinearMap
        ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))⟩,
      some ⟨0, Nat.succ_pos _⟩)
  | some t => (⟨p t, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (p t)]→L[ℝ] ℝ from
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) (y b)).compContinuousLinearMap
        ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))⟩,
      some (testPosition c inA hp β R α t))

/-- **The factors of a graph.** -/
theorem graphFactors_wordList
    {Γ : HalfEdge V (testData c inA hp β) τ (wordList c inA hp β R (J := J) α) →
      HalfEdge V (testData c inA hp β) τ (wordList c inA hp β R (J := J) α) ⊕
        Fin (wordList c inA hp β R (J := J) α).length}
    {t : HalfEdge V (testData c inA hp β) τ (wordList c inA hp β R (J := J) α) → Fin m}
    (ht : ∀ h, Γ h = Sum.inr (testPosition c inA hp β R α (t h))) (x : Fin 0 → P.M)
    (y : Fin (boundaryCount (testData c inA hp β) (wordList c inA hp β R (J := J) α)) → P.N)
    (b : Fin (boundaryCount (testData c inA hp β) (wordList c inA hp β R (J := J) α))) :
    graphFactors V (testData c inA hp β) τ (wordList c inA hp β R (J := J) α) Γ x y =
      (none :: (insertionList V (testData c inA hp β) τ
        (wordList c inA hp β R (J := J) α)).map (some ∘ t)).map
          (testFactor c inA hp β R α y b) := by
  have hTs := block_testList c inA hp β R
  rw [List.map_cons, List.map_map, graphFactors]
  refine (congrArg₂ (· ++ ·) ?_ ?_).trans List.singleton_append
  · have hfin : List.finRange (boundaryCount (testData c inA hp β)
        (wordList c inA hp β R (J := J) α)) = [b] :=
      List.ext_getElem
        (by rw [List.length_finRange]; exact boundaryCount_wordPoint_cons hTs)
        fun i _ _ => eq_of_wordPoint_cons hTs _ _
    rw [vertexFactors, hfin, List.finRange_zero, List.map_nil, List.nil_append]
    refine (congrArg (fun a => [((⟨(boundaryForm a (y b)).1,
      (boundaryForm a (y b)).2.compContinuousLinearMap
        ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))⟩, some a) :
          Factor n 0 _ (wordList c inA hp β R (J := J) α).length)])
      (boundaryPositions_get_wordPoint_cons hTs b)).trans rfl
  · rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun h _ => ?_
    rcases h with ⟨v, -⟩ | ⟨b', e⟩
    · exact v.elim0
    obtain rfl : b' = b := eq_of_wordPoint_cons hTs _ _
    simp only [HalfEdge.factor, ht, Function.comp_apply, testFactor]
    refine congrArg some (Prod.ext ?_ rfl)
    rw [residualForm_probeData_live c (te := (t (Sum.inr ⟨b', e⟩), false))
      (get_testPosition c inA hp β R α _)]
    refine congrArg (Sigma.mk (p (t (Sum.inr ⟨b', e⟩)))) (ContinuousAlternatingMap.ext fun u => ?_)
    exact one_mul _

/-- **A composite field of another degree sees nothing.** -/
theorem coeff_zero_eq_zero_of_degree (h : q' + ∑ t, p t ≠ n) :
    PowerSeries.coeff 0 (feynmanState V (testData c inA hp β) P.orientation P.boundaryOrientation
      (wordList c inA hp β R (J := J) α)) = 0 := by
  have hcount := boundaryCount_wordPoint_cons (G := testData c inA hp β) (inA := inA') (J := J)
    (α := α) (block_testList c inA hp β R)
  classical
  rw [coeff_feynmanState]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Γ hΓ => ?_)
  obtain ⟨-, t, ht, hperm⟩ := exists_leaves c inA hp β R α (Finset.mem_filter.1 hΓ).2
  rw [graphWeight_eq]
  suffices hI : graphIntegrand V (testData c inA hp β) τ (wordList c inA hp β R (J := J) α) Γ =
      fun _ _ _ => (0 : ℂ) by
    rw [hI]
    simp [configurationIntegral, configurationIntegrand, hbarMonomial]
  funext x y w
  rw [graphIntegrand, wedgeValue_of_degreeSum_ne ?_, Complex.ofReal_zero, mul_zero]
  rw [graphFactors_wordList c inA hp β R α (fun h => (ht h).1) x y ⟨0, hcount ▸ Nat.one_pos⟩,
    List.map_map, List.map_cons, List.map_map]
  intro he
  refine h ?_
  have hsum : ((insertionList V (testData c inA hp β) τ
      (wordList c inA hp β R (J := J) α)).map fun h => p (t h)).sum = ∑ s, p s := by
    rw [show (fun h => p (t h)) = p ∘ t from rfl, ← List.map_map, (hperm.map p).sum_eq,
      ← List.ofFn_eq_map, List.sum_ofFn]
  rw [degreeSum_eq_sum_map, List.map_cons, List.map_map, List.sum_cons] at he
  simp only [Function.comp_def, testFactor] at he
  rw [← hsum]
  simpa [hcount] using he

end Probe

end FieldTheoryResults.BVBFV
