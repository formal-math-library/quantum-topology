/-
The value of the state on a word and its test coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.FieldTheory.BVBFV.OnePointIntegral
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateLinear
import Canon.Lemmas.FieldTheoryResults.BVBFV.WordLeaves

/-!
# The value on a word and its test coordinates

With one test form `β` and functions `g i` as test forms, one test coordinate for each letter, the
state without bulk vertices on a composite field `α` of the word is a constant, not zero, times
`∫ α ∧ (∏ g i · β)`, if the word has no letter twice or its fields have even degree: then all its
graphs are equal.

## Main definitions

* `FieldTheoryResults.BVBFV.wordTestDegree`, `FieldTheoryResults.BVBFV.wordTestForm`: the test forms.

## Main results

* `FieldTheoryResults.BVBFV.exists_isGraph_wordList`: there is a graph.
* `FieldTheoryResults.BVBFV.exists_coeff_zero_wordList`: the value.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

/-- Sorting items of even degree gives no sign. -/
theorem sortingSign_eq_one_of_even {α : Type*} [LinearOrder α] {l : List (ℤ × α)}
    (h : ∀ x ∈ l, Even x.1) : sortingSign l = 1 := by
  refine Int.negOnePow_even _ ?_
  induction l with
  | nil => exact Even.zero
  | cons x l ih =>
    exact ((h x List.mem_cons_self).mul_right _).add
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A scalar times a wedge pulled back along a linear map. -/
theorem smul_wedgeAt_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p q : ℕ} (A : V →L[ℝ] W)
    (a : W [⋀^Fin p]→L[ℝ] ℝ) (b : W [⋀^Fin q]→L[ℝ] ℝ) (c : ℝ) (v : Fin (p + q) → V) :
    c * ((Manifold.wedgeAt a b).compContinuousLinearMap A) v =
      Manifold.wedgeAt a (c • b) (fun i => A (v i)) := by
  rw [Manifold.WedgeAlgebra.wedgeAt_smul_right]
  rfl

section OnePoint

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]

/-- A real top form at the only boundary point integrates to its integral. -/
theorem configurationIntegral_onlyPoint (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) {m : ℕ} (b : Fin m) (hm : m = 1) {D : ℕ} (hD : D = n)
    {θ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin D]→L[ℝ] ℝ}
    (hθ : Manifold.ContinuousInCharts (𝓡 n) θ) :
    configurationIntegral (k := 0) (m := m) oM oN (fun _ y w =>
        ((θ (y b) (fun a => (w (Fin.cast (by subst hm hD; simp) a)).2 b) : ℝ) : ℂ)) =
      ((Manifold.integral (𝓡 n) oN θ : ℝ) : ℂ) := by
  subst hm
  subst D
  obtain rfl : b = 0 := Subsingleton.elim _ _
  exact (configurationIntegral_oneBoundaryPoint oM oN
    (α := fun y => Complex.ofRealCLM.compContinuousAlternatingMap (θ y))
    fun c v => Complex.continuous_ofReal.comp_continuousOn (hθ c v)).trans
      (Manifold.integral_compReal (𝓡 n) oN θ Complex.ofRealCLM)

end OnePoint

section Value

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)
  (d r : ℕ)

/-- The degrees of the test forms of a word: one of degree `d`, the others functions. -/
def wordTestDegree : Fin (r + 1) → ℕ :=
  Fin.cases d fun _ => 0

/-- The degrees do not exceed `n` if `d` does not. -/
theorem wordTestDegree_le (hd : d ≤ n) (t : Fin (r + 1)) : wordTestDegree d r t ≤ n := by
  cases t using Fin.cases with
  | zero => exact hd
  | succ i => exact Nat.zero_le n

/-- The sum of the degrees. -/
theorem sum_wordTestDegree : ∑ t, wordTestDegree d r t = d := by
  rw [Fin.sum_univ_succ]
  simp [wordTestDegree]

variable {d r}

/-- The test forms of a word: `β` and the functions `g i`. -/
def wordTestForm (g : Fin r → P.M → ℝ)
    (β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin d]→L[ℝ] ℝ) :
    ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (wordTestDegree d r t)]→L[ℝ] ℝ :=
  Fin.cases β fun i x => ContinuousAlternatingMap.constOfIsEmpty ℝ
    (TangentSpace (𝓡∂ (n + 1)) x) (Fin 0) (g i x)

/-- The test forms are smooth. -/
theorem isSmoothForm_wordTestForm {g : Fin r → P.M → ℝ}
    {β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin d]→L[ℝ] ℝ}
    (hg : ∀ i, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (g i))
    (hβ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) β) (t : Fin (r + 1)) :
    Manifold.IsSmoothForm (𝓡∂ (n + 1)) (wordTestForm g β t) := by
  cases t using Fin.cases with
  | zero => exact hβ
  | succ i => exact (Manifold.isSmoothForm_constOfIsEmpty_iff (g i)).2 (hg i)

/-- They vanish tangentially where the functions and the form do. -/
theorem pullback_wordTestForm {g : Fin r → P.M → ℝ}
    {β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin d]→L[ℝ] ℝ} {y : P.N}
    (hg : ∀ i, g i (P.incl y) = 0)
    (hβ : Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β y = 0) (t : Fin (r + 1)) :
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (wordTestForm g β t) y = 0 := by
  cases t using Fin.cases with
  | zero => exact hβ
  | succ i => exact ContinuousAlternatingMap.ext fun _ => hg i

variable (inA : Bool) (hd : d ≤ n) (g : Fin r → P.M → ℝ)
  (β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin d]→L[ℝ] ℝ)
  {ι : Type} {V : Interaction n P.M ι} {τ : Fin 0 → V.Monomial} (R : Fin (r + 1) → ι)
  {J : {I : List ι // I ≠ []}} (hJ : J.1 = List.ofFn R) {q : ℕ}
  (α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q)

include hJ in
/-- **There is a graph**: the letters in their order. -/
theorem exists_isGraph_wordList :
    ∃ Γ, IsGraph V (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)) τ
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) Γ := by
  set hp := wordTestDegree_le (n := n) d r hd
  set G := testData c inA hp (wordTestForm g β)
  set l := wordList c inA hp (wordTestForm g β) R (J := J) α
  have hTs := block_testList c inA hp (wordTestForm g β) R
  have hblock : ∀ b : Fin (boundaryCount G l), blockAt G l b = (inA, J.1) :=
    fun b => blockAt_wordList c inA hp (wordTestForm g β) R α b
  have hcount : boundaryCount G l = 1 := boundaryCount_wordList c inA hp (wordTestForm g β) R α
  have hlen : ∀ b : Fin (boundaryCount G l), (blockAt G l b).2.length = r + 1 := fun b => by
    rw [hblock b, hJ, List.length_ofFn]
  have hget : ∀ b (e : Fin (blockAt G l b).2.length),
      (blockAt G l b).2.get e = R ⟨e.1, lt_of_lt_of_eq e.2 (hlen b)⟩ := by
    intro b e
    have key : ∀ (z : List ι) (hz : z = List.ofFn R) (e : Fin z.length),
        z.get e = R ⟨e.1, by simpa [hz] using e.2⟩ := by
      rintro z rfl e
      exact List.getElem_ofFn _
    exact key _ (by rw [hblock b, hJ]) e
  let Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length := fun h => Sum.inr
    (match h with
      | Sum.inl h => h.1.elim0
      | Sum.inr ⟨b, e⟩ =>
        testPosition c inA hp (wordTestForm g β) R α ⟨e.1, lt_of_lt_of_eq e.2 (hlen b)⟩)
  refine ⟨Γ, fun h h' e => absurd e (by simp [Γ]), fun h a e => ?_, fun a ha => ?_⟩
  · rcases h with ⟨v, -⟩ | ⟨b, i⟩
    · exact v.elim0
    obtain rfl := Sum.inr.inj e
    refine ⟨R ⟨i.1, lt_of_lt_of_eq i.2 (hlen b)⟩,
      Sum.inr (⟨i.1, lt_of_lt_of_eq i.2 (hlen b)⟩, false), ?_⟩
    rw [get_testPosition]
    have hf : HalfEdge.field (V := V) (G := G) (τ := τ) (l := l) (Sum.inr ⟨b, i⟩) =
        if inA then Sum.inr (R ⟨i.1, lt_of_lt_of_eq i.2 (hlen b)⟩)
          else Sum.inl (R ⟨i.1, lt_of_lt_of_eq i.2 (hlen b)⟩) := by
      simp only [HalfEdge.field, hget b i]
      rw [show (blockAt G l b).1 = inA by rw [hblock b]]
    cases inA
    · exact Or.inl ⟨hf, rfl⟩
    · exact Or.inr ⟨hf, rfl⟩
  · rcases a with ⟨_ | s, hs⟩
    · exact absurd ha (Option.some_ne_none _)
    have hs' : s < r + 1 := by simpa [l, testList] using hs
    let b : Fin (boundaryCount G l) :=
      ⟨0, hcount ▸ Nat.one_pos⟩
    refine ⟨Sum.inr ⟨b, ⟨s, lt_of_lt_of_eq hs' (hlen b).symm⟩⟩, rfl, ?_⟩
    rintro (⟨v, -⟩ | ⟨b', e⟩) he
    · exact v.elim0
    obtain rfl : b' = b := eq_of_wordList c inA hp (wordTestForm g β) R α _ _
    have hv : e.1 + 1 = s + 1 := congrArg Fin.val (Sum.inr.inj he)
    rw [show e = ⟨s, lt_of_lt_of_eq hs' (hlen b).symm⟩ from Fin.ext (Nat.succ.inj hv)]

/-- The data of the factor of the composite field or of a test coordinate. -/
def testDatum (q : ℕ) (J : {I : List ι // I ≠ []}) :
    Option (Fin (r + 1)) → ℤ × Option (ℤ × ℕ)
  | none => ((q : ℤ), some (compositeDegree n inA J.1.length - q, 0))
  | some t => ((wordTestDegree d r t : ℤ),
      some ((testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)).variables ι |>.degree
        (Sum.inl (!inA, R t, Sum.inr (t, false))), t.1 + 1))

/-- The total degree of a factor. -/
def testItemDegree (q : ℕ) (J : {I : List ι // I ≠ []}) (o : Option (Fin (r + 1))) : ℤ :=
  (testDatum c inA hd g β R q J o).1 +
    ((testDatum c inA hd g β R q J o).2.map Prod.fst).getD 0

/-- A test coordinate and its form have together the degree of the field. -/
theorem testItemDegree_some (t : Fin (r + 1)) :
    testItemDegree c inA hd g β R q J (some t) = if inA then (n : ℤ) - 1 else 1 := by
  have := wordTestDegree_le d r hd t
  show (wordTestDegree d r t : ℤ) + (if (!inA) = true
    then 1 - (probeDegree n (wordTestDegree d r) (fun _ => inA) (t, false) : ℤ)
    else (probeDegree n (wordTestDegree d r) (fun _ => inA) (t, false) : ℤ) - 2) = _
  cases inA
  all_goals simp [probeDegree]
  all_goals omega

/-- The order in which the functions come first. -/
def scalarsFirst (r : ℕ) : List (Option (Fin (r + 1))) :=
  (List.finRange r).map (fun i => some i.succ) ++ [none, some 0]

/-- The key that puts the composite field first and then the test coordinates in their order. -/
def testKey (o : Option (Fin (r + 1))) : ℕ :=
  o.elim 0 fun t => t.1 + 1

/-- The sign of all graphs of the word. -/
def testSign (q : ℕ) (J : {I : List ι // I ≠ []}) : ℝ :=
  signValue (sortingSign (keyed (testItemDegree c inA hd g β R q J) testKey (scalarsFirst r))) *
    signValue (dataSign (n : ℤ) ((scalarsFirst r).map (testDatum c inA hd g β R q J)))

include hJ in
/-- **All graphs have one integrand.** -/
theorem graphIntegrand_wordList (hq : q + d = n)
    (hR : Even (if inA then (n : ℤ) - 1 else 1) ∨ Function.Injective R)
    {Γ : HalfEdge V (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)) τ
          (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) →
      HalfEdge V (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)) τ
          (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) ⊕
        Fin (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α).length}
    (hΓ : IsGraph V (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)) τ
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) Γ)
    (b : Fin (boundaryCount (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α)))
    (x y w) :
    graphIntegrand V (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)) τ
        (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) Γ x y w =
      (testSign c inA hd g β R q J : ℂ) * ((Manifold.wedgeForms (J := 𝓡 n) α.1
        (fun z => (∏ i, g i (P.incl z)) • Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β z)
        (y b) (fun a => (w (Fin.cast (by
          rw [boundaryCount_wordList]; omega) a)).2 b) : ℝ) :
            ℂ) := by
  set F := testFactor c inA (wordTestDegree_le d r hd) (wordTestForm g β) R α y b
  have hTs := block_testList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R
  have hcount : boundaryCount (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) = 1 :=
    boundaryCount_wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R α
  have hdim : ((0 * (n + 1) + boundaryCount
      (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) * n : ℕ) : ℤ) =
        (n : ℤ) := by
    simp [hcount]
  obtain ⟨-, t, ht, hperm⟩ :=
    exists_leaves c inA (wordTestDegree_le d r hd) (wordTestForm g β) R α hΓ
  have hfac : graphFactors V (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)) τ
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) Γ x y =
      (none :: (insertionList V (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)) τ
          (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α)).map
          (some ∘ t)).map F :=
    graphFactors_wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R α
      (fun h => (ht h).1) x y b
  have hrank : ∀ h : HalfEdge V (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)) τ
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α),
      HalfEdge.rank Γ h = 0 + boundaryCount
        (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
        (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) +
          2 * h.position := fun h => by
    unfold HalfEdge.rank
    rw [show Γ h = Sum.inr (testPosition c inA (wordTestDegree_le d r hd) (wordTestForm g β) R α
        (t h)) from (ht h).1]
  -- the action is in the order of the factors
  have hact : sortingSign (actionOrder V
      (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)) τ
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α)
      (HalfEdge.rank Γ)) = 1 := by
    refine sortingSign_eq_one ?_
    have hfin : List.finRange (boundaryCount
        (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
        (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α)) = [b] :=
      List.ext_getElem
      (by rw [List.length_finRange]; exact hcount) fun i _ _ =>
        eq_of_wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R α _ _
    simp only [actionOrder, List.finRange_zero, List.flatMap_nil, List.nil_append, hfin,
      List.flatMap_cons, List.append_nil, boundaryInsertions, List.map_map, List.pairwise_cons,
      List.mem_map]
    refine ⟨?_, List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun {e e'} hlt => ?_)⟩
    · rintro z ⟨e, -, rfl⟩
      simp only [Function.comp_apply, hrank]
      have := b.2
      omega
    · simp only [Function.comp_apply, hrank, HalfEdge.position]
      have : e.1 < e'.1 := hlt
      omega
  set ts := (insertionList V (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)) τ
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α)).map t
  have hL : (none :: ts.map some).Perm (none :: (List.finRange (r + 1)).map some) :=
    (hperm.map some).cons _
  have hsorted : sortingSign (keyed (testItemDegree c inA hd g β R q J) testKey
      (none :: (List.finRange (r + 1)).map some)) = 1 := by
    refine sortingSign_eq_one (List.pairwise_map.2 (List.pairwise_cons.2
      ⟨fun o _ => Nat.zero_le _, List.pairwise_map.2 ?_⟩))
    exact (List.pairwise_lt_finRange _).imp fun {a a'} hlt => Nat.add_le_add_right
      (le_of_lt (show a.1 < a'.1 from hlt)) 1
  have hts : sortingSign (keyed (testItemDegree c inA hd g β R q J) testKey
      (none :: ts.map some)) = 1 := by
    rcases hR with he | hinj
    · rw [keyed, List.map_cons, sortingSign_cons, sortingSign_eq_one_of_even (fun z hz => ?_),
        one_mul]
      · refine Int.negOnePow_even _ ?_
        simp [crossParity, testKey]
      · simp only [List.mem_map] at hz
        obtain ⟨o, ⟨s, -, rfl⟩, rfl⟩ := hz
        simpa [testItemDegree_some] using he
    · have hins : ts.map R = (List.finRange (r + 1)).map R := by
        rw [List.map_map, ← List.ofFn_eq_map, ← hJ,
          show R ∘ t = fun h => letter h.field from funext fun h => (ht h).2]
        exact map_letter_insertionList hTs τ
      rw [(List.map_injective_iff.2 hinj) hins]
      exact hsorted
  have hFdata : ∀ o, factorData (F o) = testDatum c inA hd g β R q J o := by
    rintro (_ | s)
    · exact Prod.ext rfl rfl
    · refine Prod.ext rfl ?_
      show some (parameterDegree (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R
          (J := J) α)
        (some (testPosition c inA (wordTestDegree_le d r hd) (wordTestForm g β) R α s)),
        (testPosition c inA (wordTestDegree_le d r hd) (wordTestForm g β) R α s).1) = _
      rw [parameterDegree, get_testPosition]
      rfl
  have hFdeg : ∀ o, factorDegree (F o) = testItemDegree c inA hd g β R q J o := by
    intro o
    rw [testItemDegree, ← hFdata]
    cases h : (F o).2 <;> simp [factorDegree, factorData, h, parameterDegree]
  have hpos : ∀ {L : List (Option (Fin (r + 1)))}, L.Nodup →
      (L.filterMap fun o => (F o).2).Nodup := fun {L} hnd => by
    refine hnd.filterMap ?_
    rintro (_ | s) (_ | s') z hz hz' <;>
      simp only [F, testFactor, Option.mem_def, Option.some.injEq] at hz hz' <;>
      subst hz <;> have := congrArg Fin.val hz' <;> simp [testPosition] at this
    · rfl
    · exact congrArg some (Fin.ext this.symm)
  have hkey : Function.Injective (testKey (r := r)) := by
    rintro (_ | s) (_ | s') he <;> simp [testKey] at he
    · rfl
    · exact congrArg some (Fin.ext he)
  have hnd₀ : (none :: (List.finRange (r + 1)).map some).Nodup :=
    List.nodup_cons.2 ⟨by simp, (List.nodup_finRange _).map (Option.some_injective _)⟩
  have hS : (scalarsFirst r).Perm (none :: (List.finRange (r + 1)).map some) := by
    refine (List.perm_ext_iff_of_nodup ?_ hnd₀).2 fun o => ?_
    · refine ((List.nodup_finRange r).map
        fun i j e => Fin.succ_injective _ (Option.some.inj e)).append
        (by simp) fun o ho ho' => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ho
      simp [Fin.succ_ne_zero] at ho'
    · rcases o with _ | s
      · simp [scalarsFirst]
      · refine ⟨fun _ => by simp, fun _ => ?_⟩
        cases s using Fin.cases with
        | zero => simp [scalarsFirst]
        | succ i => simp [scalarsFirst]
  have h₁ := signedProduct_perm F testKey (0 * (n + 1) + boundaryCount
      (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) * n) hL
    ((hL.nodup_iff.2 hnd₀).map hkey) (hpos (hL.nodup_iff.2 hnd₀)) w
  have h₂ := signedProduct_perm F testKey (0 * (n + 1) + boundaryCount
      (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) * n) hS
    ((hS.nodup_iff.2 hnd₀).map hkey) (hpos (hS.nodup_iff.2 hnd₀)) w
  simp only [hFdeg] at h₁ h₂
  rw [hts, hsorted] at h₁
  rw [hsorted] at h₂
  have hone : signValue (1 : ℤˣ) = 1 := by simp [signValue]
  rw [hone, one_mul, one_mul] at h₁
  rw [hone, one_mul] at h₂
  have hsp : graphIntegrand V (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β)) τ
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) Γ x y w =
      ((signedProduct ((none :: ts.map some).map F)
        (0 * (n + 1) + boundaryCount (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
            (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) * n) w : ℝ)
            : ℂ) := by
    rw [graphIntegrand, hact, one_mul, hfac, List.map_map]
    simp only [signedProduct, signValue, ts, List.map_map]
    push_cast
    rfl
  rw [hsp, h₁, ← h₂, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  rw [signedProduct, parameterSign_eq_dataSign, List.map_map,
    List.map_congr_left (f := factorData ∘ F) (g := testDatum c inA hd g β R q J)
      fun o _ => hFdata o,
    hdim,
    ← mul_assoc]
  refine congrArg (testSign c inA hd g β R q J * ·) ?_
  -- the product of the forms
  set A := (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ
    (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))
    (Fin (boundaryCount (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
        (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α)) →
        EuclideanSpace ℝ (Fin n))) with hA
  have hN : q + d = (0 * (n + 1) + boundaryCount
      (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
      (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α) * n) := by
    simp [hcount, hq]
  have hsc : ∀ i : Fin r, (F (some i.succ)).1 = (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
      (ConfigurationVector n 0 (boundaryCount
        (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
        (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α))) (Fin 0)
        (g i (P.incl (y b)))⟩ : HomForm _) :=
    fun i => congrArg (Sigma.mk 0) (ContinuousAlternatingMap.ext fun _ => rfl)
  rw [scalarsFirst, List.map_append, List.map_append, List.map_map, List.map_map,
    List.map_congr_left (f := (Prod.fst ∘ F) ∘ fun i : Fin r => some i.succ) fun i _ => hsc i,
    wedgeValue_constants_append (fun i => g i (P.incl (y b))) (List.finRange r),
    ← List.ofFn_eq_map, List.prod_ofFn]
  show _ * wedgeValue [⟨q, (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
      α.1 (y b)).compContinuousLinearMap A⟩,
    ⟨d, (show EuclideanSpace ℝ (Fin n) [⋀^Fin d]→L[ℝ] ℝ from
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β (y b)).compContinuousLinearMap A⟩] w = _
  rw [wedgeValue_pair _ _ hN, Manifold.WedgeAlgebra.wedgeAt_compContinuousLinearMap]
  simp only [Manifold.wedgeForms]
  exact smul_wedgeAt_comp A _ _ _ _

include hJ in
/-- **The value on the word**: a multiple, not zero, of the integral with the test forms. -/
theorem exists_coeff_zero_wordList (hg : ∀ i, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (g i))
    (hβ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) β) (hq : q + d = n)
    (hR : Even (if inA then (n : ℤ) - 1 else 1) ∨ Function.Injective R) :
    ∃ w : LaurentPolynomial ℂ, w ≠ 0 ∧
      ∀ α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q,
      PowerSeries.coeff 0 (feynmanState V
          (testData c inA (wordTestDegree_le d r hd) (wordTestForm g β))
          P.orientation P.boundaryOrientation
          (wordList c inA (wordTestDegree_le d r hd) (wordTestForm g β) R (J := J) α)) =
        Manifold.integral (𝓡 n) P.boundaryOrientation (Manifold.wedgeForms (J := 𝓡 n) α.1
          fun z => (∏ i, g i (P.incl z)) • Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β z) •
          w := by
  classical
  have hsm : ∀ α : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q,
      Manifold.IsSmoothForm (𝓡 n) (Manifold.wedgeForms (J := 𝓡 n) α.1 fun z =>
        (∏ i, g i (P.incl z)) • Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β z) := fun α =>
    Manifold.WedgeAlgebra.isSmoothForm_wedgeForms α.2.1 (Manifold.IsSmoothForm.fun_smul
      (contMDiff_finsetProd fun i _ => (hg i).comp P.smooth_incl) (hβ.pullback P.smooth_incl))
  set hp := wordTestDegree_le (n := n) d r hd
  set G := testData c inA hp (wordTestForm g β)
  let τ₀ : Fin 0 → V.Monomial := Fin.elim0
  let count : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q → ℕ := fun α =>
    (Finset.univ.filter (IsGraph V G τ₀
      (wordList c inA hp (wordTestForm g β) R (J := J) α))).card
  have hcard : ∀ α, count α = count 0 := fun α => by
    set l₀ := wordList c inA hp (wordTestForm g β) R (J := J)
      (0 : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q)
    set z := wordPoint (G := G) inA J q α
    have hi : z.1 = (l₀.get ⟨0, Nat.succ_pos _⟩).1 := rfl
    refine (Finset.card_equiv (graphTransport V
      (boundaryPositions_setPositions (congrArg CompositeIndex.block? hi))
      (block_setPositions (congrArg CompositeIndex.block? hi)) τ₀) fun Γ => ?_).symm
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans
      ((isGraph_setEntry hi Γ).symm.trans
        (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).symm)
  have hpos : count 0 ≠ 0 := by
    obtain ⟨Γ, hΓ⟩ := exists_isGraph_wordList c inA hd g β R hJ (V := V) (τ := τ₀)
      (0 : sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) q)
    exact Finset.card_ne_zero.2 ⟨Γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hΓ⟩⟩
  refine ⟨hbarMonomial ((count 0 : ℂ) * (blockConstant n inA (r + 1) *
    (testSign c inA hd g β R q J : ℂ))) (-(r + 1 : ℤ)), ?_, fun α => ?_⟩
  · rw [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, Ne, AddMonoidAlgebra.single_eq_zero]
    refine mul_ne_zero (Nat.cast_ne_zero.2 hpos) (mul_ne_zero ?_ (Complex.ofReal_ne_zero.2 ?_))
    · refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (by norm_num))
      cases inA <;> simp [Complex.I_ne_zero]
    · exact mul_ne_zero (by simp [signValue]) (by simp [signValue])
  · set l := wordList c inA hp (wordTestForm g β) R (J := J) α
    have hTs := block_testList c inA hp (wordTestForm g β) R
    have hcount : boundaryCount G l = 1 := boundaryCount_wordList c inA hp (wordTestForm g β) R α
    let b : Fin (boundaryCount G l) := ⟨0, hcount ▸ Nat.one_pos⟩
    have hweight : ∀ Γ ∈ Finset.univ.filter (IsGraph V G τ₀ l),
        graphWeight V G P.orientation P.boundaryOrientation τ₀ l Γ =
          hbarMonomial (blockConstant n inA (r + 1) * ((testSign c inA hd g β R q J : ℂ) *
            ((Manifold.integral (𝓡 n) P.boundaryOrientation (Manifold.wedgeForms (J := 𝓡 n) α.1
              fun z => (∏ i, g i (P.incl z)) •
                Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β z) : ℝ) : ℂ)))
            (-(r + 1 : ℤ)) := by
      intro Γ hΓ
      have hΓ := (Finset.mem_filter.1 hΓ).2
      obtain ⟨-, t, ht, -⟩ := exists_leaves c inA hp (wordTestForm g β) R α hΓ
      have hedge : edgeCount V G τ₀ l Γ = 0 := by
        simp [edgeCount, ht]
      have hblock : ∀ b', blockAt G l b' = (inA, J.1) := fun b' =>
        blockAt_wordList c inA hp (wordTestForm g β) R α b'
      have hlen : J.1.length = r + 1 := by rw [hJ, List.length_ofFn]
      have huniv : (Finset.univ : Finset (Fin (boundaryCount G l))) = {b} :=
        Finset.eq_singleton_iff_unique_mem.2
          ⟨Finset.mem_univ _, fun b' _ => eq_of_wordList c inA hp (wordTestForm g β) R α _ _⟩
      rw [graphWeight_eq, funext fun x => funext fun y => funext fun w =>
          graphIntegrand_wordList c inA hd g β R hJ α hq hR hΓ b x y w,
        BVBFV.configurationIntegral_mul_left,
        configurationIntegral_onlyPoint P.orientation P.boundaryOrientation b hcount hq
          (hsm α).continuousInCharts]
      simp [graphConstant, graphExponent, hedge, hblock, huniv, hlen]
    rw [coeff_feynmanState, Fintype.sum_subsingleton _ τ₀, Finset.sum_congr rfl hweight,
      Finset.sum_const, show (Finset.univ.filter (IsGraph V G τ₀ l)).card = count α from rfl,
      hcard, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, ← Complex.coe_smul,
      smul_hbarMonomial, ← Nat.cast_smul_eq_nsmul ℂ, smul_hbarMonomial]
    congr 1
    ring

end Value

end FieldTheoryResults.BVBFV
