/-
Operators on functionals of boundary fields, extended to functionals of all fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Formal
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Master
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.SegmentOperators
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling

/-!
# Operators on functionals of boundary fields, extended to all fields

An operator `u` on functionals of the composite boundary fields acts on the functionals that also
depend on residual fields, as `u ⊗ 1`.  If `u` is a linear operator on the functionals that are
symmetric in the letters, so is `u ⊗ 1`.  If `u` also keeps degrees, `u ⊗ 1` commutes with the
Laplacian of the residual fields, and if it carries one boundary operator to another, `u ⊗ 1` does
so with the operators `ħ² Δ + Ω` of the master equation.

## Main definition

* `StatementNotions.BVBFV.IsFunctionalOperator`: a linear operator on the functionals that are
  symmetric in the letters.

## Main results

* `StatementNotions.BVBFV.extendToResidual_extendToResidual`
* `StatementNotions.BVBFV.IsFunctionalOperator.isSymmetricFunctional`
* `StatementNotions.BVBFV.isSymmetricFunctional_masterOperator_of_boundaryData`: `ħ² Δ + Ω` keeps the
  symmetric functionals of all fields if `Ω` keeps those of the boundary fields.
* `StatementNotions.BVBFV.IsFunctionalOperator.extendToResidual_masterOperator`
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- Exchanging two neighbours with one key costs nothing. -/
theorem sortingSign_swap_of_eq {α : Type*} [LinearOrder α] (pre post : List (ℤ × α)) {x y : ℤ × α}
    (h : x.2 = y.2) :
    sortingSign (pre ++ x :: y :: post) = sortingSign (pre ++ y :: x :: post) := by
  obtain ⟨p, a⟩ := x
  obtain ⟨q, b⟩ := y
  obtain rfl : a = b := h
  simp only [sortingSign, sortingParity_append, sortingParity,
    crossParity_perm_right (List.Perm.swap (q, a) (p, a) post)]
  congr 1
  simp
  ring

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}
  {F : List (G.variables ι).Point → StateRing}

/-- The dependence of a symmetric functional on boundary variables. -/
theorem isSymmetricFunctional_comp_withResidualTail (hF : IsSymmetricFunctional F)
    (l : List (G.variables ι).Point) :
    IsSymmetricFunctional (G := G.boundaryData G.eta) (F ∘ withResidualTail G.eta l) :=
  ⟨mem_formalFunctionals_inclusion_append G hF.1 _, isWordSymmetric_inclusion_append G hF.2 _⟩

/-- Its degree. -/
theorem hasDegree_comp_withResidualTail {k : ℤ} (hd : HasDegree k F)
    (l : List (G.variables ι).Point) :
    HasDegree (k - (G.variables ι).listDegree (l.filter fun x => (boundaryPart? G G.eta x).isNone))
      (F ∘ withResidualTail G.eta l) := fun b hb => hd _ fun h => hb (by
  rw [← h, withResidualTail, listDegree_append, add_sub_cancel_right,
    listDegree_map _ fun x => (degree_boundaryInclusion G x).1])

/-- The sign of moving the boundary entries also past a residual one in front. -/
theorem boundarySortingSign_cons (r) (v : (G.variables ι).space (Sum.inl r))
    (l : List (G.variables ι).Point) :
    (boundarySortingSign G.eta (⟨Sum.inl r, v⟩ :: l) : StateRing) =
      koszulSign StateRing ((G.variables ι).degree (Sum.inl r))
        (((G.boundaryData G.eta).variables ι).listDegree
          (l.filterMap (boundaryPart? G G.eta))) * boundarySortingSign G.eta l := by
  have h : (((l.map fun x => ((G.variables ι).degree x.1,
      if (boundaryPart? G G.eta x).isSome then (0 : ℕ) else 1)).filter
        fun y => y.2 < 1).map Prod.fst).sum =
      ((G.boundaryData G.eta).variables ι).listDegree (l.filterMap (boundaryPart? G G.eta)) := by
    rw [← listDegree_map (boundaryInclusion G G.eta) fun x => (degree_boundaryInclusion G x).1,
      map_boundaryInclusion_filterMap, GradedSpace.listDegree, List.filter_map, List.map_map]
    refine congrArg List.sum (congrArg₂ List.map rfl (List.filter_congr fun x _ => ?_))
    cases h : boundaryPart? G G.eta x <;> simp [h]
  simp only [boundarySortingSign, List.map_cons, sortingSign_cons, koszulSign]
  rw [← h, Units.val_mul, Int.cast_mul, mul_comm]
  simp [crossParity, boundaryPart?]

/-- Extensions of operators compose. -/
theorem extendToResidual_extendToResidual
    (u u' : (List ((G.boundaryData G.eta).variables ι).Point → StateRing) →
      List ((G.boundaryData G.eta).variables ι).Point → StateRing)
    (F : List (G.variables ι).Point → StateRing) :
    extendToResidual G G.eta u' (extendToResidual G G.eta u F) =
      extendToResidual G G.eta (u' ∘ u) F := by
  funext l
  refine congrArg (_ * ·) (congrFun (congrArg u' (funext fun b => ?_)) _)
  show (boundarySortingSign G.eta (withResidualTail G.eta l b) : StateRing) *
    u (F ∘ withResidualTail G.eta (withResidualTail G.eta l b))
      ((withResidualTail G.eta l b).filterMap (boundaryPart? G G.eta)) =
    u (F ∘ withResidualTail G.eta l) b
  rw [boundarySortingSign_withResidualTail, filterMap_withResidualTail,
    withResidualTail_withResidualTail, Int.cast_one, one_mul]

/-- The operator `u` on functionals of the boundary fields keeps those that are symmetric in the
letters and is linear on them. -/
structure IsFunctionalOperator (G : GaugeData n M N)
    (u : (List ((G.boundaryData G.eta).variables ι).Point → StateRing) →
      List ((G.boundaryData G.eta).variables ι).Point → StateRing) : Prop where
  map_symmetric : ∀ {F}, IsSymmetricFunctional F → IsSymmetricFunctional (u F)
  map_add : ∀ {F F'}, IsSymmetricFunctional F → IsSymmetricFunctional F' →
    u (F + F') = u F + u F'
  map_smul : ∀ (a : StateRing) {F}, IsSymmetricFunctional F → u (a • F) = a • u F

namespace IsFunctionalOperator

variable {u : (List ((G.boundaryData G.eta).variables ι).Point → StateRing) →
    List ((G.boundaryData G.eta).variables ι).Point → StateRing}
  (hu : IsFunctionalOperator G u)

include hu

/-- **The extension keeps the symmetric functionals** of all variables. -/
theorem isSymmetricFunctional (hF : IsSymmetricFunctional F) :
    IsSymmetricFunctional (extendToResidual G G.eta u F) := by
  set p := boundaryPart? G (ι := ι) G.eta with hp
  set E := extendToResidual G G.eta u F
  have hE : ∀ l, E l = (boundarySortingSign G.eta l : StateRing) *
      u (F ∘ withResidualTail G.eta l) (l.filterMap p) := fun l => rfl
  have hsym : ∀ l, IsSymmetricFunctional (G := G.boundaryData G.eta)
      (u (F ∘ withResidualTail G.eta l)) := fun l =>
    hu.map_symmetric (isSymmetricFunctional_comp_withResidualTail hF l)
  have hsign : ∀ (pre post : List (G.variables ι).Point) i v v',
      boundarySortingSign G.eta (pre ++ ⟨i, v⟩ :: post) =
        boundarySortingSign G.eta (pre ++ ⟨i, v'⟩ :: post) := fun pre post i v v' => by
    rcases i with r | d <;> simp [boundarySortingSign, boundaryPart?]
  have htail : ∀ (pre post : List (G.variables ι).Point) d v,
      withResidualTail G.eta (pre ++ ⟨Sum.inr d, v⟩ :: post) =
        withResidualTail G.eta (pre ++ post) := fun pre post d v => funext fun b => by
    simp [withResidualTail, boundaryPart?]
  have hpart : ∀ (pre post : List (G.variables ι).Point) d v,
      (pre ++ ⟨Sum.inr d, v⟩ :: post).filterMap p =
        pre.filterMap p ++ ⟨Sum.inr d, v⟩ :: post.filterMap p := fun pre post d v => by
    simp [hp, boundaryPart?]
  have hpart' : ∀ (pre post : List (G.variables ι).Point) r v,
      (pre ++ ⟨Sum.inl r, v⟩ :: post).filterMap p = (pre ++ post).filterMap p := fun _ _ r v => by
    rw [List.filterMap_append, List.filterMap_append]
    exact congrArg (_ ++ ·) (List.filterMap_cons_none rfl)
  have htail' : ∀ (pre post : List (G.variables ι).Point) r v b,
      withResidualTail G.eta (pre ++ ⟨Sum.inl r, v⟩ :: post) b =
        (b.map (boundaryInclusion G G.eta) ++ pre.filter fun x => (p x).isNone) ++
          ⟨Sum.inl r, v⟩ :: post.filter fun x => (p x).isNone := fun pre post r v b => by
    simp [withResidualTail, hp, boundaryPart?]
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩,
    fun pre post inA w v a b q α => ?_⟩
  · rw [hE, hE, hE, hsign pre post i (v + v') v, hsign pre post i v' v, ← mul_add]
    refine congrArg (_ * ·) ?_
    rcases i with r | d
    · rw [hpart', hpart', hpart', ← Pi.add_apply]
      refine congrFun (Eq.trans (congrArg u (funext fun b => ?_))
        (hu.map_add (isSymmetricFunctional_comp_withResidualTail hF (pre ++ ⟨Sum.inl r, v⟩ :: post))
          (isSymmetricFunctional_comp_withResidualTail hF (pre ++ ⟨Sum.inl r, v'⟩ :: post)))) _
      show F _ = F _ + F _
      rw [htail', htail', htail']
      exact hF.1.1 _ _ (Sum.inl r) v v'
    · rw [htail, htail, htail, hpart, hpart, hpart]
      exact (hsym _).1.1 _ _ (Sum.inr d) v v'
  · rw [hE, hE, hsign pre post i (c • v) v, ← mul_smul_comm]
    refine congrArg (_ * ·) ?_
    rcases i with r | d
    · rw [hpart', hpart']
      refine (congrFun (Eq.trans (congrArg u (funext fun b => ?_))
        (hu.map_smul (algebraMap ℝ StateRing c) (isSymmetricFunctional_comp_withResidualTail hF
          (pre ++ ⟨Sum.inl r, v⟩ :: post)))) _).trans (algebraMap_smul StateRing c _)
      show F _ = algebraMap ℝ StateRing c • F _
      rw [htail', htail', algebraMap_smul]
      exact hF.1.2.1 _ _ (Sum.inl r) c v
    · rw [htail, htail, hpart, hpart]
      exact (hsym _).1.2.1 _ _ (Sum.inr d) c v
  · have hs : (p x).isSome = (p y).isSome → boundarySortingSign G.eta (pre ++ x :: y :: post) =
        boundarySortingSign G.eta (pre ++ y :: x :: post) := fun h => by
      simp only [boundarySortingSign, List.map_append, List.map_cons]
      rw [sortingSign_swap_of_eq]
      simp [← hp, h]
    have hd : (p x).isSome ≠ (p y).isSome →
        (boundarySortingSign G.eta (pre ++ x :: y :: post) : StateRing) =
        koszulSign StateRing ((G.variables ι).degree x.1) ((G.variables ι).degree y.1) *
          (boundarySortingSign G.eta (pre ++ y :: x :: post) : StateRing) := fun h => by
      simp only [boundarySortingSign, List.map_append, List.map_cons, koszulSign]
      rw [sortingSign_swap_adjacent, Units.val_mul, Int.cast_mul]
      simp only [← hp]
      intro h'
      apply h
      revert h'
      cases (p x).isSome <;> cases (p y).isSome <;> simp
    have hmix : (p x).isSome ≠ (p y).isSome →
        (pre ++ x :: y :: post).filterMap p = (pre ++ y :: x :: post).filterMap p ∧
          withResidualTail G.eta (pre ++ x :: y :: post) =
            withResidualTail G.eta (pre ++ y :: x :: post) := fun h => by
      cases hx : p x <;> cases hy : p y <;> simp only [hx, hy, Option.isSome_none,
        Option.isSome_some, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at h
      all_goals
        refine ⟨by simp [hx, hy], funext fun b => ?_⟩
        simp [withResidualTail, ← hp, hx, hy]
    rw [hE, hE]
    by_cases h : (p x).isSome = (p y).isSome
    · rw [hs h, mul_left_comm]
      refine congrArg (_ * ·) ?_
      obtain ⟨r | d, v⟩ := x <;> obtain ⟨r' | d', v'⟩ := y
      · rw [hpart' pre _ r v, hpart' pre post r' v', hpart' pre _ r' v', hpart' pre post r v]
        refine congrFun (Eq.trans (congrArg u (funext fun b => ?_)) (hu.map_smul
          (koszulSign StateRing _ _) (isSymmetricFunctional_comp_withResidualTail hF
            (pre ++ ⟨Sum.inl r', v'⟩ :: ⟨Sum.inl r, v⟩ :: post)))) _
        show F _ = koszulSign StateRing _ _ * F _
        rw [htail' pre _ r v, htail' pre _ r' v']
        exact hF.1.2.2 _ _ ⟨Sum.inl r, v⟩ ⟨Sum.inl r', v'⟩
      · cases h
      · cases h
      · rw [htail pre _ d v, htail pre _ d' v', htail pre _ d' v', htail pre _ d v,
          hpart pre _ d v, hpart pre _ d' v']
        exact (hsym _).1.2.2 _ _ ⟨Sum.inr d, v⟩ ⟨Sum.inr d', v'⟩
    · rw [hd h, (hmix h).1, (hmix h).2, mul_assoc]
  · have h₁ := fun L : {I : List ι // I ≠ []} => congrArg₂ (fun f m => u (F ∘ f) m)
      (htail pre post (inA, L, q) α) (hpart pre post (inA, L, q) α)
    refine (hE _).trans (Eq.trans ?_ (congrArg (_ * ·) (hE _)).symm)
    rw [mul_left_comm]
    refine congrArg₂ (· * ·) (congrArg Int.cast ?_) ((h₁ ⟨w ++ a :: b :: v, by simp⟩).trans
      (((hsym (pre ++ post)).2 _ _ inA w v a b q α).trans
        (congrArg (_ * ·) (h₁ ⟨w ++ b :: a :: v, by simp⟩).symm)))
    have hd : (G.variables ι).degree (Sum.inr (inA, ⟨w ++ a :: b :: v, by simp⟩, q)) =
        (G.variables ι).degree (Sum.inr (inA, ⟨w ++ b :: a :: v, by simp⟩, q)) :=
      congrArg (fun k : ℕ => compositeDegree n inA k - (q : ℤ)) (by simp)
    simp [boundarySortingSign, boundaryPart?, hd]

/-- The extension is additive. -/
theorem extendToResidual_add {F' : List (G.variables ι).Point → StateRing}
    (hF : IsSymmetricFunctional F) (hF' : IsSymmetricFunctional F') :
    extendToResidual G G.eta u (F + F') =
      extendToResidual G G.eta u F + extendToResidual G G.eta u F' :=
  funext fun l => (congrArg (_ * ·) (congrFun (hu.map_add
    (isSymmetricFunctional_comp_withResidualTail hF l)
      (isSymmetricFunctional_comp_withResidualTail hF' l)) _)).trans (mul_add _ _ _)

/-- It commutes with constants. -/
theorem extendToResidual_smul (a : StateRing) (hF : IsSymmetricFunctional F) :
    extendToResidual G G.eta u (a • F) = a • extendToResidual G G.eta u F :=
  funext fun l => (congrArg (_ * ·) (congrFun (hu.map_smul a
    (isSymmetricFunctional_comp_withResidualTail hF l)) _)).trans (mul_left_comm _ _ _)

/-- It respects finite sums. -/
theorem extendToResidual_finset_sum {κ : Type*} (s : Finset κ)
    {f : κ → List (G.variables ι).Point → StateRing} (h : ∀ a, IsSymmetricFunctional (f a)) :
    extendToResidual G G.eta u (∑ a ∈ s, f a) = ∑ a ∈ s, extendToResidual G G.eta u (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h₀ := hu.extendToResidual_smul 0 (IsSymmetricFunctional.finset_sum ∅ fun b _ => h b)
    rwa [zero_smul, zero_smul] at h₀
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact hu.extendToResidual_add (h a) (IsSymmetricFunctional.finset_sum _ fun b _ => h b)

variable (hu₀ : ∀ {F}, IsSymmetricFunctional F → ∀ {m}, HasDegree m F → HasDegree m (u F))

include hu₀

omit hu in
/-- **The extension keeps degrees** of functionals of all variables. -/
theorem hasDegree (hF : IsSymmetricFunctional F) {k : ℤ} (hd : HasDegree k F) :
    HasDegree k (extendToResidual G G.eta u F) := fun l hl => by
  refine mul_eq_zero_of_right _ (hu₀ (isSymmetricFunctional_comp_withResidualTail hF l)
    (hasDegree_comp_withResidualTail hd l) _ fun e => hl ?_)
  have h' := ((List.filter_append_perm (fun x => (boundaryPart? G G.eta x).isSome) l).map
    fun x => (G.variables ι).degree x.1).sum_eq
  simp only [Option.not_isSome, List.map_append, List.sum_append] at h'
  rw [← map_boundaryInclusion_filterMap] at h'
  exact h'.symm.trans ((congrArg (· + _) ((listDegree_map _
    (fun x => (degree_boundaryInclusion G x).1) _).trans e)).trans (sub_add_cancel _ _))

/-- **The extension commutes with residual derivatives.** -/
theorem extendToResidual_insertion (hF : IsSymmetricFunctional F) {k : ℤ} (hd : HasDegree k F) (r)
    (v : (G.variables ι).space (Sum.inl r)) :
    extendToResidual G G.eta u (_root_.BVBFV.insertion ⟨Sum.inl r, v⟩ F) =
      _root_.BVBFV.insertion ⟨Sum.inl r, v⟩ (extendToResidual G G.eta u F) := by
  funext l
  set x : (G.variables ι).Point := ⟨Sum.inl r, v⟩
  set f := F ∘ withResidualTail G.eta (x :: l)
  have hf : IsSymmetricFunctional (G := G.boundaryData G.eta) f :=
    isSymmetricFunctional_comp_withResidualTail hF _
  set L := l.filter fun x => (boundaryPart? G G.eta x).isNone
  set a := (G.variables ι).degree (Sum.inl r)
  have hdeg : ∀ b : List ((G.boundaryData G.eta).variables ι).Point,
      (G.variables ι).listDegree (b.map (boundaryInclusion G G.eta)) =
        ((G.boundaryData G.eta).variables ι).listDegree b :=
    listDegree_map _ fun x => (degree_boundaryInclusion G x).1
  have htail : ∀ b, f b = F (b.map (boundaryInclusion G G.eta) ++ x :: L) := fun b => by
    simp [f, x, L, withResidualTail, boundaryPart?]
  have hfd : HasDegree (k - (G.variables ι).listDegree (x :: L)) f :=
    hasDegree_comp_withResidualTail hd (x :: l)
  have htwist : _root_.BVBFV.insertion x F ∘ withResidualTail G.eta l = twist a f := by
    funext b
    refine Eq.trans ?_ (congrArg (_ * ·) (htail b)).symm
    rw [formalFunctionals_perm_cons hF.1, hdeg, koszulSign_comm, ← mul_assoc,
      koszulSign_mul_self, one_mul]
    rfl
  show (boundarySortingSign G.eta l : StateRing) *
      u (_root_.BVBFV.insertion x F ∘ withResidualTail G.eta l) _ =
    (boundarySortingSign G.eta (x :: l) : StateRing) * u f _
  have h : u (twist a f) = twist a (u f) := (congrArg u (twist_of_hasDegree hfd a)).trans
    ((hu.map_smul _ hf).trans (twist_of_hasDegree (hu₀ hf hfd) a).symm)
  rw [htwist, h, boundarySortingSign_cons, mul_assoc, mul_left_comm]
  rfl

variable [Fintype ι]

/-- **The extension commutes with the Laplacian** of the residual fields. -/
theorem extendToResidual_residualLaplacian (hF : IsSymmetricFunctional F) {k : ℤ}
    (hd : HasDegree k F) :
    extendToResidual G G.eta u (residualLaplacian G F) =
      residualLaplacian G (extendToResidual G G.eta u F) := by
  have e : ∀ F : List (G.variables ι).Point → StateRing, residualLaplacian G F =
      ∑ i : ι, ∑ r : G.Res, koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) •
        _root_.BVBFV.insertion (residualPoint G true i r)
          (_root_.BVBFV.insertion (residualPoint G false i r) F) := fun F => by
    funext l
    simp only [residualLaplacian, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hs := fun i r => (hF.insertion (residualPoint G false i r)).insertion
    (residualPoint G true i r)
  rw [e, e, hu.extendToResidual_finset_sum _ fun i => IsSymmetricFunctional.finset_sum _
    fun r _ => (hs i r).smul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu.extendToResidual_finset_sum _ fun r => (hs i r).smul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine (hu.extendToResidual_smul _ (hs i r)).trans (congrArg (_ • ·) ?_)
  have hd' : HasDegree (k - (G.variables ι).degree (residualPoint G false i r).1)
      (_root_.BVBFV.insertion (residualPoint G false i r) F) := fun l hl => hd _ fun h => hl (by
    rw [← h, listDegree_cons, add_sub_cancel_left])
  exact (hu.extendToResidual_insertion hu₀ (hF.insertion _) hd' _ _).trans
    (congrArg _ (hu.extendToResidual_insertion hu₀ hF hd _ _))

variable [T2Space N] [CompactSpace N] {V : Interaction n M ι} {oN : Manifold.Orientation (𝓡 n) N}
  {η η' : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  (hΩ : ∀ {F}, IsSymmetricFunctional F → u (boundaryOperator V (G.boundaryData η) oN F) =
    boundaryOperator V (G.boundaryData η') oN (u F))

include hΩ

omit hu₀ in
/-- If the operator carries the one boundary operator to the other, so does its extension. -/
theorem extendToResidual_boundaryOperator (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (hF : IsSymmetricFunctional F) :
    extendToResidual G G.eta u (boundaryOperator V { G with eta := η } oN F) =
      boundaryOperator V { G with eta := η' } oN (extendToResidual G G.eta u F) := by
  have e := fun η {f} (hf : f ∈ formalFunctionals (G.variables ι) StateRing) =>
    (funext fun l => boundaryOperator_eq_extend_eta G hA V oN η hn hf l :
      boundaryOperator V { G with eta := η } oN f =
        extendToResidual G G.eta (boundaryOperator V (G.boundaryData η) oN) f)
  refine (congrArg (extendToResidual G G.eta u) (e η hF.1)).trans
    ((extendToResidual_extendToResidual _ u F).trans (Eq.trans (funext fun l => ?_)
      ((extendToResidual_extendToResidual u _ F).symm.trans
        (e η' (hu.isSymmetricFunctional hF).1).symm)))
  exact congrArg (_ * ·) (congrFun (hΩ (isSymmetricFunctional_comp_withResidualTail hF l)) _)

/-- **The extension carries the one operator of the master equation to the other.** -/
theorem extendToResidual_masterOperator (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (hF : IsSymmetricFunctional F) {k : ℤ} (hd : HasDegree k F)
    (hm : IsSymmetricFunctional (masterOperator V { G with eta := η } oN F)) :
    extendToResidual G G.eta u (masterOperator V { G with eta := η } oN F) =
      masterOperator V { G with eta := η' } oN (extendToResidual G G.eta u F) := by
  have hΔ := hF.residualLaplacian.smul (constantCoefficient 1 2)
  have hΩF : IsSymmetricFunctional (boundaryOperator V { G with eta := η } oN F) := by
    have h := hm.add (hF.residualLaplacian.smul (-constantCoefficient 1 2))
    rw [neg_smul] at h
    convert h using 1
    exact (add_neg_cancel_comm _ _).symm
  refine (hu.extendToResidual_add hΔ hΩF).trans (congrArg₂ (· + ·) ?_
    (hu.extendToResidual_boundaryOperator hΩ hn hA hF))
  rw [hu.extendToResidual_smul _ hF.residualLaplacian,
    hu.extendToResidual_residualLaplacian hu₀ hF hd]
  rfl

end IsFunctionalOperator

variable [T2Space N] [CompactSpace N] {V : Interaction n M ι} {oN : Manifold.Orientation (𝓡 n) N}

/-- The boundary operator is additive. -/
theorem boundaryOperator_add (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (F F' : List (G.variables ι).Point → StateRing) :
    boundaryOperator V G oN (F + F') = boundaryOperator V G oN F + boundaryOperator V G oN F' := by
  funext l
  refine PowerSeries.ext fun K => ?_
  have h := fun X => agreeUpTo_boundaryOperator G hA V hn oN K X l K le_rfl
  rw [Pi.add_apply, map_add, h, h, h, derivation_add, collapseField_add, ← map_add]
  congr 1
  simp only [Pi.add_apply]
  ring

variable [Fintype ι]

/-- The operator of the master equation is additive. -/
theorem masterOperator_add (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (F F' : List (G.variables ι).Point → StateRing) :
    masterOperator V G oN (F + F') = masterOperator V G oN F + masterOperator V G oN F' := by
  funext l
  simp only [masterOperator, Pi.add_apply, residualLaplacian_add, mul_add,
    boundaryOperator_add hn hA]
  ring

variable {η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  (hΩ : ∀ {F}, IsSymmetricFunctional F →
    IsSymmetricFunctional (G := G.boundaryData G.eta) (boundaryOperator V (G.boundaryData η) oN F))

include hΩ

/-- **`Ω` keeps the symmetric functionals of all fields** if it keeps those of the boundary
fields. -/
theorem isSymmetricFunctional_boundaryOperator_of_boundaryData (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (hF : IsSymmetricFunctional F) :
    IsSymmetricFunctional (boundaryOperator V { G with eta := η } oN F) := by
  have hu : IsFunctionalOperator G (boundaryOperator V (G.boundaryData η) oN) :=
    { map_symmetric := hΩ
      map_add := fun {F F'} _ _ => boundaryOperator_add (G := G.boundaryData η) hn hA F F'
      map_smul := fun a F _ => StateScaling.boundaryOperator_smul (G := G.boundaryData η) a F }
  have e : boundaryOperator V { G with eta := η } oN F =
      extendToResidual G G.eta (boundaryOperator V (G.boundaryData η) oN) F :=
    funext fun l => boundaryOperator_eq_extend_eta G hA V oN η hn hF.1 l
  rw [e]
  exact hu.isSymmetricFunctional hF

/-- **`ħ² Δ + Ω` keeps the symmetric functionals of all fields** if `Ω` keeps those of the boundary
fields. -/
theorem isSymmetricFunctional_masterOperator_of_boundaryData (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (hF : IsSymmetricFunctional F) :
    IsSymmetricFunctional (masterOperator V { G with eta := η } oN F) := by
  have h := isSymmetricFunctional_boundaryOperator_of_boundaryData hΩ hn hA hF
  exact (hF.residualLaplacian.smul (constantCoefficient 1 2)).add h

end StatementNotions.BVBFV
