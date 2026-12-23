/-
Graphs on two lists of variables that differ in the order of the letters of the words.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ConfigurationForm
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Basic
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Relabel

/-!
# Relettering boundary vertices

Two lists of variables carry the same forms and degrees at every position, and the insertions of
their boundary vertices correspond vertex by vertex, in some order of the letters at each vertex.
Corresponding graphs then have the same weight up to the sign of listing the action in the other
order.

## Main definitions

* `BVBFV.Relettering V G τ l l'`: the correspondence.
* `BVBFV.Relettering.graphMap`: the corresponding graph.
* `BVBFV.Relettering.sign`: the sign.

## Main results

* `BVBFV.Relettering.isGraph_graphMap`
* `BVBFV.Relettering.graphWeight_graphMap`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type}

variable (V : Interaction n M ι) (G : GaugeData n M N) {k : ℕ} (τ : Fin k → V.Monomial)
  (l l' : List (G.variables ι).Point) in
/-- A correspondence of the insertions on two lists of variables with equal forms and degrees,
respecting the vertices and the fields. -/
structure Relettering where
  /-- The numbers of boundary vertices agree. -/
  count_eq : boundaryCount G l' = boundaryCount G l
  /-- The numbers of variables agree. -/
  length_eq : l'.length = l.length
  /-- The boundary vertices stand at the same positions. -/
  position_eq : ∀ b, (boundaryPositions G l').get (Fin.cast count_eq.symm b) =
    Fin.cast length_eq.symm ((boundaryPositions G l).get b)
  /-- Residual variables are the same. -/
  residual_eq : ∀ a, CompositeIndex.block? (l.get a).1 = none →
    l'.get (Fin.cast length_eq.symm a) = l.get a
  /-- Only residual variables stand in place of residual ones. -/
  residual_iff : ∀ a, CompositeIndex.block? (l'.get (Fin.cast length_eq.symm a)).1 = none →
    CompositeIndex.block? (l.get a).1 = none
  /-- Variables in the same place have one degree. -/
  degree_eq : ∀ a, (G.variables ι).degree (l'.get (Fin.cast length_eq.symm a)).1 =
    (G.variables ι).degree (l.get a).1
  /-- Boundary vertices in the same place have one form. -/
  form_eq : ∀ b y, boundaryForm (G := G) ((boundaryPositions G l').get (Fin.cast count_eq.symm b))
    y = boundaryForm (G := G) ((boundaryPositions G l).get b) y
  /-- Words in the same place are in one representation. -/
  inA_eq : ∀ b, (blockAt G l' (Fin.cast count_eq.symm b)).1 = (blockAt G l b).1
  /-- Words in the same place have one length. -/
  wordLength_eq : ∀ b, (blockAt G l' (Fin.cast count_eq.symm b)).2.length =
    (blockAt G l b).2.length
  /-- The correspondence of the insertions. -/
  insertion : HalfEdge V G τ l ≃ HalfEdge V G τ l'
  /-- It fixes the insertions at bulk vertices. -/
  insertion_inl : ∀ g, insertion (Sum.inl g) = Sum.inl g
  /-- It respects the boundary vertices. -/
  insertion_inr : ∀ g, ∃ p, insertion (Sum.inr g) = Sum.inr ⟨Fin.cast count_eq.symm g.1, p⟩
  /-- It respects the fields. -/
  field_eq : ∀ h, (insertion h).field = h.field

variable {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l l' : List (G.variables ι).Point}

namespace Relettering

variable (R : Relettering V G τ l l')

/-- The corresponding slots. -/
def slotMap : GraphSlot V G τ l ≃ GraphSlot V G τ l' :=
  (Equiv.sumCongr (Equiv.refl _) (finCongr R.count_eq.symm)).sumCongr R.insertion

/-- The corresponding graph. -/
def graphMap : (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) ≃
    (HalfEdge V G τ l' → HalfEdge V G τ l' ⊕ Fin l'.length) :=
  Equiv.arrowCongr R.insertion (R.insertion.sumCongr (finCongr R.length_eq.symm))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The corresponding graph on a corresponding insertion. -/
theorem graphMap_apply (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (h : HalfEdge V G τ l) :
    R.graphMap P (R.insertion h) = (P h).map R.insertion (Fin.cast R.length_eq.symm) := by
  simp [graphMap]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions may be joined alike. -/
theorem canJoin_iff (h h' : HalfEdge V G τ l) :
    (R.insertion h).CanJoin (R.insertion h') ↔ h.CanJoin h' := by
  simp only [HalfEdge.CanJoin, R.field_eq]
  refine and_congr_right fun _ => ⟨fun H g g' e e' => H g g' ?_ ?_, fun H g g' e e' => H g g' ?_ ?_⟩
  · rw [e, R.insertion_inl]
  · rw [e', R.insertion_inl]
  · exact R.insertion.injective (e.trans (R.insertion_inl g).symm)
  · exact R.insertion.injective (e'.trans (R.insertion_inl g').symm)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding leaves are allowed alike. -/
theorem canBeLeaf_iff (h : HalfEdge V G τ l) (a : Fin l.length) :
    (R.insertion h).CanBeLeaf (Fin.cast R.length_eq.symm a) ↔ h.CanBeLeaf a := by
  simp only [HalfEdge.CanBeLeaf, R.field_eq]
  constructor
  · rintro ⟨i, r, hl⟩
    have hb : CompositeIndex.block? (l.get a).1 = none := R.residual_iff a <| by
      rcases hl with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> rfl
    exact ⟨i, r, by rwa [R.residual_eq a hb] at hl⟩
  · rintro ⟨i, r, hl⟩
    have hb : CompositeIndex.block? (l.get a).1 = none := by
      rcases hl with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> rfl
    exact ⟨i, r, by rwa [R.residual_eq a hb]⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Graphs correspond.** -/
theorem isGraph_graphMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsGraph V G τ l' (R.graphMap P) ↔ IsGraph V G τ l P := by
  have hc : Function.Bijective (Fin.cast R.length_eq.symm) := (finCongr R.length_eq.symm).bijective
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h h' e => ?_, fun h a e => ?_, fun a ha => ?_⟩
    · obtain ⟨e', hj⟩ := h1 (R.insertion h) (R.insertion h') (by rw [R.graphMap_apply, e]; rfl)
      refine ⟨?_, (R.canJoin_iff h h').1 hj⟩
      rw [R.graphMap_apply] at e'
      rcases hP : P h' with g | g <;> rw [hP] at e' <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq] at e'
      exact congrArg Sum.inl (R.insertion.injective e')
    · exact (R.canBeLeaf_iff h a).1
        (h2 _ (Fin.cast R.length_eq.symm a) (by rw [R.graphMap_apply, e]; rfl))
    · obtain ⟨g, hg, hu⟩ := h3 (Fin.cast R.length_eq.symm a) (by rw [R.residual_eq a ha]; exact ha)
      obtain ⟨h, rfl⟩ := R.insertion.surjective g
      rw [R.graphMap_apply] at hg
      refine ⟨h, ?_, fun h' e => R.insertion.injective (hu _ (by
        show R.graphMap P (R.insertion h') = _
        rw [R.graphMap_apply, e]; rfl))⟩
      rcases hP : P h with g | g <;> rw [hP] at hg <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq] at hg
      exact hP.trans (congrArg Sum.inr (hc.1 hg)) |>.trans rfl
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun g g' e => ?_, fun g a e => ?_, fun a ha => ?_⟩
    · obtain ⟨h, rfl⟩ := R.insertion.surjective g
      obtain ⟨h', rfl⟩ := R.insertion.surjective g'
      rw [R.graphMap_apply] at e
      rcases hP : P h with u | u <;> rw [hP] at e <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq] at e
      obtain rfl := R.insertion.injective e
      exact ⟨by rw [R.graphMap_apply, (h1 h u hP).1]; rfl, (R.canJoin_iff h u).2 (h1 h u hP).2⟩
    · obtain ⟨h, rfl⟩ := R.insertion.surjective g
      rw [R.graphMap_apply] at e
      rcases hP : P h with u | u <;> rw [hP] at e <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq] at e
      subst e
      exact (R.canBeLeaf_iff h u).2 (h2 h u hP)
    · obtain ⟨a, rfl⟩ := hc.2 a
      obtain ⟨h, hh, hu⟩ := h3 a (R.residual_iff a ha)
      refine ⟨R.insertion h, by show R.graphMap P _ = _; rw [R.graphMap_apply, hh]; rfl,
        fun g e => ?_⟩
      obtain ⟨h', rfl⟩ := R.insertion.surjective g
      rw [R.graphMap_apply] at e
      rcases hP : P h' with u | u <;> rw [hP] at e <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq] at e
      exact congrArg R.insertion (hu h' (hP.trans (congrArg Sum.inr (hc.1 e))))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions have factors alike. -/
theorem hasFactor_graphMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (h : HalfEdge V G τ l) :
    HalfEdge.hasFactor (R.graphMap P) (R.insertion h) = HalfEdge.hasFactor P h := by
  simp only [HalfEdge.hasFactor, R.graphMap_apply, R.field_eq]
  rcases P h with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The numbers of edges agree. -/
theorem edgeCount_graphMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    edgeCount V G τ l' (R.graphMap P) = edgeCount V G τ l P := by
  unfold edgeCount
  congr 1
  refine (Finset.card_equiv R.insertion fun h => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, R.graphMap_apply]
  rcases P h with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Blocks of corresponding slots. -/
theorem slotBlock_graphMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (s : GraphSlot V G τ l) :
    slotBlock (R.graphMap P) (R.slotMap s) = (slotBlock P s).map R.slotMap := by
  rcases s with s | h
  · rfl
  · simp only [slotMap, Equiv.sumCongr_apply, Sum.map_inr, slotBlock, R.graphMap_apply]
    rcases P h with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding slots list the slots of the corresponding graph. -/
theorem graphSlots_perm (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    ((graphSlots V G τ l P).map R.slotMap).Perm (graphSlots V G τ l' (R.graphMap P)) := by
  refine (List.perm_ext_iff_of_nodup ((nodup_graphSlots P).map R.slotMap.injective)
    (nodup_graphSlots _)).2 fun s => ?_
  obtain ⟨s, rfl⟩ := R.slotMap.surjective s
  rw [List.mem_map_of_injective R.slotMap.injective]
  rcases s with (v | b) | h
  · simp [slotMap, graphSlots]
  · simp [slotMap, graphSlots]
  · simp [slotMap, graphSlots, mem_insertionList, R.hasFactor_graphMap]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Positions of corresponding insertions. -/
theorem point_eq (h : HalfEdge V G τ l) (x : Fin k → M) (y : Fin (boundaryCount G l') → N) :
    (R.insertion h).point x y = h.point x (y ∘ Fin.cast R.count_eq.symm) := by
  rcases h with g | g
  · rw [R.insertion_inl]; rfl
  · obtain ⟨p, e⟩ := R.insertion_inr g
    rw [e]; rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Differentials of the positions of corresponding insertions. -/
theorem pointDeriv_eq (h : HalfEdge V G τ l) (y : Fin (boundaryCount G l') → N) :
    (R.insertion h).pointDeriv y = (h.pointDeriv (y ∘ Fin.cast R.count_eq.symm)).comp
      (configurationCast n k R.count_eq) := by
  rcases h with g | g
  · rw [R.insertion_inl]; rfl
  · obtain ⟨p, e⟩ := R.insertion_inr g
    rw [e]; rfl

/-- A factor in the place of another one. -/
def castFactor (f : Factor n k (boundaryCount G l) l.length) :
    Factor n k (boundaryCount G l') l'.length :=
  (f.1.comp (configurationCast n k R.count_eq), f.2.map (Fin.cast R.length_eq.symm))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The factor of a leaf. -/
theorem slotFactor_leaf {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {h : HalfEdge V G τ l} {a : Fin l.length} (e : P h = Sum.inr a)
    (hb : CompositeIndex.block? (l.get a).1 = none) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) :
    slotFactor P x y (Sum.inr h) =
      ((residualForm (G := G) a (h.point x y)).comp (h.pointDeriv y), some a) := by
  refine Prod.ext ?_ (by simp [slotFactor, slotPosition, e])
  show (⟨insertionDegree (P h), insertionFormAt x y h (P h)⟩ : HomForm _) = _
  rw [e]
  refine Eq.trans ?_ (mk_castDegree_comp _ (residualForm_degree (G := G) hb (h.point x y))
    (h.pointDeriv y))
  simp only [insertionFormAt, residualFieldForm, dif_pos hb]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The factor of a boundary vertex. -/
theorem slotFactor_boundary (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N) (b : Fin (boundaryCount G l)) :
    slotFactor P x y (Sum.inl (Sum.inr b)) =
      ((boundaryForm (G := G) ((boundaryPositions G l).get b) (y b)).comp
        (boundaryProjection n b), some ((boundaryPositions G l).get b)) :=
  Prod.ext (mk_castDegree_comp _ (boundaryForm_degree (isSome_block_boundaryPositions b) (y b))
    (boundaryProjection n b)) rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Factors at corresponding slots agree.** -/
theorem slotFactor_graphMap {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (x : Fin k → M) (y : Fin (boundaryCount G l') → N)
    (s : GraphSlot V G τ l) :
    slotFactor (R.graphMap P) x y (R.slotMap s) =
      R.castFactor (slotFactor P x (y ∘ Fin.cast R.count_eq.symm) s) := by
  rcases s with (v | b) | h
  · rfl
  · show slotFactor _ x y (Sum.inl (Sum.inr (Fin.cast R.count_eq.symm b))) = _
    rw [slotFactor_boundary, slotFactor_boundary]
    refine Prod.ext ?_ (congrArg some (R.position_eq b))
    exact (congrArg (fun a => HomForm.comp a (boundaryProjection n (Fin.cast R.count_eq.symm b)))
      (R.form_eq b _)).trans rfl
  · show slotFactor _ x y (Sum.inr (R.insertion h)) = _
    rcases e : P h with u | u
    · refine Prod.ext ?_ ?_
      · show (⟨insertionDegree (R.graphMap P (R.insertion h)),
          insertionFormAt x y (R.insertion h) (R.graphMap P (R.insertion h))⟩ : HomForm _) =
          HomForm.comp ⟨insertionDegree (P h), insertionFormAt x _ h (P h)⟩ _
        rw [R.graphMap_apply, e, Sum.map_inl]
        show HalfEdge.edgeForm x y (R.insertion h) (R.insertion u) =
          (HalfEdge.edgeForm x (y ∘ Fin.cast R.count_eq.symm) h u).comp _
        unfold HalfEdge.edgeForm
        rw [R.point_eq, R.point_eq, R.pointDeriv_eq, R.pointDeriv_eq]
        rfl
      · show slotPosition _ (Sum.inr (R.insertion h)) = _
        simp [castFactor, slotFactor, slotPosition, R.graphMap_apply, e]
    · have hb := block_eq_none_of_isGraph hP h u e
      have hb' : CompositeIndex.block? (l'.get (Fin.cast R.length_eq.symm u)).1 = none := by
        rw [R.residual_eq u hb]; exact hb
      rw [slotFactor_leaf (a := Fin.cast R.length_eq.symm u) (by rw [R.graphMap_apply, e]; rfl) hb',
        slotFactor_leaf e hb]
      refine Prod.ext ?_ rfl
      rw [R.point_eq, R.pointDeriv_eq]
      unfold residualForm
      rw [R.residual_eq u hb]
      rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The data of the parameters do not change. -/
theorem factorData_castFactor (f : Factor n k (boundaryCount G l) l.length) :
    factorData (R.castFactor f) = factorData f := by
  obtain ⟨a, _ | p⟩ := f
  · rfl
  · refine Prod.ext rfl ?_
    simp only [factorData, castFactor, Option.map_some, parameterDegree]
    rw [R.degree_eq p]
    rfl

/-- The sign of listing the action in the other order. -/
def sign (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : ℤˣ :=
  sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P) ∘ R.slotMap.symm)
      (actionSlots V G τ l')) *
    sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P)) (actionSlots V G τ l))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Corresponding integrands agree** up to the sign. -/
theorem graphIntegrand_graphMap {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1) (x : Fin k → M)
    (y : Fin (boundaryCount G l') → N)
    (w : Fin (k * (n + 1) + boundaryCount G l' * n) →
      ConfigurationVector n k (boundaryCount G l')) :
    graphIntegrand V G τ l' (R.graphMap P) x y w = ((signValue (R.sign P) : ℝ) : ℂ) *
      graphIntegrand V G τ l P x (y ∘ Fin.cast R.count_eq.symm)
        (configurationCast n k R.count_eq ∘ w ∘ Fin.cast (by rw [R.count_eq])) := by
  set y₀ := y ∘ Fin.cast R.count_eq.symm
  have key : ∀ (l₀ : List (G.variables ι).Point)
      (Q : HalfEdge V G τ l₀ → HalfEdge V G τ l₀ ⊕ Fin l₀.length) x y w,
      graphIntegrand V G τ l₀ Q x y w =
        ((signValue (sortingSign (actionOrder V G τ l₀ (HalfEdge.rank Q))) *
          signedProduct (graphFactors V G τ l₀ Q x y)
            (k * (n + 1) + boundaryCount G l₀ * n) w : ℝ) : ℂ) := by
    intro l₀ Q x y w
    simp only [graphIntegrand, signedProduct, signValue, Units.val_mul, Int.cast_mul]
    push_cast
    ring
  have hflat : ((graphSlots V G τ l P).map R.slotMap).flatMap (slotBlock (R.graphMap P)) =
      ((graphSlots V G τ l P).flatMap (slotBlock P)).map R.slotMap := by
    rw [List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun s _ => R.slotBlock_graphMap P s
  have e1 := graphIntegrand_eq_signedProduct ((R.isGraph_graphMap P).2 hP) hdeg
    (slotKey (HalfEdge.rank P) ∘ R.slotMap.symm) (R.graphSlots_perm P)
    (by rw [hflat, List.pairwise_map]; simpa using pairwise_slotKey_rank hP) x y w
    (k * (n + 1) + boundaryCount G l' * n)
  have e2 : signedProduct (((graphSlots V G τ l P).map R.slotMap).map
        (slotFactor (R.graphMap P) x y)) (k * (n + 1) + boundaryCount G l' * n) w =
      signedProduct ((graphSlots V G τ l P).map (slotFactor P x y₀))
        (k * (n + 1) + boundaryCount G l * n)
        (configurationCast n k R.count_eq ∘ w ∘ Fin.cast (by rw [R.count_eq])) := by
    rw [List.map_map, List.map_congr_left (f := slotFactor (R.graphMap P) x y ∘ R.slotMap)
      (g := R.castFactor ∘ slotFactor P x y₀) fun s _ => R.slotFactor_graphMap hP x y s]
    simp only [signedProduct, parameterSign_eq_dataSign, List.map_map]
    refine congrArg₂ (fun a b : ℝ => a * b) (congrArg signValue ?_) ?_
    · refine congrArg₂ dataSign ?_ (List.map_congr_left fun s _ => R.factorData_castFactor _)
      rw [R.count_eq]
    · rw [wedgeValue_congr_cast (M := k * (n + 1) + boundaryCount G l * n) _ (by rw [R.count_eq]) w,
        ← wedgeValue_map_comp _ (configurationCast n k R.count_eq), List.map_map]
      rfl
  rw [key, e1, e2, key, graphFactors_eq_map_slots P (block_eq_none_of_isGraph hP) x y₀,
    actionOrder_eq_keyed (τ := τ) (l := l), ← Complex.ofReal_mul]
  congr 1
  simp only [sign, signValue_mul]
  linear_combination -(signValue (sortingSign (keyed slotItemDegree
    (slotKey (HalfEdge.rank P) ∘ R.slotMap.symm) (actionSlots V G τ l'))) *
    signedProduct ((graphSlots V G τ l P).map (slotFactor P x y₀))
      (k * (n + 1) + boundaryCount G l * n)
      (configurationCast n k R.count_eq ∘ w ∘ Fin.cast (by rw [R.count_eq]))) *
    signValue_mul_self (sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P))
      (actionSlots V G τ l)))

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

/-- An integral of a multiple. -/
theorem configurationIntegral_ofReal_mul {k m : ℕ} (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (oN : Manifold.Orientation (𝓡 n) N) (c : ℝ)
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ) :
    configurationIntegral oM oN (fun x y w => (c : ℂ) * F x y w) =
      (c : ℂ) * configurationIntegral oM oN F :=
  Supplements.configurationIntegral_const_mul _ F

/-- **Corresponding graphs have one weight** up to the sign. -/
theorem graphWeight_graphMap {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1)
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N) :
    graphWeight V G oM oN τ l' (R.graphMap P) =
      LaurentPolynomial.C ((signValue (R.sign P) : ℝ) : ℂ) * graphWeight V G oM oN τ l P := by
  have hint : configurationIntegral oM oN (graphIntegrand V G τ l' (R.graphMap P)) =
      ((signValue (R.sign P) : ℝ) : ℂ) *
        configurationIntegral oM oN (graphIntegrand V G τ l P) := by
    rw [show graphIntegrand V G τ l' (R.graphMap P) = _ from funext fun x => funext fun y =>
      funext fun w => R.graphIntegrand_graphMap hP hdeg x y w, configurationIntegral_ofReal_mul,
      configurationIntegral_cast oM oN R.count_eq]
  have hprod : (∏ b, blockConstant n (blockAt G l' b).1 (blockAt G l' b).2.length) =
      ∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length := by
    refine (Fintype.prod_equiv (finCongr R.count_eq.symm) _ _ fun b => ?_).symm
    rw [finCongr_apply, R.inA_eq, R.wordLength_eq]
  have hsum : (∑ b, ((blockAt G l' b).2.length : ℤ)) =
      ∑ b, ((blockAt G l b).2.length : ℤ) := by
    refine (Fintype.sum_equiv (finCongr R.count_eq.symm) _ _ fun b => ?_).symm
    rw [finCongr_apply, R.wordLength_eq]
  simp only [graphWeight, hint, hprod, hsum, R.edgeCount_graphMap, hbarMonomial, ← mul_assoc,
    ← map_mul]
  congr 2
  ring

end Relettering

end BVBFV
