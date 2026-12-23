/-
The state of a theory does not depend on how its polynomial is written.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Relettering
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamTestForms
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# Rearranged monomials

Two interactions on one manifold may have monomials that differ by a scalar and by the order of the
fields.  Corresponding graphs then have the same weight up to the scalars and the signs of the
rearrangements.  So the state depends on the polynomial alone, not on the list of its monomials.

## Main definitions

* `BVBFV.Rearrangement V V' t t'`: one monomial is a rearranged multiple of another one.
* `BVBFV.Rearrangement.factor`: the factor by which the weight of a graph changes.

## Main results

* `BVBFV.Rearrangement.graphWeight_graphMap`: corresponding graphs.
* `BVBFV.feynmanState_eq_of_rearrangement`: **equal states.**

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

/-- Rearranging items inside their blocks changes the sign of sorting by the signs of the blocks. -/
theorem sortingSign_flatMap_rearrange {α J U : Type*} [LinearOrder α] (deg : J → ℤ) (key : J → α)
    {B B' : U → List J} (h : ∀ u, (B' u).Perm (B u)) (post : List J) (L : List U) :
    sortingSign (keyed deg key (L.flatMap B' ++ post)) =
      (L.map fun u => sortingSign (keyed deg key (B' u)) * sortingSign (keyed deg key (B u))).prod *
        sortingSign (keyed deg key (L.flatMap B ++ post)) := by
  have hadd : ∀ X Y : List J, sortingSign (keyed deg key (X ++ Y)) =
      sortingSign (keyed deg key X) * sortingSign (keyed deg key Y) *
        (crossParity (keyed deg key X) (keyed deg key Y)).negOnePow := fun X Y => by
    rw [keyed, List.map_append, sortingSign_append]
  induction L with
  | nil => simp
  | cons u L ih =>
    have h1 : (keyed deg key (L.flatMap B' ++ post)).Perm (keyed deg key (L.flatMap B ++ post)) :=
      ((List.Perm.flatMap_left _ fun u _ => h u).append_right post).map _
    have h2 : (keyed deg key (B' u)).Perm (keyed deg key (B u)) := (h u).map _
    have e : ∀ x p s c a : ℤˣ, x * (p * s) * c = x * a * p * (a * s * c) := fun x p s c a => by
      rw [show x * a * p * (a * s * c) = a * a * (x * (p * s) * c) by ac_rfl, Int.units_mul_self,
        one_mul]
    simp only [List.flatMap_cons, List.append_assoc, List.map_cons, List.prod_cons]
    rw [hadd, hadd (B u), ih, crossParity_perm_right h1, crossParity_perm_left h2]
    exact e _ _ _ _ _

/-- The monomial `t'` is a multiple of `t` with the fields in another order. -/
structure Rearrangement (V V' : Interaction n M ι) (t : V.Monomial) (t' : V'.Monomial) where
  /-- The new places of the fields. -/
  place : Fin (V.arity t) ≃ Fin (V'.arity t')
  /-- The fields agree. -/
  field_place : ∀ p, V'.field t' (place p) = V.field t p
  /-- The degrees of the coefficients agree. -/
  coeffDegree_eq : V'.coeffDegree t' = V.coeffDegree t
  /-- The scalar. -/
  scale : ℝ
  /-- The coefficients agree up to the scalar. -/
  coeffAt_eq : ∀ x, V'.coeffAt t' x = ⟨V.coeffDegree t, scale • V.coeff t x⟩

namespace Rearrangement

variable {V V' : Interaction n M ι}

/-- The scalar times the Koszul sign of bringing the fields back into their order. -/
def factor {t : V.Monomial} {t' : V'.Monomial} (R : Rearrangement V V' t t') : ℝ :=
  R.scale * signValue (sortingSign ((List.finRange (V'.arity t')).map fun p =>
    (fieldDegree n (V'.field t' p), R.place.symm p)))

variable {G : GaugeData n M N} {k : ℕ} {τ : Fin k → V.Monomial} {τ' : Fin k → V'.Monomial}
  (R : ∀ v, Rearrangement V V' (τ v) (τ' v)) (l : List (G.variables ι).Point)

/-- The corresponding insertions. -/
def insertion : HalfEdge V G τ l ≃ HalfEdge V' G τ' l :=
  (Equiv.sigmaCongrRight fun v => (R v).place).sumCongr (Equiv.refl _)

/-- The corresponding slots. -/
def slotMap : GraphSlot V G τ l ≃ GraphSlot V' G τ' l :=
  (Equiv.refl _).sumCongr (insertion R l)

/-- The corresponding graph. -/
def graphMap : (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) ≃
    (HalfEdge V' G τ' l → HalfEdge V' G τ' l ⊕ Fin l.length) :=
  Equiv.arrowCongr (insertion R l) ((insertion R l).sumCongr (Equiv.refl _))

variable {l}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The fields of corresponding insertions agree. -/
theorem field_insertion (h : HalfEdge V G τ l) : (insertion R l h).field = h.field := by
  rcases h with h | h
  · exact (R h.1).field_place h.2
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The corresponding graph on a corresponding insertion. -/
theorem graphMap_apply (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (h : HalfEdge V G τ l) :
    graphMap R l P (insertion R l h) = (P h).map (insertion R l) id := by
  simp [graphMap]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions may be joined alike. -/
theorem canJoin_insertion (h h' : HalfEdge V G τ l) :
    (insertion R l h).CanJoin (insertion R l h') ↔ h.CanJoin h' := by
  simp only [HalfEdge.CanJoin, field_insertion]
  refine and_congr_right fun _ => ?_
  rcases h with h | h <;> rcases h' with h' | h' <;> simp [insertion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Graphs correspond.** -/
theorem isGraph_graphMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsGraph V' G τ' l (graphMap R l P) ↔ IsGraph V G τ l P := by
  have hjoin : ∀ h h', graphMap R l P (insertion R l h) = Sum.inl (insertion R l h') ↔
      P h = Sum.inl h' := fun h h' => by
    rw [graphMap_apply]
    rcases P h with u | u <;> simp
  have hleaf : ∀ h a, graphMap R l P (insertion R l h) = Sum.inr a ↔ P h = Sum.inr a :=
    fun h a => by
    rw [graphMap_apply]
    rcases P h with u | u <;> simp
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← (insertion R l).forall_congr_right]
    refine forall_congr' fun h => ?_
    rw [← (insertion R l).forall_congr_right]
    exact forall_congr' fun h' => by rw [hjoin, hjoin, canJoin_insertion]
  · rw [← (insertion R l).forall_congr_right]
    refine forall_congr' fun h => forall_congr' fun a => ?_
    rw [hleaf, HalfEdge.CanBeLeaf, HalfEdge.CanBeLeaf, field_insertion]
  · refine forall_congr' fun a => imp_congr_right fun _ => ?_
    simp only [ExistsUnique, ← (insertion R l).exists_congr_right,
      ← (insertion R l).forall_congr_right, hleaf, (insertion R l).injective.eq_iff]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions have factors alike. -/
theorem hasFactor_graphMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (h : HalfEdge V G τ l) :
    HalfEdge.hasFactor (graphMap R l P) (insertion R l h) = HalfEdge.hasFactor P h := by
  simp only [HalfEdge.hasFactor, graphMap_apply, field_insertion]
  rcases P h with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The numbers of edges agree. -/
theorem edgeCount_graphMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    edgeCount V' G τ' l (graphMap R l P) = edgeCount V G τ l P := by
  unfold edgeCount
  congr 1
  refine (Finset.card_equiv (insertion R l) fun h => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphMap_apply]
  rcases P h with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Blocks of corresponding slots. -/
theorem slotBlock_graphMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (s : GraphSlot V G τ l) :
    slotBlock (graphMap R l P) (slotMap R l s) = (slotBlock P s).map (slotMap R l) := by
  rcases s with s | h
  · rfl
  · simp only [slotMap, Equiv.sumCongr_apply, Sum.map_inr, slotBlock, graphMap_apply]
    rcases P h with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding slots list the slots of the corresponding graph. -/
theorem graphSlots_perm (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    ((graphSlots V G τ l P).map (slotMap R l)).Perm (graphSlots V' G τ' l (graphMap R l P)) := by
  refine (List.perm_ext_iff_of_nodup ((nodup_graphSlots P).map (slotMap R l).injective)
    (nodup_graphSlots _)).2 fun s => ?_
  obtain ⟨s, rfl⟩ := (slotMap R l).surjective s
  rw [List.mem_map_of_injective (slotMap R l).injective]
  rcases s with (v | b) | h
  · simp [slotMap, graphSlots]
  · simp [slotMap, graphSlots]
  · simp [slotMap, graphSlots, mem_insertionList, hasFactor_graphMap]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding slots have one degree in the action. -/
theorem slotItemDegree_slotMap (s : GraphSlot V G τ l) :
    slotItemDegree (slotMap R l s) = slotItemDegree s := by
  rcases s with (v | b) | h
  · exact congrArg Nat.cast (R v).coeffDegree_eq
  · rfl
  · exact congrArg (fieldDegree n) (field_insertion R h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The coefficient of a bulk vertex is scaled. -/
theorem slotFactor_vertex (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N) (v : Fin k) :
    slotFactor (graphMap R l P) x y (slotMap R l (Sum.inl (Sum.inl v))) =
      (⟨V.coeffDegree (τ v), (R v).scale • slotFormAt P x y (Sum.inl (Sum.inl v))⟩, none) :=
  Prod.ext (congrArg (fun a => HomForm.comp a (bulkProjection n v)) ((R v).coeffAt_eq (x v))) rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The other factors agree. -/
theorem slotFactor_insertion (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N) (h : HalfEdge V G τ l) :
    slotFactor (graphMap R l P) x y (slotMap R l (Sum.inr h)) = slotFactor P x y (Sum.inr h) := by
  refine Prod.ext ?_ ?_
  · show (⟨insertionDegree (graphMap R l P (insertion R l h)),
      insertionFormAt x y (insertion R l h) (graphMap R l P (insertion R l h))⟩ : HomForm _) =
        ⟨insertionDegree (P h), insertionFormAt x y h (P h)⟩
    rw [graphMap_apply]
    rcases P h with u | u
    · rcases h with h | h <;> rcases u with u | u <;> rfl
    · rcases h with h | h <;> rfl
  · show slotPosition _ (Sum.inr (insertion R l h)) = _
    simp only [slotFactor, slotPosition, graphMap_apply]
    rcases P h with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The products of the factors agree** up to the scalars. -/
theorem signedProduct_slotMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N) (dim : ℕ) {q : ℕ}
    (w : Fin q → ConfigurationVector n k (boundaryCount G l)) :
    signedProduct (((graphSlots V G τ l P).map (slotMap R l)).map
        (slotFactor (graphMap R l P) x y)) dim w =
      (∏ v, (R v).scale) * signedProduct ((graphSlots V G τ l P).map (slotFactor P x y)) dim w := by
  set rest := ((List.finRange (boundaryCount G l)).map fun b =>
    (Sum.inl (Sum.inr b) : GraphSlot V G τ l)) ++
      ((insertionList V G τ l).filter (HalfEdge.hasFactor P)).map Sum.inr with hrest
  have hslots : graphSlots V G τ l P =
      (List.finRange k).map (fun v => Sum.inl (Sum.inl v)) ++ rest := List.append_assoc _ _ _
  have hother : ∀ s ∈ rest, slotFactor (graphMap R l P) x y (slotMap R l s) =
      slotFactor P x y s := fun s hs => by
    rcases s with (v | b) | h
    · simp [hrest] at hs
    · rfl
    · exact slotFactor_insertion R P x y h
  have hsign : parameterSign (((graphSlots V G τ l P).map (slotMap R l)).map
      (slotFactor (graphMap R l P) x y)) dim =
        parameterSign ((graphSlots V G τ l P).map (slotFactor P x y)) dim := by
    rw [parameterSign_eq_dataSign, parameterSign_eq_dataSign]
    simp only [List.map_map]
    refine congrArg (dataSign _) (List.map_congr_left fun s _ => ?_)
    rcases s with (v | b) | h
    · exact (congrArg factorData (slotFactor_vertex R P x y v)).trans rfl
    · rfl
    · exact congrArg factorData (slotFactor_insertion R P x y h)
  have hwedge := wedgeValue_map_smul (List.finRange k) (fun v => (R v).scale)
    (fun v => slotFormAt P x y (Sum.inl (Sum.inl v))) (rest.map fun s => (slotFactor P x y s).1) w
  rw [signedProduct, signedProduct, hsign, mul_left_comm, Fin.prod_univ_def]
  congr 1
  refine Eq.trans (congrArg (wedgeValue · w) ?_) (hwedge.trans (congrArg (_ * wedgeValue · w) ?_))
  · rw [hslots]
    simp only [List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun v _ => ?_)
      (List.map_congr_left fun s hs => congrArg Prod.fst (hother s hs))
    exact congrArg Prod.fst (slotFactor_vertex R P x y v)
  · rw [hslots]
    simp only [List.map_append, List.map_map]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The keys of different slots differ. -/
theorem slotKey_injective {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) : Function.Injective (slotKey (HalfEdge.rank P)) := by
  have hall : ∀ t, t ∈ (graphSlots V G τ l P).flatMap (slotBlock P) := fun t => by
    rw [(flatMap_slotBlock_perm hP).mem_iff, actionSlots_perm.mem_iff]
    rcases t with (u | b) | h <;> simp [mem_insertionList]
  exact fun s t e => List.inj_on_of_nodup_map
    (List.pairwise_map.2 ((pairwise_slotKey_rank hP).imp ne_of_lt)) (hall s) (hall t) e

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The sign of the action** changes by the signs of the rearrangements. -/
theorem sortingSign_actionSlots {α : Type*} [LinearOrder α] {key : GraphSlot V G τ l → α}
    (hkey : Function.Injective key) :
    sortingSign (keyed slotItemDegree (key ∘ (slotMap R l).symm) (actionSlots V' G τ' l)) =
      (∏ v, sortingSign ((List.finRange (V'.arity (τ' v))).map fun p =>
        (fieldDegree n (V'.field (τ' v) p), (R v).place.symm p))) *
          sortingSign (keyed slotItemDegree key (actionSlots V G τ l)) := by
  set B : Fin k → List (GraphSlot V G τ l) := fun v =>
    Sum.inl (Sum.inl v) :: (bulkInsertions V G τ l v).map Sum.inr with hB
  set B' : Fin k → List (GraphSlot V G τ l) := fun v => Sum.inl (Sum.inl v) ::
    (List.finRange (V'.arity (τ' v))).map fun p =>
      Sum.inr (Sum.inl ⟨v, (R v).place.symm p⟩) with hB'
  set post : List (GraphSlot V G τ l) := (List.finRange (boundaryCount G l)).flatMap fun b =>
    Sum.inl (Sum.inr b) :: (boundaryInsertions V G τ l b).map Sum.inr
  have hperm : ∀ v, (((List.finRange (V'.arity (τ' v))).map (R v).place.symm)).Perm
      (List.finRange (V.arity (τ v))) := fun v =>
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map (R v).place.symm.injective)
      (List.nodup_finRange _)).2 fun p => by
        simpa using ⟨(R v).place p, (R v).place.symm_apply_apply p⟩
  have hblock : ∀ v, (B' v).Perm (B v) := fun v => by
    refine List.Perm.cons _ ?_
    have := (hperm v).map fun p => (Sum.inr (Sum.inl ⟨v, p⟩) : GraphSlot V G τ l)
    simpa [bulkInsertions, List.map_map, Function.comp_def] using this
  have hlist : (actionSlots V' G τ' l).map (slotMap R l).symm =
      (List.finRange k).flatMap B' ++ post := by
    simp only [actionSlots, List.map_append, List.map_flatMap, List.map_cons, bulkInsertions,
      boundaryInsertions, List.map_map, post]
    rfl
  have hhead : keyed slotItemDegree (key ∘ (slotMap R l).symm) (actionSlots V' G τ' l) =
      keyed slotItemDegree key ((List.finRange k).flatMap B' ++ post) := by
    rw [← hlist, keyed, keyed, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    obtain ⟨s, rfl⟩ := (slotMap R l).surjective s
    simp only [Function.comp_apply, Equiv.symm_apply_apply, slotItemDegree_slotMap]
  rw [hhead, sortingSign_flatMap_rearrange _ _ hblock, Fin.prod_univ_def]
  refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun v _ => ?_)) rfl
  set ψ : Fin (V.arity (τ v)) → GraphSlot V G τ l := fun p => Sum.inr (Sum.inl ⟨v, p⟩)
  have hψ : Function.Injective (key ∘ ψ) := hkey.comp fun p q e => by simpa [ψ] using e
  have e1 : (B' v).map (fun s => (slotItemDegree s, key s)) =
      (slotItemDegree (Sum.inl (Sum.inl v) : GraphSlot V G τ l), key (Sum.inl (Sum.inl v))) ::
        keyed (slotItemDegree ∘ ψ) (key ∘ ψ)
          ((List.finRange (V'.arity (τ' v))).map (R v).place.symm) := by
    simp only [hB', keyed, List.map_cons, List.map_map]
    rfl
  have e2 : (B v).map (fun s => (slotItemDegree s, key s)) =
      (slotItemDegree (Sum.inl (Sum.inl v) : GraphSlot V G τ l), key (Sum.inl (Sum.inl v))) ::
        keyed (slotItemDegree ∘ ψ) (key ∘ ψ) (List.finRange (V.arity (τ v))) := by
    simp only [hB, keyed, List.map_cons, List.map_map, bulkInsertions]
    rfl
  have e3 := sortingSign_perm (slotItemDegree ∘ ψ) (f := key ∘ ψ) (g := fun p => p) (hperm v)
    (((List.nodup_finRange _).map (R v).place.symm.injective).map hψ)
    (((List.nodup_finRange _).map (R v).place.symm.injective).map Function.injective_id)
    ((List.pairwise_le_finRange _).imp fun h => h)
  have e4 : keyed (slotItemDegree ∘ ψ) (fun p => p)
      ((List.finRange (V'.arity (τ' v))).map (R v).place.symm) =
        (List.finRange (V'.arity (τ' v))).map fun p =>
          (fieldDegree n (V'.field (τ' v) p), (R v).place.symm p) := by
    rw [keyed, List.map_map]
    refine List.map_congr_left fun p _ => Prod.ext ?_ rfl
    show fieldDegree n (V.field (τ v) ((R v).place.symm p)) = _
    rw [← (R v).field_place, Equiv.apply_symm_apply]
  rw [keyed, keyed, e1, e2, sortingSign_cons, sortingSign_cons, e3, e4,
    crossParity_perm_right ((hperm v).map _)]
  have e : ∀ x y c : ℤˣ, x * y * c * (y * c) = x := fun x y c => by
    rw [show x * y * c * (y * c) = x * (y * y) * (c * c) by ac_rfl, Int.units_mul_self,
      Int.units_mul_self, mul_one, mul_one]
  exact e _ _ _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Corresponding integrands agree** up to the factors of the monomials. -/
theorem graphIntegrand_graphMap {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) → ConfigurationVector n k (boundaryCount G l)) :
    graphIntegrand V' G τ' l (graphMap R l P) x y w =
      ((∏ v, (R v).factor : ℝ) : ℂ) * graphIntegrand V G τ l P x y w := by
  have key : ∀ (W : Interaction n M ι) (σ : Fin k → W.Monomial)
      (Q : HalfEdge W G σ l → HalfEdge W G σ l ⊕ Fin l.length),
      graphIntegrand W G σ l Q x y w =
        ((signValue (sortingSign (actionOrder W G σ l (HalfEdge.rank Q))) *
          signedProduct (graphFactors W G σ l Q x y)
            (k * (n + 1) + boundaryCount G l * n) w : ℝ) : ℂ) := by
    intro W σ Q
    simp only [graphIntegrand, signedProduct, signValue, Units.val_mul, Int.cast_mul]
    push_cast
    ring
  have hflat : ((graphSlots V G τ l P).map (slotMap R l)).flatMap (slotBlock (graphMap R l P)) =
      ((graphSlots V G τ l P).flatMap (slotBlock P)).map (slotMap R l) := by
    rw [List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun s _ => slotBlock_graphMap R P s
  rw [key, graphIntegrand_eq_signedProduct ((isGraph_graphMap R P).2 hP) hdeg
    (slotKey (HalfEdge.rank P) ∘ (slotMap R l).symm) (graphSlots_perm R P)
    (by rw [hflat, List.pairwise_map]; simpa using pairwise_slotKey_rank hP) x y w,
    signedProduct_slotMap, sortingSign_actionSlots R (slotKey_injective hP), key,
    graphFactors_eq_map_slots P (block_eq_none_of_isGraph hP) x y, actionOrder_eq_keyed,
    ← Complex.ofReal_mul]
  congr 1
  have hprod : (∏ v, (R v).factor) = (∏ v, (R v).scale) *
      signValue (∏ v, sortingSign ((List.finRange (V'.arity (τ' v))).map fun p =>
        (fieldDegree n (V'.field (τ' v) p), (R v).place.symm p))) := by
    simp only [factor, Finset.prod_mul_distrib, signValue, Units.coe_prod, Int.cast_prod]
  rw [hprod, signValue_mul]
  ring

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

/-- **Corresponding graphs have one weight** up to the factors of the monomials. -/
theorem graphWeight_graphMap {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1)
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N) :
    graphWeight V' G oM oN τ' l (graphMap R l P) =
      ((∏ v, (R v).factor : ℝ) : ℂ) • graphWeight V G oM oN τ l P := by
  have hint : configurationIntegral oM oN (graphIntegrand V' G τ' l (graphMap R l P)) =
      ((∏ v, (R v).factor : ℝ) : ℂ) *
        configurationIntegral oM oN (graphIntegrand V G τ l P) := by
    rw [show graphIntegrand V' G τ' l (graphMap R l P) = _ from funext fun x => funext fun y =>
      funext fun w => graphIntegrand_graphMap R hP hdeg x y w,
      Relettering.configurationIntegral_ofReal_mul]
  rw [graphWeight, graphWeight, hint, edgeCount_graphMap, hbarMonomial, hbarMonomial,
    LaurentPolynomial.smul_eq_C_mul]
  simp only [← mul_assoc, ← map_mul]
  congr 2
  ring

end Rearrangement

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] {V V' : Interaction n M ι}
  {G : GaugeData n M N}

/-- A graph with a vertex whose coefficient is zero has weight zero. -/
theorem graphWeight_eq_zero_of_coeff {k : ℕ} {τ : Fin k → V.Monomial}
    {l : List (G.variables ι).Point} {v : Fin k} (h : ∀ x, V.coeff (τ v) x = 0)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N) :
    graphWeight V G oM oN τ l P = 0 := by
  have hz : graphIntegrand V G τ l P =
      fun x y w => ((0 : ℝ) : ℂ) * graphIntegrand V G τ l P x y w := by
    funext x y w
    have hmem : (⟨V.coeffDegree (τ v), 0⟩ : HomForm (ConfigurationVector n k (boundaryCount G l))) ∈
        (graphFactors V G τ l P x y).map Prod.fst := by
      refine List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩)), ?_⟩
      exact congrArg (fun a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (V.coeffDegree (τ v))]→L[ℝ] ℝ =>
        (⟨_, a.compContinuousLinearMap (bulkProjection n v)⟩ : HomForm _)) (h (x v))
    rw [graphIntegrand, wedgeValue_eq_zero_of_mem hmem]
    simp
  rw [graphWeight, hz, Relettering.configurationIntegral_ofReal_mul]
  simp [hbarMonomial]

open Classical in
/-- **The state depends on the polynomial alone**: it is the same for two interactions if the
monomials of the second one are those of the first one, written several times in various orders with
coefficients that add up. -/
theorem feynmanState_eq_of_rearrangement {K : Type*} [Fintype K] {t : K → V.Monomial}
    {t' : K → V'.Monomial} (R : ∀ a, Rearrangement V V' (t a) (t' a)) (ht' : Function.Injective t')
    (hzero : ∀ s ∉ Set.range t', ∀ x, V'.coeff s x = 0)
    (hsum : ∀ s, ∑ a with t a = s, (R a).factor = 1) (hdeg : ∀ r, G.deg r ≤ n + 1)
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N) :
    feynmanState V' G oM oN = feynmanState V G oM oN := by
  funext l
  refine PowerSeries.ext fun k => ?_
  rw [coeff_feynmanState, coeff_feynmanState]
  congr 1
  have hmap : ∀ α : Fin k → K, ∑ P ∈ Finset.univ.filter (IsGraph V' G (t' ∘ α) l),
      graphWeight V' G oM oN (t' ∘ α) l P = ((∏ v, (R (α v)).factor : ℝ) : ℂ) •
        ∑ P ∈ Finset.univ.filter (IsGraph V G (t ∘ α) l), graphWeight V G oM oN (t ∘ α) l P :=
    fun α => by
    rw [Finset.smul_sum]
    refine (Finset.sum_equiv (Rearrangement.graphMap (fun v => R (α v)) l) (fun P => ?_)
      fun P hP => ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Rearrangement.isGraph_graphMap (fun v => R (α v)) P).symm
    · exact (Rearrangement.graphWeight_graphMap (fun v => R (α v)) (Finset.mem_filter.1 hP).2 hdeg
        oM oN).symm
  rw [← Fintype.sum_of_injective (fun α : Fin k → K => t' ∘ α) (fun α β h => funext fun v =>
    ht' (congrFun h v)) _ _ (fun τ' hτ' => ?_) (fun α => (hmap α).symm)]
  · set S : (Fin k → V.Monomial) → LaurentPolynomial ℂ := fun τ =>
      ∑ P ∈ Finset.univ.filter (IsGraph V G τ l), graphWeight V G oM oN τ l P
    have hone : ∀ τ : Fin k → V.Monomial,
        ∑ α : Fin k → K with t ∘ α = τ, ∏ v, (R (α v)).factor = 1 := fun τ => by
      refine Eq.trans ?_ ((Finset.prod_univ_sum (fun v => Finset.univ.filter fun a => t a = τ v)
        fun _ a => (R a).factor).symm.trans (Finset.prod_eq_one fun v _ => hsum (τ v)))
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext α
      simp [Fintype.mem_piFinset, funext_iff]
    rw [← Finset.sum_fiberwise Finset.univ fun α : Fin k → K => t ∘ α]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_congr rfl fun α hα => show _ = ((∏ v, (R (α v)).factor : ℝ) : ℂ) • S τ by
        rw [← (Finset.mem_filter.1 hα).2], ← Finset.sum_smul, ← Complex.ofReal_sum, hone,
      Complex.ofReal_one, one_smul]
  · obtain ⟨v, hv⟩ : ∃ v, τ' v ∉ Set.range t' := by
      by_contra! h
      choose α hα using h
      exact hτ' ⟨α, funext hα⟩
    exact Finset.sum_eq_zero fun P _ => graphWeight_eq_zero_of_coeff (hzero _ hv) P oM oN

end BVBFV
