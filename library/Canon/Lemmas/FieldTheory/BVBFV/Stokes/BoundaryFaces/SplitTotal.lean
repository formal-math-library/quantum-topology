/-
The sign of a boundary face against the sign of `Ω_pert`.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitParameters
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterFace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-!
# The total sign of a boundary face

The sign of a glued graph in the order of the outer factors and then the internal ones, times the
sign of the coordinates of the face, is the sign of the term of `Ω_pert` times that of the outer
graph with the form of the face at one new boundary vertex, up to `(-1) ^ (D + d)` for the
dimension `D` of the configurations and `d = n + 1`.

## Main definitions

* `BVBFV.outerProductSign`: the sign of an outer graph with the new vertex.

## Main results

* `BVBFV.ListSplit.unitsSign_mul_clusterOrder`: the two orders of the vertices.
* `BVBFV.ListSplit.glueSign_mul_clusterOrder`: **the total sign.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

/-- The dependence on the dimension of the sign of the parameters. -/
theorem dataSign_dim (dim : ℤ) (ds : List (ℤ × Option (ℤ × ℕ))) :
    dataSign dim ds = (dim * degreeTotal (dataItems ds)).negOnePow * dataSign 0 ds := by
  induction ds with
  | nil => simp [dataSign, dataItems, degreeTotal]
  | cons d ds ih =>
    simp only [dataSign, ih, dataItems_cons, degreeTotal_append, mul_add, zero_mul, add_zero,
      Int.negOnePow_add]
    ac_rfl

/-- The parity of the exponents of the two signs. -/
theorem boundarySign_parity {n k' o mR mS ext q dFo dFi pR pS : ℤ}
    (hin : dFi = q + (k' * (n + 1) + mS * n))
    (hout : dFo + q = o * (n + 1) + (mR + 1) * n)
    (hR : Even (o * (n + 1) + mR * n + ext - (dFo + pR)))
    (hS : Even ((k' + 1) * (n + 1) + mS * n - ext - (dFi + pS))) :
    ((n + 1) * (o * (n + 1) + mR * n) + ((k' + 1) * (n + 1) + mS * n - ext) * ext +
        ((k' + 1 + o) * (n + 1) + (mS + mR) * n) * pR +
        ((k' + 1 + o) * (n + 1) + (mS + mR) * n) * pS + (dFo * pS + pR * pS)).negOnePow =
      ((k' + 1 + o) * (n + 1) + (mS + mR) * n + n + 1 +
        ((k' + 1) * (n + 1) + mS * n + (k' * (n + 1) + mS * n) * (ext + 1)) +
        (mR * n * n + (n - ext) * ext + (o * (n + 1) + (mR + 1) * n) * pR +
          (o * (n + 1) + (mR + 1) * n) * (n - ext - q) +
          (dFo * (n - ext - q) + pR * (n - ext - q)))).negOnePow := by
  obtain rfl : dFo = o * (n + 1) + (mR + 1) * n - q := by linarith
  subst hin
  have h2 : ∀ z : ℤ, Even z ↔ (z : ZMod 2) = 0 := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
    norm_num
  rw [Int.negOnePow_eq_iff]
  rw [h2] at hR hS ⊢
  push_cast at hR hS ⊢
  generalize ((n : ℤ) : ZMod 2) = n₂ at *
  generalize ((k' : ℤ) : ZMod 2) = k₂ at *
  generalize ((o : ℤ) : ZMod 2) = o₂ at *
  generalize ((mR : ℤ) : ZMod 2) = r₂ at *
  generalize ((mS : ℤ) : ZMod 2) = s₂ at *
  generalize ((ext : ℤ) : ZMod 2) = e₂ at *
  generalize ((q : ℤ) : ZMod 2) = q₂ at *
  generalize ((pR : ℤ) : ZMod 2) = a₂ at *
  generalize ((pS : ℤ) : ZMod 2) = b₂ at *
  revert hR hS
  revert n₂ k₂ o₂ r₂ s₂ e₂ q₂ a₂ b₂
  decide

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

/-- The degree and parameter of the factors of an outer graph with the parameters behind a new
one. -/
def shiftedOuterData {o r : ℕ} {τ' : Fin o → V.Monomial} {R : List (G.variables ι).Point}
    (w : Fin r → ι ⊕ ι)
    (P : Fin r ⊕ HalfEdge V G τ' R → (Fin r ⊕ HalfEdge V G τ' R) ⊕ Fin R.length) :
    List (ℤ × Option (ℤ × ℕ)) :=
  ((outerFactorSlots w P).map (outerData P)).map fun d => (d.1, d.2.map fun p => (p.1, p.2 + 1))

/-- The sign of an outer graph with a new boundary vertex carrying a form of degree `q` and the
numbered insertions, the new parameter standing first. -/
def outerProductSign {o r : ℕ} {τ' : Fin o → V.Monomial} {R : List (G.variables ι).Point}
    (w : Fin r → ι ⊕ ι)
    (P : Fin r ⊕ HalfEdge V G τ' R → (Fin r ⊕ HalfEdge V G τ' R) ⊕ Fin R.length) (q : ℕ) : ℤˣ :=
  let ext : ℤ := ((List.finRange r).map fun i => fieldDegree n (w i)).sum
  ((boundaryCount G R : ℤ) * n * n).negOnePow * (((n : ℤ) - ext) * ext).negOnePow *
    outerActionSign w P *
    dataSign ((o : ℤ) * ((n : ℤ) + 1) + ((boundaryCount G R : ℤ) + 1) * n)
      (shiftedOuterData w P ++ [((q : ℤ), some ((n : ℤ) - ext - q, 0))])

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of the external insertions by their numbers. -/
theorem externalTotal_eq {a : ℕ} {τ : Fin a → V.Monomial} {S : List (G.variables ι).Point}
    (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    ((List.finRange (externalCount Q)).map fun i => fieldDegree n (externalFields Q i)).sum =
      externalTotal Q := by
  rw [externalTotal]
  conv_rhs => rw [← List.map_get_finRange (externalInsertions V G τ S Q)]
  rw [List.map_map]
  rfl

namespace ListSplit

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {k' o K : ℕ}
  (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}

include e in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The bulk vertices are those of the two groups. -/
theorem bulk_count : (K : ℤ) = (k' : ℤ) + 1 + o := by
  have h := Fintype.card_congr e
  simp at h
  omega

include L in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices are those of the two parts. -/
theorem boundary_count :
    (boundaryCount G l : ℤ) = (boundaryCount G S : ℤ) + boundaryCount G R := by
  have h := Fintype.card_congr L.vertexEquiv
  simp at h
  omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The two orders of the vertices.** -/
theorem unitsSign_mul_clusterOrder :
    L.unitsSign e * sortingSign (boundaryClusterOrder (n := n) e L.vertexEquiv) =
      (((n : ℤ) + 1) * ((o : ℤ) * ((n : ℤ) + 1) + (boundaryCount G R : ℤ) * n)).negOnePow := by
  classical
  let orig : Fin K ⊕ Fin (boundaryCount G l) → ℕ := fun u => u.elim Fin.val fun b => K + b.1
  have horig : Function.Injective orig := by
    rintro (v | b) (v' | b') h <;> simp [orig] at h <;>
      first
      | (rw [Fin.ext h]) | (have := v.2; omega) | (have := v'.2; omega)
  have hact : (actionUnits G K l).Pairwise fun u u' => orig u < orig u' := by
    simp only [actionUnits, List.pairwise_append, List.pairwise_map, List.mem_map]
    refine ⟨(List.pairwise_lt_finRange K).imp fun h => h,
      (List.pairwise_lt_finRange _).imp fun h => Nat.add_lt_add_left h K, ?_⟩
    rintro _ ⟨v, -, rfl⟩ _ ⟨b, -, rfl⟩
    simp [orig]
    omega
  have hperm := L.actionUnits_perm e
  have hnd := List.pairwise_map.2 ((L.pairwise_unitKey e).imp ne_of_lt)
  have h2 := sortingSign_perm unitDegree (f := orig) (g := L.unitKey e) hperm
    (List.pairwise_map.2 (hact.imp ne_of_lt)) ((hperm.map _).nodup_iff.2 hnd)
    ((L.pairwise_unitKey e).imp fun h => h.le)
  rw [sortingSign_eq_one (l := keyed unitDegree orig (actionUnits G K l))
    (List.pairwise_map.2 (hact.imp fun h => h.le))] at h2
  have hU : L.unitsSign e =
      sortingSign (keyed unitDegree orig (L.outerUnits e ++ L.clusterUnits e)) := by
    rw [unitsSign]
    exact mul_left_cancel (a := sortingSign (keyed unitDegree (L.unitKey e) (actionUnits G K l)))
      ((Int.units_mul_self _).trans h2)
  set pre := keyed unitDegree orig (L.outerUnits e) with hpre
  set x : ℤ × ℕ := ((n : ℤ) + 1, (e (Sum.inl 0)).1) with hx
  set post := ((List.finRange k').map fun i => ((n : ℤ) + 1, (e (Sum.inl i.succ)).1)) ++
    (List.finRange (boundaryCount G S)).map
      (fun i => ((n : ℤ), K + (L.inner.vertex i).1)) with hpost
  have hlist : keyed unitDegree orig (L.outerUnits e ++ L.clusterUnits e) = pre ++ x :: post := by
    simp only [keyed, pre, x, post, List.map_append, clusterUnits, List.finRange_succ,
      List.map_cons, List.map_map, Function.comp_def, unitDegree_inr, List.cons_append]
    rfl
  have horder : boundaryClusterOrder (n := n) e L.vertexEquiv = x :: pre ++ post := by
    simp only [boundaryClusterOrder, keyed, pre, x, post, outerUnits, List.map_append,
      List.map_map, Function.comp_def, unitDegree_inr, List.cons_append, List.append_assoc]
    rfl
  have hne : ∀ z ∈ pre, z.2 ≠ x.2 := by
    intro z hz he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    rw [horig (a₁ := u) (a₂ := Sum.inl (e (Sum.inl 0))) he] at hu
    simp [outerUnits] at hu
  rw [hU, hlist, sortingSign_move_front pre post x hne, horder, mul_assoc, Int.units_mul_self,
    mul_one]
  congr 1
  simp only [pre, x, outerUnits, degreeTotal, keyed, List.map_append, List.map_map,
    Function.comp_def, List.sum_append, unitDegree_inr]
  simp [unitDegree]

variable {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The balance of degrees in the two groups. -/
theorem even_balance (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P')
    (hdeg : ∀ t, G.deg t ≤ n + 1) (x : Fin K → M) (y : Fin (boundaryCount G l) → N) :
    Even ((o : ℤ) * ((n : ℤ) + 1) + (boundaryCount G R : ℤ) * n + externalTotal Q -
        (L.outerTotal e P' + parameterTotal R)) ∧
      Even (((k' : ℤ) + 1) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n - externalTotal Q -
        (L.innerTotal e Q + parameterTotal S)) := by
  have hP := L.isGraph_glue e hS hQ hP'
  have hperm := L.glueSlots_perm e P' hQ hP'
  have hO := even_group hP hdeg x y
    ((outerFactorSlots (externalFields Q) P').map (L.outerPlaceMap e Q))
    fun s hs => hperm.subset (List.mem_append_left _ hs)
  have hI := even_group hP hdeg x y ((subgraphFactorSlots Q).map (L.innerPlaceMap e))
    fun s hs => hperm.subset (List.mem_append_right _ hs)
  have hflat := L.flatMap_glueSlots e P'
  rw [glueSlots, List.flatMap_append] at hflat
  have hin : ((subgraphFactorSlots Q).map (L.innerPlaceMap e)).flatMap (slotBlock (L.glue e Q P')) =
      (subgraphItems Q).map (L.innerPlaceMap e) := by
    simp only [List.flatMap_map, subgraphItems, List.map_flatMap]
    exact List.flatMap_congr fun z hz => L.slotBlock_innerPlaceMap e P' hz
  have hsumI : ((((subgraphFactorSlots Q).map (L.innerPlaceMap e)).flatMap
      (slotBlock (L.glue e Q P'))).map slotItemDegree).sum =
      ((k' : ℤ) + 1) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n - externalTotal Q := by
    rw [hin, List.map_map]
    simp only [Function.comp_def, slotItemDegree_innerPlaceMap]
    rw [show (fun z => slotItemDegree z) = slotItemDegree from rfl, L.sum_subgraphItems e hQ]
    push_cast
    ring
  have hsumO : ((((outerFactorSlots (externalFields Q) P').map (L.outerPlaceMap e Q)).flatMap
      (slotBlock (L.glue e Q P'))).map slotItemDegree).sum =
      (o : ℤ) * ((n : ℤ) + 1) + (boundaryCount G R : ℤ) * n + externalTotal Q := by
    have h := ((flatMap_slotBlock_perm hP).map slotItemDegree).sum_eq
    rw [← ((hperm.flatMap_right _).map slotItemDegree).sum_eq, glueSlots, List.flatMap_append,
      List.map_append, List.sum_append, hsumI, sum_actionSlots, bulk_count e,
      L.boundary_count] at h
    linarith
  have hdataO : ((outerFactorSlots (externalFields Q) P').map (L.outerPlaceMap e Q)).map
      (slotData (L.glue e Q P')) = ((outerFactorSlots (externalFields Q) P').map (outerData P')).map
        fun d => (d.1, d.2.map fun p => (p.1, L.outerShift p.2)) := by
    simp only [List.map_map]
    exact List.map_congr_left fun z _ => L.slotData_outerPlaceMap e P' z
  have hdataI : ((subgraphFactorSlots Q).map (L.innerPlaceMap e)).map
      (slotData (L.glue e Q P')) = ((subgraphFactorSlots Q).map subgraphData).map
        fun d => (d.1, d.2.map fun p => (p.1, L.innerShift p.2)) := by
    simp only [List.map_map]
    exact List.map_congr_left fun z hz => L.slotData_innerPlaceMap e P' hz
  have hitems : ∀ (χ : ℕ → ℕ) (ds : List (ℤ × Option (ℤ × ℕ))),
      degreeTotal (dataItems (ds.map fun d => (d.1, d.2.map fun p => (p.1, χ p.2)))) =
        degreeTotal (dataItems ds) := fun χ ds => by
    rw [show dataItems (ds.map fun d => (d.1, d.2.map fun p => (p.1, χ p.2))) =
        (dataItems ds).map fun p => (p.1, χ p.2) by
      simp only [dataItems, List.filterMap_map, List.map_filterMap]
      rfl, degreeTotal_map_key]
  rw [hsumO, hdataO, hitems, List.map_map,
    degreeTotal_perm (dataItems_outer_perm hP')] at hO
  rw [hsumI, hdataI, hitems, List.map_map, dataItems_subgraph hS] at hI
  exact ⟨hO, hI⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The total sign of a boundary face.** -/
theorem glueSign_mul_clusterOrder (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P')
    (hdeg : ∀ t, G.deg t ≤ n + 1) (x : Fin K → M) (y : Fin (boundaryCount G l) → N) {q : ℕ}
    (hin : L.innerTotal e Q = q + ((k' : ℤ) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n))
    (hout : L.outerTotal e P' + q =
      (o : ℤ) * ((n : ℤ) + 1) + ((boundaryCount G R : ℤ) + 1) * n) :
    sortingSign (keyed slotItemDegree (L.glueKey e P') (actionSlots V G τ l)) *
        dataSign (configurationDimension n K (boundaryCount G l) : ℤ)
          ((L.glueSlots e P').map (slotData (L.glue e Q P'))) *
        sortingSign (boundaryClusterOrder (n := n) e L.vertexEquiv) =
      ((configurationDimension n K (boundaryCount G l) : ℤ) + n + 1).negOnePow *
        ((((k' : ℤ) + 1) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n +
          ((k' : ℤ) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n) *
            (externalTotal Q + 1)).negOnePow * L.orderSign) *
        (sortingSign (actionOrder V G (fun i => τ ((e ∘ Sum.inl) i)) S
            (collapsedRank V G _ S Q HalfEdge.position)) *
          dataSign 0 ((subgraphFactorSlots Q).map subgraphData)) *
        outerProductSign (externalFields Q) P' q := by
  obtain ⟨hO, hI⟩ := L.even_balance e P' hS hQ hP' hdeg x y
  have key := boundarySign_parity hin hout hO hI
  have hU := L.unitsSign_mul_clusterOrder e
  rw [L.sortingSign_glueKey e hS hQ hP', L.dataSign_glueSlots e P' hS hP',
    dataSign_dim (configurationDimension n K (boundaryCount G l) : ℤ)
      ((outerFactorSlots (externalFields Q) P').map (outerData P')),
    dataSign_dim (configurationDimension n K (boundaryCount G l) : ℤ)
      ((subgraphFactorSlots Q).map subgraphData),
    degreeTotal_perm (dataItems_outer_perm hP'), dataItems_subgraph hS, outerProductSign,
    dataSign_append, shiftedOuterData]
  have hshift : dataSign ((o : ℤ) * ((n : ℤ) + 1) + ((boundaryCount G R : ℤ) + 1) * n)
      (((outerFactorSlots (externalFields Q) P').map (outerData P')).map
        fun d => (d.1, d.2.map fun p => (p.1, p.2 + 1))) =
      (((o : ℤ) * ((n : ℤ) + 1) + ((boundaryCount G R : ℤ) + 1) * n) *
        parameterTotal R).negOnePow *
        dataSign 0 ((outerFactorSlots (externalFields Q) P').map (outerData P')) := by
    rw [dataSign_map_key _ _ (fun a b h => Nat.add_lt_add_right h 1), dataSign_dim,
      degreeTotal_perm (dataItems_outer_perm hP')]
  have hsingle : ∀ (D p : ℤ), dataSign D [((q : ℤ), some (p, 0))] = (D * p).negOnePow := by
    intro D p
    simp [dataSign, dataItems, degreeTotal, crossParity]
  have hfst : ((((outerFactorSlots (externalFields Q) P').map (outerData P')).map
      fun d => (d.1, d.2.map fun p => (p.1, p.2 + 1))).map Prod.fst).sum = L.outerTotal e P' := by
    simp [outerTotal, Function.comp_def]
  have hcross : crossParity (dataItems (((outerFactorSlots (externalFields Q) P').map
      (outerData P')).map fun d => (d.1, d.2.map fun p => (p.1, p.2 + 1))))
      (dataItems [((q : ℤ), some ((n : ℤ) - externalTotal Q - q, 0))]) =
      parameterTotal R * ((n : ℤ) - externalTotal Q - q) := by
    have hd : dataItems (((outerFactorSlots (externalFields Q) P').map
        (outerData P')).map fun d => (d.1, d.2.map fun p => (p.1, p.2 + 1))) =
          (dataItems ((outerFactorSlots (externalFields Q) P').map (outerData P'))).map
            fun p => (p.1, p.2 + 1) := by
      simp only [dataItems, List.filterMap_map, List.map_filterMap]
      rfl
    rw [crossParity_eq_mul, hd, degreeTotal_map_key (fun i => i + 1), degreeTotal_perm (dataItems_outer_perm hP')]
    · simp [dataItems, degreeTotal]
    · intro a ha b hb
      rw [hd] at ha
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
      obtain rfl : b = ((n : ℤ) - externalTotal Q - q, 0) := by simpa [dataItems] using hb
      exact Nat.succ_pos _
  have hsnd : degreeTotal (dataItems [((q : ℤ), some ((n : ℤ) - externalTotal Q - q, 0))]) =
      (n : ℤ) - externalTotal Q - q := by
    simp [dataItems, degreeTotal]
  simp only [externalTotal_eq, hshift, hsingle, hfst, hcross, hsnd]
  have hD : (configurationDimension n K (boundaryCount G l) : ℤ) =
      ((k' : ℤ) + 1 + o) * ((n : ℤ) + 1) +
        ((boundaryCount G S : ℤ) + boundaryCount G R) * n := by
    rw [← bulk_count e, ← L.boundary_count]
    simp [configurationDimension]
  rw [hD] at *
  simp only [Int.negOnePow_add] at key ⊢
  rw [show ((k' + 1 : ℕ) : ℤ) = (k' : ℤ) + 1 by push_cast; ring]
  rw [← hU] at key
  refine Eq.trans ?_ ((congrArg (· * (sortingSign (actionOrder V G (fun i => τ ((e ∘ Sum.inl) i)) S
      (collapsedRank V G _ S Q HalfEdge.position)) * outerActionSign (externalFields Q) P' *
    dataSign 0 ((outerFactorSlots (externalFields Q) P').map (outerData P')) *
    dataSign 0 ((subgraphFactorSlots Q).map subgraphData) * L.orderSign)) key).trans ?_)
  all_goals
    simp only [parameterTotal]
    ac_rfl

end ListSplit

end BVBFV
