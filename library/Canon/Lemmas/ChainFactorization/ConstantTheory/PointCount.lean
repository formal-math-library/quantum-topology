/-
Counting the cells of dimension zero of surfaces without closed outgoing boundaries.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Surface
import Canon.Lemmas.ChainFactorization.Cellular.OpenChains
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.ChainFactorization.Cellular.RelabellingSurface

/-!
# Counting points

For `d = 0` the degree of a cell is its dimension.  Counting the cells of dimension zero between
open boundary types kills boundaries, and is multiplicative for gluing and disjoint union; so it is
the value of the open theory that is the ground ring everywhere.

## Main definitions

* `ChainFactorization.pointChainCount`: the count on chains.
-/

universe w u

noncomputable section

namespace ChainFactorization

variable (K : Type w) [CommRing K] {L : Type u} {α β γ : OpenClosedBoundary L}

/-- For `d = 0` no item of a surface has negative degree. -/
theorem CellList.IsNodal.degree_zero_nonneg {l : CellList α β} (hl : l.IsNodal) :
    ∀ x ∈ l, 0 ≤ CellItem.degree 0 x := fun x hx => by
  cases x with
  | annulus c w =>
    have := List.length_pos_iff.2 (hl.annulus_ne_nil c w hx)
    simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
    omega
  | _ => simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]

/-- The weight of a cell: one in dimension zero, else zero. -/
def pointWeight (l : CellList α β) : K := if l.degree 0 = 0 then 1 else 0

variable {K}

/-- An item of a surface of degree zero has degree zero. -/
theorem CellList.IsNodal.item_degree_eq_zero {l : CellList α β} (hl : l.IsNodal)
    (h : l.degree 0 = 0) {x} (hx : x ∈ l) : CellItem.degree 0 x = 0 := by
  have h1 := hl.degree_zero_nonneg x hx
  have h2 : CellItem.degree 0 x ≤ l.degree 0 := by
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
    have hp : 0 ≤ (p.map (CellItem.degree 0)).sum := List.sum_nonneg fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact hl.degree_zero_nonneg z (by simp [hz])
    have hq : 0 ≤ (q.map (CellItem.degree 0)).sum := List.sum_nonneg fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact hl.degree_zero_nonneg z (by simp [hz])
    simp only [CellList.degree, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  omega

/-- The weight respects the relations. -/
theorem respectsRelations_pointWeight :
    RespectsRelations K 0 (pointWeight K : CellList α β → K) := by
  intro l c l' hl h
  have key : l.degree 0 = 0 → c = 1 := fun h0 => by
    cases h with
    | exchange pre post x y => simp [hl.item_degree_eq_zero h0 (x := x) (by simp)]
    | rotate pre post a t =>
      have := hl.item_degree_eq_zero h0 (x := .disc (a :: t)) (by simp)
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount] at this
      simp [CellItem.rotationSign, this]
    | reverse pre post a b => simp
    | unitAtDisc pre post a b la lb w hw hla hlast =>
      have := hl.item_degree_eq_zero h0 (x := .disc ((a, la) :: w)) (by simp)
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount] at this
      omega
    | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
      have := hl.item_degree_eq_zero h0 (x := .annulus c (v ++ (a, la) :: w)) (by simp)
      have := List.length_pos_iff.2 hv
      simp [CellItem.degree, CellItem.cellDim, CellItem.detCount] at *
      omega
    | _ => rfl
  refine ⟨fun _ hd => ?_, fun hn => ?_⟩
  · by_cases h0 : l.degree 0 = 0
    · simp [pointWeight, hd, h0, key h0]
    · simp [pointWeight, hd, h0]
  · obtain rfl : c = 0 := by_contra fun hc => hn ⟨h.isNodal hl hc, h.degree_eq hc⟩
    have : l.degree 0 ≠ 0 := fun h0 => zero_ne_one (key h0)
    simp [pointWeight, this]

variable (K α β) in
/-- The count of the cells of dimension zero in a chain. -/
def pointChainCount : SurfaceChains K 0 α β →ₗ[K] K :=
  liftChains (pointWeight K) respectsRelations_pointWeight

/-- The count at the chain of a cell. -/
theorem pointChainCount_chainClass {l : CellList α β} (hl : l.IsNodal) :
    pointChainCount K α β (chainClass K 0 l) = pointWeight K l :=
  liftChains_chainClass _ hl

/-- The count vanishes outside degree zero. -/
theorem pointChainCount_of_ne {m : ℤ} (hm : m ≠ 0) {x : SurfaceChains K 0 α β}
    (hx : x ∈ chainsOfDegree K 0 α β m) : pointChainCount K α β x = 0 :=
  (Submodule.mem_bot K).1 (mem_of_mem_chainsOfDegree (pointChainCount K α β) ⊥
    (fun l hl e => (Submodule.mem_bot K).2 (by
      rw [pointChainCount_chainClass hl, pointWeight, if_neg (e ▸ hm)])) hx)

/-- Weights multiply when degrees add. -/
theorem pointWeight_add {α' β' α'' β'' : OpenClosedBoundary L} {l : CellList α β}
    {r : CellList α' β'} {t : CellList α'' β''} (hl : l.IsNodal) (hr : r.IsNodal)
    (h : t.degree 0 = l.degree 0 + r.degree 0) :
    pointWeight K t = pointWeight K l * pointWeight K r := by
  have h1 : 0 ≤ l.degree 0 := List.sum_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hl.degree_zero_nonneg x hx
  have h2 : 0 ≤ r.degree 0 := List.sum_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hr.degree_zero_nonneg x hx
  by_cases e1 : l.degree 0 = 0 <;> by_cases e2 : r.degree 0 = 0 <;>
    simp [pointWeight, h, e1, e2]
  all_goals omega

/-- The count of a composite along open boundaries is the product of the counts. -/
theorem pointChainCount_glueSum (hβ : β.numClosed = 0) {l : CellList α β} (hl : l.IsNodal)
    {r : CellList β γ} (hr : r.IsNodal) :
    pointChainCount K α γ (CellList.glueSum K 0 l r) = pointWeight K l * pointWeight K r := by
  rw [glueSum_eq_chainClass K 0 hβ,
    pointChainCount_chainClass (CellList.IsNodal.openGlue hβ hl hr),
    pointWeight_add hl hr (CellList.degree_openGlue 0 hβ l hr)]

/-- The signed number of degenerations of a disc with at most four slots into points is zero. -/
theorem signedSum_splitTerms_one {W CI OI OO : Type} {x : CellItem L W CI OI OO}
    (hW : x.annulusIndex = none) (h : CellItem.degree 0 x ≤ 1) :
    signedSum K (fun _ => (1 : K)) (x.splitTerms 0) = 0 := by
  cases x with
  | annulus c w => simp [CellItem.annulusIndex] at hW
  | disc w =>
    simp [CellItem.degree, CellItem.cellDim, CellItem.detCount] at h
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, w⟩⟩⟩⟩⟩
    all_goals first
      | (simp at h; omega)
      | simp [CellItem.splitTerms, cuts, List.range_succ, signedSum, Int.negOnePow_def]
  | _ => simp [CellItem.splitTerms]

/-- The same for all items of a list. -/
theorem signedSum_splitList_one {W CI OI OO : Type} :
    ∀ l : List (CellItem L W CI OI OO),
      (∀ x ∈ l, x.annulusIndex = none ∧ CellItem.degree 0 x ≤ 1) →
      signedSum K (fun _ => (1 : K)) (CellList.splitList 0 l) = 0
  | [], _ => by simp [CellList.splitList]
  | x :: l, h => by
    have hl := signedSum_splitList_one l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := signedSum_splitTerms_one (K := K) (h x List.mem_cons_self).1
      (h x List.mem_cons_self).2
    rw [CellList.splitList, signedSum_append, signedSum_map_add, signedSum, List.map_map]
    rw [show ((fun _ => (1 : K)) ∘ fun t => x :: t) = fun _ => (1 : K) from rfl, hl, smul_zero,
      add_zero]
    exact hx

/-- Without closed outgoing boundaries the count of a boundary is zero. -/
theorem pointChainCount_boundarySum (hβ : β.numClosed = 0) {l : CellList α β}
    (hl : l.IsNodal) : pointChainCount K α β (l.boundarySum K 0) = 0 := by
  rw [CellList.boundarySum, map_signedSum]
  have e : signedSum K (pointChainCount K α β ∘ chainClass K 0) (l.boundaryTerms 0) =
      signedSum K (fun _ => if l.degree 0 = 1 then (1 : K) else 0) (l.boundaryTerms 0) := by
    refine congrArg List.sum (List.map_congr_left fun t ht => congrArg _ ?_)
    obtain ⟨ht', hd⟩ := CellList.isNodal_boundaryTerms 0 hl ht
    rw [Function.comp_apply, pointChainCount_chainClass ht', pointWeight, hd]
    simp [sub_eq_zero]
  rw [e]
  split_ifs with h1
  · refine signedSum_splitList_one _ fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    refine ⟨?_, ?_⟩
    · cases y with
      | annulus c w => exact absurd c.isLt (by omega)
      | _ => rfl
    · have hnn := hl.degree_zero_nonneg
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hy
      have hp : 0 ≤ (p.map (CellItem.degree 0)).sum := List.sum_nonneg fun z hz => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
        exact hnn u (by simp [hu])
      have hq : 0 ≤ (q.map (CellItem.degree 0)).sum := List.sum_nonneg fun z hz => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
        exact hnn u (by simp [hu])
      simp only [CellList.degree, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons] at h1
      have : CellItem.degree 0 (y.mapSlots (· + 2)) = CellItem.degree 0 y := by
        cases y <;> simp [CellItem.mapSlots, CellItem.degree, CellItem.cellDim, CellItem.detCount]
      omega
  · simp [signedSum]

end ChainFactorization

end
