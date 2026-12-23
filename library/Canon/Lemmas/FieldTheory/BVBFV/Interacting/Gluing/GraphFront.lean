/-
The integrand of a graph with boundary fields of one letter in front.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Basic

/-!
# Boundary fields of one letter in front

When the first `s` variables are boundary fields of one letter, as the seam fields are, the
integrand of a graph is a sign times the product of these fields and the other factors.  The sign
depends on the form degrees of these fields only through an explicit exponent.

## Main definitions

* `BVBFV.frontRest`: the other slots, in order.
* `BVBFV.frontRestSign`: the part of the sign that does not see the fields in front.

## Main results

* `BVBFV.graphIntegrand_eq_front`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The increasing list of `Fin m` in two parts. -/
theorem finRange_eq_castLE_append {s m : ℕ} (h : s ≤ m) :
    List.finRange m = (List.finRange s).map (Fin.castLE h) ++
      (List.finRange m).filter fun b => s ≤ b.1 := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h₁ h₂ => absurd h₂ h₁.asymm)
    (List.pairwise_lt_finRange m) ?_ ?_
  · refine List.pairwise_append.2 ⟨List.pairwise_map.2 ((List.pairwise_lt_finRange s).imp fun h => h),
      (List.pairwise_lt_finRange m).filter _, fun a ha b hb => ?_⟩
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 ha
    have hb := (List.mem_filter.1 hb).2
    simp only [decide_eq_true_eq] at hb
    exact Fin.lt_def.2 (lt_of_lt_of_le r.2 hb)
  · refine (List.perm_ext_iff_of_nodup (List.nodup_finRange m) ?_).2 fun a =>
      ⟨fun _ => ?_, fun _ => List.mem_finRange a⟩
    · refine List.Nodup.append ((List.nodup_finRange s).map (Fin.castLE_injective h))
        ((List.nodup_finRange m).filter _) fun a ha hb => ?_
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 ha
      simp [Fin.castLE] at hb
      omega
    · by_cases ha : s ≤ a.1
      · exact List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_finRange a, by simpa using ha⟩)
      · exact List.mem_append_left _
          (List.mem_map.2 ⟨⟨a.1, not_le.1 ha⟩, List.mem_finRange _, rfl⟩)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The first `s` variables are boundary fields of one letter in the representation `inA`. -/
structure IsFront (l : List (G.variables ι).Point) (s : ℕ) (inA : Bool) : Prop where
  /-- There are that many boundary vertices. -/
  le : s ≤ boundaryCount G l
  /-- The first of them are the first variables. -/
  position : ∀ b : Fin (boundaryCount G l), b.1 < s → ((boundaryPositions G l).get b).1 = b.1
  /-- Their words have one letter. -/
  block : ∀ b : Fin (boundaryCount G l), b.1 < s →
    ∃ i, blockAt G l b = (inA, [i])

variable {s : ℕ} {inA : Bool}

/-- The slot of a field in front. -/
def IsFront.slot (h : IsFront l s inA) (r : Fin s) : GraphSlot V G τ l :=
  Sum.inl (Sum.inr (Fin.castLE h.le r))

variable (V G τ l s) in
/-- The slots of a graph without the fields in front. -/
def frontRest (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    List (GraphSlot V G τ l) :=
  ((List.finRange k).map fun v => Sum.inl (Sum.inl v)) ++
    (((List.finRange (boundaryCount G l)).filter fun b => s ≤ b.1).map fun b =>
        Sum.inl (Sum.inr b)) ++
      ((insertionList V G τ l).filter (HalfEdge.hasFactor P)).map Sum.inr

variable (V G τ l s) in
/-- The items of the action without the vertices in front. -/
def frontRestItems : List (GraphSlot V G τ l) :=
  ((List.finRange k).flatMap fun v => Sum.inl (Sum.inl v) ::
      (bulkInsertions V G τ l v).map Sum.inr) ++
    ((List.finRange (boundaryCount G l)).filter fun b => b.1 < s).flatMap
      (fun b => (boundaryInsertions V G τ l b).map Sum.inr) ++
    ((List.finRange (boundaryCount G l)).filter fun b => s ≤ b.1).flatMap fun b =>
      Sum.inl (Sum.inr b) :: (boundaryInsertions V G τ l b).map Sum.inr

variable (s) in
/-- The part of the sign of a graph that does not see the fields in front. -/
def frontRestSign (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : ℤˣ :=
  sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P)) (frontRestItems V G τ l s)) *
    dataSign (configurationDimension n k (boundaryCount G l) : ℤ)
      ((frontRest V G τ l s P).map (slotData P))

variable {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items at a bulk vertex have total degree `n + 1`. -/
theorem degreeTotal_bulkItems {α : Type*} [LinearOrder α] (f : GraphSlot V G τ l → α) (v : Fin k) :
    degreeTotal (keyed slotItemDegree f
      (Sum.inl (Sum.inl v) :: (bulkInsertions V G τ l v).map Sum.inr)) = (n : ℤ) + 1 := by
  rw [← V.degree_eq (τ v)]
  simp [degreeTotal, keyed, slotItemDegree, bulkInsertions, Function.comp_def, HalfEdge.field,
    Fin.sum_univ_def]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A variable that is not in front has a later position. -/
theorem IsFront.le_position (h : IsFront l s inA) (hP : IsGraph V G τ l P)
    {z : GraphSlot V G τ l} (hz : z ∈ frontRest V G τ l s P) {a : Fin l.length}
    (ha : slotPosition P z = some a) : s ≤ a.1 := by
  by_contra hlt
  set b₀ : Fin (boundaryCount G l) := ⟨a.1, (not_le.1 hlt).trans_le h.le⟩
  have hb₀ : (boundaryPositions G l).get b₀ = a := Fin.ext (h.position b₀ (not_le.1 hlt))
  have hsome := isSome_block_boundaryPositions (G := G) (l := l) b₀
  rw [hb₀] at hsome
  simp only [frontRest, List.mem_append, List.mem_map, List.mem_filter] at hz
  rcases hz with (⟨v, -, rfl⟩ | ⟨b, ⟨-, hb⟩, rfl⟩) | ⟨g, -, rfl⟩
  · simp [slotPosition] at ha
  · simp only [slotPosition, Option.some.injEq] at ha
    obtain rfl : b = b₀ :=
      List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _) (ha.trans hb₀.symm)
    simp only [decide_eq_true_eq] at hb
    exact hlt hb
  · rcases e : P g with g' | a'
    · simp [slotPosition, e] at ha
    · simp only [slotPosition, e, Option.some.injEq] at ha
      subst ha
      rw [block_eq_none_of_isGraph hP g a' e] at hsome
      simp at hsome

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The sign of the action with the fields in front taken out first. -/
theorem IsFront.sortingSign_actionSlots (h : IsFront l s inA) :
    sortingSign (keyed slotItemDegree
        (fun z => ((if ∃ r, h.slot r = z then 0 else 1 : ℕ), slotKey (HalfEdge.rank P) z) |> toLex)
        (actionSlots V G τ l)) =
      ((if inA then (1 : ℤ) else n - 1) * (s * (k * ((n : ℤ) + 1)) +
          (if inA then (n : ℤ) - 1 else 1) * (s.choose 2))).negOnePow *
        sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P))
          (frontRestItems V G τ l s)) := by
  classical
  set f : GraphSlot V G τ l → ℕ ×ₗ ℕ := fun z =>
    toLex ((if ∃ r, h.slot r = z then 0 else 1 : ℕ), slotKey (HalfEdge.rank P) z)
  have hfirst : ∀ r, f (h.slot r) = toLex (0, k + r.1) := fun r => by
    simp [f, slotKey, IsFront.slot]
  have hrest : ∀ z, (∀ r, h.slot r ≠ z) → f z = toLex (1, slotKey (HalfEdge.rank P) z) :=
    fun z hz => by simp [f, hz]
  have hbulk : ∀ v, ∀ z ∈ (Sum.inl (Sum.inl v) : GraphSlot V G τ l) ::
      (bulkInsertions V G τ l v).map Sum.inr, ∀ r, h.slot r ≠ z := fun v z hz r e => by
    subst e
    simp [IsFront.slot] at hz
  have hins : ∀ b, ∀ z ∈ (boundaryInsertions V G τ l b).map Sum.inr,
      ∀ r, h.slot r ≠ (z : GraphSlot V G τ l) := fun b z hz r e => by
    subst e
    simp [IsFront.slot] at hz
  have hlate : ∀ b : Fin (boundaryCount G l), s ≤ b.1 →
      ∀ z ∈ (Sum.inl (Sum.inr b) : GraphSlot V G τ l) :: (boundaryInsertions V G τ l b).map Sum.inr,
        ∀ r, h.slot r ≠ z := fun b hb z hz r e => by
    rcases List.mem_cons.1 hz with rfl | hz
    · simp only [IsFront.slot, Sum.inl.injEq, Sum.inr.injEq] at e
      subst e
      simp [Fin.castLE] at hb
      omega
    · exact hins b z hz r e
  have hlow : (List.finRange (boundaryCount G l)).filter (fun b => b.1 < s) =
      (List.finRange s).map (Fin.castLE h.le) := by
    conv_lhs => rw [finRange_eq_castLE_append h.le]
    rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
    · intro b hb
      have := (List.mem_filter.1 hb).2
      simp only [decide_eq_true_eq] at this ⊢
      omega
    · intro b hb
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hb
      simp [Fin.castLE]
  have hone : ∀ r : Fin s, ∃ g, boundaryInsertions V G τ l (Fin.castLE h.le r) = [g] ∧
      slotItemDegree (Sum.inl (Sum.inr (Fin.castLE h.le r)) : GraphSlot V G τ l) =
        (if inA then (1 : ℤ) else n - 1) ∧
      fieldDegree n g.field = (if inA then (n : ℤ) - 1 else 1) := fun r => by
    obtain ⟨i, hi⟩ := h.block (Fin.castLE h.le r) r.2
    have hl : (blockAt G l (Fin.castLE h.le r)).2.length = 1 := by rw [hi]; rfl
    obtain ⟨g, hg⟩ := List.length_eq_one_iff.1
      (show (boundaryInsertions V G τ l (Fin.castLE h.le r)).length = 1 by
        simp [boundaryInsertions, hl])
    refine ⟨g, hg, ?_, ?_⟩
    · simp only [slotItemDegree, hi, compositeDegree]
      cases inA <;> simp
    · have hm : g ∈ boundaryInsertions V G τ l (Fin.castLE h.le r) := by rw [hg]; simp
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hm
      cases inA <;> simp [HalfEdge.field, hi, fieldDegree]
  choose g hg hgv hgf' using hone
  have hgf : ∀ r, slotItemDegree (Sum.inr (g r) : GraphSlot V G τ l) =
      (if inA then (n : ℤ) - 1 else 1) := hgf'
  set B := ((List.finRange k).flatMap fun v => (Sum.inl (Sum.inl v) : GraphSlot V G τ l) ::
      (bulkInsertions V G τ l v).map Sum.inr)
  set C := ((List.finRange (boundaryCount G l)).filter fun b => s ≤ b.1).flatMap fun b =>
      (Sum.inl (Sum.inr b) : GraphSlot V G τ l) :: (boundaryInsertions V G τ l b).map Sum.inr
  have hB : ∀ z ∈ B, ∀ r, h.slot r ≠ z := fun z hz => by
    obtain ⟨v, -, hz⟩ := List.mem_flatMap.1 hz
    exact hbulk v z hz
  have hC : ∀ z ∈ C, ∀ r, h.slot r ≠ z := fun z hz => by
    obtain ⟨b, hb, hz⟩ := List.mem_flatMap.1 hz
    exact hlate b (by simpa using (List.mem_filter.1 hb).2) z hz
  set ps : List ((ℕ ×ₗ ℕ) × (ℕ ×ₗ ℕ)) :=
    (List.finRange s).map fun r => (f (h.slot r), f (Sum.inr (g r)))
  have eact : keyed slotItemDegree f (actionSlots V G τ l) = keyed slotItemDegree f B ++
      (ps.flatMap fun p => [((if inA then (1 : ℤ) else n - 1), p.1),
        ((if inA then (n : ℤ) - 1 else 1), p.2)]) ++ keyed slotItemDegree f C := by
    have e : actionSlots V G τ l = B ++ (((List.finRange s).flatMap fun r =>
        [h.slot r, Sum.inr (g r)]) ++ C) := by
      simp only [actionSlots, B, C]
      congr 1
      conv_lhs => rw [finRange_eq_castLE_append h.le, List.flatMap_append, List.flatMap_map]
      congr 1
      exact List.flatMap_congr fun r _ => by simp [hg, IsFront.slot]
    rw [e]
    simp only [keyed, List.map_append, List.map_flatMap, List.flatMap_map, ps, List.append_assoc]
    congr 2
    exact List.flatMap_congr fun r _ => by
      simp [hgv, hgf, IsFront.slot]
  have erest : keyed slotItemDegree f (frontRestItems V G τ l s) = keyed slotItemDegree f B ++
      ps.map (fun p => ((if inA then (n : ℤ) - 1 else 1), p.2)) ++ keyed slotItemDegree f C := by
    have e : frontRestItems V G τ l s =
        B ++ (List.finRange s).map (fun r => Sum.inr (g r)) ++ C := by
      simp only [frontRestItems, hlow, B, C]
      congr 2
      rw [List.flatMap_map, List.map_eq_flatMap]
      exact List.flatMap_congr fun r _ => by simp [hg]
    rw [e]
    simp only [keyed, List.map_append, List.map_map, ps]
    congr 2
    exact List.map_congr_left fun r _ => by simp [hgf]
  have hkey : sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P))
      (frontRestItems V G τ l s)) = sortingSign (keyed slotItemDegree f (frontRestItems V G τ l s)) := by
    have hall : ∀ z ∈ frontRestItems V G τ l s, ∀ r, h.slot r ≠ z := fun z hz => by
      simp only [frontRestItems, List.mem_append] at hz
      rcases hz with (hz | hz) | hz
      · exact hB z hz
      · obtain ⟨b, -, hz⟩ := List.mem_flatMap.1 hz
        exact hins b z hz
      · exact hC z hz
    refine sortingSign_congr_key _ _ fun a ha b hb => ?_
    rw [hrest a (hall a ha), hrest b (hall b hb)]
    simp [Prod.Lex.toLex_lt_toLex]
  have hdegB : degreeTotal (keyed slotItemDegree f B) = (k : ℤ) * ((n : ℤ) + 1) := by
    simp only [B, keyed, degreeTotal, List.flatMap_def, List.map_flatten,
      List.sum_flatten, List.map_map]
    have := fun v => degreeTotal_bulkItems (G := G) (l := l) (τ := τ) f v
    simp only [degreeTotal, keyed, List.map_map, Function.comp_def] at this
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at this
    simp [Function.comp_def, this]
  rw [show sortingSign (keyed slotItemDegree _ (actionSlots V G τ l)) =
    sortingSign (keyed slotItemDegree f (actionSlots V G τ l)) from rfl, eact,
    sortingSign_pairs_front, hkey, erest, hdegB]
  · simp [ps]
  · refine List.pairwise_map.2 ((List.pairwise_lt_finRange s).imp fun {a b} hab => ?_)
    rw [hfirst, hfirst]
    simp [Prod.Lex.toLex_lt_toLex, hab]
  · intro p hp
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hp
    have hfz : ∀ z : GraphSlot V G τ l, (∀ r', h.slot r' ≠ z) → f (h.slot r) < f z := fun z hz => by
      rw [hfirst, hrest z hz]
      simp [Prod.Lex.toLex_lt_toLex]
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun p' hp' => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact hfz z (hB z hz)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact hfz z (hC z hz)
    · obtain ⟨r', -, rfl⟩ := List.mem_map.1 hp'
      exact hfz _ fun r'' e => by simp [IsFront.slot] at e

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The integrand with the fields in front**: the exponent contains the form degrees of these
fields, the rest of the sign and of the product does not. -/
theorem graphIntegrand_eq_front (h : IsFront l s inA) (hP : IsGraph V G τ l P)
    (hdeg : ∀ r, G.deg r ≤ n + 1) (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    graphIntegrand V G τ l P x y w =
      ((((((if inA then (1 : ℤ) else n - 1) * (s * (k * ((n : ℤ) + 1)) +
          (if inA then (n : ℤ) - 1 else 1) * (s.choose 2))) +
        ((∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            (slotDegree P (h.slot (τ := τ) i) : ℤ) *
              parameterDegree l (slotPosition P (h.slot (τ := τ) j))) +
          (∑ i, (slotDegree P (h.slot (τ := τ) i) : ℤ)) *
              degreeTotal (dataItems ((frontRest V G τ l s P).map (slotData P))) +
          (configurationDimension n k (boundaryCount G l) : ℤ) *
              ∑ i, parameterDegree l (slotPosition P (h.slot (τ := τ) i)))).negOnePow *
        frontRestSign s P : ℤˣ) : ℤ) : ℂ) *
      (wedgeValue ((List.ofFn fun r => slotHom P x y (h.slot r)) ++
        (frontRest V G τ l s P).map (slotHom P x y)) w : ℂ) := by
  classical
  set L := (List.finRange s).map (h.slot (τ := τ)) ++ frontRest V G τ l s P
  set f : GraphSlot V G τ l → ℕ ×ₗ ℕ := fun z =>
    toLex ((if ∃ r, h.slot r = z then 0 else 1 : ℕ), slotKey (HalfEdge.rank P) z)
  have hL : L.Perm (graphSlots V G τ l P) := by
    simp only [L, frontRest, graphSlots, ← List.append_assoc]
    refine List.Perm.append_right _ ?_
    conv_rhs => rw [finRange_eq_castLE_append h.le, List.map_append, ← List.append_assoc]
    refine List.Perm.append_right _ ?_
    rw [List.map_map]
    exact List.perm_append_comm
  have hf : (L.flatMap (slotBlock P)).Pairwise fun z z' => f z < f z' := by
    have hne : ∀ a ∈ frontRest V G τ l s P, ∀ z ∈ slotBlock P a, ∀ r, h.slot r ≠ z := by
      intro a ha z hz r e
      subst e
      rcases a with v | g
      · simp only [slotBlock, List.mem_singleton] at hz
        rw [← hz] at ha
        simp [frontRest, IsFront.slot] at ha
        omega
      · rcases hPg : P g <;> simp [slotBlock, IsFront.slot, hPg] at hz
    rw [List.flatMap_append, List.pairwise_append]
    refine ⟨?_, ?_, fun a ha b hb => ?_⟩
    · rw [List.flatMap_map]
      simp only [IsFront.slot, slotBlock]
      rw [← List.map_eq_flatMap, List.pairwise_map]
      refine (List.pairwise_lt_finRange s).imp fun {a b} hab => ?_
      simp [f, IsFront.slot, slotKey, Prod.Lex.toLex_lt_toLex, hab]
    · have hsub : ((frontRest V G τ l s P).flatMap (slotBlock P)).Sublist
          ((graphSlots V G τ l P).flatMap (slotBlock P)) := by
        refine List.Sublist.flatMap ?_ _
        exact ((List.Sublist.refl _).append ((List.filter_sublist).map _)).append
          (List.Sublist.refl _)
      refine ((pairwise_slotKey_rank hP).sublist hsub).imp_of_mem fun {a b} ha hb hlt => ?_
      obtain ⟨a', ha', ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨b', hb', hb⟩ := List.mem_flatMap.1 hb
      simp [f, hne a' ha' a ha, hne b' hb' b hb, Prod.Lex.toLex_lt_toLex, hlt]
    · obtain ⟨a', ha', ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 ha'
      have ha : a = h.slot r := by simpa [IsFront.slot, slotBlock] using ha
      subst ha
      obtain ⟨b', hb', hb⟩ := List.mem_flatMap.1 hb
      simp [f, hne b' hb' b hb, Prod.Lex.toLex_lt_toLex]
  have hperm := graphIntegrand_eq_signedProduct hP hdeg f hL hf x y w
    (k * (n + 1) + boundaryCount G l * n)
  have hLdata : (L.map (slotFactor P x y)).map factorData =
      (List.ofFn fun r : Fin s => ((slotDegree P (h.slot (τ := τ) r) : ℤ),
        some (parameterDegree l (slotPosition P (h.slot (τ := τ) r)), r.1))) ++
        (frontRest V G τ l s P).map (slotData P) := by
    simp only [L, List.map_append, List.map_map, List.ofFn_eq_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun r _ => ?_) rfl
    simp [slotFactor, factorData, IsFront.slot, slotPosition,
      h.position (Fin.castLE h.le r) r.2]
  have hdata := dataSign_front (configurationDimension n k (boundaryCount G l) : ℤ)
    (fun r => (slotDegree P (h.slot (τ := τ) r) : ℤ))
    (fun r => parameterDegree l (slotPosition P (h.slot (τ := τ) r))) (fun r : Fin s => r.1)
    (fun a b hab => hab) ((frontRest V G τ l s P).map (slotData P)) fun r p hp => by
      simp only [dataItems, List.mem_filterMap, List.mem_map] at hp
      obtain ⟨_, ⟨z, hz, rfl⟩, hp⟩ := hp
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hp
      exact lt_of_lt_of_le r.2 (h.le_position hP hz ha)
  have hsort := h.sortingSign_actionSlots (P := P) (τ := τ)
  have hwedge : ((L.map (slotFactor P x y)).map Prod.fst) =
      (List.ofFn fun r => slotHom P x y (h.slot r)) ++
        (frontRest V G τ l s P).map (slotHom P x y) := by
    simp only [L, List.map_append, List.map_map, List.ofFn_eq_map]
    rfl
  simp only [signedProduct, ← mul_assoc, ← signValue_mul] at hperm
  rw [parameterSign_eq_dataSign (L.map (slotFactor P x y)), hLdata, hwedge] at hperm
  have hsort' : sortingSign (keyed slotItemDegree f (actionSlots V G τ l)) = _ := hsort
  rw [hsort', show ((k * (n + 1) + boundaryCount G l * n : ℕ) : ℤ) =
    (configurationDimension n k (boundaryCount G l) : ℤ) from rfl, hdata] at hperm
  rw [graphIntegrand]
  have e := congrArg (fun r : ℝ => (r : ℂ)) hperm
  simp only [signValue, Complex.ofReal_mul, Complex.ofReal_intCast, Units.val_mul,
    Int.cast_mul] at e ⊢
  rw [e]
  simp only [frontRestSign, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
  ring

end BVBFV
