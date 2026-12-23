import Canon.DerivedGeometry.DG.Perfect
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells.Homology
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Mathlib.Data.List.GetD

/-!
# Semifree resolutions with finitely many generators in each degree

Let `R` be a connective commutative dg algebra such that `H₀(R)` is Noetherian and every `Hₙ(R)`
is finitely generated over it, and `M` a dg module with finitely generated homology that vanishes
below degree `a`.  Generators are attached degree by degree: once the map is an isomorphism on
homology below degree `q - 1`, finitely many generators of degree `q` kill the kernel in degree
`q - 1` and, with finitely many more, generate the homology in degree `q`.

All stages live on one set of possible generators, a pair of a level and a number; a stage uses a
finite set of them and the others have zero differential and value.

## Main results

* `DerivedGeometry.DGModule.exists_finiteCells_resolution`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

open SemifreeModule Twist

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

namespace DGModule.FiniteCells

/-- The possible generators: a level and a number. -/
abbrev Slot : Type u := ULift.{u} (ℕ × ℕ)

/-- The data of semifree generators with values: the differentials and the values. -/
structure Cells (M : DGModule R.obj) (a : ℤ) : Type u where
  /-- The differential of a slot. -/
  δ : Slot.{u} → (Slot.{u} →₀ R.obj.carrier)
  /-- The value of a slot. -/
  v : Slot.{u} → M.carrier
  δ_mem : ∀ i l, δ i l ∈ R.obj.deg (a + i.down.1 - 1 - (a + l.down.1))
  lvl_lt : ∀ i l, δ i l ≠ 0 → l.down.1 < i.down.1
  δ_sq : ∀ i, extendD R.obj δ (δ i) = 0
  v_mem : ∀ i, v i ∈ M.deg (a + i.down.1)
  d_v : ∀ i, M.d (v i) = Finsupp.linearCombination R.obj.carrier v (δ i)

variable {M : DGModule R.obj} {a : ℤ}

/-- The semifree module on the slots. -/
@[reducible] def Cells.module (D : Cells M a) : SemifreeModule R.obj where
  basis := Slot.{u}
  degree i := a + i.down.1
  rank i := i.down.1
  differential := D.δ
  differential_mem := D.δ_mem
  rank_lt := D.lvl_lt
  differential_sq := D.δ_sq

/-- The map to `M` of the module on the slots. -/
noncomputable def Cells.map (D : Cells M a) : D.module.toDGModule ⟶ M :=
  D.module.lift D.v D.v_mem D.d_v

theorem Cells.map_apply (D : Cells M a) (x : Slot.{u} →₀ R.obj.carrier) :
    D.map.toLinearMap x = Finsupp.linearCombination R.obj.carrier D.v x := rfl

/-- Differentials and values that agree on the slots of a combination give it the same
differential and value. -/
theorem extendD_congr {δ δ' : Slot.{u} → (Slot.{u} →₀ R.obj.carrier)}
    {v v' : Slot.{u} → M.carrier} {x : Slot.{u} →₀ R.obj.carrier}
    (h : ∀ i ∈ x.support, δ i = δ' i ∧ v i = v' i) :
    extendD R.obj δ x = extendD R.obj δ' x ∧
      Finsupp.linearCombination R.obj.carrier v x =
        Finsupp.linearCombination R.obj.carrier v' x := by
  constructor
  · rw [← x.sum_single, Finsupp.sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [extendD_single, extendD_single, (h i hi).1]
  · simp only [Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun i hi => by rw [(h i hi).2]

/-- A combination of slots in a closed set comes from the module on that set. -/
theorem cellIncl_subtypeDomain {D : Cells M a} {U : Set Slot.{u}} [DecidablePred (· ∈ U)]
    (hU : D.module.IsCellClosed U) {x : Slot.{u} →₀ R.obj.carrier}
    (hx : ∀ i ∈ x.support, i ∈ U) :
    (cellIncl hU).toLinearMap (x.subtypeDomain (· ∈ U)) = x := by
  rw [cellIncl_apply]
  refine Finsupp.ext fun i => ?_
  by_cases hi : i ∈ U
  · exact Finsupp.mapDomain_apply Subtype.val_injective (x.subtypeDomain (· ∈ U)) ⟨i, hi⟩
  · refine (Finsupp.mapDomain_of_notMem_range _ _ ?_).trans
      (not_not.1 fun h => hi (hx i (Finsupp.mem_support_iff.2 (Ne.symm h))))
    rintro ⟨l, rfl⟩
    exact hi l.2

/-- The condition on cells in use up to level `j`: they are finitely many slots of lower level,
the others are zero, and on combinations of the slots in use the map is surjective on homology
below degree `a + j` and injective below degree `a + j - 1`. -/
structure IsStage (j : ℕ) (D : Cells M a) (S : Finset Slot.{u}) : Prop where
  lvl : ∀ i ∈ S, i.down.1 < j
  zero : ∀ i ∉ S, D.δ i = 0 ∧ D.v i = 0
  closed : D.module.IsCellClosed (S : Set Slot.{u})
  surj : ∀ n, n < a + j → ∀ y ∈ M.cycles n, ∃ x ∈ D.module.toDGModule.cycles n,
    x ∈ D.module.supportedBy S ∧ D.map.toLinearMap x - y ∈ M.boundaries n
  inj : ∀ n, n + 1 < a + j → ∀ x ∈ D.module.toDGModule.cycles n, x ∈ D.module.supportedBy S →
    D.map.toLinearMap x ∈ M.boundaries n →
      ∃ w ∈ D.module.degSubgroup (n + 1), w ∈ D.module.supportedBy S ∧
        D.module.toDGModule.d w = x

/-- A combination of slots in use which is a boundary is the differential of one. -/
theorem exists_supported_of_d {j : ℕ} {D : Cells M a} {S : Finset Slot.{u}} (h : IsStage j D S)
    {n : ℤ} {w x : Slot.{u} →₀ R.obj.carrier} (hw : w ∈ D.module.degSubgroup n)
    (hx : x ∈ D.module.supportedBy S) (hwx : extendD R.obj D.δ w = x) :
    ∃ w' ∈ D.module.degSubgroup n, w' ∈ D.module.supportedBy S ∧
      extendD R.obj D.δ w' = x := by
  classical
  let w' := w.filter fun i => i ∈ S
  have hw' : w' ∈ D.module.supportedBy S :=
    mem_supportedBy.2 fun i hi => Finsupp.filter_apply_neg (fun i => i ∈ S) w hi
  refine ⟨w', fun i => ?_, hw', ?_⟩
  · by_cases hi : i ∈ S
    · rw [Finsupp.filter_apply_pos (fun i => i ∈ S) w hi]
      exact hw i
    · rw [mem_supportedBy.1 hw' i hi]
      exact zero_mem _
  · have hd := extendD_mem_supportedBy h.closed hw'
    let u := w - w'
    have hu : extendD R.obj D.δ u = x - extendD R.obj D.δ w' := by
      rw [map_sub, hwx]
    refine (sub_eq_zero.1 ?_).symm
    rw [← hu]
    refine Finsupp.ext fun i => ?_
    by_cases hi : i ∈ S
    · have huz : u i = 0 := by
        simp [u, w', Finsupp.filter_apply_pos (fun i => i ∈ S) w hi]
      refine (extendD_apply_of_forall_eq_zero (F := D.module) fun l hl => ?_).trans ?_
      · show D.δ l i = 0
        rw [(h.zero l fun hl' => Finsupp.mem_support_iff.1 hl ?_).1]
        · rfl
        · simp [u, w', Finsupp.filter_apply_pos (fun i => i ∈ S) w hl']
      · rw [huz, map_zero]
        rfl
    · rw [hu]
      exact mem_supportedBy.1 (sub_mem hx hd) i hi

/-- An element of degree `n` has no component at a slot of degree above `n`. -/
theorem apply_eq_zero_of_degree_lt (hR : ∀ e < 0, R.obj.deg e = ⊥) {D : Cells M a} {n : ℤ}
    {x : Slot.{u} →₀ R.obj.carrier} (hx : x ∈ D.module.degSubgroup n) {i : Slot.{u}}
    (hi : n < a + i.down.1) : x i = 0 :=
  (Submodule.mem_bot k).1 (hR (n - (a + i.down.1)) (by omega) ▸ hx i)

section Step

variable {j : ℕ} {D : Cells M a} {S : Finset Slot.{u}}

/-- The cells extended by some slots of level `j`: pairs of a cycle and a value. -/
theorem exists_extension (h : IsStage j D S)
    (L : List ((Slot.{u} →₀ R.obj.carrier) × M.carrier))
    (hL : ∀ p ∈ L, p.1 ∈ D.module.degSubgroup (a + j - 1) ∧ extendD R.obj D.δ p.1 = 0 ∧
      p.1 ∈ D.module.supportedBy S ∧ p.2 ∈ M.deg (a + j) ∧ M.d p.2 = D.map.toLinearMap p.1) :
    ∃ (D' : Cells M a) (S' : Finset Slot.{u}),
      S ⊆ S' ∧ (∀ i ∈ S', i.down.1 < j + 1) ∧ (∀ i, i.down.1 < j → (i ∈ S' ↔ i ∈ S)) ∧
      (∀ i, i.down.1 ≠ j → D'.δ i = D.δ i ∧ D'.v i = D.v i) ∧
      (∀ i ∉ S', D'.δ i = 0 ∧ D'.v i = 0) ∧ D'.module.IsCellClosed (S' : Set Slot.{u}) ∧
      ∀ p ∈ L, ∃ i ∈ S', i.down.1 = j ∧ D'.δ i = p.1 ∧ D'.v i = p.2 := by
  classical
  let P : ℕ → (Slot.{u} →₀ R.obj.carrier) × M.carrier := fun l => L.getD l (0, 0)
  have hP : ∀ l, (P l).1 ∈ D.module.degSubgroup (a + j - 1) ∧ extendD R.obj D.δ (P l).1 = 0 ∧
      (P l).1 ∈ D.module.supportedBy S ∧ (P l).2 ∈ M.deg (a + j) ∧
        M.d (P l).2 = D.map.toLinearMap (P l).1 := by
    intro l
    by_cases hl : l < L.length
    · simp only [P, List.getD_eq_getElem _ _ hl]
      exact hL _ (List.getElem_mem hl)
    · simp only [P, List.getD_eq_default _ _ (not_lt.1 hl)]
      exact ⟨zero_mem _, map_zero _, zero_mem _, zero_mem _,
        (map_zero _).trans (map_zero _).symm⟩
  let δ' : Slot.{u} → (Slot.{u} →₀ R.obj.carrier) :=
    fun i => if i.down.1 = j then (P i.down.2).1 else D.δ i
  let v' : Slot.{u} → M.carrier := fun i => if i.down.1 = j then (P i.down.2).2 else D.v i
  have hsupp : ∀ (i l : Slot.{u}), δ' i l ≠ 0 → l.down.1 < i.down.1 ∧
      (i.down.1 = j → l ∈ S) := by
    intro i l hne
    by_cases hi : i.down.1 = j
    · simp only [δ', if_pos hi] at hne
      have hl : l ∈ S := by
        by_contra hl
        exact hne (mem_supportedBy.1 (hP _).2.2.1 l hl)
      exact ⟨hi ▸ h.lvl l hl, fun _ => hl⟩
    · simp only [δ', if_neg hi] at hne
      exact ⟨D.lvl_lt i l hne, fun e => absurd e hi⟩
  have hold : ∀ i ∈ S, δ' i = D.δ i ∧ v' i = D.v i := fun i hi =>
    ⟨if_neg (h.lvl i hi).ne, if_neg (h.lvl i hi).ne⟩
  have hext : ∀ x ∈ D.module.supportedBy S, extendD R.obj δ' x = extendD R.obj D.δ x ∧
      Finsupp.linearCombination R.obj.carrier v' x =
        Finsupp.linearCombination R.obj.carrier D.v x := by
    intro x hx
    have hS : ∀ i ∈ x.support, i ∈ S := fun i hi => by
      by_contra h'
      exact Finsupp.mem_support_iff.1 hi (mem_supportedBy.1 hx i h')
    exact extendD_congr fun i hi => hold i (hS i hi)
  have hDsupp : ∀ i, D.δ i ∈ D.module.supportedBy S := fun i => by
    by_cases hi : i ∈ S
    · exact mem_supportedBy.2 fun l hl => not_not.1 fun hne => hl (h.closed hi hne)
    · rw [(h.zero i hi).1]
      exact zero_mem _
  let D' : Cells M a :=
    { δ := δ'
      v := v'
      δ_mem := fun i l => by
        by_cases hi : i.down.1 = j
        · simp only [δ', if_pos hi]
          rw [hi]
          exact (hP i.down.2).1 l
        · simp only [δ', if_neg hi]
          exact D.δ_mem i l
      lvl_lt := fun i l hne => (hsupp i l hne).1
      δ_sq := fun i => by
        by_cases hi : i.down.1 = j
        · simp only [δ', if_pos hi]
          exact (hext _ (hP _).2.2.1).1.trans (hP _).2.1
        · rw [show δ' i = D.δ i from if_neg hi]
          exact (hext _ (hDsupp i)).1.trans (D.δ_sq i)
      v_mem := fun i => by
        by_cases hi : i.down.1 = j
        · simp only [v', if_pos hi]
          rw [hi]
          exact (hP _).2.2.2.1
        · simp only [v', if_neg hi]
          exact D.v_mem i
      d_v := fun i => by
        by_cases hi : i.down.1 = j
        · rw [show v' i = (P i.down.2).2 from if_pos hi, show δ' i = (P i.down.2).1 from if_pos hi]
          exact (hP _).2.2.2.2.trans (hext _ (hP _).2.2.1).2.symm
        · rw [show v' i = D.v i from if_neg hi, show δ' i = D.δ i from if_neg hi]
          exact (D.d_v i).trans (hext _ (hDsupp i)).2.symm }
  let new : Finset Slot.{u} := (Finset.range L.length).image fun l => ULift.up (j, l)
  refine ⟨D', S ∪ new, Finset.subset_union_left, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Nat.lt_succ_of_lt (h.lvl i hi)
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hi
      exact Nat.lt_succ_self j
  · intro i hi
    refine ⟨fun h' => ?_, fun h' => Finset.mem_union_left _ h'⟩
    rcases Finset.mem_union.1 h' with h' | h'
    · exact h'
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 h'
      exact absurd rfl hi.ne
  · exact fun i hi => ⟨if_neg hi, if_neg hi⟩
  · intro i hi
    by_cases hij : i.down.1 = j
    · have hl : L.length ≤ i.down.2 := by
        by_contra hl
        exact hi (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨i.down.2, Finset.mem_range.2 (not_le.1 hl), ULift.ext _ _ (Prod.ext hij.symm rfl)⟩))
      constructor
      · simp [D', δ', P, hij, List.getElem?_eq_none hl]
      · simp [D', v', P, hij, List.getElem?_eq_none hl]
    · simp only [D', δ', v', if_neg hij]
      exact h.zero i fun h' => hi (Finset.mem_union_left _ h')
  · intro i l hi hne
    by_cases hij : i.down.1 = j
    · exact Finset.mem_union_left _ ((hsupp i l hne).2 hij)
    · rcases Finset.mem_union.1 hi with hi | hi
      · exact Finset.mem_union_left _ (h.closed hi (by simpa [D', δ', hij] using hne))
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
        exact absurd rfl hij
  · intro p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hp
    refine ⟨ULift.up (j, l), Finset.mem_union_right _
      (Finset.mem_image.2 ⟨l, Finset.mem_range.2 hl, rfl⟩), rfl, ?_, ?_⟩
    · simp [D', δ', P, List.getElem?_eq_getElem hl]
    · simp [D', v', P, List.getElem?_eq_getElem hl]

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]

/-- A stage has a successor. -/
theorem exists_next (hR : ∀ e < 0, R.obj.deg e = ⊥)
    (hfin : ∀ n, (DGModule.self R.obj).HasFiniteHomology n) (hM : ∀ n, M.HasFiniteHomology n)
    (h : IsStage j D S) : ∃ (D' : Cells M a) (S' : Finset Slot.{u}), IsStage (j + 1) D' S' ∧
      (∀ i, i.down.1 < j → (i ∈ S' ↔ i ∈ S)) ∧
      ∀ i, i.down.1 < j → D'.δ i = D.δ i ∧ D'.v i = D.v i := by
  classical
  set q : ℤ := a + j with hq
  -- the kernel in degree `q - 1`
  obtain ⟨s, hs, hgen⟩ := SemifreeModule.exists_finset_cycles (F := D.module) hfin (q - 1) S
    h.closed
  let K : AddSubgroup D.module.toDGModule.carrier :=
    (D.module.toDGModule.cycles (q - 1) ⊓ D.module.supportedBy S) ⊓
      (M.boundaries (q - 1)).comap D.map.toLinearMap.toAddMonoidHom
  obtain ⟨t, ht, htgen⟩ := DGModule.exists_finset_generators (M := D.module.toDGModule)
    (K := K) (fun x hx => (hs x hx).1) (fun x hx => hx.1.1)
    (fun c hc hc' x hx => ⟨⟨smul_mem_cycles hc hc' hx.1.1,
      Submodule.smul_mem (Finsupp.supported R.obj.carrier R.obj.carrier (S : Set Slot.{u})) c
        hx.1.2⟩, by
      show D.map.toLinearMap (c • x) ∈ M.boundaries (q - 1)
      rw [map_smul]
      exact smul_mem_boundaries hc hc' hx.2⟩)
    (fun x hx => sup_le_sup le_rfl (AddSubgroup.map_mono inf_le_left) (hgen x hx.1.1 hx.1.2))
  choose w hw hdw using fun z : t => AddSubgroup.mem_map.1 (ht z.2).2
  -- generators of the homology in degree `q`
  obtain ⟨g, hg, hggen⟩ := hM q
  let L : List ((Slot.{u} →₀ R.obj.carrier) × M.carrier) :=
    (Finset.univ : Finset t).toList.map (fun z => ((z.1 : Slot.{u} →₀ R.obj.carrier), w z)) ++
      g.toList.map (fun y => ((0 : Slot.{u} →₀ R.obj.carrier), y))
  have hL : ∀ p ∈ L, p.1 ∈ D.module.degSubgroup (a + j - 1) ∧ extendD R.obj D.δ p.1 = 0 ∧
      p.1 ∈ D.module.supportedBy S ∧ p.2 ∈ M.deg (a + j) ∧
        M.d p.2 = D.map.toLinearMap p.1 := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hp
      exact ⟨(ht z.2).1.1.1, (ht z.2).1.1.2, (ht z.2).1.2,
        by simpa [hq] using hw z, hdw z⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
      exact ⟨zero_mem _, map_zero _, zero_mem _, (hg (Finset.mem_toList.1 hy)).1,
        (hg (Finset.mem_toList.1 hy)).2.trans (map_zero _).symm⟩
  obtain ⟨D', S', hSS, hlvl, hiff, hsame, hzero, hclosed, hnew⟩ := exists_extension h L hL
  have hsame' : ∀ i ∈ S, D'.δ i = D.δ i ∧ D'.v i = D.v i := fun i hi =>
    hsame i (h.lvl i hi).ne
  have hsub : ∀ x, x ∈ D.module.supportedBy S → x ∈ D'.module.supportedBy S' := fun x hx =>
    mem_supportedBy.2 fun i hi => mem_supportedBy.1 hx i fun h' => hi (hSS h')
  have hagree : ∀ x : Slot.{u} →₀ R.obj.carrier, x ∈ D.module.supportedBy S →
      extendD R.obj D'.δ x = extendD R.obj D.δ x ∧ D'.map.toLinearMap x = D.map.toLinearMap x := by
    intro x hx
    have hS : ∀ i ∈ x.support, i ∈ S := fun i hi => by
      by_contra h'
      exact Finsupp.mem_support_iff.1 hi (mem_supportedBy.1 hx i h')
    exact extendD_congr fun i hi => hsame' i (hS i hi)
  have hback : ∀ {n : ℤ} {x : Slot.{u} →₀ R.obj.carrier}, n < q →
      x ∈ D'.module.degSubgroup n → x ∈ D'.module.supportedBy S' →
        x ∈ D.module.supportedBy S := fun {n x} hn hx hx' => mem_supportedBy.2 fun i hi => by
    by_cases hij : i.down.1 < j
    · exact mem_supportedBy.1 hx' i fun h' => hi ((hiff i hij).1 h')
    · exact apply_eq_zero_of_degree_lt hR (D := D') hx (by omega)
  -- a new generator times a cycle of degree zero
  have hsingle : ∀ i ∈ S', i.down.1 = j → ∀ c ∈ R.obj.deg 0, R.obj.d c = 0 →
      (Finsupp.single i c : Slot.{u} →₀ R.obj.carrier) ∈ D'.module.degSubgroup q ∧
        Finsupp.single i c ∈ D'.module.supportedBy S' ∧
        extendD R.obj D'.δ (Finsupp.single i c) = c • D'.δ i ∧
        D'.map.toLinearMap (Finsupp.single i c) = c • D'.v i := by
    intro i hi hij c hc hc'
    refine ⟨D'.module.single_mem (i := i) hc (by simp [hq, hij]), mem_supportedBy.2 fun l hl =>
      Finsupp.single_eq_of_ne fun e => hl (e ▸ hi), ?_, ?_⟩
    · rw [extendD_single, hc', Finsupp.single_zero, zero_add, twist_apply hc]
      simp
    · rw [Cells.map_apply, Finsupp.linearCombination_single]
  refine ⟨D', S', ⟨hlvl, hzero, hclosed, ?_, ?_⟩, hiff, fun i hi => hsame i hi.ne⟩
  · intro n hn y hy
    rcases lt_or_eq_of_le (show n ≤ q by omega) with hn' | rfl
    · obtain ⟨x, hx, hx', hxy⟩ := h.surj n hn' y hy
      exact ⟨x, ⟨hx.1, (hagree x hx').1.trans hx.2⟩, hsub x hx', by rwa [(hagree x hx').2]⟩
    · let T : AddSubgroup M.carrier :=
        (D'.module.toDGModule.cycles q ⊓ D'.module.supportedBy S').map
          D'.map.toLinearMap.toAddMonoidHom
      have hT : M.zeroSpan g ≤ T := by
        rw [DGModule.zeroSpan, AddSubgroup.closure_le]
        rintro _ ⟨c, hc, hc', y, hy, rfl⟩
        obtain ⟨i, hi, hij, hiδ, hiv⟩ := hnew (0, y) (List.mem_append_right _
          (List.mem_map.2 ⟨y, Finset.mem_toList.2 hy, rfl⟩))
        obtain ⟨h1, h2, h3, h4⟩ := hsingle i hi hij c hc hc'
        exact ⟨Finsupp.single i c, ⟨⟨h1, h3.trans (by rw [hiδ]; exact smul_zero c)⟩, h2⟩,
          h4.trans (by rw [hiv])⟩
      obtain ⟨p, hp, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 (hggen hy)
      obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := hT hp
      exact ⟨x, hx, hx', by simpa using neg_mem hb⟩
  · intro n hn x hx hx' hxb
    have hxS : x ∈ D.module.supportedBy S := hback (show n < q by omega) hx.1 hx'
    have hxc : x ∈ D.module.toDGModule.cycles n := ⟨hx.1, (hagree x hxS).1.symm.trans hx.2⟩
    rw [(hagree x hxS).2] at hxb
    by_cases hn' : n + 1 < q
    · obtain ⟨w, hw, hw', hwx⟩ := h.inj n hn' x hxc hxS hxb
      exact ⟨w, hw, hsub w hw', (hagree w hw').1.trans hwx⟩
    · obtain rfl : n = q - 1 := by omega
      obtain ⟨p, hp, b, ⟨y, hy, rfl⟩, hpx⟩ :=
        AddSubgroup.mem_sup.1 (htgen (show x ∈ K from ⟨⟨hxc, hxS⟩, hxb⟩))
      -- the combination of the chosen kernel elements
      let T : AddSubgroup D.module.toDGModule.carrier :=
        (D'.module.degSubgroup q ⊓ D'.module.supportedBy S').map (extendD R.obj D'.δ)
      have hT : D.module.toDGModule.zeroSpan t ≤ T ⊓ D.module.supportedBy S := by
        rw [DGModule.zeroSpan, AddSubgroup.closure_le]
        rintro _ ⟨c, hc, hc', z, hz, rfl⟩
        obtain ⟨i, hi, hij, hiδ, -⟩ := hnew (z, w ⟨z, hz⟩) (List.mem_append_left _
          (List.mem_map.2 ⟨⟨z, hz⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩))
        obtain ⟨h1, h2, h3, -⟩ := hsingle i hi hij c hc hc'
        refine ⟨⟨Finsupp.single i c, ⟨h1, h2⟩, h3.trans ?_⟩, Submodule.smul_mem
          (Finsupp.supported R.obj.carrier R.obj.carrier (S : Set Slot.{u})) c (ht hz).1.2⟩
        rw [hiδ]
        rfl
      obtain ⟨⟨w₁, ⟨hw₁, hw₁'⟩, hw₁p⟩, hpS⟩ := hT hp
      have hdy : D.module.toDGModule.d y ∈ D.module.supportedBy S := by
        rw [← add_sub_cancel_left p (D.module.toDGModule.d y), hpx]
        exact sub_mem hxS hpS
      obtain ⟨y', hy', hy'S, hyy⟩ := exists_supported_of_d h hy hdy rfl
      refine ⟨w₁ + y', add_mem (by simpa [hq] using hw₁) (fun i => hy' i),
        add_mem hw₁' (hsub y' hy'S), ?_⟩
      show extendD R.obj D'.δ (w₁ + y') = x
      refine (map_add (extendD R.obj D'.δ) w₁ y').trans ?_
      refine (congrArg₂ (fun b c : Slot.{u} →₀ R.obj.carrier => b + c) hw₁p
        ((hagree y' hy'S).1.trans hyy)).trans ?_
      exact hpx

end Step

/-- The first stage, without generators. -/
theorem exists_start (hlow : ∀ n < a, M.HomologyVanishes n) :
    ∃ D : Cells M a, IsStage 0 D ∅ := by
  let D : Cells M a :=
    { δ := fun _ => 0
      v := fun _ => 0
      δ_mem := fun _ _ => zero_mem _
      lvl_lt := fun _ _ h => absurd rfl h
      δ_sq := fun _ => map_zero _
      v_mem := fun _ => zero_mem _
      d_v := fun _ => (map_zero _).trans (map_zero _).symm }
  refine ⟨D, ⟨by simp, fun _ _ => ⟨rfl, rfl⟩, fun i _ h => by simp at h, ?_, ?_⟩⟩
  · intro n hn y hy
    refine ⟨0, zero_mem _, zero_mem _, ?_⟩
    rw [map_zero, zero_sub]
    exact neg_mem (hlow n (by simpa using hn) hy)
  · intro n _ x _ hx _
    refine ⟨0, zero_mem _, zero_mem _, ?_⟩
    exact (map_zero _).trans (Finsupp.ext fun i => mem_supportedBy.1 hx i (by simp) : x = 0).symm

end DGModule.FiniteCells

open DGModule.FiniteCells in
/-- **Resolutions with finitely many cells in each degree.** Over a connective algebra with
Noetherian `H₀` and finitely generated homology, a dg module with finitely generated homology
that vanishes below degree `a` has a semifree resolution with finitely many generators in each
degree and none below `a`. -/
theorem DGModule.exists_finiteCells_resolution [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]
    (hR : ∀ e < 0, R.obj.deg e = ⊥) (hfin : ∀ n, (DGModule.self R.obj).HasFiniteHomology n)
    (M : DGModule R.obj) {a : ℤ} (hlow : ∀ n < a, M.HomologyVanishes n)
    (hM : ∀ n, M.HasFiniteHomology n) :
    ∃ F : SemifreeModule R.obj,
      (∀ q, {i : F.basis | F.degree i = q}.Finite) ∧ (∀ i, a ≤ F.degree i) ∧
        ∃ f ∈ homCycles F.toDGModule M 0, InducesIsoOnHomology f := by
  classical
  obtain ⟨D₀, h₀⟩ := exists_start hlow
  choose nextD nextS hnext hnextS hnextD using
    fun (j : ℕ) (p : {p : Cells M a × Finset Slot.{u} // IsStage j p.1 p.2}) =>
      exists_next hR hfin hM p.2
  let st : ∀ j, {p : Cells M a × Finset Slot.{u} // IsStage j p.1 p.2} := fun j =>
    Nat.rec ⟨(D₀, ∅), h₀⟩ (fun j p => ⟨(nextD j p, nextS j p), hnext j p⟩) j
  have stable : ∀ {m j : ℕ} (i : Slot.{u}), i.down.1 < m → m ≤ j →
      ((i ∈ (st j).1.2 ↔ i ∈ (st m).1.2) ∧
        (st j).1.1.δ i = (st m).1.1.δ i ∧ (st j).1.1.v i = (st m).1.1.v i) := by
    intro m j i hi hmj
    induction hmj with
    | refl => exact ⟨Iff.rfl, rfl, rfl⟩
    | step hmj ih =>
      have hij := lt_of_lt_of_le hi hmj
      exact ⟨(hnextS _ _ i hij).trans ih.1, (hnextD _ _ i hij).1.trans ih.2.1,
        (hnextD _ _ i hij).2.trans ih.2.2⟩
  let δ : Slot.{u} → (Slot.{u} →₀ R.obj.carrier) := fun i => (st (i.down.1 + 1)).1.1.δ i
  let v : Slot.{u} → M.carrier := fun i => (st (i.down.1 + 1)).1.1.v i
  have hδ : ∀ {j : ℕ} (i : Slot.{u}), i.down.1 < j →
      (st j).1.1.δ i = δ i ∧ (st j).1.1.v i = v i :=
    fun i hi => (stable i (Nat.lt_succ_self _) hi).2
  have hagree : ∀ {j : ℕ} (x : Slot.{u} →₀ R.obj.carrier), (∀ i ∈ x.support, i.down.1 < j) →
      extendD R.obj δ x = extendD R.obj (st j).1.1.δ x ∧
        Finsupp.linearCombination R.obj.carrier v x =
          Finsupp.linearCombination R.obj.carrier (st j).1.1.v x := by
    intro j x hx
    exact extendD_congr fun i hi => ⟨(hδ i (hx i hi)).1.symm, (hδ i (hx i hi)).2.symm⟩
  have hlower : ∀ (i l : Slot.{u}), l ∈ (δ i).support → l.down.1 < i.down.1 + 1 := fun i l hl =>
    Nat.lt_succ_of_lt ((st (i.down.1 + 1)).1.1.lvl_lt i l (Finsupp.mem_support_iff.1 hl))
  let D : Cells M a :=
    { δ := δ
      v := v
      δ_mem := fun i l => (st (i.down.1 + 1)).1.1.δ_mem i l
      lvl_lt := fun i l h => (st (i.down.1 + 1)).1.1.lvl_lt i l h
      δ_sq := fun i => (hagree _ (hlower i)).1.trans ((st (i.down.1 + 1)).1.1.δ_sq i)
      v_mem := fun i => (st (i.down.1 + 1)).1.1.v_mem i
      d_v := fun i => ((st (i.down.1 + 1)).1.1.d_v i).trans (hagree _ (hlower i)).2.symm }
  let U : Set Slot.{u} := {i | i ∈ (st (i.down.1 + 1)).1.2}
  have hU : D.module.IsCellClosed U := fun i l hi h =>
    (stable l (Nat.lt_succ_self _) (Nat.succ_le_succ (D.lvl_lt i l h).le)).1.1
      ((st (i.down.1 + 1)).2.closed hi h)
  have hUj : ∀ {j : ℕ} (i : Slot.{u}), i ∈ (st j).1.2 → i ∈ U := fun i hi =>
    (stable i (Nat.lt_succ_self _) ((st _).2.lvl i hi)).1.1 hi
  refine ⟨D.module.cellSub U hU, fun q => ?_, fun i => le_add_of_nonneg_right (by positivity),
    _, (toHomCycle (cellIncl hU ≫ D.map)).2, fun n => ⟨fun y hy => ?_, fun x hx hb => ?_⟩⟩
  · refine ((st ((q - a).toNat + 1)).1.2.finite_toSet.preimage
      (f := fun i : U => i.1) Subtype.val_injective.injOn).subset fun i hi => ?_
    have hlev : i.1.down.1 = (q - a).toNat := by
      have : a + (i.1.down.1 : ℤ) = q := hi
      omega
    exact hlev ▸ i.2
  · obtain ⟨x, hx, hx', hxy⟩ := (st ((n - a).toNat + 2)).2.surj n (by omega) y hy
    have hxU : ∀ i ∈ (show Slot.{u} →₀ R.obj.carrier from x).support,
        i.down.1 < (n - a).toNat + 2 ∧ i ∈ U := fun i hi => by
      have hi' : i ∈ (st ((n - a).toNat + 2)).1.2 := by
        by_contra h
        exact Finsupp.mem_support_iff.1 hi (mem_supportedBy.1 hx' i h)
      exact ⟨(st _).2.lvl i hi', hUj i hi'⟩
    let x₀ : U →₀ R.obj.carrier := (show Slot.{u} →₀ R.obj.carrier from x).subtypeDomain (· ∈ U)
    have hx₀ : (cellIncl hU).toLinearMap x₀ = x :=
      cellIncl_subtypeDomain hU fun i hi => (hxU i hi).2
    refine ⟨x₀, ⟨fun i => hx.1 i.1, cellIncl_injective hU ?_⟩, ?_⟩
    · refine ((cellIncl hU).map_d x₀).trans ?_
      rw [map_zero, hx₀]
      exact (hagree _ fun i hi => (hxU i hi).1).1.trans hx.2
    · refine (QuotientAddGroup.eq_iff_sub_mem).2 ?_
      show D.map.toLinearMap ((cellIncl hU).toLinearMap x₀) - y ∈ M.boundaries n
      rw [hx₀]
      show Finsupp.linearCombination R.obj.carrier v (show Slot.{u} →₀ R.obj.carrier from x) - y ∈
        M.boundaries n
      rw [(hagree _ fun i hi => (hxU i hi).1).2]
      exact hxy
  · set j := (n - a).toNat + 2 with hj
    let X : Slot.{u} →₀ R.obj.carrier := (cellIncl hU).toLinearMap x
    have hXdeg : X ∈ D.module.degSubgroup n := (cellIncl hU).map_mem hx.1
    have hXS : X ∈ (st j).1.1.module.supportedBy (st j).1.2 := mem_supportedBy.2 fun i hi => by
      by_cases hlev : n < a + i.down.1
      · exact apply_eq_zero_of_degree_lt hR (D := D) hXdeg hlev
      · have hX : X = Finsupp.mapDomain (cellVal hU) x := cellIncl_apply hU x
        refine (DFunLike.congr_fun hX i).trans (Finsupp.mapDomain_of_notMem_range _ _ ?_)
        rintro ⟨l, rfl⟩
        exact hi ((stable (cellVal hU l) (Nat.lt_succ_self _) (by omega)).1.2 l.2)
    have hXlev : ∀ i ∈ X.support, i.down.1 < j := fun i hi => by
      refine (st j).2.lvl i ?_
      by_contra h
      exact Finsupp.mem_support_iff.1 hi (mem_supportedBy.1 hXS i h)
    obtain ⟨W, hW, hWS, hWX⟩ := (st j).2.inj n (by omega) X
      ⟨hXdeg, (hagree X hXlev).1.symm.trans
        (((cellIncl hU).map_d x).symm.trans (by
          exact (congrArg (cellIncl hU).toLinearMap
            (show (D.module.cellSub U hU).toDGModule.d x = 0 from hx.2)).trans (map_zero _)))⟩ hXS
      (by
        rw [Cells.map_apply, ← (hagree X hXlev).2]
        exact hb)
    have hWU : ∀ i ∈ (show Slot.{u} →₀ R.obj.carrier from W).support, i.down.1 < j ∧ i ∈ U :=
      fun i hi => by
        have hi' : i ∈ (st j).1.2 := by
          by_contra h
          exact Finsupp.mem_support_iff.1 hi (mem_supportedBy.1 hWS i h)
        exact ⟨(st _).2.lvl i hi', hUj i hi'⟩
    let W₀ : U →₀ R.obj.carrier := (show Slot.{u} →₀ R.obj.carrier from W).subtypeDomain (· ∈ U)
    have hW₀ : (cellIncl hU).toLinearMap W₀ = W :=
      cellIncl_subtypeDomain hU fun i hi => (hWU i hi).2
    refine AddSubgroup.mem_map.2 ⟨W₀, fun i => hW i.1, cellIncl_injective hU ?_⟩
    refine ((cellIncl hU).map_d W₀).trans ?_
    rw [hW₀]
    exact (hagree _ fun i hi => (hWU i hi).1).1.trans hWX

end DerivedGeometry
