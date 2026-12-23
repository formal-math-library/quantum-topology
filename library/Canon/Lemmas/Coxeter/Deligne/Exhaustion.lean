import Canon.Lemmas.Coxeter.Deligne.Garside
import Canon.Lemmas.Topology.CompactlyNull
import Mathlib.Data.Set.Finite.List

/-!
# The covering space has no homotopy

The covering space of the orbit space of a finite Coxeter group is exhausted by unions of the
pieces of the positive elements of bounded length. A piece of length `n` meets the shorter ones
in a set that two linear homotopies contract, so that every map of a compact space into the
covering space is null-homotopic.

* `CoxeterMatrix.positiveBraidSubmonoid`, `CoxeterMatrix.braidLength`: positive elements, length.
* `CoxeterMatrix.contractibleSpace_chamberStar_setOf`: the pieces and their traces.
* `CoxeterMatrix.range_sheet_inter_union`: the trace of the shorter pieces on a piece.
* `CoxeterMatrix.isCompactlyNull_union_sheets`, `CoxeterMatrix.isCompactlyNull_coverSpace`.
-/

open Filter Topology
open scoped unitInterval

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The submonoid of positive elements of the Artin group. -/
def positiveBraidSubmonoid : Submonoid M.BraidGroup :=
  Submonoid.closure (Set.range M.braidGenerator)

/-- The exponent sum as an integer. -/
def braidLength (g : M.BraidGroup) : ℤ :=
  Multiplicative.toAdd (BraidGroup.exponentSum M g)

/-- The exponent sum of the identity is zero. -/
theorem braidLength_one : M.braidLength 1 = 0 := by simp [braidLength]

/-- The exponent sum is additive. -/
theorem braidLength_mul (g h : M.BraidGroup) :
    M.braidLength (g * h) = M.braidLength g + M.braidLength h := by simp [braidLength]

/-- The exponent sum of the inverse of a generator is minus one. -/
theorem braidLength_inv_generator (s : B) : M.braidLength (M.braidGenerator s)⁻¹ = -1 := by
  simp [braidLength]

/-- The exponent sum of a generator is one. -/
theorem braidLength_generator (s : B) : M.braidLength (M.braidGenerator s) = 1 := by
  simp [braidLength]

/-- A positive element is a word in the generators of as many letters as its length. -/
theorem exists_list_of_mem_positive {g : M.BraidGroup} (hg : g ∈ M.positiveBraidSubmonoid) :
    ∃ l : List B, (l.map M.braidGenerator).prod = g ∧ M.braidLength g = l.length := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact ⟨[s], by simp, by simp [braidLength_generator]⟩
  | one => exact ⟨[], by simp, by simp [braidLength_one]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, rfl, hl⟩ := hx
    obtain ⟨l', rfl, hl'⟩ := hy
    exact ⟨l ++ l', by simp, by simp [braidLength_mul, hl, hl']⟩

/-- The positive elements of bounded length are finite in number. -/
theorem finite_positive_le [Finite B] (n : ℕ) :
    {g | g ∈ M.positiveBraidSubmonoid ∧ M.braidLength g ≤ n}.Finite := by
  refine ((List.finite_length_le B n).image fun l => (l.map M.braidGenerator).prod).subset ?_
  rintro g ⟨hg, hn⟩
  obtain ⟨l, hl, hl'⟩ := M.exists_list_of_mem_positive hg
  refine ⟨l, ?_, hl⟩
  simp only [Set.mem_ofPred_eq]
  omega

variable [Fintype B] [DecidableEq B]

/-- The length of a positive lift. -/
theorem braidLength_positiveLift (u : M.Group) :
    M.braidLength (M.positiveLift u) = M.toCoxeterSystem.length u := by
  induction hn : M.toCoxeterSystem.length u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu : u = 1
    · subst hu
      rw [positiveLift_one, braidLength_one, ← hn]
      simp
    obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hu
    have h := M.toCoxeterSystem.isLeftDescent_iff.1 hs
    rw [M.toCoxeterSystem_simple] at h
    rw [positiveLift, M.liftElement_of_isLeftDescent M.braidGenerator_braidRelationsHold hs,
      braidLength_mul, braidLength_generator, ← positiveLift, ih _ (by omega) _ rfl]
    omega

variable [Finite M.Group]

omit [Finite M.Group] in
/-- A linear path of pairs stays in the star of the chamber when the imaginary part goes to the
all-ones vector, and also when afterwards the real part does. -/
theorem mem_chamberStar_segment {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.chamberStar) (t : I) :
    (p.1, (1 - (t : ℝ)) • p.2 + (t : ℝ) • fun _ => 1) ∈ M.chamberStar ∧
      ((1 - (t : ℝ)) • p.1 + (t : ℝ) • (fun _ => 1), fun _ => (1 : ℝ)) ∈ M.chamberStar := by
  have hpos : ∀ w s, ¬M.toCoxeterSystem.IsLeftDescent w s →
      0 < M.dualTitsRepresentation w (fun _ => 1) s := by
    intro w s hd
    rw [M.dualTitsRepresentation_apply]
    obtain ⟨r, hr⟩ := Function.ne_iff.1 (M.root_ne_zero w s)
    exact Finset.sum_pos' (fun r _ => by simpa using M.root_nonneg w s hd r)
      ⟨r, Finset.mem_univ r, by simpa using (M.root_nonneg w s hd r).lt_of_ne' hr⟩
  refine ⟨fun w s hd => ?_, fun w s hd => Or.inr ?_⟩
  · by_cases hx : (M.pairAct w p).1 s = 0
    · refine Or.inr ?_
      have hy : 0 < (M.pairAct w p).2 s := (hp w s hd).resolve_left fun h => h hx
      simp only [pairAct, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
      rcases t.2.1.lt_or_eq with h | h
      · have h1 : 0 ≤ (1 - (t : ℝ)) * M.dualTitsRepresentation w p.2 s :=
          mul_nonneg (sub_nonneg.2 t.2.2) hy.le
        have h2 : 0 < (t : ℝ) * M.dualTitsRepresentation w (fun _ => 1) s :=
          mul_pos h (hpos w s hd)
        linarith
      · rw [← h]; simpa using hy
    · exact Or.inl hx
  · exact hpos w s hd

omit [Finite M.Group] in
/-- The part of the star of the chamber over a set of real parts that is star-shaped about the
all-ones vector is contractible. -/
theorem contractibleSpace_chamberStar_setOf {P : (B → ℝ) → Prop} (h1 : P fun _ => 1)
    (hP : ∀ x, P x → ∀ t : I, P ((1 - (t : ℝ)) • x + (t : ℝ) • fun _ => 1)) :
    ContractibleSpace {p : M.chamberStar | P p.1.1} := by
  set one : B → ℝ := fun _ => 1
  have hc : (one, one) ∈ M.chamberStar :=
    M.fundamentalPairs_subset fun s => Or.inl one_pos
  let z : {p : M.chamberStar | P p.1.1} := ⟨⟨(one, one), hc⟩, h1⟩
  let mid : C({p : M.chamberStar | P p.1.1}, {p : M.chamberStar | P p.1.1}) :=
    ⟨fun p => ⟨⟨(p.1.1.1, one),
      by simpa [one] using (M.mem_chamberStar_segment p.1.2 1).1⟩, p.2⟩, by fun_prop⟩
  let F : ContinuousMap.Homotopy (ContinuousMap.id _) mid :=
    { toFun := fun q => ⟨⟨(q.2.1.1.1, (1 - (q.1 : ℝ)) • q.2.1.1.2 + (q.1 : ℝ) • one),
        (M.mem_chamberStar_segment q.2.1.2 q.1).1⟩, q.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => Subtype.ext (Subtype.ext (by simp))
      map_one_left := fun p => Subtype.ext (Subtype.ext (by simp [mid])) }
  let G : ContinuousMap.Homotopy mid (ContinuousMap.const _ z) :=
    { toFun := fun q => ⟨⟨((1 - (q.1 : ℝ)) • q.2.1.1.1 + (q.1 : ℝ) • one, one),
        (M.mem_chamberStar_segment q.2.1.2 q.1).2⟩, hP _ q.2.2 q.1⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p => Subtype.ext (Subtype.ext (by simp [mid]))
      map_one_left := fun p => Subtype.ext (Subtype.ext (by simp [z])) }
  exact (contractible_iff_id_nullhomotopic _).2 ⟨z, ⟨F.trans G⟩⟩

/-- The union of the pieces labelled by a set. -/
noncomputable def unionSheets (S : Set M.BraidGroup) : Set M.CoverSpace :=
  ⋃ a ∈ S, Set.range (M.sheet a)

/-- A union of pieces is open. -/
theorem isOpen_unionSheets (S : Set M.BraidGroup) : IsOpen (M.unionSheets S) :=
  isOpen_biUnion fun a _ => (M.isOpenEmbedding_sheet a).isOpen_range

/-- The trace of the shorter pieces on the piece of a positive element `g`. -/
theorem range_sheet_inter_union {g : M.BraidGroup} (hg : g ∈ M.positiveBraidSubmonoid) {n : ℕ}
    (hn : M.braidLength g = n) {T : Set M.BraidGroup}
    (hT : ∀ a ∈ T, a ∈ M.positiveBraidSubmonoid ∧ M.braidLength a ≤ n) (hgT : g ∉ T)
    (hlow : ∀ a ∈ M.positiveBraidSubmonoid, M.braidLength a < n → a ∈ T) :
    Set.range (M.sheet g) ∩ M.unionSheets T =
      M.sheet g '' {p | ∃ s, g * (M.braidGenerator s)⁻¹ ∈ M.positiveBraidSubmonoid ∧
        0 < p.1.1 s} := by
  ext e
  simp only [Set.mem_inter_iff, Set.mem_range, unionSheets, Set.mem_iUnion, exists_prop,
    Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, rfl⟩, a, haT, hp⟩
    refine ⟨p, ?_, rfl⟩
    by_contra hno
    push Not at hno
    let c : ℝ → (B → ℝ) × (B → ℝ) := fun ε => (p.1.1 - ε • fun _ => (1 : ℝ), p.1.2)
    have hc : Continuous c := by fun_prop
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ),
        c ε ∈ (Subtype.val : M.chamberStar → _) '' (M.sheet g ⁻¹' Set.range (M.sheet a)) :=
      hc.continuousAt.eventually ((M.isOpen_chamberStar.isOpenMap_subtype_val _
        ((M.isOpenEmbedding_sheet a).isOpen_range.preimage (M.continuous_sheet g))).mem_nhds
        ⟨p, hp, by simp [c]⟩)
    obtain ⟨ε, hε, hεpos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    obtain ⟨r, ⟨r', hr'⟩, hr⟩ := hε
    obtain ⟨-, h2⟩ := M.sheet_eq_sheet_iff.1 hr'.symm
    set u := BraidGroup.toCoxeterGroup M (g⁻¹ * a) * M.chamberOf r'.1 with hu
    have hdesc : ∀ s, g * (M.braidGenerator s)⁻¹ ∈ M.positiveBraidSubmonoid →
        M.toCoxeterSystem.IsLeftDescent u s := by
      intro s hs
      have hcu : M.chamberOf r.1 = u := by
        rw [hu, ← M.chamberOf_pairAct (M.chamberStar_subset r'.2),
          (M.sheet_eq_sheet_iff.1 hr'.symm).1]
      have hneg : r.1.1 s < 0 := by
        rw [hr]
        simp only [c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        linarith [hno s hs, hεpos]
      by_contra hd
      rcases (M.lexPos_iff_chamberOf (M.chamberStar_subset r.2) s).2 (hcu ▸ hd) with h | ⟨h, -⟩
      · linarith
      · linarith
    have hle : M.toCoxeterSystem.length u ≤ M.toCoxeterSystem.length (M.chamberOf r'.1) := by
      have h := congrArg M.braidLength h2
      rw [braidLength_mul, braidLength_mul, M.braidLength_positiveLift, M.braidLength_positiveLift,
        hn] at h
      have := (hT a haT).2
      omega
    exact hgT ((M.eq_of_mul_positiveLift_eq hg (hT a haT).1 h2 hle hdesc).1 ▸ haT)
  · rintro ⟨p, ⟨s, hs, hps⟩, rfl⟩
    refine ⟨⟨p, rfl⟩, g * (M.braidGenerator s)⁻¹, hlow _ hs ?_, M.exists_sheet_eq_of_pos hps g⟩
    rw [braidLength_mul, braidLength_inv_generator, hn]
    omega

/-- The pieces of the positive elements of bounded length have no homotopy. -/
theorem isCompactlyNull_union_sheets (n : ℕ) :
    IsCompactlyNull (M.unionSheets
      {g | g ∈ M.positiveBraidSubmonoid ∧ M.braidLength g ≤ n}) := by
  have hpiece : ∀ g, IsCompactlyNull (Set.range (M.sheet g)) := fun g => by
    have := M.contractibleSpace_chamberStar_setOf (P := fun _ => True) trivial
      fun _ _ _ => trivial
    have h := (IsCompactlyNull.of_contractibleSpace (S := {p : M.chamberStar | True})).image
      (M.isOpenEmbedding_sheet g).isEmbedding
    simpa using h
  induction n with
  | zero =>
    have h : {g | g ∈ M.positiveBraidSubmonoid ∧ M.braidLength g ≤ (0 : ℕ)} = {1} := by
      ext g
      refine ⟨fun ⟨hg, hl⟩ => ?_, fun h => ?_⟩
      · obtain ⟨l, rfl, hl'⟩ := M.exists_list_of_mem_positive hg
        obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        rfl
      · rw [Set.mem_singleton_iff] at h
        subst h
        exact ⟨one_mem _, by simp [braidLength_one]⟩
    rw [h, unionSheets, Set.biUnion_singleton]
    exact hpiece 1
  | succ n ih =>
    set low := {g | g ∈ M.positiveBraidSubmonoid ∧ M.braidLength g ≤ n}
    set top := {g | g ∈ M.positiveBraidSubmonoid ∧ M.braidLength g = (n + 1 : ℕ)}
    suffices H : ∀ F : Finset M.BraidGroup, (F : Set M.BraidGroup) ⊆ top →
        IsCompactlyNull (M.unionSheets (low ∪ F)) by
      have hfin : top.Finite :=
        (M.finite_positive_le (n + 1)).subset fun g hg => ⟨hg.1, hg.2.le⟩
      have heq : {g | g ∈ M.positiveBraidSubmonoid ∧ M.braidLength g ≤ (n + 1 : ℕ)} =
          low ∪ hfin.toFinset := by
        ext g
        simp only [low, top, Set.mem_ofPred_eq, Set.mem_union, Set.Finite.coe_toFinset,
          ← and_or_left, and_congr_right_iff]
        intro _
        omega
      rw [heq]
      exact H _ (by simp)
    classical
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simpa using ih
    | insert g F hgF ihF =>
      intro hsub
      rw [Finset.coe_insert, Set.insert_subset_iff] at hsub
      obtain ⟨⟨hg, hgl⟩, hF⟩ := hsub
      have hU : M.unionSheets (low ∪ ↑(insert g F)) =
          Set.range (M.sheet g) ∪ M.unionSheets (low ∪ F) := by
        simp [unionSheets]
      rw [hU]
      refine IsCompactlyNull.union (M.isOpenEmbedding_sheet g).isOpen_range
        (M.isOpen_unionSheets _) (hpiece g) (ihF hF) ?_
      rw [M.range_sheet_inter_union hg hgl (T := low ∪ F) ?_ ?_ ?_]
      · obtain ⟨s₀, hs₀⟩ := M.exists_mul_inv_braidGenerator_mem hg fun h => by
          rw [h, braidLength_one] at hgl
          omega
        have := M.contractibleSpace_chamberStar_setOf (P := fun x => ∃ s,
            g * (M.braidGenerator s)⁻¹ ∈ M.positiveBraidSubmonoid ∧ 0 < x s)
          ⟨s₀, hs₀, one_pos⟩ fun x ⟨s, hs, hx⟩ t => ⟨s, hs, by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
            rcases t.2.1.lt_or_eq with h | h
            · have := mul_nonneg (sub_nonneg.2 t.2.2) hx.le
              linarith
            · rw [← h]; simpa using hx⟩
        exact IsCompactlyNull.of_contractibleSpace.image (M.isOpenEmbedding_sheet g).isEmbedding
      · rintro a (ha | ha)
        · exact ⟨ha.1, by have := ha.2; omega⟩
        · exact ⟨(hF ha).1, (hF ha).2.le⟩
      · rintro (h | h)
        · have := h.2
          omega
        · exact hgF h
      · intro a ha hlt
        exact Or.inl ⟨ha, by omega⟩

/-- Every map of a compact Hausdorff space into the covering space is null-homotopic. -/
theorem isCompactlyNull_coverSpace : IsCompactlyNull (Set.univ : Set M.CoverSpace) := by
  have : Nonempty M.CoverSpace := ⟨⟨1, ⟨((fun _ => 1), 0), fun _ => Or.inl one_pos⟩⟩⟩
  refine IsCompactlyNull.univ_of_isCompact fun K hK => ?_
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun a => Set.range (M.sheet a))
    (fun a => (M.isOpenEmbedding_sheet a).isOpen_range)
    fun e _ => Set.mem_iUnion.2 ⟨e.deck, _, M.sheet_deck_base e⟩
  set D := M.positiveLift M.longest
  have hD : D ∈ M.positiveBraidSubmonoid := M.positiveLift_mem _
  choose k hk using M.exists_longest_pow_mul_mem
  set k₀ := F.sup k
  have hmem : ∀ a ∈ F, D ^ k₀ * a ∈ M.positiveBraidSubmonoid := fun a ha => by
    have hle : k a ≤ k₀ := Finset.le_sup ha
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact mul_mem (pow_mem hD _) (hk a)
  set n := F.sup fun a => (M.braidLength (D ^ k₀ * a)).toNat
  refine ⟨_, ?_, (M.isCompactlyNull_union_sheets n).image
    (Homeomorph.smul (D ^ k₀)⁻¹).isEmbedding⟩
  intro e he
  obtain ⟨a, ha, p, rfl⟩ : ∃ a ∈ F, e ∈ Set.range (M.sheet a) := by simpa using hF he
  refine ⟨M.sheet (D ^ k₀ * a) p, Set.mem_biUnion (x := D ^ k₀ * a)
    ⟨hmem a ha, ?_⟩ ⟨p, rfl⟩, ?_⟩
  · have h1 : (M.braidLength (D ^ k₀ * a)).toNat ≤ n :=
      Finset.le_sup (f := fun a => (M.braidLength (D ^ k₀ * a)).toNat) ha
    omega
  · change (D ^ k₀)⁻¹ • M.sheet (D ^ k₀ * a) p = _
    rw [M.smul_sheet, inv_mul_cancel_left]

end CoxeterMatrix
