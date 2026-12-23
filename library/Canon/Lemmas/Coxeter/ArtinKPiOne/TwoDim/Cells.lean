import Canon.Lemmas.Combinatorics.CellBoundary
import Canon.Lemmas.Coxeter.ArtinKPiOne.Amalgam
import Canon.Lemmas.Coxeter.ArtinKPiOne.ParabolicInjective
import Canon.Lemmas.GroupTheory.DihedralSyllables

/-!
# The cells of an Artin group

A cell is a pair of indices with finite entry together with a coset of its Artin group. Injectivity
of parabolic subgroups and the syllable bound for dihedral Artin groups make the cells a geometry
for pictures as soon as the three entries of any triangle have reciprocals of sum at most one.

* `CoxeterMatrix.FinitePair`, `CoxeterMatrix.ArtinCell`: pairs and cells.
* `CoxeterMatrix.cellGeometry`: the geometry.
* `CoxeterMatrix.dvd_of_dvd_cellBoundary`: the boundary of triangles is injective modulo every `n`.
-/

open CombinatorialMapB CayleyFlow PictureCurvature
open CoxeterSystem (alternatingWord)

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- A set of two indices with finite entry. -/
def FinitePair : Type _ := {P : Set B // ∃ s t, s ≠ t ∧ M s t ≠ 0 ∧ P = {s, t}}

/-- A pair of indices with finite entry and a coset of its Artin group. -/
def ArtinCell : Type _ :=
  Σ P : M.FinitePair, M.BraidGroup ⧸ (M.restrictBraidHom P.1).range

/-- The entry of a pair. -/
noncomputable def pairOrder (P : M.FinitePair) : ℕ := M P.2.choose P.2.choose_spec.choose

/-- The entry of a pair is the entry of any two distinct members. -/
theorem pairOrder_eq (P : M.FinitePair) {a b : B} (hab : a ≠ b) (ha : a ∈ P.1) (hb : b ∈ P.1) :
    M.pairOrder P = M a b ∧ P.1 = {a, b} := by
  obtain ⟨-, -, hP⟩ := P.2.choose_spec.choose_spec
  have key : ∀ (s t : B) (Q : Set B), Q = {s, t} → a ∈ Q → b ∈ Q →
      M s t = M a b ∧ Q = {a, b} := by
    rintro s t Q rfl (rfl | rfl) (rfl | rfl)
    · exact absurd rfl hab
    · exact ⟨rfl, rfl⟩
    · exact ⟨M.symmetric _ _, Set.pair_comm _ _⟩
    · exact absurd rfl hab
  exact key _ _ _ hP ha hb

/-- The entry of a pair is at least two. -/
theorem two_le_pairOrder (P : M.FinitePair) : 2 ≤ M.pairOrder P := by
  obtain ⟨hne, h0, -⟩ := P.2.choose_spec.choose_spec
  have := M.off_diagonal _ _ hne
  rw [pairOrder]
  omega

/-- An alternating word read through a map of its two letters. -/
theorem map_alternatingWord {α β : Type*} (f : α → β) (x y : α) (x' y' : β) (hx : f x = x')
    (hy : f y = y') (n : ℕ) :
    (alternatingWord x y n).map f = alternatingWord x' y' n := by
  induction n generalizing x y x' y' with
  | zero => rfl
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ,
      List.concat_eq_append, List.map_append, ih y x y' x' hy hx, List.map_singleton, hy,
      List.concat_eq_append]

/-- A positive alternating word in the image of a dihedral group. -/
theorem alternatingWord_eq_alternate (a : Bool) (n : ℕ) :
    alternatingWord ((a, true) : Bool × Bool) (!a, true) n =
      DihedralSyllable.alternate (bif decide (Even n) then a else !a, true) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ', ih]
    rcases Nat.even_or_odd n with h | h
    · simp [h, Nat.even_add_one, DihedralSyllable.alternate]
    · simp [Nat.not_even_iff_odd.2 h, Nat.even_add_one, DihedralSyllable.alternate]

open Classical in
/-- The images of the generators of a pair in the image of a dihedral group, by the one that is
`t`. -/
noncomputable def pairGen (P : Set B) (t : B) (m : ℕ) (i : P) : DihedralSyllable.Image m :=
  DihedralSyllable.gen m (decide (i.1 = t))

/-- The braid relations of a pair hold in the image of its dihedral group. -/
theorem braidRelationsHold_pairGen {s t : B} (hst : s ≠ t) :
    (M.restrict {s, t}).BraidRelationsHold (pairGen {s, t} t (M s t)) := by
  classical
  intro i i'
  by_cases hii : i = i'
  · rw [hii]
  have hne : i.1 ≠ i'.1 := fun h => hii (Subtype.ext h)
  have hm : (M.restrict ({s, t} : Set B)) i i' = M s t ∧
      (M.restrict ({s, t} : Set B)) i' i = M s t := by
    change M i.1 i'.1 = M s t ∧ M i'.1 i.1 = M s t
    rcases i.2 with h | h <;> rcases i'.2 with h' | h' <;> rw [h, h'] <;>
      first | exact absurd (h.trans h'.symm) hne | exact ⟨rfl, M.symmetric _ _⟩
            | exact ⟨M.symmetric _ _, rfl⟩
  have hdec : decide (i'.1 = t) = !decide (i.1 = t) := by
    rcases i.2 with h | h <;> rcases i'.2 with h' | h' <;>
      first | exact absurd (h.trans h'.symm) hne | simp [show i.1 = _ from h, show i'.1 = _ from h', hst]
  have key : ∀ (x y : ({s, t} : Set B)) (a : Bool), decide (x.1 = t) = a → decide (y.1 = t) = !a →
      ((alternatingWord x y (M s t)).map (pairGen {s, t} t (M s t))).prod =
        DihedralSyllable.garside (M s t) := by
    intro x y a hx hy
    have h1 : (alternatingWord x y (M s t)).map (pairGen {s, t} t (M s t)) =
        ((alternatingWord x y (M s t)).map fun i => ((decide (i.1 = t)), true)).map
          (DihedralSyllable.letter (M s t)) := by
      rw [List.map_map]; rfl
    rw [h1, map_alternatingWord _ x y (a, true) (!a, true) (Prod.ext hx rfl) (Prod.ext hy rfl),
      alternatingWord_eq_alternate]
    exact DihedralSyllable.value_alternate (M s t) _
  simp only [CoxeterSystem.braidWord, hm.1, hm.2]
  rw [key i i' _ rfl hdec, key i' i (!decide (i.1 = t)) hdec (by simp)]

/-- A cyclically reduced relation in the generators of a pair turns at least twice as often as the
entry. -/
theorem two_mul_pairOrder_le [Finite B] (P : M.FinitePair) (n : ℕ) (f : ℕ → B × Bool) (hn : 0 < n)
    (hf : ∀ i, f (i + n) = f i) (hP : ∀ i, (f i).1 ∈ P.1)
    (hred : ∀ i, f (i + 1) ≠ ((f i).1, !(f i).2))
    (h1 : ((List.range n).map fun i => letterValue M.braidGenerator (f i)).prod = 1)
    (S : Finset ℕ) (hS : ∀ i, i < n → (f i).1 ≠ (f (i + 1)).1 → i ∈ S) :
    2 * M.pairOrder P ≤ S.card := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨P, hP'⟩ := P
  obtain ⟨s, t, hst, h0, rfl⟩ := hP'
  rw [(M.pairOrder_eq ⟨{s, t}, _⟩ hst (Or.inl rfl) (Or.inr rfl)).1]
  have : NeZero (M s t) := ⟨h0⟩
  let e : B × Bool → Bool × Bool := fun x => (decide (x.1 = t), x.2)
  let g : ℕ → Bool × Bool := fun i => e (f i)
  have hinj : ∀ i j, (g i).1 = (g j).1 → (f i).1 = (f j).1 := fun i j h => by
    simp only [g, e, decide_eq_decide] at h
    rcases hP i with hi | hi <;> rcases hP j with hj | hj
    · exact hi.trans hj.symm
    · exact absurd (h.2 hj) (fun h' => hst (hi.symm.trans h'))
    · exact absurd (h.1 hi) (fun h' => hst (hj.symm.trans h'))
    · exact hi.trans hj.symm
  let ψ := BraidGroup.lift (M := M.restrict {s, t}) _ (M.braidRelationsHold_pairGen hst)
  have hψ : ∀ i, ψ ((M.restrict ({s, t} : Set B)).braidGenerator i) = pairGen _ t (M s t) i :=
    BraidGroup.lift_braidGenerator _ _
  let lab : ℕ → ({s, t} : Set B) × Bool
 := fun i => (⟨(f i).1, hP i⟩, (f i).2)
  let w := ((List.range n).map fun i : ℕ =>
    letterValue (M.restrict ({s, t} : Set B)).braidGenerator (lab i)).prod
  have hw : w = 1 := by
    refine M.restrictBraidHom_injective ({s, t} : Set B) ?_
    rw [map_one, map_list_prod, List.map_map, ← h1]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    cases h : (f i).2 <;> simp [letterValue, lab, h, restrictBraidHom_braidGenerator]
  have hval : DihedralSyllable.value (M s t) ((List.range n).map g) = 1 := by
    rw [DihedralSyllable.value, List.map_map, ← map_one ψ, ← hw, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    cases h : (f i).2 <;>
      simp [letterValue, lab, h, hψ, pairGen, g, e, DihedralSyllable.letter]
  refine (DihedralSyllable.two_mul_le_card_turns (M s t) hn (f := g) (fun i => by simp [g, e, hf])
    (fun i he => ?_) hval).trans (Finset.card_le_card fun i hi => ?_)
  · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 he
    exact hred i (Prod.ext (hinj _ _ h2) h3)
  · obtain ⟨hi, hne⟩ := Finset.mem_filter.1 hi
    exact hS i (Finset.mem_range.1 hi) fun h => hne (by simp [g, e, h])

/-- The condition on triangles that makes the cells a geometry. -/
def HasFlatTriangles : Prop :=
  ∀ s t u : B, s ≠ t → t ≠ u → u ≠ s → M s t ≠ 0 → M t u ≠ 0 → M u s ≠ 0 →
    (1 / M s t + 1 / M t u + 1 / M u s : ℝ) ≤ 1

/-- The cells of an Artin group as a geometry for pictures. -/
noncomputable def cellGeometry [Finite B] (htri : M.HasFlatTriangles) :
    Geometry M.braidGenerator M.ArtinCell where
  gens c := c.1.1
  verts c := {g | (g : M.BraidGroup ⧸ (M.restrictBraidHom c.1.1).range) = c.2}
  order c := M.pairOrder c.1
  two_le_order c := M.two_le_pairOrder c.1
  eq_of_mem := by
    rintro ⟨P, q⟩ ⟨P', q'⟩ g a b hab ha hb ha' hb' hg hg'
    obtain rfl : P = P' := Subtype.ext
      ((M.pairOrder_eq P hab ha hb).2.trans (M.pairOrder_eq P' hab ha' hb').2.symm)
    obtain rfl : q = q' := hg.symm.trans hg'
    rfl
  two_mul_order_le c := M.two_mul_pairOrder_le c.1
  triangle c₁ c₂ c₃ a b d hab hbd hda h₁ h₁' h₂ h₂' h₃ h₃' := by
    rw [(M.pairOrder_eq c₁.1 hab h₁ h₁').1, (M.pairOrder_eq c₂.1 hbd h₂ h₂').1,
      (M.pairOrder_eq c₃.1 hda h₃ h₃').1]
    have hne : ∀ (P : M.FinitePair) x y, x ≠ y → x ∈ P.1 → y ∈ P.1 → M x y ≠ 0 :=
      fun P x y h hx hy => by
        have := M.two_le_pairOrder P
        rw [(M.pairOrder_eq P h hx hy).1] at this
        omega
    exact htri a b d hab hbd hda (hne _ _ _ hab h₁ h₁') (hne _ _ _ hbd h₂ h₂')
      (hne _ _ _ hda h₃ h₃')

/-- The exponent sum of the Artin group. -/
noncomputable def exponentSum : M.BraidGroup →* Multiplicative ℤ :=
  BraidGroup.lift (M := M) (fun _ => Multiplicative.ofAdd 1) fun i i' => by
    simp only [CoxeterSystem.braidWord, List.map_const', List.prod_replicate,
      CoxeterSystem.length_alternatingWord, M.symmetric i i']

/-- The positive powers of a generator are distinct. -/
theorem injective_braidGenerator_pow (a : B) :
    Function.Injective fun k : ℕ => M.braidGenerator a ^ k := fun i j h => by
  simpa [exponentSum, ← ofAdd_nsmul] using congrArg M.exponentSum h

/-- The generators map the free group onto the Artin group. -/
theorem surjective_lift_braidGenerator :
    Function.Surjective (FreeGroup.lift M.braidGenerator) := by
  rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, closure_range_braidGenerator]

/-- A cell is connected by its generators. -/
theorem exists_word_cell [Finite B] (htri : M.HasFlatTriangles) (c : M.ArtinCell) (g g' : M.BraidGroup)
    (hg : g ∈ (M.cellGeometry htri).verts c) (hg' : g' ∈ (M.cellGeometry htri).verts c) :
    ∃ L : List (B × Bool), (∀ x ∈ L, x.1 ∈ (M.cellGeometry htri).gens c) ∧
      g * wordValue M.braidGenerator L = g' := by
  classical
  obtain ⟨h, hh⟩ := QuotientGroup.eq.1 (hg.trans hg'.symm :
    (g : M.BraidGroup ⧸ (M.restrictBraidHom c.1.1).range) = g')
  obtain ⟨w, rfl⟩ := (M.restrict c.1.1).surjective_lift_braidGenerator h
  refine ⟨w.toWord.map fun x => (x.1.1, x.2), fun x hx => ?_, ?_⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.1.2
  · rw [eq_inv_mul_iff_mul_eq.1 hh |>.symm]
    congr 1
    conv_rhs => rw [← FreeGroup.mk_toWord (x := w), lift_mk_eq, wordValue, map_list_prod]
    rw [wordValue, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
    obtain ⟨i, _ | _⟩ := x <;> simp [letterValue, restrictBraidHom_braidGenerator]

/-- The cosets of a cell are closed under its generators. -/
theorem mem_cell_mul_iff [Finite B] (htri : M.HasFlatTriangles) (c : M.ArtinCell) (g : M.BraidGroup) (a : B)
    (ha : a ∈ (M.cellGeometry htri).gens c) :
    g * M.braidGenerator a ∈ (M.cellGeometry htri).verts c ↔
      g ∈ (M.cellGeometry htri).verts c := by
  change (_ : M.BraidGroup ⧸ (M.restrictBraidHom c.1.1).range) = c.2 ↔ _ = c.2
  rw [show ((g * M.braidGenerator a : M.BraidGroup) : M.BraidGroup ⧸
      (M.restrictBraidHom c.1.1).range) = g from
    QuotientGroup.mk_mul_of_mem g (M.braidGenerator_mem_range ha)]

/-- Every relation is a product of entries. -/
theorem exists_entries [Finite B] (htri : M.HasFlatTriangles) (w : FreeGroup B)
    (hw : FreeGroup.lift M.braidGenerator w = 1) :
    ∃ L : List (Entry B M.ArtinCell), (∀ e ∈ L, IsEntry (M.cellGeometry htri) e) ∧
      FreeGroup.mk (L.flatMap entryWord) = w := by
  classical
  let H : Subgroup (FreeGroup B) :=
    { carrier := {x | ∃ L : List (Entry B M.ArtinCell),
        (∀ e ∈ L, IsEntry (M.cellGeometry htri) e) ∧ FreeGroup.mk (L.flatMap entryWord) = x}
      one_mem' := ⟨[], by simp, rfl⟩
      mul_mem' := fun {x y} ⟨A, hA, hA'⟩ ⟨A', hB, hB'⟩ =>
        ⟨A ++ A', List.forall_mem_append.2 ⟨hA, hB⟩,
          by rw [List.flatMap_append, ← FreeGroup.mul_mk, hA', hB']⟩
      inv_mem' := fun {x} ⟨A, hA, hA'⟩ =>
        ⟨revEntries A, (revEntries_spec _ A hA).1, by rw [(revEntries_spec _ A hA).2.1, hA']⟩ }
  change w ∈ H
  have hk : w ∈ Subgroup.normalClosure M.braidRelationsSet := by
    have h : FreeGroup.lift M.braidGenerator = PresentedGroup.mk M.braidRelationsSet :=
      FreeGroup.ext_hom _ _ fun a => by simp [braidGenerator, PresentedGroup.of]; rfl
    rw [h] at hw
    exact (QuotientGroup.eq_one_iff w).1 hw
  refine Subgroup.closure_le H |>.2 (fun x hx => ?_) hk
  obtain ⟨_, ⟨⟨i, i'⟩, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hx
  obtain ⟨u, rfl⟩ := isConj_iff.1 hconj
  simp only [Function.uncurry]
  by_cases htriv : i = i' ∨ M i i' = 0
  · have h1 : M.braidRelation i i' = 1 := by
      rcases htriv with rfl | h
      · simp [braidRelation]
      · simp [braidRelation, CoxeterSystem.braidWord, h, M.symmetric i' i, alternatingWord]
    simp [h1, H.one_mem]
  rw [not_or] at htriv
  let P : M.FinitePair := ⟨{i, i'}, i, i', htriv.1, htriv.2, rfl⟩
  let r : List (B × Bool) := (CoxeterSystem.braidWord M i i').map (fun b => (b, true)) ++
    FreeGroup.invRev ((CoxeterSystem.braidWord M i' i).map fun b => (b, true))
  have hr : FreeGroup.mk r = M.braidRelation i i' := by
    have hmk : ∀ l : List B, FreeGroup.mk (l.map fun b => (b, true)) =
        (l.map FreeGroup.of).prod := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [← ih, show
 FreeGroup.of a = FreeGroup.mk [(a, true)]
          from rfl, FreeGroup.mul_mk]
        rfl
    rw [braidRelation, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, hmk, hmk]
  refine ⟨[(u.toWord, ⟨P, (wordValue M.braidGenerator u.toWord : M.BraidGroup)⟩, r)], ?_, ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    refine ⟨fun x hx => ?_, ?_, rfl⟩
    · simp only [r, List.mem_append, FreeGroup.invRev, List.mem_reverse, List.mem_map] at hx
      rcases hx with ⟨b, hb, rfl⟩ | ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      · exact mem_pair_of_mem_alternatingWord hb
      · exact (Set.pair_comm i' i).le (mem_pair_of_mem_alternatingWord hb)
    · have h : PresentedGroup.mk M.braidRelationsSet (M.braidRelation i i') = 1 :=
        PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure ⟨(i, i'), rfl⟩)
      rw [← lift_mk_eq, hr,
        show FreeGroup.lift M.braidGenerator = PresentedGroup.mk M.braidRelationsSet from
          FreeGroup.ext_hom _ _ fun a => by simp [braidGenerator, PresentedGroup.of]; rfl]
      exact h
  · simp only [List.flatMap_singleton, entryWord, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, hr,
      FreeGroup.mk_toWord]

/-- **The boundary of triangles of chambers, lines and cells is injective modulo every `n`.** -/
theorem dvd_of_dvd_cellBoundary [Finite B] (htri
 : M.HasFlatTriangles) {Λ : Type*} (q : M.BraidGroup × B → Λ)
    (hq : ∀ g s g' s', q (g, s) = q (g', s') ↔
      s = s' ∧ ∃ k : ℤ, g' = g * M.braidGenerator s ^ k)
    (n : ℤ) (b : M.BraidGroup × B × M.ArtinCell →₀ ℤ)
    (hb : ∀ t ∈ b.support, t.2.1 ∈ t.2.2.1.1 ∧
      (t.1 : M.BraidGroup ⧸ (M.restrictBraidHom t.2.2.1.1).range) = t.2.2.2)
    (h1 : ∀ p, n ∣ b.mapDomain (fun t => (t.1, t.2.1)) p)
    (h2 : ∀ p, n ∣ b.mapDomain (fun t => (t.1, t.2.2)) p)
    (h3 : ∀ p, n ∣ b.mapDomain (fun t => (q (t.1, t.2.1), t.2.2)) p)
    (t : M.BraidGroup × B × M.ArtinCell) : n ∣ b t :=
  dvd_of_dvd_boundary (M.cellGeometry htri) (fun c g a ha => M.mem_cell_mul_iff htri c g a ha)
    M.surjective_lift_braidGenerator (M.exists_word_cell htri) (M.exists_entries htri)
    M.injective_braidGenerator_pow q hq n b hb h1 h2 h3 t

end CoxeterMatrix
