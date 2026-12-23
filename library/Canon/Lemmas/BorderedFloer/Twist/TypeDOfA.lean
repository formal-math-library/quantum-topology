/-
The type D structure of a bordered diagram is its type A module twisted by the chord pairs.
-/
import Canon.Lemmas.BorderedFloer.CountModule.Module
import Canon.Lemmas.BorderedFloer.ModuleCategory.TypeD
import Canon.Lemmas.BorderedFloer.Twist.ChordPairs

/-!
# From the type A to the type D invariant

The counted sequences of single chords are strongly boundary monotone.  Under this hypothesis
`CFD(H, J)` is the twist of `CFA(H, J)` by the chord pairs, so its structure equation and the
homotopy equivalences between such structures follow from those of the type A modules.

## Main results

* `BorderedFloer.isTypeDStructure_module`: the twist of `CFA(H, J)` is `CFD(H, J)`.
* `BorderedFloer.isHomotopyEquivalent_typeD_of_typeA`: equivalent type A modules give equivalent
  type D structures.
-/

open Finset

namespace BorderedFloer

open MatchedAlgebra AnalyticBorderedDiagram

variable {k : ℕ}

/-- The sequence of single chords is strongly boundary monotone from the pairs `s`. -/
def IsMonotonePath (Z : PointedMatchedCircle k) :
    Finset (Fin (2 * k)) → List (Fin (4 * k) × Fin (4 * k)) → Prop
  | _, [] => True
  | s, c :: cs => c.1 < c.2 ∧ Z.matching c.1 ∈ s ∧ Z.matching c.2 ∉ s.erase (Z.matching c.1) ∧
      IsMonotonePath Z (afterChord Z s c) cs

/-- Every counted sequence of single chords is strongly boundary monotone. -/
def CountsMonotone {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
    (J : H.StructureFamily) : Prop :=
  ∀ x y cs, H.curveCount J x y (cs.map fun c => {c}) ≠ 0 → IsMonotonePath Z (H.occupied x) cs

/-- The chord pairs follow one another from the pairs `s`. -/
def Follows (Z : PointedMatchedCircle k) : Finset (Fin (2 * k)) → List (ChordPair Z) → Prop
  | _, [] => True
  | s, p :: l => p.1.2 = s ∧ Follows Z (afterChord Z s p.1.1) l

/-- The sequence of chords moves at each step a pair of `s` to a pair outside it. -/
def IsGoodPath (Z : PointedMatchedCircle k) :
    Finset (Fin (2 * k)) → List (Fin (4 * k) × Fin (4 * k)) → Prop
  | _, [] => True
  | s, c :: cs => c.1 < c.2 ∧ Z.matching c.1 ∈ s ∧ Z.matching c.2 ∉ s ∧
      IsGoodPath Z (afterChord Z s c) cs

variable {Z : PointedMatchedCircle k}

/-- After the initial idempotent the chord pairs multiply like the reversed chords. -/
theorem Follows.idempotent_mul_prod :
    ∀ {s : Finset (Fin (2 * k))} {l : List (ChordPair Z)}, Follows Z s l →
      idempotent Z.reverse sᶜ * (l.map (chordPairs Z).right).prod =
        idempotent Z.reverse sᶜ *
          (l.map fun p => chordElement Z.reverse {revChord p.1.1}).prod
  | _, [], _ => rfl
  | s, p :: l, ⟨hp, h⟩ => by
    subst hp
    have ih := h.idempotent_mul_prod
    rw [afterChord_compl] at ih
    set a := chordElement Z.reverse {revChord p.1.1}
    set t := afterChord Z.reverse p.1.2ᶜ (revChord p.1.1)
    set u := idempotent Z.reverse p.1.2ᶜ
    have hu : u * u = u := by rw [idempotent_mul_idempotent, if_pos rfl]
    have ht : u * a * idempotent Z.reverse t = u * a :=
      idempotent_mul_chordElement_mul_idempotent _ _
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    calc u * (u * a * (l.map (chordPairs Z).right).prod)
        = u * u * a * (l.map (chordPairs Z).right).prod := by simp only [mul_assoc]
      _ = u * a * (idempotent Z.reverse t * (l.map (chordPairs Z).right).prod) := by
        rw [hu, ← mul_assoc, ht]
      _ = u * a * idempotent Z.reverse t *
          (l.map fun p => chordElement Z.reverse {revChord p.1.1}).prod := by
        rw [ih]; simp only [mul_assoc]
      _ = u * (a * (l.map fun p => chordElement Z.reverse {revChord p.1.1}).prod) := by
        rw [ht, mul_assoc]

/-- A monotone path whose reversed chords multiply to something is good. -/
theorem IsMonotonePath.isGoodPath :
    ∀ {s : Finset (Fin (2 * k))} {cs : List (Fin (4 * k) × Fin (4 * k))}, IsMonotonePath Z s cs →
      idempotent Z.reverse sᶜ * (cs.map fun c => chordElement Z.reverse {revChord c}).prod ≠ 0 →
        IsGoodPath Z s cs
  | _, [], _, _ => trivial
  | s, c :: cs, ⟨h1, h2, h3, h⟩, hne => by
    simp only [List.map_cons, List.prod_cons, ← mul_assoc] at hne
    have h4 : Z.matching c.2 ∉ s := fun hc => left_ne_zero_of_mul hne
      (idempotent_mul_chordElement_eq_zero (mem_singleton_self _)
        (by simpa [revChord, reverse_matching_rev] using hc))
    refine ⟨h1, h2, h4, h.isGoodPath ?_⟩
    rw [← idempotent_mul_chordElement_mul_idempotent, mul_assoc] at hne
    rw [afterChord_compl ⟨(c, s), h1, h2, h4⟩]
    exact right_ne_zero_of_mul hne

/-- The coefficient of a chord pair is one at its chord and its initial pairs. -/
theorem coeffAt_left (p : ChordPair Z) (s : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    ((chordPairs Z).left p).coeffAt s ρ = if s = p.1.2 ∧ ρ = {p.1.1} then 1 else 0 := by
  classical
  obtain ⟨⟨c, u⟩, hc, h1, h2⟩ := p
  rw [coeffAt_idempotent_mul]
  by_cases hs : s = u
  swap
  · simp [hs]
  subst hs
  simp only [if_true, true_and]
  unfold coeffAt
  by_cases hρ : ρ = {c}
  · subst hρ
    have hex : ∃ f, Z.IsSection f ∧ f.moving = {c} ∧ f.source.image Z.matching = s := by
      have hsurj : Function.Surjective Z.matching := fun i => by
        obtain ⟨q, hq⟩ := Finset.card_pos.1 (Z.card_fiber i ▸ Nat.two_pos)
        exact ⟨q, (mem_filter.1 hq).2⟩
      choose g hg using hsurj
      have hmem : ∀ a ∈ (s.erase (Z.matching c.1)).image g,
          Z.matching a ∈ s ∧ Z.matching a ≠ Z.matching c.1 ∧ g (Z.matching a) = a := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
        rw [hg]
        exact ⟨(mem_erase.1 hi).2, (mem_erase.1 hi).1, rfl⟩
      set S := insert c.1 ((s.erase (Z.matching c.1)).image g) with hS
      have hc2 : c.2 ∉ S := by
        rw [hS, mem_insert]
        rintro (e | e)
        · exact hc.ne' e
        · exact h2 (hmem _ e).1
      obtain ⟨e1, e2, e3⟩ := Strand.moveOne_spec (S := S) hc (mem_insert_self _ _) hc2
      refine ⟨Strand.moveOne S c hc hc2, ⟨?_, ?_⟩, e2, ?_⟩
      · rw [e1, hS]
        intro a ha b hb e
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · exact absurd e.symm (hmem _ hb).2.1
        · exact absurd e (hmem _ ha).2.1
        · rw [← (hmem _ ha).2.2, ← (hmem _ hb).2.2, e]
      · rw [e3, hS, erase_insert fun e => (hmem _ e).2.1 rfl]
        intro a ha b hb e
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · exact absurd (e.symm ▸ (hmem _ hb).1) h2
        · exact absurd (e ▸ (hmem _ ha).1) h2
        · rw [← (hmem _ ha).2.2, ← (hmem _ hb).2.2, e]
      · rw [e1, hS, image_insert, image_image]
        simp only [Function.comp_def, hg, image_id']
        exact insert_erase h1
    rw [dif_pos hex, chordElement_coeff, if_pos ⟨hex.choose_spec.1, hex.choose_spec.2.1⟩,
      if_pos rfl]
  · rw [if_neg hρ]
    by_cases h : ∃ f, Z.IsSection f ∧ f.moving = ρ ∧ f.source.image Z.matching = s
    · rw [dif_pos h, chordElement_coeff, if_neg fun e => hρ (h.choose_spec.2.1.symm.trans e.2)]
    · rw [dif_neg h]

open Classical in
/-- The product of the inputs along chord pairs selects their chords. -/
theorem inputProduct_left :
    ∀ (l : List (ChordPair Z)) (s : Finset (Fin (2 * k)))
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      inputProduct Z s (l.map (chordPairs Z).left) ρs =
        if Follows Z s l ∧ ρs = l.map (fun p => {p.1.1}) then 1 else 0
  | [], _, [] => by simp [inputProduct, Follows]
  | [], _, _ :: _ => by simp [inputProduct]
  | _ :: _, _, [] => by simp [inputProduct]
  | p :: l, s, ρ :: ρs => by
    rw [List.map_cons, inputProduct, coeffAt_left, inputProduct_left l]
    by_cases hp : s = p.1.2 ∧ ρ = {p.1.1}
    · obtain ⟨rfl, rfl⟩ := hp
      have : occupiedAfter Z p.1.2 [{p.1.1}] = afterChord Z p.1.2 p.1.1 := by
        ext i
        simp [occupiedAfter, afterChord]
        tauto
      simp [this, Follows]
    · rw [if_neg hp, zero_mul, if_neg]
      rintro ⟨⟨h1, -⟩, h2⟩
      exact hp ⟨h1.symm, (List.cons_eq_cons.1 h2).1⟩

/-- The chords of a monotone path go up. -/
theorem IsMonotonePath.fst_lt_snd :
    ∀ {s : Finset (Fin (2 * k))} {cs : List (Fin (4 * k) × Fin (4 * k))}, IsMonotonePath Z s cs →
      ∀ c ∈ cs, c.1 < c.2
  | _, _ :: _, ⟨h, _, _, h'⟩, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h
    · exact h'.fst_lt_snd c hc

/-- A product of long enough sequences of rising chords vanishes. -/
theorem prod_chordElement_eq_zero {cs : List (Fin (4 * k) × Fin (4 * k))}
    (h : ∀ c ∈ cs, c.1 < c.2) (hlen : 4 * k * (4 * k) < cs.length) :
    (cs.map fun c => chordElement Z {c}).prod = 0 := by
  refine eq_zero_of_hasDisplacement hlen ?_
  clear hlen
  induction cs with
  | nil =>
    intro g hg
    simp only [List.map_nil, List.prod_nil, one_apply, ne_eq, ite_eq_right_iff,
      Classical.not_imp, Strand.moving_eq_empty] at hg
    obtain ⟨⟨-, hg⟩, -⟩ := hg
    rw [hg.eq_idStrand]
    simp [displacement, (Strand.target_idStrand _).1, (Strand.target_idStrand _).2.1]
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    refine HasDisplacement.mul (fun g hg => ?_) (ih fun d hd => h d (List.mem_cons_of_mem _ hd))
    refine hasDisplacement_idempotent_mul_chordElement (Z := Z) (g.source.image Z.matching)
      (h c List.mem_cons_self) g ?_
    rwa [idempotent_mul_apply, if_pos rfl]

variable {H : AnalyticBorderedDiagram Z} {J : H.StructureFamily}

open Classical in
/-- On chord pairs the operation of `CFA` is the count of their chords. -/
theorem typeAOperation_left (l : List (ChordPair Z)) (x y : H.Generator) :
    H.typeAOperation J x (l.map (chordPairs Z).left) y =
      if Follows Z (H.occupied x) l then H.curveCount J x y (l.map fun p => {p.1.1}) else 0 := by
  rw [typeAOperation_eq]
  have hunit : ∀ a ∈ l.map (chordPairs Z).left, ∀ s, a.coeffAt s ∅ = 0 := by
    intro a ha s
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
    rw [coeffAt_left, if_neg fun h => singleton_ne_empty _ h.2.symm]
  have hfirst : (if h : (l.map (chordPairs Z).left).length = 1 ∧ x = y then
      ((l.map (chordPairs Z).left)[0]'(by omega)).coeffAt (H.occupied x) ∅ else 0) = 0 := by
    split_ifs with h
    · exact hunit _ (List.getElem_mem _) _
    · rfl
  rw [hfirst, zero_add, chordSum]
  rw [Finset.sum_congr rfl fun ρ _ => by rw [inputProduct_left]]
  by_cases hf : Follows Z (H.occupied x) l
  · rw [if_pos hf, Finset.sum_eq_single
      (fun i : Fin (l.map (chordPairs Z).left).length => {(l[(i : ℕ)]'(by simpa using i.2)).1.1})]
    · have e : List.ofFn (fun i : Fin (l.map (chordPairs Z).left).length =>
          ({(l[(i : ℕ)]'(by simpa using i.2)).1.1} : Finset (Fin (4 * k) × Fin (4 * k)))) =
          l.map fun p => {p.1.1} :=
        List.ext_getElem (by simp) fun i h₁ h₂ => by simp
      rw [e, if_pos ⟨hf, rfl⟩, mul_one]
    · intro ρ _ hρ
      rw [if_neg, mul_zero]
      rintro ⟨-, e⟩
      refine hρ (funext fun i => ?_)
      simpa using List.getElem_of_eq e (i := (i : ℕ)) (by simp only [List.length_ofFn]; exact i.2)
    · intro h
      exact absurd (mem_filter.2 ⟨mem_univ _, fun i => singleton_nonempty _⟩) h
  · rw [if_neg hf]
    exact Finset.sum_eq_zero fun ρ _ => by rw [if_neg fun h => hf h.1, mul_zero]

section Lists

variable {C : Type*} [Fintype C] [DecidableEq C] {R : Type*} [AddCommMonoid R]

/-- The finsum over the lists of a function that vanishes on long ones is the sum over words. -/
theorem finsum_eq_wordTotal (n : ℕ) {F : List C → R} (hF : ∀ l, n ≤ l.length → F l = 0) :
    ∑ᶠ l, F l = wordTotal n F := by
  suffices h : ∀ (n : ℕ) (F : List C → R), ∃ S : Finset (List C),
      (∀ l, l ∈ S ↔ l.length < n) ∧ ∑ l ∈ S, F l = wordTotal n F by
    obtain ⟨S, hS, e⟩ := h n F
    rw [← e]
    refine finsum_eq_sum_of_support_subset _ fun l hl => mem_coe.2 ((hS l).2 ?_)
    exact not_le.1 fun hle => hl (hF l hle)
  intro n
  induction n with
  | zero => exact fun F => ⟨∅, by simp, by simp [wordTotal]⟩
  | succ n ih =>
    intro F
    choose S hS using fun c => ih fun l => F (c :: l)
    refine ⟨insert [] (univ.biUnion fun c => (S c).image (List.cons c)), fun l => ?_, ?_⟩
    · rcases l with _ | ⟨c, l⟩
      · simp
      · simp [(hS c).1]
    · rw [sum_insert (by simp), sum_biUnion, wordTotal]
      · refine congrArg (_ + ·) (sum_congr rfl fun c _ => ?_)
        rw [sum_image (fun a _ b _ h => (List.cons_injective h)), (hS c).2]
      · intro c _ d _ hcd
        simp only [Function.onFun, disjoint_left, mem_image]
        rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
        exact hcd (List.cons_eq_cons.1 e).1.symm

end Lists

open Classical in
/-- Summing over chord pairs that follow one another is summing over the good paths. -/
theorem wordTotal_follows {R : Type*} [AddCommGroup R] :
    ∀ (n : ℕ) (s : Finset (Fin (2 * k))) (F : List (Fin (4 * k) × Fin (4 * k)) → R),
      (∀ cs, F cs ≠ 0 → IsGoodPath Z s cs) →
        wordTotal n (fun l : List (ChordPair Z) =>
          if Follows Z s l then F (l.map fun p => p.1.1) else 0) = wordTotal n F
  | 0, _, _, _ => rfl
  | n + 1, s, F, hF => by
    rw [wordTotal, wordTotal]
    simp only [Follows, if_true, List.map_nil, List.map_cons]
    refine congrArg (_ + ·) ?_
    have e : ∀ p : ChordPair Z, wordTotal n (fun l => if p.1.2 = s ∧
          Follows Z (afterChord Z s p.1.1) l then F (p.1.1 :: l.map fun p => p.1.1) else 0) =
        if p.1.2 = s then wordTotal n (fun cs => F (p.1.1 :: cs)) else 0 := by
      intro p
      by_cases hp : p.1.2 = s
      · simp only [hp, true_and, if_true]
        exact wordTotal_follows n (afterChord Z s p.1.1) (fun cs => F (p.1.1 :: cs))
          fun cs h => (hF _ h).2.2.2
      · simp only [hp, false_and, if_false]
        exact wordTotal_eq_zero _ fun _ => rfl
    have hzero : ∀ c : Fin (4 * k) × Fin (4 * k),
        ¬ (c.1 < c.2 ∧ Z.matching c.1 ∈ s ∧ Z.matching c.2 ∉ s) →
          wordTotal n (fun cs => F (c :: cs)) = 0 := fun c h =>
      wordTotal_eq_zero _ fun cs => by_contra fun hne =>
        h ⟨(hF _ hne).1, (hF _ hne).2.1, (hF _ hne).2.2.1⟩
    simp only [e]
    rw [sum_chordPair (fun c u => if u = s then wordTotal n (fun cs => F (c :: cs)) else 0),
      Finset.sum_eq_single s]
    · simp only [if_true]
      exact sum_subset (subset_univ _) fun c _ hc => hzero c fun h => hc (by simp [chords, h.1])
    · intro u _ hu
      simp [hu]
    · simp
    · intro c u h
      split_ifs with hu
      · subst hu
        exact hzero c fun hc => h.elim (fun h => h hc.2.1) hc.2.2
      · rfl

/-- Under monotonicity `CFD(H, J)` is the twist of `CFA(H, J)` by the chord pairs. -/
theorem isTypeDStructure_module (hmono : CountsMonotone H J)
    {M : AInfinityModule (borderedDGA Z)} [Fintype M.Gen] (hM : H.IsTypeAModule J M) :
    H.IsTypeDStructure J ((chordPairs Z).module M) := by
  classical
  obtain ⟨hJ, e, hidem, hop⟩ := hM
  refine ⟨hJ, e, fun a => by simp [TwistData.module, chordPairs, hidem], fun a b => ?_⟩
  simp only [TwistData.module, TwistData.twist_apply, hop, hidem]
  rw [typeDCoefficient]
  set s := H.occupied (e a)
  let mul₂ : MatchedAlgebra Z.reverse →+ MatchedAlgebra Z.reverse :=
    (AddMonoidHom.mulRight (idempotent Z.reverse (H.occupied (e b))ᶜ)).comp
      (AddMonoidHom.mulLeft (idempotent Z.reverse sᶜ))
  let F : List (Fin (4 * k) × Fin (4 * k)) → MatchedAlgebra Z.reverse := fun cs =>
    mul₂ (H.curveCount J (e a) (e b) (cs.map fun c => {c}) •
      (cs.map fun c => chordElement Z.reverse {revChord c}).prod)
  have hgood : ∀ cs, F cs ≠ 0 → IsGoodPath Z s cs := by
    intro cs h
    simp only [F, mul₂, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft,
      AddMonoidHom.coe_mulRight, mul_smul_comm, smul_mul_assoc] at h
    exact (hmono _ _ _ (left_ne_zero_of_smul h)).isGoodPath
      (left_ne_zero_of_mul (right_ne_zero_of_smul h))
  simp only [borderedDGA]
  refine Eq.trans (wordTotal_map mul₂ _ _) (Eq.trans ?_ (Eq.trans (wordTotal_map mul₂
    ((chordPairs Z).bound + 1) fun cs => H.curveCount J (e a) (e b) (cs.map fun c => {c}) •
      (cs.map fun c => chordElement Z.reverse {revChord c}).prod).symm ?_))
  · refine Eq.trans ?_ (wordTotal_follows ((chordPairs Z).bound + 1) s F hgood)
    refine congrArg _ (funext fun l => ?_)
    rw [show H.typeAOperation J (e a) (l.map fun p => idempotent Z p.1.2 * chordElement Z {p.1.1})
      (e b) = _ from typeAOperation_left l (e a) (e b)]
    split_ifs with hl
    · simp only [F, mul₂, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft,
        AddMonoidHom.coe_mulRight, mul_smul_comm, List.map_map, Function.comp_def]
      congr 2
      exact hl.idempotent_mul_prod
    · simp
  · refine congrArg (fun X => idempotent Z.reverse sᶜ * X *
      idempotent Z.reverse (H.occupied (e b))ᶜ) ?_
    refine (finsum_eq_wordTotal _ fun cs hcs => ?_).symm
    by_contra hne
    refine right_ne_zero_of_smul hne ?_
    have hup := (hmono _ _ _ (left_ne_zero_of_smul hne)).fst_lt_snd
    have := prod_chordElement_eq_zero (Z := Z.reverse) (cs := cs.map revChord)
      (fun d hd => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
        exact Fin.rev_lt_rev.2 (hup c hc))
      (by rw [List.length_map]; exact Nat.lt_of_succ_le ((Nat.le_succ _).trans hcs))
    rwa [List.map_map] at this

/-- Two type D structures of the same diagram and structure are homotopy equivalent. -/
theorem isHomotopyEquivalent_of_isTypeDStructure {N N' : TypeDStructure (borderedDGA Z.reverse)}
    (h : H.IsTypeDStructure J N) (h' : H.IsTypeDStructure J N') : N.IsHomotopyEquivalent N' := by
  obtain ⟨-, e, hi, hδ⟩ := h
  obtain ⟨-, e', hi', hδ'⟩ := h'
  exact .of_equiv (e.trans e'.symm) (fun x => by simp [hi, hi']) fun x y => by simp [hδ, hδ']

/-- Equivalent type A modules give equivalent type D structures. -/
theorem isHomotopyEquivalent_typeD_of_typeA {H' : AnalyticBorderedDiagram Z}
    {J' : H'.StructureFamily} (hmono : CountsMonotone H J) (hmono' : CountsMonotone H' J')
    {M M' : AInfinityModule (borderedDGA Z)} (hM : H.IsTypeAModule J M)
    (hM' : H'.IsTypeAModule J' M') (hMM' : M.IsHomotopyEquivalent M')
    {N N' : TypeDStructure (borderedDGA Z.reverse)} (hN : H.IsTypeDStructure J N)
    (hN' : H'.IsTypeDStructure J' N') : N.IsHomotopyEquivalent N' := by
  have := hM.fintype
  have := hM'.fintype
  exact (isHomotopyEquivalent_of_isTypeDStructure hN (isTypeDStructure_module hmono hM)).trans
    (((chordPairs Z).isHomotopyEquivalent_module hMM').trans
      (isHomotopyEquivalent_of_isTypeDStructure (isTypeDStructure_module hmono' hM') hN'))

end BorderedFloer
