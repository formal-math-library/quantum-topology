import Canon.Lemmas.FiniteTypeFoundations.Join.ChordKernel
import Canon.Lemmas.FiniteTypeFoundations.Join.OrderingPerms
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Jacobi.TreeValues
import Canon.Lemmas.Jacobi.Wheeling.StackAlgebra

/-!
# Words of chords from skeleton components to colours

A word of chords, each from a component of the skeleton to a colour, is the product of its chords
in the stacking algebra, and the chord kernel of a diagram is such a word.

## Main definitions and results

* `FiniteTypeFoundations.chordWord`: the diagram of a word.
* `FiniteTypeFoundations.of_chordWord`: its class is the product of the chords.
* `FiniteTypeFoundations.of_chordKernel`: the chord kernel as a product.
* `FiniteTypeFoundations.iso_permLegs_chordWord_const`: equal chords can be reordered.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.TangleDiagram

variable {S Y : Type} [DecidableEq S] [DecidableEq Y] {n : ℕ}

/-- The diagram of the chords `f i`, each from a component to a colour, met on every component in
the order of `i`. -/
def chordWord (f : Fin n → S × Y) : TangleDiagram (S ⊕ Y) where
  V := Empty
  L := Fin n ⊕ Fin n
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm (Fin n) (Fin n))
      pair_pair := by
        rintro (⟨v, _⟩ | l | l)
        · exact v.elim
        · rfl
        · rfl
      pair_ne := by
        rintro (⟨v, _⟩ | l | l)
        · exact v.elim
        · exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)
        · exact fun h => Sum.inl_ne_inr (Sum.inr_injective h) }
  legs := Sum.elim (fun s => ((List.finRange n).filter fun i => (f i).1 = s).map Sum.inl)
    fun y => ((List.finRange n).filter fun i => (f i).2 = y).map Sum.inr
  legs_nodup := by
    rintro (s | y)
    · exact ((List.nodup_finRange n).filter _).map Sum.inl_injective
    · exact ((List.nodup_finRange n).filter _).map Sum.inr_injective
  legs_disjoint := by
    rintro (s | y) (t | z) h x hx hx' <;>
      simp only [Sum.elim_inl, Sum.elim_inr, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq] at hx hx' <;>
      obtain ⟨i, hi, rfl⟩ := hx <;> obtain ⟨j, hj, e⟩ := hx' <;> simp at e
    · subst e
      exact h (congrArg Sum.inl (hi.symm.trans hj))
    · subst e
      exact h (congrArg Sum.inr (hi.symm.trans hj))
  legs_cover := by
    rintro (i | i)
    · exact ⟨Sum.inl (f i).1, by simp⟩
    · exact ⟨Sum.inr (f i).2, by simp⟩
  linked_leg v := v.elim

theorem site_chordWord_inl (f : Fin n → S × Y) (i : Fin n) :
    (chordWord f).site (Sum.inl i) = Sum.inl (f i).1 :=
  TangleDiagram.site_eq_of_mem _ (List.mem_map.mpr ⟨i, by simp, rfl⟩)

theorem site_chordWord_inr (f : Fin n → S × Y) (i : Fin n) :
    (chordWord f).site (Sum.inr i) = Sum.inr (f i).2 :=
  TangleDiagram.site_eq_of_mem _ (List.mem_map.mpr ⟨i, by simp, rfl⟩)

/-- The chord from the colour `p.2` to the component `p.1`. -/
abbrev chordTo (p : S × Y) : TangleDiagram (S ⊕ Y) :=
  SmallDiagram.strandChord (Sum.inr p.2) (Sum.inl p.1)

/-- The legs of a word after its first chord. -/
def chordWordLegs (n : ℕ) : Fin 2 ⊕ (Fin n ⊕ Fin n) ≃ Fin (n + 1) ⊕ Fin (n + 1) where
  toFun := Sum.elim ![Sum.inr 0, Sum.inl 0] (Sum.map Fin.succ Fin.succ)
  invFun := Sum.elim
    (Fin.cases (Sum.inl 1) fun i => Sum.inr (Sum.inl i))
    (Fin.cases (Sum.inl 0) fun i => Sum.inr (Sum.inr i))
  left_inv := by
    rintro (i | i | i)
    · fin_cases i <;> rfl
    · exact Fin.cases_succ i
    · exact Fin.cases_succ i
  right_inv := by
    rintro (i | i) <;> induction i using Fin.cases <;> rfl

theorem iso_chordWord_succ (κ : S ⊕ Y → SiteKind) (f : Fin (n + 1) → S × Y) :
    TangleDiagram.Iso κ ((chordTo (f 0)).stack (chordWord (f ∘ Fin.succ))) (chordWord f) := by
  refine Iso.of_pair (D := (chordTo (f 0)).stack (chordWord (f ∘ Fin.succ))) (E := chordWord f)
    (Equiv.equivOfIsEmpty (Empty ⊕ Empty) Empty) (chordWordLegs n) ?_ fun t => ?_
  · rintro (⟨v | v, -⟩ | i | i | i)
    · exact v.elim
    · exact v.elim
    · change Fin 2 at i
      fin_cases i <;> rfl
    · rfl
    · rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    rcases t with s | y
    · change ((List.finRange (n + 1)).filter fun i => (f i).1 = s).map Sum.inl =
        ((((if (Sum.inl s : S ⊕ Y) = Sum.inr (f 0).2 then [(0 : Fin 2)] else []) ++
          if (Sum.inl s : S ⊕ Y) = Sum.inl (f 0).1 then [1] else []).map Sum.inl) ++
          (((List.finRange n).filter fun i => (f i.succ).1 = s).map Sum.inl).map
            Sum.inr).map (chordWordLegs n)
      rw [List.finRange_succ, List.filter_cons, if_neg Sum.inl_ne_inr, List.nil_append,
        List.filter_map]
      by_cases h : (f 0).1 = s
      · simp [h, chordWordLegs, List.map_map, Function.comp_def]
      · simp [h, Ne.symm h, chordWordLegs, List.map_map, Function.comp_def]
    · change ((List.finRange (n + 1)).filter fun i => (f i).2 = y).map Sum.inr =
        ((((if (Sum.inr y : S ⊕ Y) = Sum.inr (f 0).2 then [(0 : Fin 2)] else []) ++
          if (Sum.inr y : S ⊕ Y) = Sum.inl (f 0).1 then [1] else []).map Sum.inl) ++
          (((List.finRange n).filter fun i => (f i.succ).2 = y).map Sum.inr).map
            Sum.inr).map (chordWordLegs n)
      rw [List.finRange_succ, List.filter_cons, if_neg Sum.inr_ne_inl, List.append_nil,
        List.filter_map]
      by_cases h : (f 0).2 = y
      · simp [h, chordWordLegs, List.map_map, Function.comp_def]
      · simp [h, Ne.symm h, chordWordLegs, List.map_map, Function.comp_def]

section algebra

variable (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
  [Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The class of a chord. -/
abbrev chordClass (p : S × Y) : TangleSpace k κ :=
  TangleSpace.of k κ (chordTo p)

/-- **A word of chords is the product of its chords.** -/
theorem of_chordWord (f : Fin n → S × Y) :
    TangleSpace.of k κ (chordWord f) = (List.ofFn (chordClass k κ ∘ f)).prod := by
  induction n with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, TangleSpace.stack_one_def]
    refine (TangleSpace.of_iso (Iso.of_pair (D := TangleDiagram.empty (S ⊕ Y))
      (E := chordWord f) (Equiv.refl Empty) (Equiv.equivOfIsEmpty Empty (Fin 0 ⊕ Fin 0))
      ?_ fun t => SiteKind.SameLegs.of_eq _ ?_))
    · rintro (⟨v, -⟩ | l)
      · exact v.elim
      · exact Empty.elim l
    · rcases t with s | y <;> rfl
  | succ n ih =>
    rw [← TangleSpace.of_iso (iso_chordWord_succ κ f).symm, ← TangleSpace.of_mul_of, ih,
      List.ofFn_succ, List.prod_cons]
    rfl

variable [Fintype S] (D : TangleDiagram Y) {c : S → List Y} (hc : IsCutting c)

omit [DecidableEq Y] [Fintype S] in
theorem filter_site_flatMap_legs (J : TangleDiagram S) {l : List S} (hl : l.Nodup) (s : S) :
    ((l.flatMap J.legs).filter fun x => J.site x = s) = if s ∈ l then J.legs s else [] := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.filter_append, ih hl]
    by_cases hts : t = s
    · subst hts
      rw [if_neg ht, List.append_nil, if_pos List.mem_cons_self, List.filter_eq_self]
      exact fun x hx => decide_eq_true (J.site_eq_of_mem hx)
    · have : (J.legs t).filter (fun x => J.site x = s) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by simp [J.site_eq_of_mem hx, hts]
      rw [this, List.nil_append]
      simp [List.mem_cons, Ne.symm hts]

/-- **The chord kernel is the product of its chords**, component after component. -/
theorem of_chordKernel (hκ : ∀ y, κ (Sum.inr y) = SiteKind.asterisk) :
    TangleSpace.of k κ (chordKernel D hc) =
      ((Finset.univ : Finset S).toList.map fun s =>
        ((c s).map fun y => chordClass k κ (s, y) ^ D.numLegs y).prod).prod := by
  let J := D.join c hc
  let ℓ : List D.L := (Finset.univ : Finset S).toList.flatMap J.legs
  have hnd : ℓ.Nodup := List.nodup_flatMap.mpr
    ⟨fun s _ => J.legs_nodup s, (Finset.nodup_toList _).imp fun h => J.legs_disjoint _ _ h⟩
  have hall : ∀ x, x ∈ ℓ := fun x =>
    List.mem_flatMap.mpr ⟨J.site x, Finset.mem_toList.mpr (Finset.mem_univ _), J.mem_legs_site x⟩
  let e := hnd.getEquivOfForallMemList ℓ hall
  let w : D.L → S × Y := fun x => (J.site x, D.site x)
  have hprod : (ℓ.map (chordClass k κ ∘ w)).prod =
      ((Finset.univ : Finset S).toList.map fun s =>
        ((c s).map fun y => chordClass k κ (s, y) ^ D.numLegs y).prod).prod := by
    change (List.map (chordClass k κ ∘ w) ((Finset.univ : Finset S).toList.flatMap
      (fun s => (c s).flatMap D.legs))).prod = _
    rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun s hs => ?_)
    change (((c s).flatMap D.legs).map (chordClass k κ ∘ w)).prod = _
    rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
    refine (List.prod_eq_pow_card _ (chordClass k κ (s, y)) fun z hz => ?_).trans
      (by rw [List.length_map]; rfl)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    refine congrArg (chordClass k κ) (Prod.ext ?_ (D.site_eq_of_mem hx))
    exact J.site_eq_of_mem (List.mem_flatMap.mpr ⟨y, hy, hx⟩)
  refine Eq.trans ?_ ((congrArg (fun l => (List.map (chordClass k κ ∘ w) l).prod)
    (List.ofFn_getElem (xs := ℓ))).trans hprod)
  rw [List.map_ofFn]
  refine (TangleSpace.of_iso ?_).trans (of_chordWord k κ (w ∘ e))
  refine Iso.of_pair (D := chordWord (w ∘ e)) (E := chordKernel D hc) (Equiv.refl Empty)
    (Equiv.sumCongr e e) ?_ fun t => ?_
  · rintro (⟨v, -⟩ | i | i)
    · exact v.elim
    · rfl
    · rfl
  · rcases t with s | y
    · refine SiteKind.SameLegs.of_eq _ ?_
      change (J.legs s).map Sum.inl =
        ((((List.finRange ℓ.length).filter fun i => J.site (e i) = s).map Sum.inl)).map
          (Equiv.sumCongr e e)
      have hfilt : ((List.finRange ℓ.length).filter fun i => J.site (e i) = s).map e =
          J.legs s := by
        refine (List.filter_map (p := fun x : J.L => decide (J.site x = s)) (f := e)
          (l := List.finRange ℓ.length)).symm.trans ?_
        refine (congrArg (List.filter fun x : J.L => decide (J.site x = s))
          (List.map_getElem_finRange ℓ)).trans ?_
        exact (filter_site_flatMap_legs J (Finset.nodup_toList _) s).trans
          (if_pos (Finset.mem_toList.mpr (Finset.mem_univ s)))
      rw [List.map_map, show (Equiv.sumCongr e e) ∘ Sum.inl = Sum.inl ∘ e from rfl,
        ← List.map_map]
      exact congrArg (List.map Sum.inl) hfilt.symm
    · rw [hκ]
      refine (List.perm_ext_iff_of_nodup ((chordKernel D hc).legs_nodup _)
        (((chordWord (w ∘ e)).legs_nodup _).map (Equiv.injective _))).mpr ?_
      rintro (x | x)
      · refine iff_of_false (fun h => ?_) fun h => ?_
        · obtain ⟨z, -, hz⟩ := List.mem_map.mp h
          exact Sum.inr_ne_inl hz
        · obtain ⟨z, hz, he⟩ := List.mem_map.mp h
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
          exact Sum.inr_ne_inl he
      · change Sum.inr x ∈ (D.legs y).map Sum.inr ↔ Sum.inr x ∈
          (((List.finRange ℓ.length).filter fun i => D.site (e i) = y).map Sum.inr).map
            (Equiv.sumCongr e e)
        simp only [List.mem_map_of_injective Sum.inr_injective, List.map_map, List.mem_map,
          List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Function.comp_apply,
          Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]
        exact ⟨fun h => ⟨e.symm x, by simpa using D.site_eq_of_mem h, by simp⟩,
          by rintro ⟨i, rfl, rfl⟩; exact D.mem_legs_site _⟩

end algebra

/-- Equal chords from one component can be met in any order. -/
theorem iso_permLegs_chordWord_const (κ : S ⊕ Y → SiteKind)
    (hκ : ∀ y, κ (Sum.inr y) = SiteKind.asterisk) (p : S × Y)
    {π : Equiv.Perm (Fin n ⊕ Fin n)}
    (hπ : ∀ x, (chordWord fun _ : Fin n => p).site (π x) = (chordWord fun _ : Fin n => p).site x) :
    TangleDiagram.Iso κ (chordWord fun _ : Fin n => p)
      ((chordWord fun _ : Fin n => p).permLegs π) := by
  have hleft : ∀ i, ∃ j, π (Sum.inl i) = Sum.inl j := fun i => by
    have h : (chordWord fun _ : Fin n => p).site (π (Sum.inl i)) = Sum.inl p.1 :=
      (hπ (Sum.inl i)).trans (site_chordWord_inl (fun _ : Fin n => p) i)
    rcases hx : π (Sum.inl i) with j | j
    · exact ⟨j, rfl⟩
    · rw [hx] at h
      exact absurd ((site_chordWord_inr (fun _ : Fin n => p) j).symm.trans h) Sum.inr_ne_inl
  choose σ hσ using hleft
  have hinj : Function.Injective σ := fun a b e =>
    Sum.inl_injective (π.injective (by rw [hσ, hσ, e]))
  let σe : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
  refine Iso.of_pair (D := chordWord fun _ : Fin n => p)
    (E := (chordWord fun _ : Fin n => p).permLegs π) (Equiv.refl Empty) (Equiv.sumCongr σe σe) ?_
    fun t => ?_
  · rintro (⟨v, -⟩ | i | i)
    · exact v.elim
    · rfl
    · rfl
  · rcases t with s | y
    · refine SiteKind.SameLegs.of_eq _ ?_
      change (((List.finRange n).filter fun _ => p.1 = s).map Sum.inl).map π =
        (((List.finRange n).filter fun _ => p.1 = s).map Sum.inl).map (Equiv.sumCongr σe σe)
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun i _ => hσ i
    · rw [hκ]
      refine (List.perm_ext_iff_of_nodup (((chordWord _).legs_nodup _).map π.injective)
        (((chordWord _).legs_nodup _).map (Equiv.injective _))).mpr fun x => ?_
      have key : ∀ g : Equiv.Perm (Fin n ⊕ Fin n), (∀ z, (chordWord fun _ : Fin n => p).site (g z)
          = (chordWord fun _ : Fin n => p).site z) →
          (x ∈ ((chordWord fun _ : Fin n => p).legs (Sum.inr y)).map g ↔
            (chordWord fun _ : Fin n => p).site x = Sum.inr y) := by
        intro g hg
        constructor
        · intro h
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
          rw [hg]
          exact TangleDiagram.site_eq_of_mem _ hz
        · intro h
          refine List.mem_map.mpr ⟨g.symm x, ?_, g.apply_symm_apply x⟩
          have h' := hg (g.symm x)
          rw [g.apply_symm_apply, h] at h'
          exact h'.symm ▸ (chordWord fun _ : Fin n => p).mem_legs_site (g.symm x)
      refine (key π hπ).trans (key (Equiv.sumCongr σe σe) ?_).symm
      rintro (i | i)
      · exact (site_chordWord_inl (fun _ : Fin n => p) _).trans
          (site_chordWord_inl (fun _ : Fin n => p) i).symm
      · exact (site_chordWord_inr (fun _ : Fin n => p) _).trans
          (site_chordWord_inr (fun _ : Fin n => p) i).symm

end FiniteTypeFoundations

end
