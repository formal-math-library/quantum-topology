/-
Composition of the operations on complexes bounded above.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.AboveRelist

/-!
# Composition of operations

The operation of a composite functor on complexes bounded above is the operation of the outer
functor applied to the results of the operations of the inner ones, when the slots are listed
lexicographically.

## Main results

* `BarNatan.summandId_boundedAboveOperation`: the entries of the identity of an operation.
* `BarNatan.nonempty_boundedAboveOperation_sigma`: composition of operations.
-/

open CategoryTheory Limits

namespace BarNatan

universe v v' v'' u u' u''

section Identity

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ a, Category.{v} (C a)] [∀ a, Preadditive (C a)]
variable {E : Type u'} [Category.{v'} E] [Preadditive E] {c : ComplexShape ℤ}

/-- A summand of an operation is determined by the summands that it chooses. -/
theorem complexSummand_above_ext {F : (∀ a, C a) ⥤ E} {hF : IsSlotAdditive F} {hc : StepsByOne c}
    {Ω : ∀ a, HomologicalComplex (Mat_ (C a)) c} {hΩ : ∀ a, boundedAbove (Ω a)}
    {u v : ComplexSummand (boundedAboveOperation F hF hc Ω hΩ)} (h : u.2.1 = v.2.1) : u = v := by
  obtain ⟨⟨r, hr⟩, z⟩ := u
  obtain ⟨⟨s, hs⟩, w⟩ := v
  obtain rfl : r = s := z.2.symm.trans ((congrArg
    (fun p : ∀ a, ComplexSummand (Ω a) => ∑ a, ((p a).1 : ℤ)) h).trans w.2)
  obtain rfl : z = w := Subtype.ext h
  rfl

/-- The entries of the identity of an operation are the values of the functor at the entries of
the identities. -/
theorem summandId_boundedAboveOperation {F : (∀ a, C a) ⥤ E} (hF : IsSlotAdditive F)
    (hc : StepsByOne c) {Ω : ∀ a, HomologicalComplex (Mat_ (C a)) c}
    (hΩ : ∀ a, boundedAbove (Ω a))
    (u v : ComplexSummand (boundedAboveOperation F hF hc Ω hΩ)) :
    summandId (boundedAboveOperation F hF hc Ω hΩ) u v =
      F.map ((fun a => summandId (Ω a) (u.2.1 a) (v.2.1 a) :
          ∀ a, ((Ω a).X (u.2.1 a).1).X (u.2.1 a).2 ⟶ ((Ω a).X (v.2.1 a).1).X (v.2.1 a).2) :
        (fun a => ((Ω a).X (u.2.1 a).1).X (u.2.1 a).2) ⟶
          (fun a => ((Ω a).X (v.2.1 a).1).X (v.2.1 a).2)) := by
  classical
  by_cases h : u = v
  · subst h
    refine (dif_pos rfl).trans ((F.map_id _).symm.trans (congrArg F.map (funext fun a => ?_)))
    rw [summandId, dif_pos rfl]
    rfl
  · obtain ⟨a, ha⟩ : ∃ a, u.2.1 a ≠ v.2.1 a := by
      by_contra hc'
      push Not at hc'
      exact h (complexSummand_above_ext (funext hc'))
    exact (dif_neg h).trans (hF.map_eq_zero _ a (dif_neg ha)).symm

end Identity

section Sigma

variable {κ : Type} [Fintype κ] [LinearOrder κ]
variable {J : κ → Type} [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]
variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ a, Category.{v} (C a)] [∀ a, Preadditive (C a)]
variable {D : κ → Type u'} [∀ i, Category.{v'} (D i)] [∀ i, Preadditive (D i)]
variable {E : Type u''} [Category.{v''} E] [Preadditive E] {c : ComplexShape ℤ}
variable (e : (Σ i, J i) ≃ ι) (Ω : ∀ a, HomologicalComplex (Mat_ (C a)) c)

/-- The choices of one summand in each slot, grouped by the outer slot, with a given total
degree. -/
abbrev GroupedIndex (r : ℤ) : Type :=
  {w : ∀ i j, ComplexSummand (Ω (e ⟨i, j⟩)) // ∑ i, ∑ j, ((w i j).1 : ℤ) = r}

/-- The entry between grouped choices: for each outer slot the signed entry of the inner
functor. -/
noncomputable def groupedEntry (F : ∀ i, (∀ j, C (e ⟨i, j⟩)) ⥤ D i) (G : (∀ i, D i) ⥤ E)
    (w w' : ∀ i j, ComplexSummand (Ω (e ⟨i, j⟩))) :
    G.obj (fun i => (F i).obj fun j => ((Ω (e ⟨i, j⟩)).X (w i j).1).X (w i j).2) ⟶
      G.obj (fun i => (F i).obj fun j => ((Ω (e ⟨i, j⟩)).X (w' i j).1).X (w' i j).2) :=
  ∑ i, operationSign (fun l => ∑ j, ((w l j).1 : ℤ)) i •
    G.map (Function.update (fun l => (F l).map ((fun j => summandId _ (w l j) (w' l j) :
        ∀ j, ((Ω (e ⟨l, j⟩)).X (w l j).1).X (w l j).2 ⟶ ((Ω (e ⟨l, j⟩)).X (w' l j).1).X (w' l j).2) :
        (fun j => ((Ω (e ⟨l, j⟩)).X (w l j).1).X (w l j).2) ⟶
          (fun j => ((Ω (e ⟨l, j⟩)).X (w' l j).1).X (w' l j).2))) i
      (aboveEntry (F i) (fun j => Ω (e ⟨i, j⟩)) (w i) (w' i)) :
      (fun l => (F l).obj fun j => ((Ω (e ⟨l, j⟩)).X (w l j).1).X (w l j).2) ⟶
        (fun l => (F l).obj fun j => ((Ω (e ⟨l, j⟩)).X (w' l j).1).X (w' l j).2))

/-- The entry of an operation, with the differential put into the family of identities. -/
theorem aboveEntry_eq_sum_update {F : (∀ a, C a) ⥤ E} (x y : ∀ a, ComplexSummand (Ω a)) :
    aboveEntry F Ω x y = ∑ i, operationSign (fun l => ((x l).1 : ℤ)) i •
      F.map (Function.update (fun l => summandId (Ω l) (x l) (y l)) i
        (summandD (Ω i) (x i) (y i)) :
        (fun l => ((Ω l).X (x l).1).X (x l).2) ⟶ (fun l => ((Ω l).X (y l).1).X (y l).2)) := by
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (congrArg F.map (funext fun l => ?_))
  by_cases h : l = i
  · subst h
    rw [Function.update_self]
    exact if_pos rfl
  · rw [Function.update_of_ne h]
    exact if_neg h

variable {e Ω} {F : ∀ i, (∀ j, C (e ⟨i, j⟩)) ⥤ D i} {G : (∀ i, D i) ⥤ E}
  (he₁ : ∀ (i i' : κ) (j : J i) (j' : J i'), i < i' → e ⟨i, j⟩ < e ⟨i', j'⟩)
  (he₂ : ∀ (i : κ) (j j' : J i), j < j' → e ⟨i, j⟩ < e ⟨i, j'⟩)

include he₁ he₂ in
/-- The entries of a composite functor are the grouped entries. -/
theorem aboveEntry_sigmaComp (hG : IsSlotAdditive G) (x y : ∀ a, ComplexSummand (Ω a)) :
    aboveEntry (sigmaComp e F G) Ω x y =
      groupedEntry e Ω F G (fun i j => x (e ⟨i, j⟩)) (fun i j => y (e ⟨i, j⟩)) := by
  rw [aboveEntry_eq_sum_update]
  refine (sum_sigmaComp_map_update e he₁ he₂ hG (fun a => summandD (Ω a) (x a) (y a))
    (fun a => summandId (Ω a) (x a) (y a)) (fun a => ((x a).1 : ℤ))).trans ?_
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (congrArg G.map ?_)
  exact congrArg (Function.update _ i)
    (aboveEntry_eq_sum_update (fun j => Ω (e ⟨i, j⟩)) (F := F i) (fun j => x (e ⟨i, j⟩))
      (fun j => y (e ⟨i, j⟩))).symm

include he₁ he₂ in
/-- **Composition of operations**: the operation of the composite of `G` with the `F i` is the
operation of `G` on the operations of the `F i`. -/
theorem nonempty_boundedAboveOperation_sigma (hF : ∀ i, IsSlotAdditive (F i))
    (hG : IsSlotAdditive G) (hc : StepsByOne c) (hΩ : ∀ a, boundedAbove (Ω a)) :
    Nonempty (boundedAboveOperation (sigmaComp e F G) (isSlotAdditive_sigmaComp e hF hG) hc Ω hΩ ≅
      boundedAboveOperation G hG hc
        (fun i => boundedAboveOperation (F i) (hF i) hc (fun j => Ω (e ⟨i, j⟩)) fun _ => hΩ _)
        fun _ => boundedAbove_boundedAboveOperation _ _ _ _ _) := by
  classical
  let K := fun i =>
    boundedAboveOperation (F i) (hF i) hc (fun j => Ω (e ⟨i, j⟩)) fun j => hΩ _
  let ρ : ∀ r, AboveIndex Ω r → GroupedIndex e Ω r := fun r x =>
    ⟨fun i j => x.1 (e ⟨i, j⟩),
      (Fintype.sum_sigma (fun z : Σ i, J i => ((x.1 (e z)).1 : ℤ))).symm.trans
        ((Equiv.sum_comp e fun a => ((x.1 a).1 : ℤ)).trans x.2)⟩
  let σ : ∀ r, AboveIndex K r → GroupedIndex e Ω r := fun r z =>
    ⟨fun i j => (z.1 i).2.1 j,
      (Finset.sum_congr rfl fun i _ => (z.1 i).2.2).trans z.2⟩
  have hρ : ∀ r, Function.Bijective (ρ r) := fun r => by
    refine ⟨fun x y h => Subtype.ext (funext fun a => ?_), fun t => ?_⟩
    · obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective a
      exact congrFun (congrFun (congrArg Subtype.val h) i) j
    · let w := Equiv.piCongrLeft (fun a => ComplexSummand (Ω a)) e fun z => t.1 z.1 z.2
      have hw : ∀ i j, w (e ⟨i, j⟩) = t.1 i j := fun i j =>
        Equiv.piCongrLeft_apply_apply (fun a => ComplexSummand (Ω a)) e _ ⟨i, j⟩
      refine ⟨⟨w, ?_⟩, Subtype.ext (funext fun i => funext (hw i))⟩
      rw [← Equiv.sum_comp e, Fintype.sum_sigma]
      simp only [hw]
      exact t.2
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence (T := fun r => GroupedIndex e Ω r)
    (O := fun r t => G.obj fun i => (F i).obj fun j =>
      ((Ω (e ⟨i, j⟩)).X (t.1 i j).1).X (t.1 i j).2)
    ρ σ (fun r => (hρ r).1)
    (fun r z w h => Subtype.ext (funext fun i =>
      complexSummand_above_ext (congrFun (congrArg Subtype.val h) i)))
    (fun r x => Iso.refl _) (fun r z => Iso.refl _) (fun r t ht => ?_) (fun r t ht => ?_)
    (fun r s t t' => groupedEntry e Ω F G t.1 t'.1) (fun r s hrs x y => ?_)
    (fun r s hrs z w => ?_)⟩
  · obtain ⟨x, hx⟩ := (hρ r).2 t
    exact absurd hx (ht x)
  · by_cases h : ∃ i, IsZero ((K i).X (∑ j, ((t.1 i j).1 : ℤ)))
    · obtain ⟨i, hi⟩ := h
      have h0 := Mat_.isZero_summand hi ⟨t.1 i, rfl⟩
      refine (IsZero.iff_id_eq_zero _).2 ((G.map_id _).symm.trans (hG.map_eq_zero _ i ?_))
      exact (IsZero.iff_id_eq_zero _).1 h0
    · push Not at h
      exact absurd rfl (ht ⟨fun i => ⟨⟨_, h i⟩, ⟨t.1 i, rfl⟩⟩, t.2⟩)
  · exact (Category.comp_id _).trans
      ((boundedAboveOperation_d_eq _ hc hΩ x y).trans
        ((aboveEntry_sigmaComp he₁ he₂ hG x.1 y.1).trans (Category.id_comp _).symm))
  · refine (Category.comp_id _).trans
      ((boundedAboveOperation_d_eq hG hc _ z w).trans (Eq.trans ?_ (Category.id_comp _).symm))
    rw [aboveEntry_eq_sum_update]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg₂ (· • ·) ?_ (congrArg G.map ?_)
    · exact congrArg (fun d => operationSign d i) (funext fun l => (z.1 l).2.2.symm)
    · exact congrArg₂ (fun δ d => Function.update δ i d)
        (funext fun l => summandId_boundedAboveOperation (hF l) hc _ (z.1 l) (w.1 l))
        (boundedAboveOperation_d_eq (hF i) hc _ (z.1 i).2 (w.1 i).2)

end Sigma

end BarNatan
