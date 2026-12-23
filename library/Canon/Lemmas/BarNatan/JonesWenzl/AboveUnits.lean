/-
Operations with one slot or none on complexes bounded above.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.AboveRelist
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand

/-!
# Operations with at most one slot

An operation with a single slot applies a functor to every summand, and an operation without
slots is a complex with one summand in degree `0`.

## Main results

* `BarNatan.nonempty_boundedAboveOperation_unique`
* `BarNatan.nonempty_boundedAboveOperation_isEmpty`
-/

open CategoryTheory Limits

namespace BarNatan

universe v u u'

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {E : Type u'} [Category.{v} E] [Preadditive E] {c : ComplexShape ℤ}

/-- **An operation with one slot** applies the functor of that slot to every summand. -/
theorem nonempty_boundedAboveOperation_unique [Unique ι] {A : Type u} [Category.{v} A]
    [Preadditive A] {H : (∀ _ : ι, A) ⥤ E} (hH : IsSlotAdditive H)
    [(Functor.pi' (fun _ : ι => 𝟭 A) ⋙ H).Additive] (hc : StepsByOne c)
    (K : HomologicalComplex (Mat_ A) c) (hK : boundedAbove K) :
    Nonempty (boundedAboveOperation H hH hc (fun _ => K) (fun _ => hK) ≅
      haveI : (Functor.pi' (fun _ : ι => 𝟭 A) ⋙ H).mapMat_.Additive := additive_mapMat _
      ((Functor.pi' (fun _ : ι => 𝟭 A) ⋙ H).mapMat_.mapHomologicalComplex c).obj K) := by
  classical
  let Φ := Functor.pi' (fun _ : ι => 𝟭 A) ⋙ H
  have hΦ : ∀ {X : ι → A}, X = fun _ => X default := fun {X} =>
    funext fun i => congrArg X (Subsingleton.elim i default)
  let ρ : ∀ r, AboveIndex (fun _ : ι => K) r → {t : Σ p, (K.X p).ι // t.1 = r} := fun r x =>
    ⟨⟨(x.1 default).1, (x.1 default).2⟩, (Fintype.sum_unique _).symm.trans x.2⟩
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => {t : Σ p, (K.X p).ι // t.1 = r})
    (O := fun r t => Φ.obj ((K.X t.1.1).X t.1.2)) ρ (fun r w => ⟨⟨r, w⟩, rfl⟩)
    (fun r x y h => ?_) (fun r v w h => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)
    (fun r x => eqToIso (congrArg H.obj hΦ)) (fun r w => Iso.refl _) (fun r t ht => ?_)
    (fun r t ht => ?_) (fun r s t t' => Φ.map (K.d t.1.1 t'.1.1 t.1.2 t'.1.2))
    (fun r s hrs x y => ?_) (fun r s hrs v w => ?_)⟩
  · refine Subtype.ext (funext fun i => ?_)
    obtain rfl := Subsingleton.elim i default
    obtain ⟨h1, h2⟩ := Sigma.mk.inj (congrArg Subtype.val h)
    exact Sigma.ext (Subtype.ext h1) h2
  · obtain ⟨⟨p, w⟩, rfl⟩ := t
    by_cases hp : IsZero (K.X p)
    · exact Φ.map_isZero (Mat_.isZero_summand hp w)
    exact absurd rfl (ht ⟨fun _ => ⟨⟨p, hp⟩, w⟩, Fintype.sum_unique _⟩)
  · obtain ⟨⟨p, w⟩, rfl⟩ := t
    exact absurd rfl (ht w)
  · obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain ⟨x₀, rfl⟩ : ∃ x₀, x = fun _ => x₀ :=
      ⟨x default, funext fun i => congrArg x (Subsingleton.elim i default)⟩
    obtain ⟨y₀, rfl⟩ : ∃ y₀, y = fun _ => y₀ :=
      ⟨y default, funext fun i => congrArg y (Subsingleton.elim i default)⟩
    refine (Category.comp_id _).trans
      (((boundedAboveOperation_d_eq hH hc (fun _ => hK) ⟨_, hx⟩ ⟨_, hy⟩).trans ?_).trans
        (Category.id_comp _).symm)
    rw [aboveEntry, Fintype.sum_unique]
    refine (congrArg₂ (· • ·) ?_ (congrArg H.map (funext fun i => ?_))).trans (one_smul _ _)
    · rw [operationSign, Finset.filter_false_of_mem fun l _ => by
        rw [Subsingleton.elim l default]
        exact lt_irrefl _]
      rfl
    · obtain rfl := Subsingleton.elim i default
      exact if_pos rfl
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **An operation without slots** is the complex of the value of the functor in degree `0`. -/
theorem nonempty_boundedAboveOperation_isEmpty [IsEmpty ι] {C : ι → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] {H : (∀ i, C i) ⥤ E}
    (hH : IsSlotAdditive H) (hc : StepsByOne c) (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c)
    (hΩ : ∀ i, boundedAbove (Ω i)) :
    Nonempty (boundedAboveOperation H hH hc Ω hΩ ≅
      oneSummand c 0 (H.obj fun i => isEmptyElim i)) := by
  classical
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => PLift (r = 0)) (O := fun _ _ => H.obj fun i => isEmptyElim i)
    (fun r x => ⟨x.2.symm.trans (Finset.sum_of_isEmpty _)⟩) (fun r w => w)
    (fun r x y _ => Subtype.ext (funext fun i => isEmptyElim i)) (fun r => Function.injective_id)
    (fun r x => eqToIso (congrArg H.obj (funext fun i => isEmptyElim i)))
    (fun r w => Iso.refl _) (fun r t ht => ?_) (fun r t ht => ?_) (fun _ _ _ _ => 0)
    (fun r s hrs x y => ?_) (fun r s hrs v w => ?_)⟩
  · exact absurd (Subsingleton.elim _ t)
      (ht ⟨fun i => isEmptyElim i, (Finset.sum_of_isEmpty _).trans t.down.symm⟩)
  · exact absurd rfl (ht t)
  · exact (congrArg (· ≫ _) ((boundedAboveOperation_d_eq hH hc hΩ x y).trans
      (Finset.sum_of_isEmpty _))).trans (zero_comp.trans comp_zero.symm)
  · refine (Category.comp_id _).trans (Eq.trans ?_ comp_zero.symm)
    rfl

end BarNatan
