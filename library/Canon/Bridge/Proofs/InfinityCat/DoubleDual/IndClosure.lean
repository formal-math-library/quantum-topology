import Canon.Bridge.Proofs.InfinityCat.DoubleDual.Evaluation
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.UniversalArrowCompact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulTransport
import Canon.InfinityCat.FilteredExtension
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The Ind-completion inside the double dual

In a quasicategory with small filtered colimits the closure under these of the compact values of
a fully faithful functor is an Ind-completion of its source.  For the evaluation of a small
quasicategory `C` into `Fun(Fun(C, S), S)` this gives a model of `Ind(C)` on which a functor
`C ⟶ C'` acts by restriction, preserving small filtered colimits.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.11.

## Main definitions

* `InfinityCat.filteredClosure S`: the closure of a set of objects under small filtered colimits.

## Main results

* `InfinityCat.isIndCompletion_lift_filteredClosure`: the recognition.
* `InfinityCat.isCardinalCompact_toDoubleDual`: evaluations are compact.
* `InfinityCat.isIndCompletion_lift_doubleDual`: the model of the Ind-completion.
* `InfinityCat.preservesFilteredColimits_restrict_filteredClosure`: restriction to closures.
* `InfinityCat.preservesFilteredColimits_pre`: restriction of functors preserves filtered colimits.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open scoped Cardinal
open MonoidalClosed (pre)

universe w u

noncomputable section

namespace InfinityCat

/-- The closure of a set of objects under colimits of small filtered diagrams. -/
def filteredClosure {X : SSet.{u}} (S : Set (X _⦋0⦌)) : Set (X _⦋0⦌) :=
  {x | ∀ P : X _⦋0⦌ → Prop, (∀ s ∈ S, P s) →
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
      SSet.IsCardinalFiltered.{w} ℵ₀ K → SSet.IsColimitCocone c →
        (∀ k : K _⦋0⦌, P (p.app _ k)) → P (coconeApex c)) → P x}

variable {X Y : SSet.{u}} {S : Set (X _⦋0⦌)}

/-- The closure contains the set. -/
theorem subset_filteredClosure : S ⊆ filteredClosure.{w} S := fun _ hx _ hP _ ↦ hP _ hx

/-- The closure contains the colimits of its small filtered diagrams. -/
theorem coconeApex_mem_filteredClosure {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n))
    {p : K ⟶ X} {c : (coconeSpace p) _⦋0⦌} (hKf : SSet.IsCardinalFiltered.{w} ℵ₀ K)
    (hc : SSet.IsColimitCocone c) (hp : ∀ k, p.app _ k ∈ filteredClosure.{w} S) :
    coconeApex c ∈ filteredClosure.{w} S :=
  fun P hP hcl ↦ hcl K hK p c hKf hc fun k ↦ hp k P hP hcl

/-- A functor that preserves filtered colimits carries closures into closures. -/
theorem app_mem_filteredClosure {F : X ⟶ Y} (hF : PreservesFilteredColimits.{w} F)
    {T : Set (Y _⦋0⦌)} (hST : ∀ s ∈ S, F.app _ s ∈ filteredClosure.{w} T) {x : X _⦋0⦌}
    (hx : x ∈ filteredClosure.{w} S) : F.app _ x ∈ filteredClosure.{w} T := by
  refine hx (fun z ↦ F.app _ z ∈ filteredClosure.{w} T) hST fun K hK p c hKf hc hp ↦ ?_
  obtain ⟨c', hc', -, hcol⟩ := hF K hK p c hKf hc
  exact hc' ▸ coconeApex_mem_filteredClosure hK hKf hcol hp

/-- The closure contains the objects equivalent to its objects. -/
theorem mem_filteredClosure_of_vertexIso [Quasicategory X] {x y : X _⦋0⦌} (h : X.VertexIso x y)
    (hx : x ∈ filteredClosure.{w} S) : y ∈ filteredClosure.{w} S :=
  of_vertexIso_of_closed (P := (· ∈ filteredClosure.{w} S))
    (fun _ hK _ _ hKf hc hp ↦ coconeApex_mem_filteredClosure hK hKf hc hp) h hx

/-- The closure of the compact values of a fully faithful functor is an Ind-completion. -/
theorem isIndCompletion_lift_filteredClosure {C : SSet.{u}} [Quasicategory C] [Quasicategory X]
    (hX : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X),
      SSet.IsCardinalFiltered.{w} ℵ₀ K → ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c)
    {f : C ⟶ X} (hf : IsFullyFaithful f)
    (hcpt : ∀ a, SSet.IsCardinalCompact.{w} ℵ₀ (f.app _ a))
    (i : C ⟶ (fullSubcomplex X (filteredClosure.{w} (Set.range (f.app (op ⦋0⦌)))) : SSet.{u}))
    (hi : i ≫ (fullSubcomplex X _).ι = f) :
    IsIndCompletion.{w} i := by
  let P := filteredClosure.{w} (Set.range (f.app (op ⦋0⦌)))
  have hP := isFullInclusion_infinityCat_fullSubcomplex (X := X) P
  have := quasicategory_fullSubcomplex P
  have hapex : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n))
      (p : K ⟶ (fullSubcomplex X P : SSet.{u}))
      (d : (coconeSpace (p ≫ (fullSubcomplex X P).ι)) _⦋0⦌),
      SSet.IsCardinalFiltered.{w} ℵ₀ K → SSet.IsColimitCocone d → coconeApex d ∈ P :=
    fun K hK p d hKf hd ↦ coconeApex_mem_filteredClosure hK hKf hd fun k ↦
      (vertex_mem_fullSubcomplex_iff _).1 (p.app _ k).2
  refine ⟨inferInstance, inferInstance, fun K hK p hKf ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_,
    fun Q hQ hcl x ↦ ?_⟩
  · obtain ⟨d, hd⟩ := hX K hK (p ≫ (fullSubcomplex X P).ι) hKf
    obtain ⟨c, -, -, hc⟩ := hP.exists_isColimitCocone p hd
      (x := ⟨coconeApex d, (vertex_mem_fullSubcomplex_iff _).2 (hapex K hK p d hKf hd)⟩) rfl
    exact ⟨c, hc⟩
  · exact isFullyFaithful_iff.1 (isFullyFaithful_of_fullInclusion hP (hi.symm ▸ hf)) a b
  · intro K hK p c hKf hc
    obtain ⟨d, hd⟩ := hX K hK (p ≫ (fullSubcomplex X P).ι) hKf
    have hval : SSet.IsCardinalCompact.{w} ℵ₀ (i.app _ a).1 := by
      have h : (i.app _ a).1 = f.app _ a := congrArg (fun g : C ⟶ X ↦ g.app _ a) hi
      exact h ▸ hcpt a
    exact hP.isWeakEquivalence_fst_comma (const_comp _ _) (coconeHomotopy_coconeSpaceMap _ c).symm _
      (hval K hK (p ≫ _) ((coconeSpaceMap _ p).app _ c) hKf ((mapsToColimit_iff _ c).1
        (mapsToColimit_fullSubcomplex_ι hd (hapex K hK p d hKf hd) hc)))
  · suffices h : ∀ z ∈ P, z ∈ P ∧ ∀ hz, Q ⟨z, hz⟩ from
      (h x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)).2 x.2
    intro z hz
    refine hz (fun z ↦ z ∈ P ∧ ∀ hz, Q ⟨z, hz⟩) ?_ ?_
    · rintro _ ⟨a, rfl⟩
      refine ⟨subset_filteredClosure ⟨a, rfl⟩, fun hz ↦ ?_⟩
      have h : (⟨f.app _ a, hz⟩ : (fullSubcomplex X P : SSet.{u}) _⦋0⦌) = i.app _ a :=
        Subtype.ext (congrArg (fun g : C ⟶ X ↦ g.app _ a) hi).symm
      exact h ▸ hQ a
    · intro K hK p c hKf hc hp
      refine ⟨coconeApex_mem_filteredClosure hK hKf hc fun k ↦ (hp k).1, fun hm ↦ ?_⟩
      obtain ⟨q, rfl⟩ : ∃ q : K ⟶ (fullSubcomplex X P : SSet.{u}),
          q ≫ (fullSubcomplex X P).ι = p :=
        ⟨Subcomplex.lift p (range_le_fullSubcomplex p fun k ↦ (hp k).1), Subcomplex.lift_ι _ _⟩
      obtain ⟨c', -, hx, hc'⟩ := hP.exists_isColimitCocone q hc (x := ⟨coconeApex c, hm⟩) rfl
      exact hx ▸ hcl K hK q c' hKf hc' fun k ↦ (hp k).2 _

/-- A functor that preserves filtered colimits preserves them between full subcategories, when
the source one is a closure under them. -/
theorem preservesFilteredColimits_restrict_filteredClosure [Quasicategory X] [Quasicategory Y]
    (hX : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X),
      SSet.IsCardinalFiltered.{w} ℵ₀ K → ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c)
    {F : X ⟶ Y} (hF : PreservesFilteredColimits.{w} F) {T : Set (Y _⦋0⦌)}
    (F' : (fullSubcomplex X (filteredClosure.{w} S) : SSet.{u}) ⟶
      (fullSubcomplex Y T : SSet.{u}))
    (hF' : F' ≫ (fullSubcomplex Y T).ι = (fullSubcomplex X _).ι ≫ F) :
    PreservesFilteredColimits.{w} F' := by
  intro K hK p c hKf hc
  obtain ⟨d, hd⟩ := hX K hK (p ≫ (fullSubcomplex _ _).ι) hKf
  have hdP := coconeApex_mem_filteredClosure hK hKf hd fun k ↦
    (vertex_mem_fullSubcomplex_iff _).1 (p.app _ k).2
  have h := (mapsToColimit_iff _ c).1 (mapsToColimit_fullSubcomplex_ι hd hdP hc)
  have h' := (mapsToColimit_iff_isColimitCocone _ _).1 (hF K hK _ _ hKf h)
  rw [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap, Category.assoc, ← hF'] at h'
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hF'] at h'
  have := quasicategory_fullSubcomplex T
  exact (mapsToColimit_iff_isColimitCocone F' c).2
    (isColimitCocone_of_comp_fullSubcomplex_ι _ _ (by rw [Category.assoc]; exact h'))

/-- Restriction along any map preserves the small filtered colimits of functors into a
quasicategory that has them. -/
theorem preservesFilteredColimits_pre {A B E : SSet.{u}} [Quasicategory E] (k : A ⟶ B)
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    PreservesFilteredColimits.{w} ((pre k).app E) := by
  intro K hK p c _ hc
  refine (mapsToColimit_iff_isColimitCocone _ c).2 (isColimitCocone_of_evalAt
    (by rw [← Category.assoc, ι₁_coconeCylinder, SSet.const_comp]) fun a ↦ ?_)
  have he : ((pre k).app E ≫ SSet.evalAt E a) = SSet.evalAt E (k.app _ a) :=
    SSet.pre_app_comp_evalAt k E a
  have h := (isColimitCocone_of_sset hc).evalAt (fun b ↦ by
    obtain ⟨d, y, hd⟩ := hE K hK (ι₀ ≫ coconeCylinder c ≫ SSet.evalAt E b)
    exact ⟨d, y, hd⟩) (k.app _ a)
  rw [Category.assoc, he]
  exact (congrArg (fun g : (ihom B).obj E ⟶ E ↦ g.app _ (coconeApex c)) he) ▸ h

section Spaces

variable {E : SSet.{u}} {pt : E _⦋0⦌} (C : SSet.{u}) [Quasicategory C] [∀ n, Small.{w} (C.obj n)]

/-- The evaluations are compact in the double dual. -/
theorem isCardinalCompact_toDoubleDual (hE : IsSpacesLike.{w} E pt) (c : C _⦋0⦌) :
    SSet.IsCardinalCompact.{w} ℵ₀ ((toDoubleDual C E).app _ c) := by
  have := hE.quasicategory
  obtain ⟨h, -, ψ, -, -, hψ⟩ := exists_corepresenting hE c
  refine isCardinalCompact_of_isUniversalArrow hψ hE.compact ?_
  intro K hK p a _ ha
  exact (mapsToColimit_iff_isColimitCocone _ a).2 ((isColimitCocone_of_sset ha).evalAt
    (fun b ↦ by
      obtain ⟨d, y, hd⟩ := hE.hasColimits K hK (ι₀ ≫ coconeCylinder a ≫ SSet.evalAt E b)
      exact ⟨d, y, hd⟩) h)

/-- The closure of the evaluations in the double dual is an Ind-completion. -/
theorem isIndCompletion_lift_doubleDual (hE : IsSpacesLike.{w} E pt)
    (i : C ⟶ (fullSubcomplex _ (filteredClosure.{w} (Set.range
      ((toDoubleDual C E).app (op ⦋0⦌)))) : SSet.{u}))
    (hi : i ≫ (fullSubcomplex _ _).ι = toDoubleDual C E) :
    IsIndCompletion.{w} i := by
  have := hE.quasicategory
  exact isIndCompletion_lift_filteredClosure
    (fun _ hK p _ ↦ hasSmallColimits_of_hasColimitsOfShape
      (fun K hK' ↦ hasColimitsOfShape_functors (hE.hasColimits K hK')) _ hK p)
    (isFullyFaithful_toDoubleDual hE) (isCardinalCompact_toDoubleDual C hE) i hi

end Spaces

end InfinityCat
