import Canon.Bridge.Proofs.StableHomotopy.SpanEquivalence
import Canon.Lemmas.CategoryTheory.PositivitySpanClasses
import Canon.Lemmas.StableHomotopy.Roofs
import Canon.Lemmas.StableHomotopy.SignLoopFunctor

/-!
# Spans whose squares commute up to a natural homotopy

A comparison of two spans over `Ω^σ` whose square at the bulk commutes and whose square at the
positive object commutes up to a homotopy factors through the span on the spectrum of paths. If
the comparison is componentwise a weak equivalence, natural along two maps of spans, and so is the
homotopy, then restriction along one map is bijective when restriction along the other is.

## Main definitions

* `PositivitySpan.SoftMap`: a comparison with a homotopy in the second square.

## Main statements

* `PositivitySpan.SoftMap.bijective_restrict`: the transport of bijectivity.
-/

noncomputable section

open CategoryTheory
open scoped unitInterval

namespace PositivitySpan

/-- A comparison of spans whose square at the positive object commutes up to a homotopy, an
equivariant map from the boundary into the twist of the spectrum of paths. -/
structure SoftMap (A B : PositivitySpan GSpectrum.signLoopFunctor) where
  /-- The component at the bulk. -/
  bulk : A.bulk ⟶ B.bulk
  /-- The component at the boundary. -/
  boundary : A.boundary ⟶ B.boundary
  /-- The component at the positive object. -/
  positive : A.positive ⟶ B.positive
  /-- The homotopy. -/
  homotopy : A.boundary ⟶ GSpectrum.signLoopFunctor.obj B.positive.pathSpectrum
  incl_comm : A.incl ≫ bulk = boundary ≫ B.incl
  homotopy_zero : homotopy ≫ GSpectrum.signLoopFunctor.map (B.positive.pathEval 0) =
    A.proj ≫ GSpectrum.signLoopFunctor.map positive
  homotopy_one : homotopy ≫ GSpectrum.signLoopFunctor.map (B.positive.pathEval 1) =
    boundary ≫ B.proj

namespace SoftMap

variable {A B A' B' : PositivitySpan GSpectrum.signLoopFunctor} (f : SoftMap A B)
  (f' : SoftMap A' B')

/-- The components are weak equivalences. -/
structure IsWeakEquivalence : Prop where
  bulk : GSpectrum.borelWeakEquivalences ℤˣ f.bulk
  boundary : GSpectrum.borelWeakEquivalences ℤˣ f.boundary
  positive : SequentialSpectrum.weakEquivalences f.positive

/-- The span at the start of the homotopy. -/
abbrev startSpan : PositivitySpan GSpectrum.signLoopFunctor :=
  { A with positive := B.positive, proj := A.proj ≫ GSpectrum.signLoopFunctor.map f.positive }

/-- The span with the homotopy as its leg. -/
abbrev pathSpan : PositivitySpan GSpectrum.signLoopFunctor :=
  { A with positive := B.positive.pathSpectrum, proj := f.homotopy }

/-- The span to the start of the homotopy. -/
def toStart : A ⟶ f.startSpan where
  bulk := 𝟙 _
  boundary := 𝟙 _
  positive := f.positive
  incl_comm := (Category.comp_id _).trans (Category.id_comp _).symm
  proj_comm := (Category.id_comp _).symm

/-- The evaluation at the start. -/
def evalStart : f.pathSpan ⟶ f.startSpan where
  bulk := 𝟙 _
  boundary := 𝟙 _
  positive := B.positive.pathEval 0
  incl_comm := (Category.comp_id _).trans (Category.id_comp _).symm
  proj_comm := f.homotopy_zero.trans (Category.id_comp _).symm

/-- The evaluation at the end, followed by the comparison. -/
def evalEnd : f.pathSpan ⟶ B where
  bulk := f.bulk
  boundary := f.boundary
  positive := B.positive.pathEval 1
  incl_comm := f.incl_comm
  proj_comm := f.homotopy_one

/-- The isomorphism in the homotopy category of spans. -/
def iso (hf : f.IsWeakEquivalence) : spanEquivalences.Q.obj A ≅ spanEquivalences.Q.obj B :=
  Localization.Construction.wIso f.toStart
      ⟨MorphismProperty.id_mem _ _, MorphismProperty.id_mem _ _, hf.positive⟩ ≪≫
    (Localization.Construction.wIso f.evalStart
      ⟨MorphismProperty.id_mem _ _, MorphismProperty.id_mem _ _,
        SequentialSpectrum.weakEquivalences_pathEval _ 0⟩).symm ≪≫
    Localization.Construction.wIso f.evalEnd
      ⟨hf.bulk, hf.boundary, SequentialSpectrum.weakEquivalences_pathEval _ 1⟩

variable {f f'} (r : A ⟶ A') (s : B ⟶ B')
  (hb : r.bulk ≫ f'.bulk = f.bulk ≫ s.bulk)
  (hd : r.boundary ≫ f'.boundary = f.boundary ≫ s.boundary)
  (hp : r.positive ≫ f'.positive = f.positive ≫ s.positive)
  (hh : r.boundary ≫ f'.homotopy =
    f.homotopy ≫ GSpectrum.signLoopFunctor.map (SequentialSpectrum.pathMap s.positive))

/-- The map of the spans at the starts. -/
def startMap : f.startSpan ⟶ f'.startSpan where
  bulk := r.bulk
  boundary := r.boundary
  positive := s.positive
  incl_comm := r.incl_comm
  proj_comm := by
    rw [Category.assoc, ← Functor.map_comp, ← hp, Functor.map_comp, ← Category.assoc,
      r.proj_comm,
      Category.assoc]

/-- The map of the spans with the homotopies as legs. -/
def pathSpanMap : f.pathSpan ⟶ f'.pathSpan where
  bulk := r.bulk
  boundary := r.boundary
  positive := SequentialSpectrum.pathMap s.positive
  incl_comm := r.incl_comm
  proj_comm := hh.symm

include hb hd hp hh in
/-- The isomorphisms commute with the two maps of spans. -/
theorem iso_naturality (hf : f.IsWeakEquivalence) (hf' : f'.IsWeakEquivalence) :
    (f.iso hf).hom ≫ spanEquivalences.Q.map s =
      spanEquivalences.Q.map r ≫ (f'.iso hf').hom := by
  let u := startMap r s hp
  let v := pathSpanMap r s hh
  have h₁ : spanEquivalences.Q.map r ≫ spanEquivalences.Q.map f'.toStart =
      spanEquivalences.Q.map f.toStart ≫ spanEquivalences.Q.map u := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg spanEquivalences.Q.map (PositivitySpan.Hom.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) hp)
  have h₂ : spanEquivalences.Q.map v ≫ spanEquivalences.Q.map f'.evalStart =
      spanEquivalences.Q.map f.evalStart ≫ spanEquivalences.Q.map u := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg spanEquivalences.Q.map (PositivitySpan.Hom.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) rfl)
  have h₃ : spanEquivalences.Q.map v ≫ spanEquivalences.Q.map f'.evalEnd =
      spanEquivalences.Q.map f.evalEnd ≫ spanEquivalences.Q.map s := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg spanEquivalences.Q.map (PositivitySpan.Hom.ext hb hd rfl)
  let i := Localization.Construction.wIso f.evalStart (W := spanEquivalences)
    ⟨MorphismProperty.id_mem _ _, MorphismProperty.id_mem _ _,
      SequentialSpectrum.weakEquivalences_pathEval _ 0⟩
  let i' := Localization.Construction.wIso f'.evalStart (W := spanEquivalences)
    ⟨MorphismProperty.id_mem _ _, MorphismProperty.id_mem _ _,
      SequentialSpectrum.weakEquivalences_pathEval _ 0⟩
  have h₄ : i.inv ≫ spanEquivalences.Q.map v = spanEquivalences.Q.map u ≫ i'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h₂
  show (spanEquivalences.Q.map f.toStart ≫ i.inv ≫ spanEquivalences.Q.map f.evalEnd) ≫
      spanEquivalences.Q.map s =
    spanEquivalences.Q.map r ≫
      spanEquivalences.Q.map f'.toStart ≫ i'.inv ≫ spanEquivalences.Q.map f'.evalEnd
  rw [Category.assoc, Category.assoc, ← h₃, ← Category.assoc (spanEquivalences.Q.map r), h₁,
    Category.assoc, ← Category.assoc i.inv, h₄, Category.assoc]

include hb hd hp hh in
/-- Restriction along the first map is bijective when restriction along the second is. -/
theorem bijective_restrict {Z Z' : PositivitySpan GSpectrum.signLoopFunctor}
    (c : spanEquivalences.Q.obj Z ≅ spanEquivalences.Q.obj Z') (hf : f.IsWeakEquivalence)
    (hf' : f'.IsWeakEquivalence)
    (hs : Function.Bijective (restrict s : Classes (GSpectrum.borelWeakEquivalences ℤˣ)
      SequentialSpectrum.weakEquivalences B' Z' → _)) :
    Function.Bijective (restrict r : Classes (GSpectrum.borelWeakEquivalences ℤˣ)
      SequentialSpectrum.weakEquivalences A' Z → _) :=
  bijective_restrict_congr r s (f'.iso hf') (f.iso hf) c (iso_naturality r s hb hd hp hh hf hf') hs

end SoftMap

end PositivitySpan
