import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Canon.AlgebraicTopology.Quasicategory.PresheafCategory
import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.CategoryTheory.Presentable.DGCategory.Compact
import Canon.AlgebraicTopology.SimplicialCategory.HomotopyCategory
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.CategoryTheory.Localization.Hammock
import Canon.AlgebraicTopology.SimplicialSet.TwistedArrow
import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityFoundations.Yoneda.ClassifiedFibration
import Mathlib.AlgebraicTopology.SimplicialNerve
/-!
# Spectrum objects, idempotent completion, localisation and local objects

Notions of a simplicial set `X` that are used for stable and for presentable ∞-categories: spectrum
objects, compactly generated presentable ∞-categories, the idempotent completion, localisations of
the nerve of a category, strongly saturated classes of arrows, and local objects.
-/

universe w v u
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section
namespace SSet

/-- The vertex `A` of the simplicial set of maps from `ℤ × ℤ` to `C` is a spectrum object: its
values off the diagonal are zero objects, and for every `i` the square on `(i, i)`, `(i, i + 1)`,
`(i + 1, i)` and `(i + 1, i + 1)` is a pull-back square. -/
def IsSpectrumObject (C : SSet.{u}) (A : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C) _⦋0⦌) :
    Prop :=
  (∀ i j : ℤ, i ≠ j → IsZeroVertex C ((homOfVertex A).app _ (nerveEquiv.symm ⟨(i, j)⟩))) ∧
    ∀ i : ℤ, IsPullbackSquareOf C
      ((homOfVertex A).app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
      ((homOfVertex A).app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1)))

/-- The map of simplicial sets that an edge of `kanComplexNerve` from `X` to `Y` stands for. -/
def kanComplexNerve.edgeMapOfEdge {X Y : kanComplexNerve.{u} _⦋0⦌} (e : Edge X Y) :
    (X.obj ⟨⟨0⟩⟩).obj ⟶ (Y.obj ⟨⟨0⟩⟩).obj :=
  eqToHom (congrArg (fun x : kanComplexNerve.{u} _⦋0⦌ => (x.obj ⟨⟨0⟩⟩).obj) e.src_eq).symm ≫
    kanComplexNerve.edgeMap e.edge ≫
      eqToHom (congrArg (fun x : kanComplexNerve.{u} _⦋0⦌ => (x.obj ⟨⟨0⟩⟩).obj) e.tgt_eq)

/-- The edge of `X` that is a vertex of the mapping space from `x` to `y`. -/
def homSpace.edge {X : SSet.{u}} {x y : X _⦋0⦌} (v : (homSpace X x y) _⦋0⦌) : X _⦋1⦌ :=
  yonedaEquiv (homOfVertex ((pullback.fst _ _ : homSpace X x y ⟶ (ihom Δ[1]).obj X).app _ v))

/-- A Yoneda embedding of an ∞-category `C`: a map `yo : C ⟶ P(C)` into the presheaves of spaces
on `C` whose adjoint `Cᵒᵖ × C ⟶ S`, `(a, b) ↦ yo(b)(a)`, is the mapping space functor of `C`.

The mapping spaces of `C`, with their functoriality in both variables, are the fibres of the left
fibration of twisted arrows `Tw(C) ⟶ Cᵒᵖ × C`: an object over `(a, b)` is an arrow `a ⟶ b`.  A
functor to `S` classifies a left fibration, whose fibre over an object is the value there.  The
condition is that the adjoint of `yo` classifies the twisted arrows of `C`, by an equivalence over
`Cᵒᵖ × C`.  It fixes `yo` up to natural equivalence.

The spaces of `S` are `u`-small, and `C` may have more objects than that; an ∞-category whose
mapping spaces are not `u`-small up to equivalence has no Yoneda embedding in this sense.

The condition is that of `InfinityFoundations.IsYonedaEmbedding`, written out because the file of
that definition stands on this one; the tests of this file show that the two agree.

See more: lurie-ha p.804 ; lurie-htt p.333 ; entries p.1899 -/
structure YonedaEmbedding (C : SSet.{u + 1}) where
  /-- `C` is an ∞-category. -/
  quasicategory : C.Quasicategory
  /-- The map `C ⟶ P(C)`. -/
  yo : C ⟶ presheaves.{u} C
  /-- The twisted arrows of `C` are equivalent, over `Cᵒᵖ × C`, to the left fibration that the
  adjoint of `yo` classifies. -/
  classifies : ∃ χ : edgewiseSubdivision.obj C ⟶ InfinityFoundations.classifiedFibration
      (C.op ◁ yo ≫ (ihom.ev C.op).app kanComplexNerve.{u}),
    InfinityCat.IsEquivalenceOver (twistedDiagonal C)
      (InfinityFoundations.classifiedFibration.proj _) χ

/-- The quasi-category `X` has all `w`-small colimits and mapping spaces that are `w`-small up to
weak equivalence, and every vertex is the apex of a colimit cocone on a `w`-small filtered diagram
with values in one `w`-small set of compact vertices. -/
def IsCompactlyGeneratedPresentable (X : SSet.{u}) : Prop :=
  X.Quasicategory ∧ IsCocomplete.{w} X ∧
    (∀ a b : X _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace X a b), IsWeakEquivalence f) ∧
    ∃ S : Set (X _⦋0⦌), Small.{w} S ∧ (∀ s ∈ S, IsCompactObject.{w} s) ∧ ∀ x : X _⦋0⦌,
      ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
        IsCardinalFiltered.{w} Cardinal.aleph0 K ∧ (∀ k, p.app _ k ∈ S) ∧ IsColimitCocone c ∧
          coconeApex c = x

/-- An idempotent completion of `C`: a map `incl` to an idempotent complete quasi-category. It is a
weak categorical equivalence onto the full simplicial subset of the vertices that are isomorphic, in
the homotopy category, to one in its image, and every vertex is a retract, in the homotopy category,
of one in its image. -/
structure IdempotentCompletion (C : SSet.{u}) where
  /-- The idempotent complete quasi-category. -/
  carrier : SSet.{u}
  quasicategory : carrier.Quasicategory
  isIdempotentComplete : IsIdempotentComplete carrier
  /-- The map of `C` to it. -/
  incl : C ⟶ carrier
  fullyFaithful : ∃ i' : C ⟶ fullSubcomplex carrier (fun d => ∃ c,
    Nonempty (hoObj (incl.app _ c) ≅ hoObj d)), i' ≫ Subcomplex.ι _ = incl ∧
      IsWeakCategoricalEquivalence i'
  retract (d : carrier _⦋0⦌) : ∃ (c : C _⦋0⦌) (s : hoObj d ⟶ hoObj (incl.app _ c))
    (r : hoObj (incl.app _ c) ⟶ hoObj d), s ≫ r = 𝟙 _

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

/-- The map `loc` is a localisation of the nerve of `C` at the arrows in `W`: it inverts them, and
for every quasi-category `E` composition with it is, on the homotopy categories of maps to `E`,
fully faithful with the maps that invert these arrows as its essential image. -/
def IsInfinityLocalization {D : SSet.{max u v}} (loc : nerve C ⟶ D) : Prop :=
  IsLocalizationAt (fun e : (nerve C) _⦋1⦌ => W (e.map' 0 1)) loc

/-- A fibrant model of the localisation of `C` at `W`: a simplicial category whose simplicial sets
of morphisms are Kan complexes, with a Dwyer–Kan equivalence to it from the hammock localisation. -/
structure DwyerKanLocalization (C : Type u) [Category.{u} C] (W : MorphismProperty C)
    [W.ContainsIdentities] where
  /-- The objects of the simplicial category. -/
  L : Type u
  [category : Category.{u} L]
  [simplicial : SimplicialCategory L]
  fibrant (x y : L) : KanComplex (x ⟶[SSet.{u}] y)
  /-- The functor from the hammock localisation. -/
  fromHammock : EnrichedFunctor SSet.{u} W.HammockLocalization L
  isDwyerKanEquivalence : fromHammock.IsDwyerKanEquivalence

attribute [instance] DwyerKanLocalization.category DwyerKanLocalization.simplicial

/-- The class `S` of edges of `X` is strongly saturated: it is closed under push-outs along any
edge, under `w`-small colimits in the arrows of `X` and under retracts, it contains the
equivalences, and if two edges of a triangle are in `S`, so is the third. -/
def IsStronglySaturated (X : SSet.{u}) (S : X _⦋1⦌ → Prop) : Prop :=
  (∀ ⦃x'' x y'' y : X _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄ ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄
    ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄ (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
      IsPushoutSquare τ₁ τ₂ → S g''.edge → S g.edge) ∧
  (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ (ihom Δ[1]).obj X)
    (c : (coconeSpace p) _⦋0⦌), (∀ k, S (yonedaEquiv (homOfVertex (p.app _ k)))) →
      IsColimitCocone c → S (yonedaEquiv (homOfVertex (coconeApex c)))) ∧
  (∀ σ : X _⦋2⦌, (S (X.δ 2 σ) → S (X.δ 0 σ) → S (X.δ 1 σ)) ∧
    (S (X.δ 2 σ) → S (X.δ 1 σ) → S (X.δ 0 σ)) ∧ (S (X.δ 0 σ) → S (X.δ 1 σ) → S (X.δ 2 σ))) ∧
  (∀ e : X _⦋1⦌, IsEquivalenceEdge e → S e) ∧
  ∀ (f g : ((ihom Δ[1]).obj X) _⦋0⦌) (s : hoObj f ⟶ hoObj g) (r : hoObj g ⟶ hoObj f),
    s ≫ r = 𝟙 _ → S (yonedaEquiv (homOfVertex g)) → S (yonedaEquiv (homOfVertex f))

/-- The edges that lie in every strongly saturated class that contains `S`. -/
def stronglySaturatedClosure (X : SSet.{u}) (S : X _⦋1⦌ → Prop) : X _⦋1⦌ → Prop :=
  fun e => ∀ T, IsStronglySaturated.{w} X T → (∀ e', S e' → T e') → T e

/-- The simplicial set of triangles in `X` whose edge from the vertex `0` to the vertex `1` is `s`
and whose vertex `2` is `z`. -/
def localFillerSpace (X : SSet.{u}) (s : X _⦋1⦌) (z : X _⦋0⦌) : SSet.{u} :=
  pullback (lift ((pre (stdSimplex.δ 2)).app X) (evalAt X (stdSimplex.obj₀Equiv.symm 2)))
    (lift (const (X := Δ[0]) (diagramVertex (yonedaEquiv.symm s))) (const z))

/-- The vertex `z` is local for the class `S` of edges: for every edge `s` in `S` the map that takes
a triangle on `s` with last vertex `z` to its edge from the source of `s` to `z` is a weak
equivalence onto the mapping space. -/
def IsLocalVertex (X : SSet.{u}) (S : X _⦋1⦌ → Prop) (z : X _⦋0⦌) : Prop :=
  ∀ s, S s → ∃ g : localFillerSpace X s z ⟶ homSpace X (X.δ 1 s) z,
    g ≫ (pullback.fst _ _ : homSpace X (X.δ 1 s) z ⟶ (ihom Δ[1]).obj X) =
      pullback.fst _ _ ≫ (pre (stdSimplex.δ 1)).app X ∧ IsWeakEquivalence g

/-- The full simplicial subset of `X` on the vertices that are local for `S`. -/
def localVertices (X : SSet.{u}) (S : X _⦋1⦌ → Prop) : X.Subcomplex :=
  fullSubcomplex X (IsLocalVertex X S)

/-- The map `f` of quasi-categories has a right adjoint, in the 2-category of quasi-categories, with
an isomorphism as counit. -/
def IsBousfieldLocalization {A B : QCat.{u}} (f : A ⟶ B) : Prop :=
  ∃ (g : B ⟶ A) (adj : Bicategory.Adjunction f g), IsIso adj.counit

/-- A lift of the Yoneda embedding `Y` of `A` to presheaves of spectra: an exact map `yo` whose
values are left exact presheaves and whose composite with `Ω^∞` is isomorphic to `Y` in the homotopy
category. -/
structure StableYonedaEmbedding {A : SSet.{u + 1}} (Y : YonedaEmbedding.{u} A) where
  /-- The map to the presheaves of spectra. -/
  yo : A ⟶ (ihom A.op).obj infinityCategoryOfSpectra.{u}
  exact : IsLeftExact yo ∧ IsRightExact yo
  landsInExact (a : A _⦋0⦌) : IsLeftExact (homOfVertex (yo.app _ a))
  omegaInfty : Nonempty (hoObj (diagramVertex
    (yo ≫ (ihom A.op).map (stabilizationEval infinityCategoryOfPointedSpaces.{u} 0 ≫
      pointedObjectCategory.forget _))) ≅ hoObj (diagramVertex Y.yo))

/-- For every integer `n` the presheaf of spaces `Ω^{∞-n} X` is isomorphic, in the homotopy
category, to the presheaf that `Y` assigns to some vertex of `C`. -/
def IsStablyRepresentable {C : SSet.{u + 1}} (Y : YonedaEmbedding.{u} C)
    (X : ((ihom C.op).obj infinityCategoryOfSpectra.{u}) _⦋0⦌) : Prop :=
  ∀ n : ℤ, ∃ a : C _⦋0⦌, Nonempty (hoObj (((ihom C.op).map
    (stabilizationEval infinityCategoryOfPointedSpaces.{u} n ≫
      pointedObjectCategory.forget _)).app _ X) ≅ hoObj (Y.yo.app _ a))

end SSet
end
