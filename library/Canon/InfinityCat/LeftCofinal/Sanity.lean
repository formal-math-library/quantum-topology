import Canon.InfinityCat.Cofinal.Sanity
import Canon.InfinityCat.LeftCofinal
import Canon.Lemmas.FoundationalLemmas.Cofinal.Basic
import Canon.Lemmas.FoundationalLemmas.Cofinal.ContractibleCommas
import Canon.Lemmas.FoundationalLemmas.Cofinal.LeftFibrations
import Canon.Lemmas.FoundationalLemmas.Cofinal.OppositeCommas
import Canon.Lemmas.FoundationalLemmas.Cofinal.WeakEquivalence
import Canon.Lemmas.InfinityCat.CofinalStdSimplex

/-!
# Tests for left cofinal and right cofinal maps

* `isLeftCofinal_iff_isCofinal`, `isLeftCofinal_iff`: the left cofinal maps are the cofinal
  maps, those along which the sections of every right fibration restrict by a homotopy
  equivalence.
* `isLeftCofinal_stdSimplex_map_iff`, `isRightCofinal_stdSimplex_map_iff`: a map of standard
  simplices is left cofinal exactly when it sends the last vertex to the last vertex, and right
  cofinal exactly when it sends the first vertex to the first vertex.  So the inclusion of the
  vertex `1` of `Δ[1]` is left cofinal and not right cofinal, the inclusion of the vertex `0` is
  right cofinal and not left cofinal, and the inclusion of the middle vertex of `Δ[2]` is
  neither.
* `isLeftCofinal_of_isIso`, `isRightCofinal_of_isIso`: isomorphisms are left and right cofinal.
* `isRightCofinal_opFunctor_map_iff`: the opposite of a map is right cofinal exactly when the
  map is left cofinal.
* `isLeftCofinal_const_top`, `exists_le_of_isLeftCofinal`: the inclusion of a greatest element
  of a preorder is left cofinal, and a left cofinal map to the nerve of a preorder is cofinal
  in the sense of order theory.
* `isLeftCofinal_nerveMap_of_leftAdjoint`, `final_of_isLeftCofinal_nerveMap`: the nerve of a
  functor with a left adjoint is left cofinal, and a functor whose nerve is left cofinal is
  final.
* `isLeftCofinal_iff_kanComplex`: the two simplicial sets of maps over the base that the
  restriction map relates are Kan complexes.
* `isLeftCofinal_comp_iff`, `isRightCofinal_comp`: composition and cancellation.
* `isRightCofinal_iff_leftFibrations`: right cofinality by restriction of the sections of left
  fibrations.
* `isLeftCofinal_iff_isRightCofinal`: over a Kan complex left and right agree.
* `isLeftCofinal_nerveMap_of_contractible`, `isRightCofinal_nerveMap_of_contractible`: the
  criterion of contractible comma categories for nerves of functors.
* `isWeakEquivalence_of_isLeftCofinal`, `not_isLeftCofinal_nerve_singleObj`: a left cofinal map
  is a weak homotopy equivalence, so the map from the nerve of a nontrivial group to the point is
  not left cofinal, although the functor under it is final.
* `exists_section_of_isLeftCofinal`: a right fibration through which a left cofinal map
  factors has a section.
-/

namespace InfinityCat

namespace LeftCofinalSanity

universe v u

open CategoryTheory SSet Simplicial Opposite

variable {S T X : SSet.{u}}

/-- The left cofinal maps are the cofinal maps. -/
theorem isLeftCofinal_iff_isCofinal (f : S ⟶ T) : IsLeftCofinal f ↔ IsCofinal f :=
  Iff.rfl

/-- A map `f : S ⟶ T` is left cofinal exactly when, for every right fibration `q : X ⟶ T`,
the restriction map `Map_T(T, X) ⟶ Map_T(S, X)` has a homotopy inverse. -/
theorem isLeftCofinal_iff (f : S ⟶ T) :
    IsLeftCofinal f ↔ ∀ (X : SSet.{u}) (q : X ⟶ T), IsRightFibration q →
      ∃ g : mapOver f q ⟶ mapOver (𝟙 T) q,
        Nonempty (Homotopy (mapOver.restrict f q ≫ g) (𝟙 _)) ∧
          Nonempty (Homotopy (g ≫ mapOver.restrict f q) (𝟙 _)) :=
  Iff.rfl

/-- A map of standard simplices is left cofinal exactly when it sends the last vertex to the
last vertex. -/
theorem isLeftCofinal_stdSimplex_map_iff {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    IsLeftCofinal (SSet.stdSimplex.map θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) ↔
      θ.toOrderHom (Fin.last m) = Fin.last n :=
  isCofinal_stdSimplex_map_iff θ

/-- A map of standard simplices is right cofinal exactly when it sends the first vertex to the
first vertex. -/
theorem isRightCofinal_stdSimplex_map_iff {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    IsRightCofinal (SSet.stdSimplex.map θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) ↔ θ.toOrderHom 0 = 0 :=
  isCofinal_opFunctor_map_stdSimplex_map_iff θ

/-- The inclusion of the vertex `1` of `Δ[1]` is left cofinal and not right cofinal. -/
theorem isLeftCofinal_and_not_isRightCofinal_δ_zero :
    IsLeftCofinal (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ∧
      ¬ IsRightCofinal (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  ⟨(isLeftCofinal_stdSimplex_map_iff _).2 (by decide),
    fun h => absurd ((isRightCofinal_stdSimplex_map_iff _).1 h) (by decide)⟩

/-- The inclusion of the vertex `0` of `Δ[1]` is right cofinal and not left cofinal. -/
theorem isRightCofinal_and_not_isLeftCofinal_δ_one :
    IsRightCofinal (SSet.stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ∧
      ¬ IsLeftCofinal (SSet.stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  ⟨(isRightCofinal_stdSimplex_map_iff _).2 (by decide),
    fun h => absurd ((isLeftCofinal_stdSimplex_map_iff _).1 h) (by decide)⟩

/-- The inclusion of the middle vertex of `Δ[2]` is neither left cofinal nor right cofinal. -/
theorem not_isLeftCofinal_and_not_isRightCofinal_const_one :
    ¬ IsLeftCofinal (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) :
        (Δ[0] : SSet.{u}) ⟶ Δ[2]) ∧
      ¬ IsRightCofinal (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) :
        (Δ[0] : SSet.{u}) ⟶ Δ[2]) :=
  ⟨fun h => absurd ((isLeftCofinal_stdSimplex_map_iff _).1 h) (by decide),
    fun h => absurd ((isRightCofinal_stdSimplex_map_iff _).1 h) (by decide)⟩

/-- An isomorphism is left cofinal. -/
theorem isLeftCofinal_of_isIso (f : S ⟶ T) [IsIso f] : IsLeftCofinal f :=
  CofinalSanity.isCofinal_of_isIso f

/-- An isomorphism is right cofinal. -/
theorem isRightCofinal_of_isIso (f : S ⟶ T) [IsIso f] : IsRightCofinal f :=
  CofinalSanity.isCofinal_of_isIso (opFunctor.map f)

/-- The opposite of a map is right cofinal exactly when the map is left cofinal. -/
theorem isRightCofinal_opFunctor_map_iff (f : S ⟶ T) :
    IsRightCofinal (opFunctor.map f) ↔ IsLeftCofinal f := by
  have e : opFunctor.map (opFunctor.map f) ≫ (opFunctorCompOpFunctorIso.{u}.app T).hom =
      (opFunctorCompOpFunctorIso.{u}.app S).hom ≫ f :=
    opFunctorCompOpFunctorIso.{u}.hom.naturality f
  change IsCofinal (opFunctor.map (opFunctor.map f)) ↔ IsCofinal f
  rw [← isCofinal_comp_iso_iff _ (opFunctorCompOpFunctorIso.{u}.app T), e,
    isCofinal_iso_comp_iff]

/-- The inclusion of the greatest element of a preorder is left cofinal. -/
theorem isLeftCofinal_const_top {P : Type u} [Preorder P] [OrderTop P] :
    IsLeftCofinal (const (nerveEquiv.symm (⊤ : P)) : (Δ[0] : SSet.{u}) ⟶ nerve P) :=
  CofinalSanity.isCofinal_const_top

/-- A left cofinal map to the nerve of a preorder is cofinal in the sense of order theory:
every element lies below the image of some vertex. -/
theorem exists_le_of_isLeftCofinal {P : Type u} [Preorder P] {p : S ⟶ nerve P}
    (hp : IsLeftCofinal p) (x : P) : ∃ s : S _⦋0⦌, x ≤ nerveEquiv (p.app _ s) :=
  CofinalSanity.exists_le_of_isCofinal hp x

/-- The nerve of a functor that has a left adjoint is left cofinal. -/
theorem isLeftCofinal_nerveMap_of_leftAdjoint {C D : Type u} [Category.{v} C] [Category.{v} D]
    {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G) : IsLeftCofinal (nerveMap G) :=
  CofinalSanity.isCofinal_nerveMap_of_leftAdjoint adj

/-- A functor between small categories whose nerve is left cofinal is a final functor in the
sense of ordinary category theory. -/
theorem final_of_isLeftCofinal_nerveMap {C D : Type u} [Category.{u} C] [Category.{u} D]
    (G : C ⥤ D) (hG : IsLeftCofinal (nerveMap G)) : G.Final :=
  CofinalSanity.final_of_isCofinal_nerveMap G hG

/-- The definition in the form of the source: for every right fibration, both simplicial sets of
maps over the base are Kan complexes and the restriction between them is a homotopy equivalence. -/
theorem isLeftCofinal_iff_kanComplex (f : S ⟶ T) :
    IsLeftCofinal f ↔ ∀ (X : SSet.{u}) (q : X ⟶ T), IsRightFibration q →
      SSet.KanComplex (mapOver (𝟙 T) q) ∧ SSet.KanComplex (mapOver f q) ∧
        IsHomotopyEquivalence (mapOver.restrict f q) :=
  FoundationalLemmas.Cofinal.isLeftCofinal_iff_kanComplex f

/-- After a left cofinal map, a map is left cofinal exactly when the composite is. -/
theorem isLeftCofinal_comp_iff {U : SSet.{u}} {f : S ⟶ T} (hf : IsLeftCofinal f) (g : T ⟶ U) :
    IsLeftCofinal (f ≫ g) ↔ IsLeftCofinal g :=
  FoundationalLemmas.Cofinal.isCofinal_comp_iff hf g

/-- A composite of right cofinal maps is right cofinal. -/
theorem isRightCofinal_comp {U : SSet.{u}} {f : S ⟶ T} (hf : IsRightCofinal f) {g : T ⟶ U}
    (hg : IsRightCofinal g) : IsRightCofinal (f ≫ g) :=
  FoundationalLemmas.Cofinal.isRightCofinal_comp hf hg

/-- A map is right cofinal as soon as its composite with a right cofinal map before it is. -/
theorem isRightCofinal_of_comp {U : SSet.{u}} {f : S ⟶ T} (hf : IsRightCofinal f) {g : T ⟶ U}
    (h : IsRightCofinal (f ≫ g)) : IsRightCofinal g :=
  FoundationalLemmas.Cofinal.isRightCofinal_of_comp hf h

/-- A map to a Kan complex is left cofinal exactly when it is right cofinal. -/
theorem isLeftCofinal_iff_isRightCofinal [SSet.KanComplex T] (f : S ⟶ T) :
    IsLeftCofinal f ↔ IsRightCofinal f :=
  FoundationalLemmas.Cofinal.isLeftCofinal_iff_isRightCofinal f

/-- The second form of right cofinality in the source: restriction along the map is a homotopy
equivalence on the sections of every left fibration. -/
theorem isRightCofinal_iff_leftFibrations (f : S ⟶ T) :
    IsRightCofinal f ↔ ∀ (X : SSet.{u}) (q : X ⟶ T), SSet.leftFibrations q →
      IsHomotopyEquivalence (mapOver.restrict f q) :=
  FoundationalLemmas.Cofinal.isRightCofinal_iff_leftFibrations f

/-- The criterion of the source for left cofinality, for nerves of small categories: it suffices
that every category of maps from a fixed object to the values of the functor has a weakly
contractible nerve. -/
theorem isLeftCofinal_nerveMap_of_contractible {C D : Type u} [SmallCategory C] [SmallCategory D]
    (G : C ⥤ D) (h : ∀ y : D, HigherCat.IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow y G)))) :
    IsLeftCofinal (nerveMap G) :=
  FoundationalLemmas.Cofinal.isLeftCofinal_nerveMap_of_isWeakEquivalence G h

/-- The criterion of the source for right cofinality, for nerves of small categories: it suffices
that every category of maps from the values of the functor to a fixed object has a weakly
contractible nerve. -/
theorem isRightCofinal_nerveMap_of_contractible {C D : Type u} [SmallCategory C] [SmallCategory D]
    (G : C ⥤ D) (h : ∀ y : D, HigherCat.IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (CostructuredArrow G y)))) :
    IsRightCofinal (nerveMap G) :=
  FoundationalLemmas.Cofinal.isRightCofinal_nerveMap_of_isWeakEquivalence G h

/-- A left cofinal map is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isLeftCofinal {f : S ⟶ T} (hf : IsLeftCofinal f) :
    HigherCat.IsWeakEquivalence f :=
  FoundationalLemmas.Cofinal.isWeakEquivalence_of_isCofinal hf

/-- Left cofinality is more than finality of functors: the functor from a nontrivial group, as a
category with one object, to the point is final, but on nerves it is not left cofinal. -/
theorem not_isLeftCofinal_nerve_singleObj (G : Type u) [Group G] [Nontrivial G]
    (p : nerve (SingleObj G) ⟶ Δ[0]) :
    ((Functor.const (SingleObj G)).obj (⟨⟨⟩⟩ : Discrete PUnit.{u + 1})).Final ∧
      ¬ IsLeftCofinal p :=
  FoundationalLemmas.Cofinal.final_and_not_isLeftCofinal_nerve_singleObj G p

/-- If a left cofinal map `p : S ⟶ T` factors through a right fibration `q : X ⟶ T`, then `q`
has a section. -/
theorem exists_section_of_isLeftCofinal {p : S ⟶ T} (hp : IsLeftCofinal p) {q : X ⟶ T}
    (hq : IsRightFibration q) (l : S ⟶ X) (hl : l ≫ q = p) : ∃ k : T ⟶ X, k ≫ q = 𝟙 T :=
  CofinalSanity.exists_section_of_isCofinal hp hq l hl

end LeftCofinalSanity

end InfinityCat
