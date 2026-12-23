import Canon.HigherCat.HoCat
import Canon.HigherCat.HoMonoidal
import Canon.HigherCat.LaxArrow
import Canon.HigherCat.SymmMonoidalFunctor

/-!
# Functors induced on homotopy categories

A symmetric monoidal functor between symmetric monoidal `(∞, 1)`-categories induces a symmetric
monoidal functor between their homotopy categories. A symmetric monoidal functor is a homotopy
coherent map of `Γ`-objects; it becomes a map of `Γ`-objects, which acts on objects and arrows,
after its target is replaced by an equivalent one, and this fixes the functor up to isomorphism.

## Main definitions

* `FurtherTheory.IsInducedMonoidal cA cB f`: the functor on homotopy categories of a map `f` of
  `Γ`-objects has the monoidal structure that `f` induces.
* `FurtherTheory.IsHomotopyFunctor Φ G`: the functor `G` is the one that `Φ` induces on homotopy
  categories.
-/

universe u

open CategoryTheory MonoidalCategory HigherCat

namespace FurtherTheory

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}

/-- The functors on homotopy categories of a map `f` of `Γ`-objects commute with those of a morphism
`g` of `Γ`; the isomorphism is an identity. -/
noncomputable def hoNatIso (f : A ⟶ B) {m m' : SegalGamma} (g : m ⟶ m') :
    hoCat.map (A.map g) ⋙ hoCat.map (f.app m') ≅ hoCat.map (f.app m) ⋙ hoCat.map (B.map g) :=
  eqToIso (by rw [← hoCat.map_comp, ← hoCat.map_comp, f.naturality])

/-- The monoidal structure of the functor on homotopy categories of a map `f` from `A` to `B` is the
one that `f` induces. At every object `S` over `⟨2⟩` it carries the comparison of the tensor product
with the fold in `A` to the one in `B`, and at every object `S` over `⟨0⟩` the comparison of the unit
with the image of `S` in `A` to the one in `B`. -/
def IsInducedMonoidal
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (B.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B.obj (1 : ℕ)))]
    (cA : InducedComparisons A) (cB : InducedComparisons B) (f : A ⟶ B)
    [(hoCat.map (f.app (1 : ℕ))).LaxMonoidal] : Prop :=
  (∀ S : hoCat (A.obj (2 : ℕ)),
    Functor.LaxMonoidal.μ (hoCat.map (f.app (1 : ℕ))) _ _ ≫
        (hoCat.map (f.app (1 : ℕ))).map (cA.tensorIso.hom.app S) =
      ((hoNatIso f _).hom.app S ⊗ₘ (hoNatIso f _).hom.app S) ≫
        cB.tensorIso.hom.app ((hoCat.map (f.app (2 : ℕ))).obj S) ≫ (hoNatIso f _).inv.app S) ∧
  ∀ S : hoCat (A.obj (0 : ℕ)),
    Functor.LaxMonoidal.ε (hoCat.map (f.app (1 : ℕ))) ≫
        (hoCat.map (f.app (1 : ℕ))).map (cA.unitIso.hom.app S) =
      cB.unitIso.hom.app ((hoCat.map (f.app (0 : ℕ))).obj S) ≫ (hoNatIso f _).inv.app S

/-- The functor `T` from `Γ` is a symmetric monoidal Segal space and its levels are Kan complexes. -/
def IsKanSymmetricMonoidal (T : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) : Prop :=
  IsSymmetricMonoidal T ∧ ∀ m K, SSet.KanComplex ((T.obj m).obj K)

/-- Symmetric monoidal Segal spaces have such levels by definition. -/
theorem isKanSymmetricMonoidal_iff {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} :
    IsKanSymmetricMonoidal T ↔ IsSymmetricMonoidal T :=
  ⟨fun h => h.1, fun h => ⟨h, fun m K => (h.1 m).1.kanComplex_obj 0 K.unop⟩⟩

/-- So either may be used for the other. -/
instance (T : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) :
    CoeOut (IsKanSymmetricMonoidal T) (IsSymmetricMonoidal T) :=
  ⟨isKanSymmetricMonoidal_iff.1⟩

instance (T : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) :
    CoeOut (IsSymmetricMonoidal T) (IsKanSymmetricMonoidal T) :=
  ⟨isKanSymmetricMonoidal_iff.2⟩

/-- The functor `G` is the symmetric monoidal functor that the symmetric monoidal functor `Φ` from
`A` to `T` induces on homotopy categories. For an equivalence `w` of `T` with a symmetric monoidal
Segal space `T'`, whose levels are Kan complexes, the composite of `Φ` and `w` is homotopic to a map
`Z` of `Γ`-objects, and `G` followed by the functor of `w` is isomorphic to the functor of `Z`. The
homotopy categories of `A`, `T` and `T'` have the symmetric monoidal structures that these induce,
and `G` is symmetric monoidal with the structure that makes this an isomorphism of monoidal functors,
where the functors of `w` and `Z` have the structures that `w` and `Z` induce.

See more: calaque-scheimbauer-infinity-n-cobordisms p.72
See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: `G` is determined up to isomorphism only; monoidal: admits such a structure, the one induced by `w` and `Z`. All `T'`, `w` and `Z` give isomorphic `G` (proved). If `A` or `T` is not symmetric monoidal, only the functors are compared. `Φ` is a homotopy coherent map; its functor is read off the map `Z` to an equivalent `T'`. -/
def IsHomotopyFunctor {A T : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (Φ : SymmMonoidalFunctor A T)
    (G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))) : Prop :=
  ∃ (T' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) (w : T ⟶ T') (Z : A ⟶ T')
    (e : G ⋙ hoCat.map (w.app (1 : ℕ)) ≅ hoCat.map (Z.app (1 : ℕ))),
    IsKanSymmetricMonoidal T' ∧ (∀ m K, IsWeakEquivalence ((w.app m).app K)) ∧
    SSet.π₀.mk (X := (symmMonoidalFun A T').core) (symmMonoidalFun.postcompObj w Φ) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans Z) ∧
    ∀ (hA : IsSymmetricMonoidal A) (hT : IsSymmetricMonoidal T) (hT' : IsSymmetricMonoidal T'),
      let _ := (hoSymmMonoidal hA).1
      let _ := (hoSymmMonoidal hA).2
      let _ := (hoSymmMonoidal hT).1
      let _ := (hoSymmMonoidal hT).2
      let _ := (hoSymmMonoidal hT').1
      let _ := (hoSymmMonoidal hT').2
      ∀ (cA : InducedComparisons A) (cT : InducedComparisons T) (cT' : InducedComparisons T'),
        ∃ (_ : G.Braided) (_ : (hoCat.map (w.app (1 : ℕ))).Braided)
          (_ : (hoCat.map (Z.app (1 : ℕ))).Braided),
          IsInducedMonoidal cT cT' w ∧ IsInducedMonoidal cA cT' Z ∧ NatTrans.IsMonoidal e.hom

end FurtherTheory
