import Canon.Lemmas.Algebra.Homology.MapExtend
import Canon.Lemmas.Algebra.Homology.MapTotal
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.NonemptyIso

/-!
# Bicomplexes of ordered complexes under a functor of the entries

Let `F` and `F'` be functors to complexes in degrees `0, 1, …`, `S` a functor between their
categories of values and `G`, `G'` systems on the finite subsets of a finite linear order. If
`S F G` and `F' G'` are isomorphic on the nonempty subsets, naturally in them, then `S` applied to
the bicomplex of `F` and the ordered complex of `G` is the bicomplex of `F'` and that of `G'`.

## Main results

* `CategoryTheory.FinsetComplex.bicomplexIso`
-/

universe w v₁ u₁ u₂ u₃ u₄

open CategoryTheory Limits

noncomputable section

namespace HomologicalComplex

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] {D : Type u₂}
  [Category.{v₁} D] [Preadditive D] [HasZeroObject D] (F : C ⥤ D) [F.Additive]

/-- Applying an additive functor and extending by zero commute, as functors. -/
def extendMapIso {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c') :
    e.extendFunctor C ⋙ F.mapHomologicalComplex c' ≅
      F.mapHomologicalComplex c ⋙ e.extendFunctor D :=
  NatIso.ofComponents (fun K => mapExtendIso F K e) fun φ => mapExtendIso_hom_naturality F e φ

end HomologicalComplex

namespace CategoryTheory.FinsetComplex

variable {ι : Type w} [LinearOrder ι] [Fintype ι]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasFiniteProducts A] [HasZeroObject A]
  {A' : Type u₂} [Category.{v₁} A'] [Preadditive A'] [HasFiniteProducts A'] [HasZeroObject A']
  {B : Type u₃} [Category.{v₁} B] [Abelian B] {B' : Type u₄} [Category.{v₁} B'] [Abelian B']
  (S : B ⥤ B') [S.Additive] (F : A ⥤ CochainComplex B ℕ) [F.Additive]
  (F' : A' ⥤ CochainComplex B' ℕ) [F'.Additive] {G : Finset ι ⥤ A} {G' : Finset ι ⥤ A'}
  (α : ∀ s : Finset ι, s.Nonempty →
    ((S.mapHomologicalComplex (ComplexShape.up ℕ)).obj (F.obj (G.obj s)) ≅ F'.obj (G'.obj s)))
  (hα : ∀ ⦃s t : Finset ι⦄ (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t),
    (S.mapHomologicalComplex (ComplexShape.up ℕ)).map (F.map (trans G h)) ≫ (α t ht).hom =
      (α s hs).hom ≫ F'.map (trans G' h))

include hα in
/-- `S` carries the one bicomplex to the other. -/
def bicomplexIso :
    HomologicalComplex₂.mapEntries S
        (((F ⋙ ComplexShape.embeddingUpNat.extendFunctor B).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj ((complex G).extend ComplexShape.embeddingUpNat)) ≅
      ((F' ⋙ ComplexShape.embeddingUpNat.extendFunctor B').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((complex G').extend ComplexShape.embeddingUpNat) :=
  let e : ComplexShape.Embedding (ComplexShape.up ℕ) (ComplexShape.up ℤ) :=
    ComplexShape.embeddingUpNat
  let Ψ : A ⥤ CochainComplex B' ℤ :=
    (F ⋙ S.mapHomologicalComplex (ComplexShape.up ℕ)) ⋙ e.extendFunctor B'
  let Ψ' : A' ⥤ CochainComplex B' ℤ := F' ⋙ e.extendFunctor B'
  let i₀ : (F ⋙ e.extendFunctor B) ⋙ S.mapHomologicalComplex (ComplexShape.up ℤ) ≅ Ψ :=
    Functor.isoWhiskerLeft F (HomologicalComplex.extendMapIso S e)
  let β : ∀ s : Finset ι, s.Nonempty → ((G ⋙ Ψ).obj s ≅ (G' ⋙ Ψ').obj s) :=
    fun s hs => (e.extendFunctor B').mapIso (α s hs)
  have hβ : ∀ ⦃s t : Finset ι⦄ (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t),
      trans (G ⋙ Ψ) h ≫ (β t ht).hom = (β s hs).hom ≫ trans (G' ⋙ Ψ') h :=
    fun _ _ hs ht h => ((e.extendFunctor B').map_comp _ _).symm.trans
      ((congrArg (e.extendFunctor B').map (hα hs ht h)).trans ((e.extendFunctor B').map_comp _ _))
  (NatIso.mapHomologicalComplex i₀ (ComplexShape.up ℤ)).app _ ≪≫
    HomologicalComplex.mapExtendIso Ψ (complex G) e ≪≫
    (e.extendFunctor _).mapIso (mapIso G Ψ ≪≫ isoOfNonempty β hβ ≪≫ (mapIso G' Ψ').symm) ≪≫
    (HomologicalComplex.mapExtendIso Ψ' (complex G') e).symm

end CategoryTheory.FinsetComplex

end
