import Canon.AlgebraicGeometry.IndCoh.ConicalSupport
import Canon.AlgebraicGeometry.IndCoh.DerivedFiberProduct
import Canon.AlgebraicGeometry.IndCoh.SingularSupport
import Canon.CategoryTheory.Presentable.DGCategory.Cont


universe w w' u' v u

open CategoryTheory Limits Simplicial MonoidalClosed

namespace AlgebraicGeometry

structure SheafCategories (C : Type u) [Category.{v} C] (V : SSet.{u'}) (μ : V.MonoidalData) where
  qc (X : Cᵒᵖ) : SSet.DGCat.{w'} V μ
  pullback {X Y : Cᵒᵖ} (f : X ⟶ Y) : (qc X).carrier ⟶ (qc Y).carrier
  pullback_id (X : Cᵒᵖ) : pullback (𝟙 X) = 𝟙 _
  pullback_comp {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback (f ≫ g) = pullback f ≫ pullback g
  indCoh (X : Cᵒᵖ) : SSet.DGCat.{w'} V μ
  shriek {X Y : Cᵒᵖ} (f : X ⟶ Y) : (indCoh X).carrier ⟶ (indCoh Y).carrier
  shriek_id (X : Cᵒᵖ) : shriek (𝟙 X) = 𝟙 _
  shriek_comp {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) : shriek (f ≫ g) = shriek f ≫ shriek g
  isPerf {X : Cᵒᵖ} : (qc X).carrier _⦋0⦌ → Prop
  isPerf_congr {X : Cᵒᵖ} {F F' : (qc X).carrier _⦋0⦌} :
    (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _) F ≅
      SSet.Truncated.HomotopyCategory.mk F') → (isPerf F ↔ isPerf F')
  isCoh {X : Cᵒᵖ} : (indCoh X).carrier _⦋0⦌ → Prop
  isCoh_iff {X : Cᵒᵖ} (F : (indCoh X).carrier _⦋0⦌) : isCoh F ↔ SSet.IsCompactObject.{w'} F
  isCompactlyGenerated (X : Cᵒᵖ) : SSet.IsCompactlyGenerated.{w'} (indCoh X).carrier
  psi (X : Cᵒᵖ) : (indCoh X).carrier ⟶ (qc X).carrier
  xi (X : Cᵒᵖ) : (qc X).carrier ⟶ (indCoh X).carrier
  adj (X : Cᵒᵖ) : Bicategory.Adjunction
    (ObjectProperty.homMk (xi X) : (⟨(qc X).carrier, (qc X).isStable.1⟩ : SSet.QCat) ⟶
      ⟨(indCoh X).carrier, (indCoh X).isStable.1⟩) (ObjectProperty.homMk (psi X))
  isIso_unit (X : Cᵒᵖ) : IsIso (adj X).unit
  continuousExact_psi (X : Cᵒᵖ) : SSet.IsContinuousExact.{w'} (psi X)
  continuousExact_xi (X : Cᵒᵖ) : SSet.IsContinuousExact.{w'} (xi X)
  isCoh_xi {X : Cᵒᵖ} {F : (qc X).carrier _⦋0⦌} : isPerf F → isCoh ((xi X).app _ F)

namespace SheafCategories

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}

@[simps]
def indCohFunctor (S : SheafCategories.{w'} C V μ) : Cᵒᵖ ⥤ SSet.{u'} where
  obj X := (S.indCoh X).carrier
  map f := S.shriek f
  map_id := S.shriek_id
  map_comp := S.shriek_comp

/-- The singular supports of the objects of `QC^!(X) = IndCoh(X)`, for the categories `S` of sheaves
on the objects `X` of `C`.  They are closed conical subsets of the space `Sing(X)` of pairs `(x, ξ)`
of a point of `X` and a codirection, and the objects with support in such a subset `Λ` form a stable
subcategory closed under colimits.

* The singular support of `g^! F` lies in the closure of the codirections of `F` pulled back
  along `g`.
* The objects of `QC(X)`, embedded by `Ξ`, are those with support in the zero section.

The space `Sing(X)` is a datum, as in `ComplementaryLemmas.SingularitySpaces`, and the singular support is
asked to satisfy these laws; it is not computed from operators on `F`. -/
structure SingularSupport (S : SheafCategories.{w'} C V μ) where
  /-- The spaces `Sing(X)`. -/
  spaces : ComplementaryLemmas.SingularitySpaces.{u'} C
  /-- The singular supports of the objects of `QC^!(X)`. -/
  support (X : Cᵒᵖ) : ComplementaryLemmas.ConicalSupport.{w'} (S.indCoh X).carrier spaces.k
    (spaces.Sing X.unop)
  supp_shriek_subset {X Y : Cᵒᵖ} (g : X ⟶ Y) (F : (S.indCoh X).carrier _⦋0⦌) :
    ((support Y).supp ((S.shriek g).app _ F) : Set (spaces.Sing Y.unop)) ⊆
      closure (ComplementaryLemmas.SingularitySpaces.pullback g.unop ((support X).supp F))
  supp_xi_le {X : Cᵒᵖ} (F : (S.qc X).carrier _⦋0⦌) :
    (support X).supp ((S.xi X).app _ F) ≤ spaces.zeroSection X.unop
  exists_xi_of_supp_le {X : Cᵒᵖ} (F : (S.indCoh X).carrier _⦋0⦌) :
    (support X).supp F ≤ spaces.zeroSection X.unop → ∃ G : (S.qc X).carrier _⦋0⦌,
      Nonempty (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _)
        ((S.xi X).app _ G) ≅ SSet.Truncated.HomotopyCategory.mk F)

namespace SingularSupport

variable {S : SheafCategories.{w'} C V μ} (ss : S.SingularSupport) {X : Cᵒᵖ}

variable (X) in
/-- The space `Sing(X)`. -/
abbrev sing : Type u' :=
  ss.spaces.Sing X.unop

variable (X) in
/-- The zero section of `Sing(X)`. -/
def zeroSection : Set (ss.sing X) :=
  ss.spaces.zeroSection X.unop

/-- The singular support of an object of `QC^!(X)`. -/
def singSupp (F : (S.indCoh X).carrier _⦋0⦌) : Set (ss.sing X) :=
  (ss.support X).supp F

theorem singSupp_congr {F F' : (S.indCoh X).carrier _⦋0⦌}
    (e : SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _) F ≅
      SSet.Truncated.HomotopyCategory.mk F') : ss.singSupp F = ss.singSupp F' :=
  congrArg SetLike.coe ((ss.support X).supp_congr e)

theorem singSupp_eq_empty_iff (F : (S.indCoh X).carrier _⦋0⦌) :
    ss.singSupp F = ∅ ↔ SSet.IsZeroObject (S.indCoh X).carrier F :=
  SetLike.coe_set_eq.trans ((ss.support X).supp_eq_bot_iff F)

theorem singSupp_xi_subset (F : (S.qc X).carrier _⦋0⦌) :
    ss.singSupp ((S.xi X).app _ F) ⊆ ss.zeroSection X :=
  ss.supp_xi_le F

theorem exists_xi_of_singSupp_subset (F : (S.indCoh X).carrier _⦋0⦌)
    (h : ss.singSupp F ⊆ ss.zeroSection X) : ∃ G : (S.qc X).carrier _⦋0⦌,
      Nonempty (SSet.Truncated.HomotopyCategory.mk (V := (SSet.truncation 2).obj _)
        ((S.xi X).app _ G) ≅ SSet.Truncated.HomotopyCategory.mk F) :=
  ss.exists_xi_of_supp_le F h

/-- The closed conical subsets `Λ` of `Sing(X)` bound singular supports and pull back along the
arrows of `C`, if closed conical subsets pull back to closed ones, as they do along smooth maps. -/
def toFormalism (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (Λ : ss.spaces.ClosedConical Y),
    IsClosed (ComplementaryLemmas.SingularitySpaces.pullback f Λ.1 : Set (ss.spaces.Sing X))) :
    SingularSupportFormalism.{u', u'} C where
  indCoh := S.indCohFunctor
  quasicategory X := (S.indCoh X).isStable.1
  sing :=
    { obj X := ss.spaces.ClosedConical X.unop
      map g := TypeCat.ofHom fun Λ => ⟨_, h g.unop Λ⟩
      map_id _ := ConcreteCategory.hom_ext _ _ fun Λ =>
        Subtype.ext (ComplementaryLemmas.SingularitySpaces.pullback_id Λ.1)
      map_comp f g := ConcreteCategory.hom_ext _ _ fun Λ =>
        Subtype.ext (ComplementaryLemmas.SingularitySpaces.pullback_comp g.unop f.unop Λ.1) }
  order X := (inferInstance : PartialOrder (ss.spaces.ClosedConical X.unop))
  orderTop X := (inferInstance : OrderTop (ss.spaces.ClosedConical X.unop))
  bounded {X} (Λ : ss.spaces.ClosedConical X.unop) F := (ss.support X).supp F ≤ Λ.1
  bounded_mono h _ hF := hF.trans h
  bounded_top _ := le_top
  bounded_map g Λ F hF := (ss.supp_shriek_subset g F).trans (closure_minimal
    (ComplementaryLemmas.SingularitySpaces.pullback_mono g.unop hF) (h g.unop Λ))

/-- `QC^!_Λ(X)`: the full subcategory of `QC^!(X)` on the objects with singular support in `Λ`. -/
def indCohWithSupport (Λ : Set (ss.sing X)) : (S.indCoh X).carrier.Subcomplex :=
  (S.indCoh X).carrier.fullSubcomplex fun F => ss.singSupp F ⊆ Λ

/-- `Coh_Λ(X)`: the coherent objects with singular support in `Λ`. -/
def cohWithSupport (Λ : Set (ss.sing X)) : (S.indCoh X).carrier.Subcomplex :=
  (S.indCoh X).carrier.fullSubcomplex fun F => S.isCoh F ∧ ss.singSupp F ⊆ Λ

end SingularSupport

end SheafCategories

variable {C : Type u} [Category.{v} C]

noncomputable def mappingStack (K : SSet.{w}) (X : Cᵒᵖ ⥤ SSet.{w}) : Cᵒᵖ ⥤ SSet.{w} :=
  X ⋙ ihom K

noncomputable def _root_.SSet.circle : SSet.{w} :=
  colimit (parallelPair (SSet.stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) (SSet.stdSimplex.δ 1))

noncomputable def loopStack (X : Cᵒᵖ ⥤ SSet.{w}) : Cᵒᵖ ⥤ SSet.{w} :=
  mappingStack SSet.circle X

end AlgebraicGeometry
