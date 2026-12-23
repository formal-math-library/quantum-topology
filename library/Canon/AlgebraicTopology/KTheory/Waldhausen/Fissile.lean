import Canon.AlgebraicTopology.KTheory.Waldhausen.Labeled
import Canon.AlgebraicTopology.HomotopyLimit.Basic

/-!
# Fissile virtual Waldhausen infinity-categories

The filtered objects of a Waldhausen infinity-category and the totally filtered ones, whose first
step is zero; presheaves of spaces on Waldhausen infinity-categories that are additive for these
filtrations; and the sequence of suspensions of a Waldhausen infinity-category in which every map is
ingressive.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

noncomputable section

namespace SSet

instance WaldhausenQCat.category : Category WaldhausenQCat.{u} where
  Hom C D := {F : C.carrier ⟶ D.carrier // WaldhausenQCat.IsExact C D F}
  id C := ⟨𝟙 _, fun _ h => h, fun _ h => h, fun _ _ h _ => h⟩
  comp F G := ⟨F.1 ≫ G.1, fun e h => G.2.1 _ (F.2.1 e h), fun z h => G.2.2.1 _ (F.2.2.1 z h),
    fun σ₁ σ₂ h hi => G.2.2.2 _ _ (F.2.2.2 σ₁ σ₂ h hi) (by
      have := F.2.1 _ hi
      simp only [SimplicialObject.δ] at this ⊢
      rwa [NatTrans.naturality_apply] at this)⟩
  id_comp F := Subtype.ext (Category.id_comp F.1)
  comp_id F := Subtype.ext (Category.comp_id F.1)
  assoc F G H := Subtype.ext (Category.assoc F.1 G.1 H.1)

/-- The simplicial set of the filtered objects `X₀ ⟶ ⋯ ⟶ X_m` of `C` whose steps are ingressive. -/
abbrev filteredLevel (C : WaldhausenQCat.{u}) (m : ℕ) : SSet.{u} :=
  (filteredObjects C.carrier C.ingressive.mem).obj (op ⦋m⦌)

/-- The map that sends a filtered object `X₀ ⟶ ⋯ ⟶ X_m` to `X₀`. -/
def filteredBase (C : WaldhausenQCat.{u}) (m : ℕ) : filteredLevel C m ⟶ C.carrier :=
  Subcomplex.ι _ ≫ evalAt C.carrier (stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1)))

/-- The totally filtered objects: the filtered objects `X₀ ⟶ ⋯ ⟶ X_m` for which `X₀` is a zero
object. -/
def totallyFiltered (C : WaldhausenQCat.{u}) (m : ℕ) : (filteredLevel C m).Subcomplex :=
  fullSubcomplex _ fun X => IsZeroVertex C.carrier ((filteredBase C m).app _ X)

/-- The ingressive edges between filtered objects: the smallest pair structure with the edges
`Y ⟶ X` for which, at every step `Y_i ⟶ Y_j`, the map `Y_i ⟶ X_i` and the map from the pushout of
`X_i` and `Y_j` to `X_j` are ingressive. -/
def filteredIngressive (C : WaldhausenQCat.{u}) (m : ℕ) : PairStructure (filteredLevel C m) :=
  PairStructure.generatedBy fun η => ∀ f : (Δ[m] : SSet.{u}) _⦋1⦌, IsIngressiveSquare C.ingressive
    (squareTriangle ((yonedaEquiv.symm f ▷ Δ[1]) ≫ uncurry (yonedaEquiv.symm η.1)) 0)
    (squareTriangle ((yonedaEquiv.symm f ▷ Δ[1]) ≫ uncurry (yonedaEquiv.symm η.1)) 1)

/-- The mapping cylinder of the totally filtered objects in the filtered ones: the simplices of
`Δ[1] × filteredLevel C m` whose vertices over `1` are totally filtered. -/
def mappingCylinder (C : WaldhausenQCat.{u}) (m : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ filteredLevel C m).Subcomplex :=
  fullSubcomplex _ fun p => stdSimplex.obj₀Equiv ((fst (Δ[1] : SSet.{u}) _).app _ p) = 1 →
    (snd _ (filteredLevel C m)).app _ p ∈ (totallyFiltered C m).obj (op ⦋0⦌)

/-- The ingressive edges of the mapping cylinder: the smallest pair structure with the edges that
are constant in `Δ[1]` and ingressive as edges between filtered objects. -/
def mappingCylinderIngressive (C : WaldhausenQCat.{u}) (m : ℕ) :
    PairStructure (mappingCylinder C m : SSet.{u}) :=
  PairStructure.generatedBy fun e =>
    (Δ[1] : SSet.{u}).δ 1 ((fst (Δ[1] : SSet.{u}) _).app _ e.1) =
      (Δ[1] : SSet.{u}).δ 0 ((fst (Δ[1] : SSet.{u}) _).app _ e.1) ∧
    (filteredIngressive C m).mem ((snd _ (filteredLevel C m)).app _ e.1)

/-- A left adjoint, in the 2-category of quasi-categories, of the inclusion of the totally filtered
objects that preserves ingressive edges. -/
structure FilteredQuotientAdjunction (C : WaldhausenQCat.{u}) (m : ℕ)
    [(filteredLevel C m).Quasicategory] [(totallyFiltered C m : SSet.{u}).Quasicategory] where
  /-- The left adjoint. -/
  quotient : (⟨filteredLevel C m, ‹_›⟩ : QCat.{u}) ⟶ ⟨totallyFiltered C m, ‹_›⟩
  quotient_ingressive (e : (filteredLevel C m) _⦋1⦌) : (filteredIngressive C m).mem e →
    (filteredIngressive C m).mem ((quotient.hom ≫ Subcomplex.ι _).app _ e)
  /-- The adjunction. -/
  adj : Bicategory.Adjunction quotient
    (ObjectProperty.homMk (Subcomplex.ι (totallyFiltered C m)))

/-- The map that sends an object `X` to the filtered object `X ⟶ ⋯ ⟶ X` of length `m`. -/
def constantFiltration (C : WaldhausenQCat.{u}) (m : ℕ) : filteredLevel C 0 ⟶ filteredLevel C m :=
  (filteredObjects C.carrier C.ingressive.mem).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op

/-- The map that sends a zero object to the constant filtered object of length `m`, which is totally
filtered. -/
def zeroFiltration (C : WaldhausenQCat.{u}) (m : ℕ) :
    (totallyFiltered C 0 : SSet.{u}) ⟶ (totallyFiltered C m : SSet.{u}) :=
  Subcomplex.lift (Subcomplex.ι _ ≫ constantFiltration C m) (by
    rintro n _ ⟨τ, rfl⟩ f
    exact τ.2 f)

/-- The exact functor `F` is an equivalence in the 2-category of quasi-categories whose inverse is
exact, too. -/
def WaldhausenQCat.IsExactEquivalence {C D : WaldhausenQCat.{u}} (F : C ⟶ D) : Prop :=
  ∃ (G : D ⟶ C) (e : Bicategory.Equivalence (⟨C.carrier, C.quasicategory⟩ : QCat.{u})
    ⟨D.carrier, D.quasicategory⟩),
    e.hom = ObjectProperty.homMk F.1 ∧ e.inv = ObjectProperty.homMk G.1

/-- The presheaf `X` on `D` sends the morphisms whose image under `ι` is an exact equivalence to
weak equivalences. -/
def InvertsExactEquivalences {D : Type*} [Category D] (ι : D ⥤ WaldhausenQCat.{u})
    (X : Dᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ ⦃c d : D⦄ (f : c ⟶ d), WaldhausenQCat.IsExactEquivalence (ι.map f) →
    IsWeakEquivalence (X.map f.op)

/-- The Waldhausen quasi-category `P` is the direct sum of `C` and `D`: its underlying simplicial
set is the product, and an edge is ingressive exactly when both components are.  The inclusions of
`C` and `D`, which put a zero object into the other component, are exact. -/
structure DirectSumModel (C D P : WaldhausenQCat.{u}) where
  /-- The isomorphism with the product. -/
  iso : P.carrier ≅ C.carrier ⊗ D.carrier
  ingressive_iff (e : P.carrier _⦋1⦌) : P.ingressive.mem e ↔
    C.ingressive.mem ((iso.hom ≫ fst _ _).app _ e) ∧ D.ingressive.mem ((iso.hom ≫ snd _ _).app _ e)
  /-- The inclusion of `C`. -/
  inl : C ⟶ P
  /-- The zero object of `D` in the inclusion of `C`. -/
  zeroRight : D.carrier _⦋0⦌
  zeroRight_isZero : IsZeroVertex D.carrier zeroRight
  inl_eq : inl.1 ≫ iso.hom = lift (𝟙 _) (const zeroRight)
  /-- The inclusion of `D`. -/
  inr : D ⟶ P
  /-- The zero object of `C` in the inclusion of `D`. -/
  zeroLeft : C.carrier _⦋0⦌
  zeroLeft_isZero : IsZeroVertex C.carrier zeroLeft
  inr_eq : inr.1 ≫ iso.hom = lift (const zeroLeft) (𝟙 _)

/-- The virtual Waldhausen quasi-categories on the class `K`: the presheaves of Kan complexes on `K`
that send quasi-categories of zero objects to contractible spaces, direct sums to products and exact
equivalences to weak equivalences. -/
def virtualWaldhausen (K : ObjectProperty WaldhausenQCat.{u}) :
    ObjectProperty (K.FullSubcategoryᵒᵖ ⥤ SSet.{u}) :=
  fun X => (∀ Z : K.FullSubcategory, (∀ z, IsZeroVertex Z.obj.carrier z) →
      IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (X.obj (op Z)))) ∧
    (∀ (C D P : K.FullSubcategory) (M : DirectSumModel C.obj D.obj P.obj),
      IsWeakEquivalence (lift (X.map (ObjectProperty.homMk M.inl).op)
        (X.map (ObjectProperty.homMk M.inr).op))) ∧
    (∀ c, (X.obj c).KanComplex) ∧ InvertsExactEquivalences K.ι X

end SSet

namespace AdditionalLemmas.Fissile

open SSet

/-- The presheaves of spaces on the Waldhausen ∞-categories that `ι` names, as strict functors to
simplicial sets that take exact equivalences to weak equivalences. -/
abbrev HomotopicalPresheaf {D : Type*} [Category D] (ι : D ⥤ WaldhausenQCat.{u}) : Type _ :=
  ObjectProperty.FullSubcategory (C := Dᵒᵖ ⥤ SSet.{u}) (InvertsExactEquivalences ι)

/-- The maps of presheaves that are weak equivalences of simplicial sets at every object. -/
def presheafEquivalences {D : Type*} [Category D] (ι : D ⥤ WaldhausenQCat.{u}) :
    MorphismProperty (HomotopicalPresheaf ι) :=
  fun _ _ f => ∀ d, IsWeakEquivalence (f.hom.app d)

/-- Restriction of presheaves from all Waldhausen quasi-categories to the class `K`, as a functor
between the categories in which the weak equivalences of presheaves are inverted. -/
def presheafRestriction (K : ObjectProperty WaldhausenQCat.{u}) :
    (presheafEquivalences (𝟭 WaldhausenQCat.{u})).Localization ⥤
      (presheafEquivalences K.ι).Localization :=
  Localization.Construction.lift
    (ObjectProperty.lift (InvertsExactEquivalences K.ι)
      (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj K.ι.op)
      (fun X _ _ f hf => X.property (K.ι.map f) hf) ⋙ (presheafEquivalences K.ι).Q)
    fun _ _ _ hf => (presheafEquivalences K.ι).Q_inverts _ fun d => hf (K.ι.op.obj d)

end AdditionalLemmas.Fissile

namespace SSet

open AdditionalLemmas.Fissile

/-- An extension of the presheaf `X` on the class `K` to all Waldhausen quasi-categories, up to
weak equivalence: a presheaf `ext` whose restriction to `K` is `X`, such that maps from any presheaf
`Y` to `ext` are the same as maps from the restriction of `Y` to `X`. Maps are taken in the
categories in which weak equivalences are inverted, so `ext` is a homotopy right Kan extension, and
two extensions are weakly equivalent.

The source extends presheaves from the compact Waldhausen ∞-categories, and describes the extension
as the one that takes filtered colimits to limits of spaces. Here `K` is any class. That the two
descriptions agree when `K` is the class of compact objects, and that an extension exists, is not
proved here. -/
structure PresheafExtension (K : ObjectProperty WaldhausenQCat.{u})
    (X : HomotopicalPresheaf K.ι) where
  /-- The presheaf on all Waldhausen quasi-categories. -/
  ext : HomotopicalPresheaf (𝟭 WaldhausenQCat.{u})
  /-- The isomorphism of its restriction with `X`. -/
  restrict : (presheafRestriction K).obj
    ((presheafEquivalences (𝟭 WaldhausenQCat.{u})).Q.obj ext) ≅ (presheafEquivalences K.ι).Q.obj X
  bijective (Y : HomotopicalPresheaf (𝟭 WaldhausenQCat.{u})) :
    Function.Bijective fun f : (presheafEquivalences (𝟭 WaldhausenQCat.{u})).Q.obj Y ⟶
      (presheafEquivalences (𝟭 WaldhausenQCat.{u})).Q.obj ext =>
        (presheafRestriction K).map f ≫ restrict.hom

/-- The filtered objects of length `m` and the totally filtered ones, as Waldhausen quasi-categories
with the ingressive edges of `filteredIngressive`, for which the constant filtered objects and the
inclusion are exact functors. -/
structure FilteredModel (C : WaldhausenQCat.{u}) (m : ℕ) where
  /-- The Waldhausen quasi-category of the filtered objects. -/
  filtered : WaldhausenQCat.{u}
  /-- The identification of its underlying simplicial set. -/
  filteredIso : filtered.carrier ≅ filteredLevel C m
  filtered_ingressive (e : filtered.carrier _⦋1⦌) :
    filtered.ingressive.mem e ↔ (filteredIngressive C m).mem (filteredIso.hom.app _ e)
  /-- The Waldhausen quasi-category of the totally filtered objects. -/
  totally : WaldhausenQCat.{u}
  /-- The identification of its underlying simplicial set. -/
  totallyIso : totally.carrier ≅ (totallyFiltered C m : SSet.{u})
  totally_ingressive (e : totally.carrier _⦋1⦌) : totally.ingressive.mem e ↔
    (filteredIngressive C m).mem ((totallyIso.hom ≫ Subcomplex.ι _).app _ e)
  /-- The exact functor that sends an object to the constant filtered object. -/
  constant : C ⟶ filtered
  constant_eq : constant.1 ≫ filteredIso.hom ≫ Subcomplex.ι _ = curry (snd (Δ[m] : SSet.{u}) _)
  /-- The inclusion of the totally filtered objects, as an exact functor. -/
  inclusion : totally ⟶ filtered
  inclusion_eq : inclusion.1 ≫ filteredIso.hom = totallyIso.hom ≫ Subcomplex.ι _

/-- The presheaf `X` is fissile: it sends exact equivalences to weak equivalences, and its value at
the filtered objects of `C` is weakly equivalent to the product of its values at `C` and at the
totally filtered objects, by the restrictions to the constant filtered objects and to the totally
filtered ones. -/
def IsFissile (X : WaldhausenQCat.{u}ᵒᵖ ⥤ SSet.{u}) : Prop :=
  InvertsExactEquivalences (𝟭 _) X ∧ ∀ (C : WaldhausenQCat.{u}) (m : ℕ) (M : FilteredModel C m),
    IsWeakEquivalence (lift (X.map M.constant.op) (X.map M.inclusion.op))

/-- The fissile virtual Waldhausen quasi-categories on the class `K`: those with an extension to all
Waldhausen quasi-categories that is fissile. Extensions are taken up to weak equivalence, so the
condition passes to weakly equivalent presheaves and does not depend on the extension. In the source
`K` is the class of compact objects. -/
def fissileDerived (K : ObjectProperty WaldhausenQCat.{u}) :
    ObjectProperty (virtualWaldhausen K).FullSubcategory :=
  fun X => ∃ E : PresheafExtension K ⟨X.obj, X.property.2.2.2⟩, IsFissile E.ext.obj

/-- The vertex `(a, b)` of the square `Δ[1] × Δ[1]`. -/
def suspensionSquareVertex (a b : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b)

/-- The square `s` is a pushout square whose vertices `(1, 0)` and `(0, 1)` are zero objects.  So
the vertex `(1, 1)` is a suspension of the vertex `(0, 0)`. -/
def IsSuspensionSquare (X : SSet.{u}) (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) : Prop :=
  ∃ (f'' : Edge (s.app _ (suspensionSquareVertex 0 0)) (s.app _ (suspensionSquareVertex 1 0)))
    (g : Edge (s.app _ (suspensionSquareVertex 1 0)) (s.app _ (suspensionSquareVertex 1 1)))
    (g'' : Edge (s.app _ (suspensionSquareVertex 0 0)) (s.app _ (suspensionSquareVertex 0 1)))
    (f : Edge (s.app _ (suspensionSquareVertex 0 1)) (s.app _ (suspensionSquareVertex 1 1)))
    (h : Edge (s.app _ (suspensionSquareVertex 0 0)) (s.app _ (suspensionSquareVertex 1 1)))
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
    τ₁.simplex = squareTriangle s 0 ∧ τ₂.simplex = squareTriangle s 1 ∧
    IsZeroVertex X (s.app _ (suspensionSquareVertex 1 0)) ∧
    IsZeroVertex X (s.app _ (suspensionSquareVertex 0 1)) ∧
    IsPushoutSquare τ₁ τ₂

/-- A functorial choice of suspension squares in a Waldhausen quasi-category in which every edge is
ingressive. -/
structure MaximalSuspension (A : WaldhausenQCat.{u}) where
  maximal (e : A.carrier _⦋1⦌) : A.ingressive.mem e
  /-- The suspension square of an object. -/
  square : A.carrier ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj A.carrier
  square_zero : square ≫ evalAt A.carrier (suspensionSquareVertex 0 0) = 𝟙 _
  isSuspensionSquare (x : A.carrier _⦋0⦌) :
    IsSuspensionSquare A.carrier (homOfVertex (square.app _ x))

/-- The suspension functor: the vertex `(1, 1)` of the suspension square. -/
def MaximalSuspension.suspension {A : WaldhausenQCat.{u}} (S : MaximalSuspension A) :
    A.carrier ⟶ A.carrier :=
  S.square ≫ evalAt A.carrier (suspensionSquareVertex 1 1)

/-- The colimit of the simplicial sets `A ⟶ A ⟶ A ⟶ ⋯`, in which each map is the suspension functor.
-/
def spHat {A : WaldhausenQCat.{u}} (S : MaximalSuspension A) : SSet.{u} :=
  colimit (Functor.ofSequence (X := fun _ => A.carrier) fun _ => S.suspension)

/-- The map from the first term `A` to the colimit. -/
def sigmaInfty {A : WaldhausenQCat.{u}} (S : MaximalSuspension A) : A.carrier ⟶ spHat S :=
  colimit.ι (Functor.ofSequence (X := fun _ => A.carrier) fun _ => S.suspension) 0

end SSet
