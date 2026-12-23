import Canon.CategoryTheory.Presentable.DGCategory
import Canon.CategoryTheory.Presentable.DGCategory.IndCompletion
import Canon.CategoryTheory.Presentable.DGCategory.TensorProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace AdditionalLemmas

open SSet

/-- **Linearity over a part `W` of the coefficients.** `V` acts on `M` and on `N`, and the homotopy
`η` compares `F (x m)` with `x (F m)` for `x` in `W`. It respects the associativity of the actions
for those `x` and `y` in `W` whose product lies in `W`, and the units if the unit of `V` lies in
`W`: these are the rules of `AdditionalLemmas.IsLinear` for the objects of `W`. -/
structure IsLinearOn.{u} {V M N : SSet.{u}} {μ : MonoidalData V} (W : V.Subcomplex)
    (A : μ.LeftAction M) (B : μ.LeftAction N) {F : M ⟶ N}
    (η : Homotopy ((W.ι ▷ M ≫ A.act) ≫ F) ((W : SSet.{u}) ◁ F ≫ W.ι ▷ N ≫ B.act)) : Prop where
  associativity (x y : V _⦋0⦌) (hx : x ∈ W.obj (op ⦋0⦌)) (hy : y ∈ W.obj (op ⦋0⦌))
    (hxy : μ.tensor.app (op ⦋0⦌) (x, y) ∈ W.obj (op ⦋0⦌)) (m : M _⦋0⦌) :
    edgeClass ((A.associator.component (x, y, m)).map F) ≫
        edgeClass (η.component (⟨x, hx⟩, A.act.app (op ⦋0⦌) (y, m))) ≫
          mapClass B.act (.id x) (η.component (⟨y, hy⟩, m)) =
      edgeClass (η.component (⟨_, hxy⟩, m)) ≫
        edgeClass (B.associator.component (x, y, F.app (op ⦋0⦌) m))
  unit (m : M _⦋0⦌) (h : (const μ.unit : M ⟶ V).app (op ⦋0⦌) m ∈ W.obj (op ⦋0⦌)) :
    edgeClass (η.component (⟨_, h⟩, m)) ≫ edgeClass (B.unitor.component (F.app (op ⦋0⦌) m)) =
      edgeClass ((A.unitor.component m).map F)

end AdditionalLemmas

namespace SSet

/-- The *heart* `C♥ = C^{≤0} ∩ C^{≥0}` of a t-structure (cohomological indexing): the full
sub-∞-category on the objects in both halves; `Vect♥`, `g-mod♥` in the standing convention.
See more: Raskin, W-algebras and Whittaker categories, §1.2, unnumbered.
Catalogue: rt-not-dg-category-conventions. -/
def TStructure.heart.{u} {X : SSet.{u}} (t : X.TStructure) : X.Subcomplex :=
  fullSubcomplex X fun x => t.le 0 x ∧ t.ge 0 x

/-- `Vect` over the field `k`, given by a characterisation: a presentable stable ∞-category with
a tensor product continuous in each variable and a t-structure whose heart `Vect♥` is
`ModuleCat k` (the ordinary category of vector spaces), the unit going to `k`; the unit is a
compact generator with `Map(𝟙, 𝟙[n])` connected for `n ≥ 1`, so `End(𝟙) = k` in degree `0`.
The carrier lives one universe up, in `SSet.{w + 1}`, as for `SpectraCategory`: a `w`-presentable
stable ∞-category with `w`-small simplices is zero (Freyd), so no smaller carrier is possible.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2),
§0.5.2(iv), unnumbered.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §1.5.2(v).
See more: Gaitsgory, Contractibility of the space of rational maps, §0.7.2, unnumbered.
Catalogue: rt-not-notation-vect-vect. -/
structure Vect.{w} (k : Type w) [Field k] where
  /-- The underlying ∞-category. -/
  carrier : SSet.{w + 1}
  /-- The tensor product of complexes, with unit `k`. -/
  monoidal : MonoidalData carrier
  isPresentable : IsPresentable.{w} carrier
  isStable : IsStable carrier
  continuous_left (x : carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (𝟙 carrier) (const x) ≫ monoidal.tensor)
  continuous_right (x : carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (const x) (𝟙 carrier) ≫ monoidal.tensor)
  /-- The standard t-structure. -/
  tStructure : carrier.TStructure
  /-- `Vect♥ ≃ k-mod`. -/
  heartEquiv : hoFunctor.obj tStructure.heart.toSSet ≌ ModuleCat.{w} k
  unit_mem_heart : monoidal.unit ∈ tStructure.heart.obj (op ⦋0⦌)
  /-- The unit is `k`. -/
  heartEquivUnit :
    heartEquiv.functor.obj ((hoFunctor.obj.equiv _).symm ⟨_, unit_mem_heart⟩) ≅ ModuleCat.of k k
  isCompactObject_unit : IsCompactObject.{w} monoidal.unit
  generates (c : carrier _⦋0⦌) : (∀ t : carrier _⦋0⦌, Relation.ReflTransGen (IsLoop carrier)
    monoidal.unit t → trivialFibrations (toUnit (homSpace carrier t c))) → IsZeroObject carrier c
  ext_vanishing (y : carrier _⦋0⦌) : Relation.TransGen (IsSuspension carrier) monoidal.unit y →
    Subsingleton (π₀ (homSpace carrier monoidal.unit y))

/-- `Vect` as a cocomplete DG category (an object of `DGCatCont`), acting on itself by the tensor
product; the standing convention's DG categories are the objects of
`DGCatCont V.carrier V.monoidal`.
See more: Raskin, W-algebras and Whittaker categories, §1.2, unnumbered.
Catalogue: rt-not-notation-vect-vect. -/
def Vect.toDGCatCont.{w} {k : Type w} [Field k] (V : Vect.{w} k) :
    DGCatCont.{w, w + 1} V.carrier V.monoidal where
  carrier := V.carrier
  isStable := V.isStable
  isCocomplete := V.isPresentable.2.1
  action := ⟨V.monoidal.tensor, V.monoidal.associator, V.monoidal.leftUnitor,
    ⟨V.monoidal.invertible.1, V.monoidal.invertible.2.1⟩⟩
  continuous_left := V.continuous_left
  continuous_right := V.continuous_right

/-- The *mapping complex* `Hom_C(c, -) : C ⟶ Vect` of an object `c` of a DG category (a module
`M` over coefficients `V`, in the source `V = Vect`): a right adjoint of `- · c : V ⟶ M` in the
homotopy 2-category. Its `0`-th space `Map_V(𝟙, Hom_C(c, c'))` is the mapping ∞-groupoid.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §1.5.2(vi).
Catalogue: rt-not-mapping-complex-viewed-object-vect-spectrum. -/
structure MonoidalData.LeftAction.MappingComplex.{u} {V : SSet.{u}} {μ : MonoidalData V}
    {M : SSet.{u}} (A : μ.LeftAction M) (c : M _⦋0⦌) where
  /-- The functor `Hom_C(c, -)`. -/
  hom : M ⟶ V
  quasicategory_coeff : V.Quasicategory
  quasicategory : M.Quasicategory
  /-- `- · c ⊣ Hom_C(c, -)`. -/
  adj : Bicategory.Adjunction (ObjectProperty.homMk (A.actOn c) :
    (⟨V, quasicategory_coeff⟩ : QCat) ⟶ ⟨M, quasicategory⟩) (ObjectProperty.homMk hom)

/-- `Maps_C(c, c') ∈ Vect`, the mapping complex from `c` to `c'`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §1.5.2(vi).
Catalogue: rt-not-mapping-complex-viewed-object-vect-spectrum. -/
noncomputable def MonoidalData.LeftAction.MappingComplex.obj.{u} {V : SSet.{u}}
    {μ : MonoidalData V} {M : SSet.{u}} {A : μ.LeftAction M} {c : M _⦋0⦌}
    (P : A.MappingComplex c) (c' : M _⦋0⦌) : V _⦋0⦌ :=
  P.hom.app _ c'

/-- The mapping ∞-category of `DGCat` (GR §10.3.4): `DGCat` has the objects of
`DGCatCont`, and all exact `Vect^{f.d.}`-linear functors, continuous or not: pairs `(F, η)` of an
exact `F` and an invertible `η : F(v · d) ≃ v · F(d)` for `v` in the compact part `V^c` of the
coefficients only (the action restricted along `V^c ⊂ V`), as in `DGCat^{non-cocmpl}`. `η` respects
the associativity and the units of the two actions, in the homotopy category of `C`
(`AdditionalLemmas.IsLinearOn`); higher coherence is not asked. For non-continuous `F`, linearity over
all of `V` would be strictly stronger. `DGCatCont ⊂ DGCat` is 1-full (restricting the linearity
to `V^c`), `DGCat ⊂ DGCat^{non-cocmpl}` full.
The ∞-category `DGCat` itself (its composition) is not formed; the passage for the mapping
∞-category `Funct_k(D, C)` is GR §10.3.5.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §10.3.4, unnumbered
(following Lemma 10.3.4).
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §10.3.5
(`Funct_k(D, C)`).
Catalogue: rt-def-dg-category-6. -/
noncomputable def DGCatCont.funct.{w, u} {V : SSet.{u}} {μ : MonoidalData V}
    (D C : DGCatCont.{w, u} V μ) :
    (functorComparisons ((compactObjects.{w} V).ι ▷ D.carrier ≫ D.action.act)
      ((compactObjects.{w} V).ι ▷ C.carrier ≫ C.action.act)).Subcomplex :=
  fullSubcomplex _ fun x => IsExact (functorComparisons.functor x) ∧
    Nonempty (functorComparisons.comparison x).InvStruct ∧
      ∃ η : Homotopy (((compactObjects.{w} V).ι ▷ D.carrier ≫ D.action.act) ≫
          functorComparisons.functor x)
        ((compactObjects.{w} V : SSet.{u}) ◁ functorComparisons.functor x ≫
          (compactObjects.{w} V).ι ▷ C.carrier ≫ C.action.act),
        yonedaEquiv (curry η.h) = (functorComparisons.comparison x).edge ∧
          AdditionalLemmas.IsLinearOn (compactObjects.{w} V) D.action C.action η

/-- An object of `DGCat_k`, the ∞-category of small idempotent-complete `k`-linear DG categories
and exact functors (`StableLinearCat.funct`): a `k`-linear stable ∞-category (closed under finite
limits and colimits) with small sets of simplices, idempotent complete.
This definition
keeps strict smallness: every set of simplices of `carrier` is `w`-small. Strict smallness is not
invariant under categorical equivalence: the chaotic nerve on `Type w` is equivalent to
`Δ[0]` and is the carrier of no `SmallDGCat`. The action (`MonoidalData.LeftAction`) and the
coefficients' `MonoidalData` are coherent to first order only (no higher coherence); the
∞-category `DGCat_k` (its composition)
is not formed. The coefficients `(V, μ)` are a parameter: users must instantiate them as `Vect^c`
(stable, with a zero object).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.2, unnumbered.
Catalogue: rt-not-∞-category-dgcat-k-small-dg-categories. -/
structure SmallDGCat.{w, u} (V : SSet.{u}) (μ : MonoidalData V) extends StableLinearCat V μ where
  small_obj (n : SimplexCategoryᵒᵖ) : Small.{w} (carrier.obj n)
  isIdempotentComplete : IsIdempotentComplete carrier

/-- The functor of the `i`-th variable, `C i ⟶ ∏ⱼ C j`, with the other coordinates those
of `x`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, Chapter 1, §6.1 and
§6.1.3, unnumbered.
Catalogue: rt-def-lurie-tensor-product. -/
noncomputable def piInsert.{u} {I : Type u} (C : I → SSet.{u}) (x : ∀ j, (C j) _⦋0⦌) (i : I) :
    C i ⟶ ∏ᶜ C := by
  classical
  exact Pi.lift fun j => if h : i = j then eqToHom (congrArg C h) else const (x j)

/-- `G : ∏ᵢ Cᵢ ⟶ E` is exact and continuous in each variable separately.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, Chapter 1, §6.1 and
§6.1.3, unnumbered.
Catalogue: rt-def-lurie-tensor-product. -/
def IsSeparatelyContinuousExact.{w, u} {I : Type u} {C : I → SSet.{u}} {E : SSet.{u}}
    (G : ∏ᶜ C ⟶ E) : Prop :=
  ∀ (x : ∀ j, (C j) _⦋0⦌) (i : I), IsContinuousExact.{w} (piInsert C x i ≫ G)

/-- The full sub-∞-category of `Fun(X, Y)` on the exact continuous functors.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, Chapter 1, §6.1 and
§6.1.3, unnumbered.
Catalogue: rt-def-lurie-tensor-product. -/
noncomputable def contExactFunctors.{w, u} (X Y : SSet.{u}) : ((ihom X).obj Y).Subcomplex :=
  fullSubcomplex _ fun F => IsContinuousExact.{w} (homOfVertex F)

/-- The *Lurie tensor product* `⊗ᵢ Cᵢ` of stable cocomplete ∞-categories: a stable cocomplete
`carrier` with `pair : ∏ᵢ Cᵢ ⟶ carrier` such that, for stable cocomplete `E`, precomposition with
`pair` is fully faithful on exact continuous functors `carrier ⟶ E`, with essential image the
functors exact and continuous in each variable separately (`pair` among them).
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, Chapter 1, §6.1 and
§6.1.3, unnumbered.
Catalogue: rt-def-lurie-tensor-product. -/
structure LurieTensorProduct.{w, u} {I : Type u} (C : I → SSet.{u}) where
  /-- The underlying ∞-category `⊗ᵢ Cᵢ`. -/
  carrier : SSet.{u}
  isStable : IsStable carrier
  isCocomplete : IsCocomplete.{w} carrier
  /-- The universal functor `(cᵢ) ↦ ⊠ᵢ cᵢ`. -/
  pair : ∏ᶜ C ⟶ carrier
  fullyFaithful (E : SSet.{u}) : IsStable E → IsCocomplete.{w} E →
    ∀ a b : (contExactFunctors.{w} carrier E : SSet.{u}) _⦋0⦌,
      IsWeakEquivalence (homSpace.map ((contExactFunctors.{w} carrier E).ι ≫ (pre pair).app E) a b)
  essImage (E : SSet.{u}) : IsStable E → IsCocomplete.{w} E → ∀ G : ∏ᶜ C ⟶ E,
    IsSeparatelyContinuousExact.{w} G ↔ ∃ F : carrier ⟶ E, IsContinuousExact.{w} F ∧
      ∃ H : Homotopy (pair ≫ F) G, H.ComponentwiseInvertible

end SSet
