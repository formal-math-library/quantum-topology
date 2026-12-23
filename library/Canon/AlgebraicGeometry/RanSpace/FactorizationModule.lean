import Canon.AlgebraicGeometry.RanSpace.DScheme
import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.LaxUnital
import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.MarkedFamily
import Canon.InfinityCat.CompactlyGenerated
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.AlgebraicTopology.DoldKan.Equivalence

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable (k : Type u) [CommRing k]

/-- The functor of *chains with coefficients in `k`*, `S ↦ C_•(S, k)`, from spaces to
`Vect^{≤0}`: the normalized chain complex `N(k[S])` of the free simplicial `k`-module on `S`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §10.2.4, unnumbered.
Catalogue: rt-def-chains-coefficients-ring. -/
noncomputable def chains : SSet.{u} ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (ModuleCat.free k) ⋙ Abelian.DoldKan.N

/-- The *Dold–Kan functor* `Vect^{≤0} → Spc`: the inverse `Γ` of the Dold–Kan equivalence, then
the underlying simplicial set.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §10.2.4, unnumbered.
Catalogue: rt-def-chains-coefficients-ring. -/
noncomputable def doldKan : ChainComplex (ModuleCat.{u} k) ℕ ⥤ SSet.{u} :=
  Abelian.DoldKan.Γ ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (forget (ModuleCat k))

/-- Dold–Kan is right adjoint to chains with coefficients in `k`: `C_•(-, k) ⊣ Dold–Kan`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §10.2.4, unnumbered.
Catalogue: rt-def-chains-coefficients-ring. -/
noncomputable def chainsAdjunction : chains k ⊣ doldKan k :=
  ((ModuleCat.adj k).whiskerRight SimplexCategoryᵒᵖ).comp
    Abelian.DoldKan.equivalence.toAdjunction

open ComplementaryLemmas

variable {P : Type u} {V : PresentableBase.{w, u}}

/-- A factorization category is *compactly generated* if it is so as a sheaf of categories over
Ran: every fibre `C_S` over a point `S` of Ran (a nonempty finite set) is compactly generated.
See more: GLC II (Kac–Moody localization and the FLE), §B.11.10.
Catalogue: rt-def-compactly-generated-factorization-category-automatic-factori. -/
def UnitalFactorizationCategory.IsCompactlyGenerated (C : LaxFactorizationCategory P V) : Prop :=
  ∀ S : Finset P, S.Nonempty → InfinityCat.IsCompactlyGenerated.{w} (C.obj S).obj

/-- A factorization functor `Φ` *preserves compactness*: every `Φ_S`, `S` a point of Ran, sends
compact objects to compact objects (so that `Φ^R` is a functor of sheaves of categories).
See more: GLC II (Kac–Moody localization and the FLE), §B.11.10.
Catalogue: rt-def-compactly-generated-factorization-category-automatic-factori. -/
def FactorizationFunctor.PreservesCompactness {C₁ C₂ : LaxFactorizationCategory P V}
    (Φ : FactorizationFunctor C₁ C₂) : Prop :=
  ∀ S : Finset P, S.Nonempty → ∀ x : (C₁.obj S).obj _⦋0⦌,
    IsCompactObject.{w} x → IsCompactObject.{w} ((Φ.app S).hom.app _ x)

section ModuleCategories

open InfinityCat

variable {A A₁ A₂ : UnitalFactorizationCategory P V} {z : Finset P}

variable (A z) in
/-- A unital *factorization module category* `C` over `A` at the finite set `z`: presentable
infinity-categories `C_T` over `V` for `T ⊇ z`, with equivalences `A_S ⊗ C_T ≃ C_{S ∪ T}` for `S` disjoint
from `T`, and functors `C_T → C_T'` that insert the unit for `T ⊆ T'`, compatible in all degrees.  These
are one map to the operad of presentable infinity-categories over `V`, on the finite families of finite
sets with a marked member that contains `z`, or none, where the value is that of `A`.
See more: GLC II (Kac–Moody localization and the FLE), §B.12.1, (B.42).
See more: GLC II (Kac–Moody localization and the FLE), §C.14.1–C.14.2.
Catalogue: rt-def-functor-between-factorization-module-categories-compatible-f. -/
structure FactorizationModuleCategory where
  /-- The map `(S₁, …, T, …, Sₙ) ↦ (A_{S₁}, …, C_T, …, A_{Sₙ})`. -/
  toMap : SSet.uliftFunctor.{u + 1, u}.obj (nerve (MarkedFamily z)) ⟶
    (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1})
  /-- A family goes to a family with the same indices. -/
  toMap_proj : toMap ≫ commutativeModulesOver.proj PrLTensor.proj V =
    SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.toFamilies z ≫ PointFamily.toNFin P) ≫ NFin.ofULift
  /-- Without a marked member the value is that of `A`. -/
  toMap_unmarked : SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.ofFamilies z) ≫ toMap = A.toMap
  /-- `A_S ⊗ C_T ≃ C_{S ∪ T}` for disjoint `S` and `T`. -/
  isCoCartesianEdge (e : (nerve (MarkedFamily z)) _⦋1⦌) :
    PointFamily.IsUnionEdge ((MarkedFamily.toFamilies z).app _ e) →
      IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj V) (toMap.app _ ⟨e⟩)

variable (A z) in
/-- The *vacuum* factorization module category `A^{fact_z}` over `A` at `z`, with `C_T = A_T`.
See more: GLC II (Kac–Moody localization and the FLE), §B.12.4.
Catalogue: rt-def-functor-between-factorization-module-categories-compatible-f. -/
noncomputable def FactorizationModuleCategory.vacuum : FactorizationModuleCategory A z where
  toMap := SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.toFamilies z) ≫ A.toMap
  toMap_proj := by
    rw [Category.assoc, A.toMap_proj]
    rfl
  toMap_unmarked := rfl
  isCoCartesianEdge _ := A.isCoCartesianEdge_of_isUnionEdge _

/-- A map over a base respects the parts that are cut out by a condition on edges of the base. -/
theorem range_edgeSubcomplex_le {X Y N : SSet.{u}} {p : X ⟶ N} {q : Y ⟶ N} (Q : Set (N _⦋1⦌))
    (F : X ⟶ Y) (h : F ≫ q = p) :
    Subcomplex.range ((InfinityCat.edgeSubcomplex X {e | p.app _ e ∈ Q}).ι ≫ F) ≤
      InfinityCat.edgeSubcomplex Y {e | q.app _ e ∈ Q} := by
  subst h
  rintro Δ _ ⟨x, rfl⟩ e
  exact (congrArg (fun y => q.app _ y ∈ Q) (NatTrans.naturality_apply F e.op x.1)).mp (x.2 e)

namespace FactorizationModuleCategory

variable (C : FactorizationModuleCategory A z)

/-- The diagram that takes a family to the product of the infinity-categories of its members. -/
noncomputable def diagram :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (MarkedFamily z)) ⟶ CatInfty.{u} :=
  C.toMap ≫ ((commutativeModulesOver PrLTensor.proj V).ι ≫ commutativeModules.forget PrLTensor.proj) ≫
    PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The total infinity-category of a factorization module category: an object is a family with at most
one marked member, with an object of the infinity-category of each member. -/
noncomputable def total : SSet.{u} :=
  catElements C.diagram

/-- The projection of the total infinity-category to the families. -/
noncomputable def proj : C.total ⟶ nerve (MarkedFamily z) :=
  catElements.proj C.diagram

theorem diagram_unmarked :
    SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.ofFamilies z) ≫ C.diagram = A.diagram := by
  rw [diagram, ← Category.assoc, C.toMap_unmarked]
  simp only [LaxFactorizationCategory.diagram, LaxFactorizationCategory.toPresentable, Category.assoc]

/-- The inclusion of the total infinity-category of `A`, as the part without a marked member. -/
noncomputable def unmarked : A.total ⟶ C.total :=
  eqToHom (congrArg catElements C.diagram_unmarked.symm) ≫
    elementsPull CatObj.forget (MarkedFamily.ofFamilies z) C.diagram

theorem unmarked_proj : C.unmarked ≫ C.proj = A.proj ≫ MarkedFamily.ofFamilies z := by
  have h : ∀ {D : SSet.uliftFunctor.{u + 1, u}.obj (nerve (PointFamily P)) ⟶ CatInfty.{u}}
      (h : SSet.uliftFunctor.{u + 1, u}.map (MarkedFamily.ofFamilies z) ≫ C.diagram = D),
      (eqToHom (congrArg catElements h.symm) ≫
        elementsPull CatObj.forget (MarkedFamily.ofFamilies z) C.diagram) ≫ C.proj =
          catElements.proj D ≫ MarkedFamily.ofFamilies z := by
    rintro _ rfl
    exact congrArg (· ≫ C.proj)
      (Category.id_comp (elementsPull CatObj.forget (MarkedFamily.ofFamilies z) C.diagram))
  exact h C.diagram_unmarked

/-- The part of the total infinity-category over the morphisms that join disjoint sets. -/
noncomputable def unions : C.total.Subcomplex :=
  InfinityCat.edgeSubcomplex C.total
    {e | PointFamily.IsUnionEdge ((C.proj ≫ MarkedFamily.toFamilies z).app _ e)}

theorem unmarked_proj_toFamilies : C.unmarked ≫ C.proj ≫ MarkedFamily.toFamilies z = A.proj := by
  rw [← Category.assoc, C.unmarked_proj, Category.assoc, MarkedFamily.ofFamilies_toFamilies,
    Category.comp_id]

theorem range_unmarked_le : Subcomplex.range (A.unions.ι ≫ C.unmarked) ≤ C.unions :=
  range_edgeSubcomplex_le PointFamily.IsUnionEdge C.unmarked C.unmarked_proj_toFamilies

end FactorizationModuleCategory

/-- A *functor compatible with factorization* `Φm : C₁ → C₂` over a factorization functor `Φ : A₁ → A₂`:
functors `Φm_T : C₁_T → C₂_T` over `V` that preserve small colimits, with equivalences
`Φm(a ⊠ c) ≃ Φ(a) ⊠ Φm(c)`, compatible in all degrees.  These are one functor of the parts of the total
infinity-categories over the morphisms that join disjoint sets, which carries products to products and
is `Φ` on the families without a marked member.
See more: GLC II (Kac–Moody localization and the FLE), §B.12.10.
Catalogue: rt-def-functor-between-factorization-module-categories-compatible-f. -/
structure FactorizationModuleFunctor
    (Φ : FactorizationFunctor A₁.toLaxFactorizationCategory A₂.toLaxFactorizationCategory)
    (C₁ : FactorizationModuleCategory A₁ z) (C₂ : FactorizationModuleCategory A₂ z) where
  /-- The functor on families of objects. -/
  toMap : (C₁.unions : SSet.{u}) ⟶ C₂.unions
  toMap_proj : toMap ≫ C₂.unions.ι ≫ C₂.proj = C₁.unions.ι ≫ C₁.proj
  /-- Without a marked member the functor is `Φ`. -/
  toMap_unmarked : Subcomplex.lift (A₁.unions.ι ≫ C₁.unmarked) C₁.range_unmarked_le ≫ toMap =
    Φ.toMap ≫ Subcomplex.lift (A₂.unions.ι ≫ C₂.unmarked) C₂.range_unmarked_le
  /-- `Φm(a ⊠ c) ≃ Φ(a) ⊠ Φm(c)`. -/
  isCoCartesianEdge (e : (C₁.unions : SSet.{u}) _⦋1⦌) : IsCoCartesianEdge C₁.proj e.1 →
    IsCoCartesianEdge C₂.proj (toMap.app _ e).1
  preservesSmallColimits {T : Finset P} (h : z ⊆ T) :
    PreservesSmallColimits.{w} (fibreMap toMap toMap_proj (MarkedFamily.pt h))

end ModuleCategories

variable [DecidableEq P]

/-- `Ran_z^⊆`, the points `T ⊇ z` of Ran.
See more: GLC II (Kac–Moody localization and the FLE), §B.12.10.
Catalogue: rt-def-functor-between-factorization-module-categories-compatible-f. -/
abbrev RanUnder (z : Finset P) : Type u := {T : Finset P // z ⊆ T}

/-- `S ∪ T ∈ Ran_z^⊆` for `T ∈ Ran_z^⊆`.
See more: GLC II (Kac–Moody localization and the FLE), §B.12.10.
Catalogue: rt-def-functor-between-factorization-module-categories-compatible-f. -/
def RanUnder.union {z : Finset P} (S : Finset P) (T : RanUnder z) : RanUnder z :=
  ⟨S ∪ T.1, T.2.trans Finset.subset_union_right⟩

end SSet

namespace AlgebraicGeometry

/-- The prestack `X^I = ∏_{i ∈ I} X`.
See more: AGKRRV, The stack of local systems with restricted variation, §15.1.1, (15.1)–(15.2). -/
noncomputable abbrev prestackPow (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) (I : Type u) :
    AffineScheme.{u}ᵒᵖ ⥤ Type u :=
  ∏ᶜ fun _ : I => X

/-- The diagonal `Δ_ψ : X^J → X^I`, `(x_j) ↦ (x_{ψ i})`, of `ψ : I → J`.
See more: AGKRRV, The stack of local systems with restricted variation, §15.1.1, (15.1)–(15.2). -/
noncomputable def prestackDiag (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) {I J : Type u} (ψ : I → J) :
    prestackPow X J ⟶ prestackPow X I :=
  Pi.lift fun i => Pi.π (fun _ : J => X) (ψ i)

end AlgebraicGeometry
