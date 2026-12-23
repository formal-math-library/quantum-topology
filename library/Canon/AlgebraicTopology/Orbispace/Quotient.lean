import Canon.AlgebraicTopology.Orbispace.Basic
import Canon.CategoryTheory.Action.OrbitCategory

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory

noncomputable section

namespace CategoryTheory.OrbitCategory

/-- The orbit `G/H`, as a vertex of the nerve `N(Orbit(G))` in the universe of `S`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.2.10.
Catalogue: ht-def-g-space-genuine-equivariant-space. -/
def vertex {G : Type u} [Group G] (H : Subgroup G) :
    (nerve (AsSmall.{u + 1} (OrbitCategory G))) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj (of H))

/-- The free orbit `G = {e}\G`, spanning the full subcategory `BG ⊆ Orbit(G)`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 3.2.11.
Catalogue: ht-con-forgetful-functor-from-g-spaces-to-spaces-notation-x-hg-x-hg. -/
def freeOrbit (G : Type u) [Group G] : ObjectProperty (OrbitCategory G) := fun X => X.subgroup = ⊥

/-- The orbits `H\G` with `H` abelian, spanning `Orbit(G)^ab`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Construction 3.2.16,
embedded definition.
Catalogue: ht-def-abelian-orbit-category-orbit-g-ab. -/
def isAbelian (G : Type u) [Group G] : ObjectProperty (OrbitCategory G) :=
  fun X => IsMulCommutative X.subgroup

variable (G : Type u) [Group G] (X : Type u) [TopologicalSpace X] [MulAction G X]

/-- The diagram `Orbit(G)ᵒᵖ ⥤ Top`, `H\G ↦ Hom_G(H\G, X)` (the `G`-maps, as a subspace of
`X^{G/H}`; it is `X^H` for a continuous action), with precomposition on morphisms.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.2.13.
Catalogue: ht-con-singular-g-space-functor-sing-g-x-of-a-topological-g-space. -/
def equivariantMaps [ContinuousConstSMul G X] : (OrbitCategory G)ᵒᵖ ⥤ TopCat.{u} where
  obj H := TopCat.of {φ : G ⧸ H.unop.subgroup → X // ∀ (g : G) q, φ (g • q) = g • φ q}
  map f := TopCat.ofHom
    { toFun := fun φ => ⟨fun q => φ.1 ((InducedCategory.homEquiv f.unop).hom q), fun g q =>
        (congrArg φ.1 (ConcreteCategory.congr_hom
          ((InducedCategory.homEquiv f.unop).comm g) q)).trans (φ.2 g _)⟩
      continuous_toFun := by
        refine .subtype_mk (continuous_pi fun q => ?_) _
        first | fun_prop | exact (continuous_apply _).comp continuous_subtype_val }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- `Sing^G_•(X)` as a strict diagram `Orbit(G)ᵒᵖ ⥤ SSet`, `H\G ↦ Sing_•(X^H)`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.2.13.
Catalogue: ht-con-singular-g-space-functor-sing-g-x-of-a-topological-g-space. -/
def singularDiagram [ContinuousConstSMul G X] : (OrbitCategory G)ᵒᵖ ⥤ SSet.{u} :=
  equivariantMaps G X ⋙ TopCat.toSSet

end CategoryTheory.OrbitCategory

/-- The abelian orbit category `Orbit(G)^ab ⊆ Orbit(G)`, the full subcategory on `H\G`, `H` abelian.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Construction 3.2.16,
embedded definition.
Catalogue: ht-def-abelian-orbit-category-orbit-g-ab. -/
abbrev CategoryTheory.AbelianOrbitCategory (G : Type u) [Group G] : Type u :=
  (OrbitCategory.isAbelian G).FullSubcategory

namespace SSet

variable (G : Type u) [Group G]

/-- The ∞-category of `G`-spaces `S^G = Fun(N(Orbit(G))ᵒᵖ, S)`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.2.10.
Catalogue: ht-def-g-space-genuine-equivariant-space. -/
abbrev gSpaces : SSet.{u + 1} := presheaves.{u} (nerve (AsSmall.{u + 1} (OrbitCategory G)))

/-- A `G`-space: a functor `N(Orbit(G))ᵒᵖ ⟶ S`, i.e. a vertex of `S^G`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 3.2.10.
Catalogue: ht-def-g-space-genuine-equivariant-space. -/
abbrev GSpace : Type (u + 1) := (gSpaces G) _⦋0⦌

/-- The fixed-point functor `S^G ⟶ S`, `Y ↦ Y^H`: evaluation at the orbit `H\G`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.2.15.
Catalogue: ht-not-fixed-points-y-h-of-a-g-space. -/
def gSpaces.fixedPoints (H : Subgroup G) : gSpaces G ⟶ kanComplexNerve.{u} :=
  evalAt _ (opObjEquiv.symm (OrbitCategory.vertex H))

/-- The fixed points `Y^H ∈ S` of a `G`-space `Y`, its value at `H\G`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.2.15.
Catalogue: ht-not-fixed-points-y-h-of-a-g-space. -/
def GSpace.fixedPoints {G : Type u} [Group G] (Y : GSpace G) (H : Subgroup G) :
    kanComplexNerve.{u} _⦋0⦌ :=
  (gSpaces.fixedPoints G H).app _ Y

/-- Restriction `S^G ⟶ Fun(N(P)ᵒᵖ, S)` to the full subcategory `P ⊆ Orbit(G)`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 3.2.11.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Construction 3.2.16.
Catalogue: ht-con-forgetful-functor-from-g-spaces-to-spaces-notation-x-hg-x-hg,
ht-con-orbispace-quotient. -/
def gSpaces.restrict (P : ObjectProperty (OrbitCategory G)) :
    gSpaces G ⟶ presheaves.{u} (nerve (AsSmall.{u + 1} P.FullSubcategory)) :=
  (pre (opFunctor.map (nerveMap (AsSmall.down ⋙ P.ι ⋙ AsSmall.up)))).app _

/-- The forgetful functor `S^G ⟶ S`: restriction to `BG`, then evaluation at `{e}\G`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 3.2.11.
Catalogue: ht-con-forgetful-functor-from-g-spaces-to-spaces-notation-x-hg-x-hg. -/
def gSpaces.forget : gSpaces G ⟶ kanComplexNerve.{u} :=
  gSpaces.restrict G (OrbitCategory.freeOrbit G) ≫
    evalAt _ (opObjEquiv.symm (nerveEquiv.symm (AsSmall.up.obj ⟨OrbitCategory.of ⊥, rfl⟩)))

variable {G}

/-- The underlying `G`-equivariant object `X|_{BG} : N(BG)ᵒᵖ ⟶ S` of a `G`-space.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 3.2.11.
Catalogue: ht-con-forgetful-functor-from-g-spaces-to-spaces-notation-x-hg-x-hg. -/
def GSpace.toEquivariant (X : GSpace G) :
    (nerve (AsSmall.{u + 1} (OrbitCategory.freeOrbit G).FullSubcategory)).op ⟶
      kanComplexNerve.{u} :=
  homOfVertex ((gSpaces.restrict G _).app _ X)

/-- `c` exhibits its apex as the homotopy orbits `X_hG`: a colimit cocone of `X|_{BG}`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 3.2.11.
Catalogue: ht-con-forgetful-functor-from-g-spaces-to-spaces-notation-x-hg-x-hg. -/
def GSpace.IsHomotopyOrbits (X : GSpace G) (c : (coconeSpace X.toEquivariant) _⦋0⦌) : Prop :=
  IsColimitCocone c

/-- `c` exhibits its apex as the homotopy fixed points `X^hG`: a limit cone of `X|_{BG}`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 3.2.11.
Catalogue: ht-con-forgetful-functor-from-g-spaces-to-spaces-notation-x-hg-x-hg. -/
def GSpace.IsHomotopyFixedPoints (X : GSpace G) (c : (coneSpace X.toEquivariant) _⦋0⦌) : Prop :=
  IsLimitCone c

/-- A `G`-space is *finite* if it lies in the closure of the orbits `H\G` (via the Yoneda datum
`Y`) under colimits of diagrams indexed by finite simplicial sets.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 3.2.12, embedded definition.
Catalogue: ht-def-finite-g-space. -/
inductive GSpace.IsFinite (Y : YonedaEmbedding.{u} (nerve (AsSmall.{u + 1} (OrbitCategory G)))) :
    GSpace G → Prop
  /-- Every orbit `H\G` is finite. -/
  | orbit (H : Subgroup G) : IsFinite Y (Y.yo.app _ (OrbitCategory.vertex H))
  /-- A colimit of a finite diagram of finite `G`-spaces is finite. -/
  | colimit {K : SSet.{u + 1}} [K.Finite] (p : K ⟶ gSpaces G) (c : (coconeSpace p) _⦋0⦌) :
      (∀ k : K _⦋0⦌, IsFinite Y (p.app _ k)) → IsColimitCocone c → IsFinite Y (coconeApex c)

variable (G) in
/-- `S^G_ab ⊆ S^G`: the full subcategory of `G`-spaces `X` with `X^H = ∅` for nonabelian `H`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Proposition 3.3.13,
embedded definition.
Catalogue: ht-def-g-spaces-with-abelian-isotropy-s-g-ab. -/
def gSpacesAbelianIsotropy : (gSpaces G).Subcomplex :=
  fullSubcomplex _ fun X => ∀ H : Subgroup G, ¬ IsMulCommutative H →
    IsEmpty ((EnrichedFunctor.obj (GSpace.fixedPoints X H) ⟨⟨0⟩⟩).obj _⦋0⦌)

/-- The orbispace quotient `X//G = Q_!(R X)`: `Q : N(Orbit(G)^ab) ⟶ T` with `Q ≃ colim_{BG} ∘ y`,
witnessed by a natural family of colimit cocones from the restriction to `BG` of the orbit `S`
(via the Yoneda datum `Y`) to `Q(S) = S_hG`, and `obj` with unit `unit : R X ⟶ obj ∘ Qᵒᵖ` a left
Kan extension of `R X = X|_{Orbit(G)^ab}` along `Qᵒᵖ`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Construction 3.2.16.
Catalogue: ht-con-orbispace-quotient. -/
structure GSpace.OrbispaceQuotient [Finite G]
    (Y : YonedaEmbedding.{u} (nerve (AsSmall.{u + 1} (OrbitCategory G)))) (X : GSpace G) where
  /-- The functor `Q : Orbit(G)^ab ⟶ T`, `S ↦ S_hG`. -/
  quotientMap : nerve (AsSmall.{u + 1} (AbelianOrbitCategory G)) ⟶
    (finiteAbelianClassifyingSpaces.{u} : SSet.{u + 1})
  /-- The natural family of cocones `y(S)|_{BG} ⟶ Q(S)`, a map
  `Δ¹ × N(Orbit(G)^ab) × N(BG)ᵒᵖ ⟶ S` in curried form. -/
  cocones : nerve (AsSmall.{u + 1} (AbelianOrbitCategory G)) ⟶
    (ihom (nerve (AsSmall.{u + 1} (OrbitCategory.freeOrbit G).FullSubcategory)).op).obj
      (sHom Δ[1] kanComplexNerve.{u})
  /-- At `0` the family is the restricted Yoneda family `(S, b) ↦ y(S)|_{BG}(b)`. -/
  cocones_zero : cocones ≫ (ihom _).map (kanComplexNerve.evVertex 0) =
    nerveMap (AsSmall.down ⋙ (OrbitCategory.isAbelian G).ι ⋙ AsSmall.up) ≫ Y.yo ≫
      gSpaces.restrict G (OrbitCategory.freeOrbit G) ≫
        (ihom _).map kanComplexNerve.toEHomStdSimplexZero
  /-- At `1` the family is `Q ∘ pr₁`, constant in `N(BG)ᵒᵖ`. -/
  cocones_one : cocones ≫ (ihom _).map (kanComplexNerve.evVertex 1) =
    quotientMap ≫ Subcomplex.ι _ ≫ curry (snd _ _ ≫ kanComplexNerve.toEHomStdSimplexZero)
  /-- Each component of the family is a colimit cocone of the restriction of `S` to `BG`, with
  apex `Q(S)`. -/
  quotientMap_obj (S : AbelianOrbitCategory G) :
    ∃ c : (coconeSpace (GSpace.toEquivariant (Y.yo.app _ (OrbitCategory.vertex S.obj.subgroup))))
      _⦋0⦌, IsColimitCocone c ∧
      coconeApex c = (quotientMap ≫ Subcomplex.ι _).app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (AsSmall.up.obj S)) ∧
      (pullback.fst (lift ((ihom _).map (kanComplexNerve.evVertex 0))
          ((ihom _).map (kanComplexNerve.evVertex 1))) _).app (Opposite.op ⦋0⦌) c =
        cocones.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj S))
  /-- The orbispace `X//G`. -/
  obj : Orbispace.{u}
  /-- The unit `R X ⟶ (X//G) ∘ Qᵒᵖ`, a map `Δ¹ × N(Orbit(G)^ab)ᵒᵖ ⟶ S`. -/
  unit : Δ[1] ⊗ (nerve (AsSmall.{u + 1} (AbelianOrbitCategory G))).op ⟶ kanComplexNerve.{u}
  /-- `(obj, unit)` is an initial vertex of the comma `R X ↓ (Qᵒᵖ)^*`. -/
  isLeftKanExtension : ∃ v : (comma (curry (fst _ Δ[0] ≫
      homOfVertex ((gSpaces.restrict G (OrbitCategory.isAbelian G)).app _ X)) :
        Δ[0] ⟶ sHom (nerve (AsSmall.{u + 1} (AbelianOrbitCategory G))).op kanComplexNerve.{u})
      (eHomWhiskerRight SSet (opFunctor.map quotientMap) kanComplexNerve.{u})) _⦋0⦌,
    yonedaEquiv.symm v ≫ comma.toArrow _ _ =
        curry (curry (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ unit)) ∧
      yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ snd _ _ = curry (fst _ Δ[0] ≫ homOfVertex obj) ∧
      IsHomInitial _ v

end SSet
