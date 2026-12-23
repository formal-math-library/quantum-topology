import Canon.AlgebraicTopology.HomotopyColimit.BarFormula
import Canon.AlgebraicTopology.SimplicialCategory.Functor
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.Category.Cat.Op
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products

universe w v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace SimplexCategory

/-- The vertex inclusion `iε : Δ → Δ_{/[1]}`, `[n] ↦ ([n] → {ε} ⊆ [1])`; `iε*` restricts
a diagram on `Δ_{/[1]}` to `Δ`.
See more: Lurie, Higher Algebra, Definition 7.2.1.6.
Catalogue: ht-def-simplicial-homotopy-2. -/
@[simps]
def toOverVertex (ε : Fin 2) : SimplexCategory ⥤ Over ⦋1⦌ where
  obj n := Over.mk (const n ⦋1⦌ ε)
  map θ := Over.homMk θ rfl

end SimplexCategory

namespace SSet

/-- `δ*` on nerves: the nerve of the forgetful functor `Δ_{/[1]} → Δ` (opposite categories).
See more: Lurie, Higher Algebra, Definition 7.2.1.6.
Catalogue: ht-def-simplicial-homotopy-2. -/
def sliceForget : nerve (AsSmall.{u} (Over ⦋1⦌)ᵒᵖ) ⟶ nerve (AsSmall.{u} SimplexCategoryᵒᵖ) :=
  nerveMap (AsSmall.down ⋙ (Over.forget ⦋1⦌).op ⋙ AsSmall.up)

/-- `iε*` on nerves: the nerve of `iε : Δ → Δ_{/[1]}` (opposite categories).
See more: Lurie, Higher Algebra, Definition 7.2.1.6.
Catalogue: ht-def-simplicial-homotopy-2. -/
def vertexRestrict (ε : Fin 2) :
    nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ nerve (AsSmall.{u} (Over ⦋1⦌)ᵒᵖ) :=
  nerveMap (AsSmall.down ⋙ (SimplexCategory.toOverVertex ε).op ⋙ AsSmall.up)

/-- A *simplicial homotopy* from `X` to `Y`, simplicial objects of an ∞-category `C`: a morphism
`δ*X → δ*Y` in `Fun(N(Δ_{/[1]})ᵒᵖ, C)`, i.e. a map `δ*X ⊗ Δ[1] ⟶ C` with ends `δ*X`, `δ*Y`.
See more: Lurie, Higher Algebra, Definition 7.2.1.6.
Catalogue: ht-def-simplicial-homotopy-2. -/
@[nolint unusedArguments]
def SimplicialHomotopy {C : SSet.{u}} [Quasicategory C]
    (X Y : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ C) : Type u :=
  Homotopy (sliceForget ≫ X) (sliceForget ≫ Y)

/-- The end `iε* h : X → Y` of a simplicial homotopy `h : X ⇒ Y`, a morphism of
`Fun(N(Δ)ᵒᵖ, C)`: the homotopy `vertexRestrict ε ▷ Δ[1] ≫ h` (`iε* δ* = id`).
See more: Lurie, Higher Algebra, Definition 7.2.1.6.
Catalogue: ht-def-simplicial-homotopy-2. -/
@[simps]
noncomputable def SimplicialHomotopy.restrict (ε : Fin 2) {C : SSet.{u}} [Quasicategory C]
    {X Y : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ C} (h : SimplicialHomotopy X Y) :
    Homotopy X Y where
  h := vertexRestrict ε ▷ Δ[1] ≫ (show Homotopy _ _ from h).h
  h₀ := by rw [ι₀_comp_assoc, Homotopy.h₀]; rfl
  h₁ := by rw [ι₁_comp_assoc, Homotopy.h₁]; rfl
  rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact (hx : False).elim

end SSet

namespace CategoryTheory

namespace SimplicialCategory

open SimplicialCategory

variable {M : Type u} [Category.{v} M] [SimplicialCategory M]

/-- A *simplicial homotopy equivalence* `m ≃ n`: maps `f : m ⟶ n`, `g : n ⟶ m` with simplicial
homotopies (edges of the hom-objects) from `gf` to `1_m` and from `fg` to `1_n`.
Original citation: Riehl, Categorical Homotopy Theory, p. 42.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733.
Catalogue: ht-def-simplicial-homotopy-equivalence-2. -/
structure HomotopyEquiv (m n : M) where
  /-- The map `f : m ⟶ n`. -/
  hom : m ⟶ n
  /-- The homotopy inverse `g : n ⟶ m`. -/
  inv : n ⟶ m
  /-- A simplicial homotopy from `gf` to `1_m`. -/
  homInvHomotopy : SSet.Edge (homEquiv' m m (hom ≫ inv)) (homEquiv' m m (𝟙 m))
  /-- A simplicial homotopy from `fg` to `1_n`. -/
  invHomHomotopy : SSet.Edge (homEquiv' n n (inv ≫ hom)) (homEquiv' n n (𝟙 n))

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A *homotopy coherent natural transformation* `F ⇒ G` of homotopy coherent diagrams
`F, G : K ⟶ 𝔑C` in a simplicial category `C`: a diagram `K ⊗ Δ[1] ⟶ 𝔑C` restricting to `F`
and `G` (for `K = N A`, a homotopy coherent diagram of shape `A × 2`).
Original citation: Riehl, Categorical Homotopy Theory, §16.3.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
§7.2, prose between Theorem 7.2.2 and Corollary 7.2.3; Riehl, Homotopy coherent structures,
arXiv:1801.07404, Definition I.3.6; Loregian, Coend calculus, arXiv:1501.02503v6, Definition 7.2.17.
Catalogue: ht-def-homotopy-coherent-natural-transformation. -/
abbrev HomotopyCoherentNatTrans {K : SSet.{max u v}} (F G : K ⟶ SimplicialNerve C) :
    Type (max u v) :=
  SSet.Homotopy F G

variable (A : Type v) [SmallCategory A]

/-- The Bousfield–Kan colimit weight `a ↦ N(a/A)ᵒᵖ`: Dugger's `B_A`, `SSet.underNerveDiagram A`.
Original citation: Riehl, Categorical Homotopy Theory, §2.4.
See more: Cordier–Porter, Homotopy coherent category theory; Shulman, Homotopy limits and colimits and
enriched homotopy theory, arXiv:math/0610194, Definition 6.6.
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
abbrev bousfieldKanColimitWeight : Aᵒᵖ ⥤ SSet.{v} :=
  SSet.underNerveDiagram A

/-- The Bousfield–Kan limit weight `a ↦ N(A/a)`.
Original citation: Riehl, Categorical Homotopy Theory, §2.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 6.6, Remark 6.8, (6.9); §10 after Definition 10.2; Cordier–Porter, Homotopy coherent
category theory; Loregian, Coend calculus, arXiv:1501.02503, Theorem 4.2.5.
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
def bousfieldKanLimitWeight : A ⥤ SSet.{v} :=
  Over.mapFunctor A ⋙ nerveFunctor

variable {A}

/-- The simplicial set `sSet^{Aᵒᵖ}(N(−/A)ᵒᵖ, M(F−, m))` of homotopy coherent cocones under `F`
with nadir `m`, as a functor of `m`.
Original citation: Riehl, Categorical Homotopy Theory, §2.4.
See more: Cordier–Porter, Homotopy coherent category theory; Shulman, Homotopy limits and colimits and
enriched homotopy theory, arXiv:math/0610194, Definition 6.6.
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
noncomputable def homotopyCoherentCocones (F : A ⥤ M) : M ⥤ SSet.{v} :=
  (sHomFunctor M).flip ⋙ (Functor.whiskeringLeft _ _ _).obj F.op ⋙
    (sHomFunctor (DiagramCategory SSet.{v} Aᵒᵖ)).obj
      (op (show DiagramCategory SSet.{v} Aᵒᵖ from bousfieldKanColimitWeight A))

/-- The simplicial set `sSet^A(N(A/−), M(m, F−))` of homotopy coherent cones over `F` with
summit `m`, as a functor of `m`.
Original citation: Riehl, Categorical Homotopy Theory, §2.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 6.6, Remark 6.8, (6.9); §10 after Definition 10.2; Cordier–Porter, Homotopy coherent
category theory; Loregian, Coend calculus, arXiv:1501.02503, Theorem 4.2.5.
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
noncomputable def homotopyCoherentCones (F : A ⥤ M) : Mᵒᵖ ⥤ SSet.{v} :=
  sHomFunctor M ⋙ (Functor.whiskeringLeft _ _ _).obj F ⋙
    (sHomFunctor (DiagramCategory SSet.{v} A)).obj
      (op (show DiagramCategory SSet.{v} A from bousfieldKanLimitWeight A))

/-- A *classical homotopy colimit* of `F`: an object representing homotopy coherent cocones,
`M(hocolim F, m) ≅ hcCocones(F, m)` naturally in `m`.
Original citation: Riehl, Categorical Homotopy Theory, §2.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 6.6, Remark 6.8, (6.9); §10 after Definition 10.2; Cordier–Porter, Homotopy coherent
category theory; Loregian, Coend calculus, arXiv:1501.02503, Theorem 4.2.5.
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
structure ClassicalHomotopyColimit (F : A ⥤ M) where
  /-- The homotopy colimit. -/
  pt : M
  /-- The representing isomorphism. -/
  iso : (sHomFunctor M).obj (op pt) ≅ homotopyCoherentCocones F

/-- A *classical homotopy limit* of `F`: an object representing homotopy coherent cones,
`M(m, holim F) ≅ hcCones(m, F)` naturally in `m`.
Original citation: Riehl, Categorical Homotopy Theory, §2.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 6.6, Remark 6.8, (6.9); §10 after Definition 10.2; Cordier–Porter, Homotopy coherent
category theory; Loregian, Coend calculus, arXiv:1501.02503, Theorem 4.2.5.
Catalogue: ht-def-homotopy-colimit-homotopy-limit-2. -/
structure ClassicalHomotopyLimit (F : A ⥤ M) where
  /-- The homotopy limit. -/
  pt : M
  /-- The representing isomorphism. -/
  iso : (sHomFunctor M).flip.obj pt ≅ homotopyCoherentCones F

end SimplicialCategory

/-- The *pointwise tensor* on `M^D` for a tensor `T : SSet ⥤ M ⥤ M`: `(K ⊗ X)(d) = K ⊗ X(d)`.
Original citation: Riehl, Categorical Homotopy Theory, Remark 3.8.2.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Example 5.1.8; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194.
Catalogue: ht-def-pointwise-tensor-on-a-diagram-category-versus-the-preferred. -/
def Functor.pointwiseTensor {M : Type u} [Category.{v} M] (T : SSet.{w} ⥤ M ⥤ M)
    (D : Type*) [Category D] : SSet.{w} ⥤ (D ⥤ M) ⥤ D ⥤ M :=
  T ⋙ whiskeringRight D M M

/-- The *preferred tensor* of Riehl's Exercise 3.7.18 on simplicial objects, a bifunctor
`(K, X) ↦ K ⊗ X` with `(K ⊗ X)_n = K_n · X_n = ∐_{K_n} X_n` and structure maps `θ* ⊗ θ*`; a map
`f : K ⟶ K'` acts by `f_n` on summands, a map `g : X ⟶ Y` by `g_n` on each summand.
Original citation: Riehl, Categorical Homotopy Theory, Remark 3.8.2.
See more: Riehl–Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, Example 5.1.8; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194.
Catalogue: ht-def-pointwise-tensor-on-a-diagram-category-versus-the-preferred. -/
@[simps]
noncomputable def SimplicialObject.levelwiseTensor {M : Type u} [Category.{v} M]
    [HasCoproducts.{w} M] : SSet.{w} ⥤ SimplicialObject M ⥤ SimplicialObject M where
  obj K :=
    { obj X :=
        { obj n := ∐ fun _ : K.obj n => X.obj n
          map θ := Sigma.map' (K.map θ) fun _ => X.map θ
          map_id n := by
            ext
            simp only [Functor.map_id, Sigma.ι_comp_map', id_apply, Category.id_comp,
              Category.comp_id]
          map_comp θ θ' := by
            ext
            simp only [Functor.map_comp, Sigma.ι_comp_map', comp_apply, Category.assoc,
              Sigma.ι_comp_map'_assoc] }
      map g :=
        { app n := Sigma.map' id fun _ => g.app n
          naturality n n' θ := by
            ext
            simp only [Sigma.map'_id, Sigma.ι_comp_map'_assoc, Sigma.ι_map,
              NatTrans.naturality_assoc, Sigma.ι_map_assoc, Sigma.ι_comp_map'] }
      map_id X := by
        ext
        simp only [NatTrans.id_app, Sigma.map'_id, Sigma.map_id, Category.comp_id]
      map_comp g g' := by
        ext
        simp only [NatTrans.comp_app, Sigma.map'_id, Sigma.ι_map, Category.assoc,
          Sigma.ι_map_assoc] }
  map f :=
    { app X :=
        { app n := Sigma.map' (f.app n) fun _ => 𝟙 _
          naturality n n' θ := by
            ext
            simp only [Sigma.map'_id, Sigma.ι_comp_map'_assoc, Sigma.ι_comp_map',
              NatTrans.naturality_apply, Category.id_comp] }
      naturality X Y g := by
        ext
        simp only [Sigma.map'_id, NatTrans.comp_app, Sigma.ι_map_assoc, Sigma.ι_comp_map',
          Category.id_comp, Sigma.ι_comp_map'_assoc, Sigma.ι_map] }
  map_id K := by
    ext
    simp only [Sigma.map'_id, NatTrans.id_app, Sigma.ι_comp_map', id_apply, Category.id_comp,
      Category.comp_id]
  map_comp f f' := by
    ext
    simp only [Sigma.map'_id, NatTrans.comp_app, Sigma.ι_comp_map', comp_apply,
      Category.id_comp, Sigma.ι_comp_map'_assoc]

end CategoryTheory
