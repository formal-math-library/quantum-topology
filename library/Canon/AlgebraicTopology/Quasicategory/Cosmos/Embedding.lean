import Canon.AlgebraicTopology.Quasicategory.Cosmos.Yoneda
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

universe w w' v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite MonoidalCategory
  HomotopicalAlgebra

namespace SSet

variable {J : Type w} [Category.{w'} J] [∀ a b : J, HasCoproductsOfShape (a ⟶ b) SSet.{v}]

/-- The projective `n`-cell `∂Δ[n] × J(a, −) ↪ Δ[n] × J(a, −)` at `a`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §6.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definitions 4.1.4 and 4.1.1; Riehl–Verity, Completeness results for
quasi-categories of algebras, arXiv:1401.6247; Riehl–Verity, On the construction of limits and
colimits in ∞-categories, arXiv:1808.09835.
Catalogue: ht-def-flexible-weighted-limit-2. -/
noncomputable def projectiveCell (n : ℕ) (a : J) :
    (evaluationLeftAdjoint SSet.{v} a).obj (∂Δ[n] : SSet.{v}) ⟶
      (evaluationLeftAdjoint SSet.{v} a).obj Δ[n] :=
  (evaluationLeftAdjoint SSet.{v} a).map (boundary.{v} n).ι

variable (J) in
/-- Projective cell complexes: `ℕ`-composites of pushouts of coproducts of projective cells.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §6.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definitions 4.1.4 and 4.1.1; Riehl–Verity, Completeness results for
quasi-categories of algebras, arXiv:1401.6247; Riehl–Verity, On the construction of limits and
colimits in ∞-categories, arXiv:1808.09835.
Catalogue: ht-def-flexible-weighted-limit-2. -/
def projectiveCellComplexes : MorphismProperty (J ⥤ SSet.{v}) :=
  (MorphismProperty.coproducts.{max w v}
    (MorphismProperty.ofHoms fun x : ℕ × J ↦ projectiveCell.{w, w', v} x.1 x.2)).pushouts
    |>.transfiniteCompositionsOfShape ℕ

/-- A weight `W : J ⥤ sSet` is flexible: `∅ → W` is a projective cell complex.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §6.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definitions 4.1.4 and 4.1.1; Riehl–Verity, Completeness results for
quasi-categories of algebras, arXiv:1401.6247; Riehl–Verity, On the construction of limits and
colimits in ∞-categories, arXiv:1808.09835.
Catalogue: ht-def-flexible-weighted-limit-2. -/
def IsFlexibleWeight (W : J ⥤ SSet.{v}) : Prop :=
  projectiveCellComplexes J (initial.to W)

/-- The iso-comma weight `𝟙 --1--> 𝕀 <--0-- 𝟙` on the cospan shape.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 6.2.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 3.3.3,
(3.3.4); Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories,
arXiv:1507.01460.
Catalogue: ht-def-iso-comma-object. -/
noncomputable def isoCommaWeight : WalkingCospan ⥤ SSet.{v} :=
  cospan (yonedaEquiv.symm coherentIso.x₁ : Δ[0] ⟶ coherentIso.{v})
    (yonedaEquiv.symm coherentIso.x₀)

/-- The represented weight `ω(−, n) : ωᵒᵖ ⥤ sSet`, i.e. `𝟙 × ω(−, n)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 6.2.15.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definitions 4.1.1 and 4.1.4.
Catalogue: ht-def-iso-tower. -/
noncomputable abbrev towerRep (n : ℕ) : ℕᵒᵖ ⥤ SSet.{v} :=
  (evaluationLeftAdjoint SSet.{v} (op n)).obj Δ[0]

/-- `ω(−, ι_{n,n+1}) : ω(−, n) ⟶ ω(−, n + 1)`, adjunct to `ι_{n,n+1} ∈ ω(n, n + 1)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 6.2.15.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definitions 4.1.1 and 4.1.4.
Catalogue: ht-def-iso-tower. -/
noncomputable def towerRepSucc (n : ℕ) : towerRep.{v} n ⟶ towerRep.{v} (n + 1) :=
  ((evaluationAdjunctionRight SSet.{v} (op n)).homEquiv _ _).symm
    (Sigma.ι (fun _ : op (n + 1) ⟶ op n ↦ (Δ[0] : SSet.{v})) (homOfLE (Nat.le_succ n)).op)

/-- The `n`-th cell boundary `∂𝕀 × ω(−, n) = ω(−, n) + ω(−, n) ↪ 𝕀 × ω(−, n)`, via `(x₀, x₁)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 6.2.15.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definitions 4.1.1 and 4.1.4.
Catalogue: ht-def-iso-tower. -/
noncomputable def isoTowerBoundary (n : ℕ) :
    towerRep.{v} n ⨿ towerRep.{v} n ⟶ (evaluationLeftAdjoint SSet.{v} (op n)).obj coherentIso :=
  coprod.desc ((evaluationLeftAdjoint SSet.{v} (op n)).map (yonedaEquiv.symm coherentIso.x₀))
    ((evaluationLeftAdjoint SSet.{v} (op n)).map (yonedaEquiv.symm coherentIso.x₁))

/-- The attaching map `(id_n, ι_{n,n+1}) : ω(−, n) + ω(−, n) ⟶ ∐ₘ ω(−, m)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 6.2.15.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definitions 4.1.1 and 4.1.4.
Catalogue: ht-def-iso-tower. -/
noncomputable def isoTowerAttach (n : ℕ) : towerRep.{v} n ⨿ towerRep.{v} n ⟶ ∐ towerRep.{v} :=
  coprod.desc (Sigma.ι towerRep.{v} n) (towerRepSucc n ≫ Sigma.ι towerRep.{v} (n + 1))

/-- `W^←`: the pushout (6.2.16) of `∐ₙ ∂𝕀 × ω(−, n) ↪ ∐ₙ 𝕀 × ω(−, n)` along `∐ₙ (id_n, ι)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 6.2.15.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definitions 4.1.1 and 4.1.4.
Catalogue: ht-def-iso-tower. -/
noncomputable def isoTowerWeight : ℕᵒᵖ ⥤ SSet.{v} :=
  pushout (Limits.Sigma.desc isoTowerAttach.{v}) (Limits.Sigma.map isoTowerBoundary.{v})

end SSet

namespace CategoryTheory.SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type w} [Category.{w'} J]

/-- A cone over `F : J ⥤ C` weighted by `W : J ⥤ sSet`: a vertex `L`, `π : W ⟶ Fun(L, F-)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §6.
See more: Riehl–Verity, On the construction of limits and colimits in ∞-categories, arXiv:1808.09835,
Definition 2.2.1; Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147; Riehl–Verity, Recognizing
quasi-categorical limits and colimits in homotopy coherent nerves, arXiv:1808.09834, Definitions
4.1.4 and 4.1.1.
Catalogue: ht-def-flexible-weighted-limit-2. -/
structure WeightedCone (W : J ⥤ SSet.{v}) (F : J ⥤ C) where
  /-- The vertex `L` of the cone. -/
  pt : C
  /-- The cone `π : W ⟶ Fun(L, F-)`, natural in the index. -/
  π : W ⟶ F ⋙ eCoyoneda SSet.{v} pt

/-- A weighted limit: each `A × W ⟶ Fun(X, F-)` is `∘ (g ⊗ π)` for a unique `g : A ⟶ Fun(X, L)`.
This is (A.6.6), `Fun(X, L) ≅ sSet^J(W, Fun(X, F))` induced by `π`, read on `A`-points for every
`A`. The index `J` is an ordinary category: the standard simplicial index `𝒜` with discrete homs
(the free simplicial category on `J`). Not claimed: weighted limits over a simplicially enriched
`𝒜` with non-discrete homs, which this text cannot state.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, 6.2.1.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 4.1.1; Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147.
Catalogue: ht-def-flexible-weighted-limit-2. -/
def WeightedCone.IsLimit {W : J ⥤ SSet.{v}} {F : J ⥤ C} (c : WeightedCone W F) : Prop :=
  ∀ (A : SSet.{v}) (X : C) (μ : W ⋙ tensorLeft A ⟶ F ⋙ eCoyoneda SSet.{v} X),
    ∃! g : A ⟶ (X ⟶[SSet.{v}] c.pt),
      ∀ j : J, (g ⊗ₘ c.π.app j) ≫ eComp SSet.{v} X c.pt (F.obj j) = μ.app j

/-- A flexible weighted limit: a weighted limit whose weight is flexible.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §6.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definitions 4.1.4 and 4.1.1; Riehl–Verity, Completeness results for
quasi-categories of algebras, arXiv:1401.6247; Riehl–Verity, On the construction of limits and
colimits in ∞-categories, arXiv:1808.09835.
Catalogue: ht-def-flexible-weighted-limit-2. -/
def WeightedCone.IsFlexibleLimit [∀ a b : J, HasCoproductsOfShape (a ⟶ b) SSet.{v}]
    {W : J ⥤ SSet.{v}} {F : J ⥤ C} (c : WeightedCone W F) : Prop :=
  SSet.IsFlexibleWeight W ∧ c.IsLimit

/-- `c` exhibits its vertex as the iso-comma `E ⨰_A B` of `E --g--> A <--f-- B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 6.2.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 3.3.3,
(3.3.4); van der Weide, Univalent Enriched Categories and the Enriched Rezk Completion.
Catalogue: ht-def-iso-comma-object. -/
def IsIsoComma {A B E : C} (g : E ⟶ A) (f : B ⟶ A)
    (c : WeightedCone SSet.isoCommaWeight (cospan g f)) : Prop := c.IsLimit

/-- `c` exhibits its vertex as the iso-tower `lim_{W^←} F` of the tower `F : ωᵒᵖ ⥤ C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 6.2.15.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definitions 4.1.1 and 4.1.4.
Catalogue: ht-def-iso-tower. -/
def IsIsoTower (F : ℕᵒᵖ ⥤ C) (c : WeightedCone SSet.isoTowerWeight F) : Prop := c.IsLimit

end CategoryTheory.SimplicialCategory

namespace CategoryTheory.Subcategory

open InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- `Fun_ℒ(X, Y) ⊆ Fun(X, Y)` full on positive-dimensional arrows: simplices with ℒ-vertices. The
subcategory `ℒ` of `K₀` (objects, and 0-arrows between them closed under `𝟙` and `≫`) is Canon's
`CategoryTheory.Subcategory`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 195.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, condition (4); Riehl–Verity, The
2-category theory of quasi-categories, arXiv:1306.5144, §4.4, condition (4).
Catalogue: ht-def-subcategory-full-on-positive-dimensional-arrows. -/
def funSpace (S : Subcategory C) (X Y : C) : (sHom X Y).Subcomplex where
  obj n := {σ | ∀ i : Fin (n.unop.len + 1),
    S.hom ((homEquiv' X Y).symm ((sHom X Y).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ))}
  map {n m} f σ hσ i := by
    dsimp only
    rw [← Functor.map_comp_apply]
    exact hσ (f.unop.toOrderHom i)

/-- Definition obligation of `FullOnPos.simplicialCategory`: every vertex of a simplex in the
image of a 0-arrow `g : 𝟙 ⟶ Fun(X, Y)` is that 0-arrow (used by its `id` and `homEquiv`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 195.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, condition (4).
Catalogue: ht-def-subcategory-full-on-positive-dimensional-arrows. -/
private theorem homEquiv'_symm_map_app (X Y : C) (g : 𝟙_ SSet.{v} ⟶ sHom X Y)
    {n : SimplexCategoryᵒᵖ} (x : (𝟙_ SSet.{v}).obj n) (c : n ⟶ op ⦋0⦌) :
    (homEquiv' X Y).symm ((sHom X Y).map c (g.app n x)) = (eHomEquiv SSet.{v}).symm g := by
  rw [Equiv.symm_apply_eq, ← NatTrans.naturality_apply]
  change _ = (sHom X Y).unitHomEquiv ((eHomEquiv SSet.{v}) ((eHomEquiv SSet.{v}).symm g))
  rw [Equiv.apply_symm_apply]
  exact congrArg (g.app _) (Subsingleton.elim (α := PUnit.{v + 1}) _ _)

/-- Definition obligation of `FullOnPos.simplicialCategory`: the composite in `Fun(X, Z)` of the
vertices `f` of `Fun(X, Y)` and `g` of `Fun(Y, Z)` is the vertex `f ≫ g` (used by its `comp`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 195.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, condition (4).
Catalogue: ht-def-subcategory-full-on-positive-dimensional-arrows. -/
private theorem homEquiv'_symm_eComp (X Y Z : C) (a : sHom X Y _⦋0⦌) (b : sHom Y Z _⦋0⦌) :
    (homEquiv' X Z).symm ((eComp SSet.{v} X Y Z).app _ ((a, b) : (sHom X Y ⊗ sHom Y Z) _⦋0⦌)) =
      (homEquiv' X Y).symm a ≫ (homEquiv' Y Z).symm b := by
  obtain ⟨f, rfl⟩ := (homEquiv' X Y).surjective a
  obtain ⟨g, rfl⟩ := (homEquiv' Y Z).surjective b
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  change _ = (sHom X Z).unitHomEquiv ((eHomEquiv SSet.{v}) (f ≫ g))
  rw [eHomEquiv_comp]
  rfl

/-- Definition obligation of `FullOnPos.simplicialCategory`: composition of `𝒦` maps
`Fun_ℒ(X, Y) × Fun_ℒ(Y, Z)` into `Fun_ℒ(X, Z)`, since the vertices of a composite are composites
of vertices (used by its `comp`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 195.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, condition (4).
Catalogue: ht-def-subcategory-full-on-positive-dimensional-arrows. -/
private theorem eComp_mem_funSpace (S : Subcategory C) {X Y Z : C} {n : SimplexCategoryᵒᵖ}
    {σ : (sHom X Y).obj n} {τ : (sHom Y Z).obj n} (hσ : σ ∈ (S.funSpace X Y).obj n)
    (hτ : τ ∈ (S.funSpace Y Z).obj n) :
    (eComp SSet.{v} X Y Z).app n ((σ, τ) : (sHom X Y ⊗ sHom Y Z).obj n) ∈
      (S.funSpace X Z).obj n := by
  intro i
  have h := NatTrans.naturality_apply (eComp SSet.{v} X Y Z)
    (SimplexCategory.const ⦋0⦌ n.unop i).op (x := ((σ, τ) : (sHom X Y ⊗ sHom Y Z).obj n))
  rw [← h]
  change S.hom ((homEquiv' X Z).symm ((eComp SSet.{v} X Y Z).app _
    (((sHom X Y).map _ σ, (sHom Y Z).map _ τ) : (sHom X Y ⊗ sHom Y Z) _⦋0⦌)))
  rw [homEquiv'_symm_eComp]
  exact S.comp_mem _ _ (hσ i) (hτ i)

variable (S : Subcategory C) in
/-- The objects of the simplicially enriched subcategory `ℒ ⊂ 𝒦` full on positive-dimensional
arrows; its 0-arrows are those of `ℒ` and its functor spaces are the `Fun_ℒ(X, Y)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 195.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, condition (4); Riehl–Verity, The
2-category theory of quasi-categories, arXiv:1306.5144, §4.4, condition (4).
Catalogue: ht-def-subcategory-full-on-positive-dimensional-arrows. -/
def FullOnPos : Type u := {X : C // X ∈ S.obj}

/-- The underlying category of `ℒ`: the 0-arrows of `ℒ`, with identities and composition of `𝒦`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 195.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, condition (4).
Catalogue: ht-def-subcategory-full-on-positive-dimensional-arrows. -/
instance FullOnPos.category (S : Subcategory C) : Category.{v} S.FullOnPos where
  Hom X Y := {f : X.1 ⟶ Y.1 // S.hom f}
  id X := ⟨𝟙 X.1, S.id_mem X.1 X.2⟩
  comp f g := ⟨f.1 ≫ g.1, S.comp_mem f.1 g.1 f.2 g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- `ℒ` as a simplicial category: `Fun_ℒ(X, Y)`, with composition and identities of `𝒦`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 195.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, condition (4); Riehl–Verity, The
2-category theory of quasi-categories, arXiv:1306.5144, §4.4, condition (4).
Catalogue: ht-def-subcategory-full-on-positive-dimensional-arrows. -/
noncomputable instance FullOnPos.simplicialCategory (S : Subcategory C) :
    SimplicialCategory S.FullOnPos where
  Hom X Y := (S.funSpace X.1 Y.1).toSSet
  id X := SSet.Subcomplex.lift (eId SSet.{v} X.1) (by
    rintro n _ ⟨x, rfl⟩ i
    have h := (eHomEquiv SSet.{v}).symm_apply_apply (𝟙 X.1)
    rw [eHomEquiv_id] at h
    rw [homEquiv'_symm_map_app, h]
    exact S.id_mem X.1 X.2)
  comp X Y Z := SSet.Subcomplex.lift ((SSet.Subcomplex.ι _ ⊗ₘ SSet.Subcomplex.ι _) ≫
      eComp SSet.{v} X.1 Y.1 Z.1) (by
    rintro n _ ⟨⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩, rfl⟩
    exact eComp_mem_funSpace S hσ hτ)
  id_comp X Y := by
    ext n x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{v} X.1 Y.1) n)
      ((S.funSpace X.1 Y.1).ι.app n x)
  comp_id X Y := by
    ext n x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{v} X.1 Y.1) n)
      ((S.funSpace X.1 Y.1).ι.app n x)
  assoc W X Y Z := by
    ext n x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_assoc SSet.{v} W.1 X.1 Y.1 Z.1) n)
      (((S.funSpace W.1 X.1).ι ⊗ₘ ((S.funSpace X.1 Y.1).ι ⊗ₘ (S.funSpace Y.1 Z.1).ι)).app n x)
  homEquiv {X Y} :=
    { toFun f := SSet.Subcomplex.lift (eHomEquiv SSet.{v} f.1) (by
        rintro n _ ⟨x, rfl⟩ i
        rw [homEquiv'_symm_map_app, Equiv.symm_apply_apply]
        exact f.2)
      invFun g := ⟨(eHomEquiv SSet.{v}).symm (g ≫ (S.funSpace X.1 Y.1).ι), by
        have h := (g.app (op ⦋0⦌) PUnit.unit).2 0
        rwa [← homEquiv'_symm_map_app X.1 Y.1 (g ≫ (S.funSpace X.1 Y.1).ι) PUnit.unit
          (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op]⟩
      left_inv f := Subtype.ext ((eHomEquiv SSet.{v}).symm_apply_apply f.1)
      right_inv g := (cancel_mono (S.funSpace X.1 Y.1).ι).1
        ((eHomEquiv SSet.{v}).apply_symm_apply (g ≫ (S.funSpace X.1 Y.1).ι)) }
  homEquiv_id X := (cancel_mono (SSet.Subcomplex.ι _)).1 (eHomEquiv_id SSet.{v} X.1)
  homEquiv_comp f g := by
    ext n x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (eHomEquiv_comp SSet.{v} f.1 g.1) n) x

variable (S : Subcategory C) in
/-- The inclusion `ℒ ↪ 𝒦`, a simplicial functor whose hom maps are `Fun_ℒ(X, Y) ↪ Fun(X, Y)`.
When `S.IsCosmologicallyEmbedded` holds it is the cosmological embedding `ℒ ↪ 𝒦` (Riehl–Verity);
this declaration carries that term and does not assume it.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 196.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, after Remark 4.5.
Catalogue: ht-def-cosmologically-embedded-cosmos-and-cosmological-embedding. -/
noncomputable def FullOnPos.inclusion : EnrichedFunctor SSet.{v} S.FullOnPos C where
  obj X := X.1
  map X Y := (S.funSpace X.1 Y.1).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- `ℒ` is replete: (i) objects equivalent to ℒ-objects, (ii) equivalences between ℒ-objects, (iii)
0-arrows isomorphic in `h Fun(X, Y)` to 0-arrows of `ℒ`, all lie in `ℒ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 6.3.1.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, conditions (1)–(4); Riehl–Verity,
The comprehension construction, arXiv:1706.10023, Definition 4.1.1; Lurie, Kerodon.
Catalogue: ht-def-replete-subcategory. -/
structure IsReplete (S : Subcategory C) : Prop where
  /-- (i) Along an equivalence `f : A ⟶ B`, `A` lies in `ℒ` iff `B` does. -/
  obj_iff {A B : C} (f : A ⟶ B) : IsEquivalence f → (A ∈ S.obj ↔ B ∈ S.obj)
  /-- (ii) Every equivalence between objects of `ℒ` is a 0-arrow of `ℒ`. -/
  hom_of_isEquivalence {A B : C} (f : A ⟶ B) : A ∈ S.obj → B ∈ S.obj → IsEquivalence f → S.hom f
  /-- (iii) A 0-arrow isomorphic in `h Fun(X, Y)` to a 0-arrow of `ℒ` is a 0-arrow of `ℒ`. -/
  hom_of_iso {X Y : C} {f g : X ⟶ Y} : S.hom f → Nonempty (hoHom f ≅ hoHom g) → S.hom g

/-- `ℒ` is closed under flexible weighted limits: for a diagram in `ℒ` the vertex and 0-arrow legs
of a flexible limit cone lie in `ℒ`, as do 0-arrows from `ℒ` whose composites with legs are in `ℒ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 196.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, after Remark 4.5; Riehl–Verity, On
the construction of limits and colimits in ∞-categories, arXiv:1808.09835.
Catalogue: ht-def-cosmologically-embedded-cosmos-and-cosmological-embedding. -/
def IsClosedUnderFlexibleLimits (S : Subcategory C) : Prop :=
  ∀ (J : Type v) [Category.{v} J] (W : J ⥤ SSet.{v}) (F : J ⥤ C) (c : WeightedCone W F),
    c.IsFlexibleLimit → (∀ j, F.obj j ∈ S.obj) → (∀ {i j : J} (a : i ⟶ j), S.hom (F.map a)) →
    c.pt ∈ S.obj ∧
      (∀ (j : J) (x : W.obj j _⦋0⦌), S.hom ((homEquiv' _ _).symm ((c.π.app j).app _ x))) ∧
      ∀ {X : C} (h : X ⟶ c.pt), X ∈ S.obj → (∀ (j : J) (x : W.obj j _⦋0⦌),
        S.hom (h ≫ (homEquiv' _ _).symm ((c.π.app j).app _ x))) → S.hom h

/-- Global isofibration: the data `(f, g, fg ≅ 1, gf ≅ 1)` of an equivalence out of `ℒ` is in `ℒ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 210.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §4.4, conditions (1)–(2) and Remark 4.5;
Riehl–Verity, The comprehension construction, arXiv:1706.10023, Definition 4.1.1; Lurie, Kerodon,
Example 4.4.1.12.
Catalogue: ht-def-global-isofibration-replete-subcategory-inclusion. -/
def IsGlobalIsofibration (S : Subcategory C) : Prop :=
  ∀ {A B : C} (f : A ⟶ B) (g : B ⟶ A),
    SSet.VertexIso (sHom A A) (homEquiv' A A (f ≫ g)) (homEquiv' A A (𝟙 A)) →
    SSet.VertexIso (sHom B B) (homEquiv' B B (g ≫ f)) (homEquiv' B B (𝟙 B)) →
    A ∈ S.obj → B ∈ S.obj ∧ S.hom f ∧ S.hom g

/-- Local isofibration: each `Fun_ℒ(A, B) ⟶ Fun(A, B)` is a mono and an isofibration of qcats.
The mono half holds for every `S`: `S.funSpace A B` is a subcomplex, so its `.ι` is an inclusion
(this module already uses `cancel_mono` on it unconditionally). Only the `joyalFibrations`
conjunct constrains `S`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Exercise 6.3.i.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, Lemma 4.6; Riehl–Verity, Homotopy
coherent adjunctions and the formal theory of monads, arXiv:1310.8279.
Catalogue: ht-def-local-isofibration. -/
def IsLocalIsofibration (S : Subcategory C) : Prop :=
  ∀ A B : C, A ∈ S.obj → B ∈ S.obj →
    Mono (S.funSpace A B).ι ∧ SSet.joyalFibrations (S.funSpace A B).ι

end CategoryTheory.Subcategory
