import Canon.CategoryTheory.MorphismProperty.WeaklySaturated
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open scoped MonoidalCategory.ExternalProduct

/-- A *bisimplicial set* (simplicial space): a presheaf on `Δ × Δ`, with `X_{m,n}` its value at
`(op ⦋m⦌, op ⦋n⦌)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.1.15.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §2.1.8; Weibel, The
K-book, Chapter IV.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.3, unnumbered.
Catalogue: ht-def-simplicial-space. -/
abbrev BisSet : Type (u + 1) := SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u

namespace BisSet

/-- The constant simplicial space on a simplicial set `K`: `X_{m,n} = K_n`, constant in the
simplicial direction `m`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.1.15.
See more: Dugger, A primer on homotopy colimits; Ramero, ∞-Categories and Homotopical Algebra (notes,
April 2024), §2.1.8.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.3, unnumbered.
Catalogue: ht-def-simplicial-space. -/
def const : SSet.{u} ⥤ BisSet.{u} := (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.snd _ _)

/-- The diagonal `δ* = diag`: `diag(X)_n = X_{n,n}`, precomposition with `δ : Δ → Δ × Δ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.5.1.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §3.1;
§3.3 for d(K□L) = K×L.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.3, unnumbered.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.1.15.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §2.1.8; Weibel, The
K-book, Chapter IV.
Catalogue: ht-def-diagonal-of-a-bisimplicial-set. -/
def diagonal : BisSet.{u} ⥤ SSet.{u} := (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

/-- `δ_!`, the left adjoint of the diagonal: left Kan extension along `δ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.5.1.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §3.1;
§3.3 for d(K□L) = K×L.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.3, unnumbered.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.1.15.
See more: Dugger, A primer on homotopy colimits; Ramero, ∞-Categories and Homotopical Algebra (notes,
April 2024), §2.1.8.
Catalogue: ht-def-diagonal-of-a-bisimplicial-set. -/
noncomputable def diagonalLeft : SSet.{u} ⥤ BisSet.{u} := (Functor.diag SimplexCategoryᵒᵖ).lan

/-- `δ_*`, the right adjoint of the diagonal: right Kan extension along `δ`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.5.1.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §3.1;
§3.3 for d(K□L) = K×L.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.3, unnumbered.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.1.15.
See more: Dugger, A primer on homotopy colimits; Ramero, ∞-Categories and Homotopical Algebra (notes,
April 2024), §2.1.8.
Catalogue: ht-def-diagonal-of-a-bisimplicial-set. -/
noncomputable def diagonalRight : SSet.{u} ⥤ BisSet.{u} := (Functor.diag SimplexCategoryᵒᵖ).ran

/-- `δ*(A ⊠ B) ≅ A × B`, Mathlib's `externalProductCompDiagIso` at `(A, B)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.5.1.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §3.1;
§3.3 for d(K□L) = K×L.
See more: Rezk, A model for the homotopy theory of homotopy theory, §2.3, unnumbered.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §3.1.15.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §2.1.8; Weibel, The
K-book, Chapter IV.
Catalogue: ht-def-diagonal-of-a-bisimplicial-set. -/
def diagonalBoxIso (A B : SSet.{u}) : diagonal.obj (A ⊠ B) ≅ A ⊗ B :=
  (externalProductCompDiagIso _ _).app (A, B)

/-- The cotensor `X^K`: `(X^K)_m = Hom(Δ^m ⊠ K, X) = lim_{Δ^n → K} X_{m,n}`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.5.2.
See more: Joyal, Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §2, A\X and X/B;
Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815.
Catalogue: ht-con-cotensors-of-a-bisimplicial-set-by-a-simplicial-set. -/
def cotensor (X : BisSet.{u}) (K : SSet.{u}) : SSet.{u} :=
  (SSet.stdSimplex ⋙ (Functor.curry.obj (externalProductBifunctor SimplexCategoryᵒᵖ
    SimplexCategoryᵒᵖ (Type u))).flip.obj K).op ⋙ yoneda.obj X

/-- The cotensor `^K X` in the other variable: `(^K X)_n = Hom(K ⊠ Δ^n, X)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.5.2.
See more: Joyal, Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §2, A\X and X/B;
Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815.
Catalogue: ht-con-cotensors-of-a-bisimplicial-set-by-a-simplicial-set. -/
def cotensorLeft (K : SSet.{u}) (X : BisSet.{u}) : SSet.{u} :=
  (SSet.stdSimplex ⋙ (Functor.curry.obj (externalProductBifunctor SimplexCategoryᵒᵖ
    SimplexCategoryᵒᵖ (Type u))).obj K).op ⋙ yoneda.obj X

variable (A B : SSet.{u})

/-- `δ*^{A,B} : bisSet/(A ⊠ B) → sSet/(A × B)`, `p ↦ δ*(p)` read over `δ*(A ⊠ B) = A × B`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.5.23.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Introduction.
Catalogue: ht-con-adjunction-between-simplicial-sets-over-a-product-and-bisimp. -/
def overDiagonal : Over (A ⊠ B) ⥤ Over (A ⊗ B) :=
  Over.post diagonal ⋙ Over.map (diagonalBoxIso A B).hom

/-- `δ_{A,B,!}`: `p ↦ ε ∘ δ_!(p) : δ_!(X) → A ⊠ B`, `ε : δ_!(A × B) → A ⊠ B` the counit.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.5.23.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Introduction.
Catalogue: ht-con-adjunction-between-simplicial-sets-over-a-product-and-bisimp. -/
noncomputable def overDiagonalLeft : Over (A ⊗ B) ⥤ Over (A ⊠ B) :=
  Over.map (diagonalBoxIso A B).inv ⋙ Over.post (Functor.diag SimplexCategoryᵒᵖ).lan ⋙
    Over.map (((Functor.diag SimplexCategoryᵒᵖ).lanAdjunction (Type u)).counit.app (A ⊠ B))

/-- `δ_{A,B,*}`: `q ↦` the pullback of `δ_*(q)` along the unit `A ⊠ B → δ_*(A × B)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 5.5.23.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Introduction.
Catalogue: ht-con-adjunction-between-simplicial-sets-over-a-product-and-bisimp. -/
noncomputable def overDiagonalRight : Over (A ⊗ B) ⥤ Over (A ⊠ B) :=
  Over.map (diagonalBoxIso A B).inv ⋙ Over.post (Functor.diag SimplexCategoryᵒᵖ).ran ⋙
    Over.pullback (((Functor.diag SimplexCategoryᵒᵖ).ranAdjunction (Type u)).unit.app (A ⊠ B))

variable {A B} in
/-- `(S ⊠ B) ∪ (A ⊠ T) ⊆ A ⊠ B`: first coordinate in `S` or second coordinate in `T`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.5.3.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815; Warner,
Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-bi-anodyne-extension. -/
def boxUnion (S : A.Subcomplex) (T : B.Subcomplex) : Subfunctor (A ⊠ B) where
  obj p := {x | x.1 ∈ S.obj p.1 ∨ x.2 ∈ T.obj p.2}
  map f _ hx := hx.imp (fun h => S.map f.1 h) (fun h => T.map f.2 h)

/-- The bi-horn inclusions `Δ^m ⊠ ∂Δ^n ∪ Λ^m_k ⊠ Δ^n → Δ^m ⊠ Δ^n` (`m ≥ 1`) and
`Δ^m ⊠ Λ^n_k ∪ ∂Δ^m ⊠ Δ^n → Δ^m ⊠ Δ^n` (`n ≥ 1`) whose horn index satisfies `adm`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.5.3.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815; Warner,
Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.5.10.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-bi-anodyne-extension. -/
inductive biHorns (adm : (n : ℕ) → Fin (n + 2) → Prop) : MorphismProperty BisSet.{u}
  | fst (m n : ℕ) (k : Fin (m + 2)) (hk : adm m k) : biHorns adm (boxUnion Λ[m + 1, k] ∂Δ[n]).ι
  | snd (m n : ℕ) (k : Fin (n + 2)) (hk : adm n k) : biHorns adm (boxUnion ∂Δ[m] Λ[n + 1, k]).ι

/-- The bi-anodyne extensions: the smallest saturated class containing all bi-horn inclusions.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.5.3.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815; Warner,
Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-bi-anodyne-extension. -/
def biAnodyne : MorphismProperty BisSet.{u} :=
  sInf {W | biHorns (fun _ _ => True) ≤ W ∧
    MorphismProperty.IsStableUnderTransfinitePushouts.{u} W ∧ W.IsStableUnderRetracts}

/-- The left bi-anodyne extensions: generated by the bi-horn inclusions with `0 ≤ k < m`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.5.10.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-left-bi-anodyne-extension. -/
def leftBiAnodyne : MorphismProperty BisSet.{u} :=
  sInf {W | biHorns (fun n k => k ≠ Fin.last (n + 1)) ≤ W ∧
    MorphismProperty.IsStableUnderTransfinitePushouts.{u} W ∧ W.IsStableUnderRetracts}

/-- The right bi-anodyne extensions: generated by the bi-horn inclusions with `0 < k ≤ m`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.5.10.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-right-bi-anodyne-extension. -/
def rightBiAnodyne : MorphismProperty BisSet.{u} :=
  sInf {W | biHorns (fun _ k => k ≠ 0) ≤ W ∧
    MorphismProperty.IsStableUnderTransfinitePushouts.{u} W ∧ W.IsStableUnderRetracts}

/-- Kan bifibrations: the right lifting property against every bi-anodyne extension.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.5.3.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815; Warner,
Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-kan-bifibration. -/
def kanBifibrations : MorphismProperty BisSet.{u} := biAnodyne.rlp

/-- A Kan bicomplex: `X → ∗` is a Kan bifibration.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.5.3.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815; Warner,
Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-kan-bicomplex. -/
def IsKanBicomplex (X : BisSet.{u}) : Prop := kanBifibrations (terminal.from X)

/-- Left bifibrations: the right lifting property against every left bi-anodyne extension.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.5.10.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-left-bifibration. -/
def leftBifibrations : MorphismProperty BisSet.{u} := leftBiAnodyne.rlp

/-- Right bifibrations: the right lifting property against every right bi-anodyne extension.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.5.10.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-right-bifibration. -/
def rightBifibrations : MorphismProperty BisSet.{u} := rightBiAnodyne.rlp

/-- Trivial fibrations: each `X^{Δ^m} → Y^{Δ^m} ×_{Y^{∂Δ^m}} X^{∂Δ^m}` is a trivial
fibration, i.e. `f` lifts against `∂Δ^m ⊠ Δ^n ∪ Δ^m ⊠ ∂Δ^n → Δ^m ⊠ Δ^n`.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §5.2, Lemma 5.2.1 (i),
(iii), (vii); Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Proposition 2.10;
Lurie, Higher Topos Theory, arXiv:math/0608040, Example A.2.9.21.
Catalogue: ht-con-model-category-structure-on-bisimplicial-sets-from-the-inter. -/
def trivialFibrations : MorphismProperty BisSet.{u} := fun _ _ f =>
  ∀ m n : ℕ, HasLiftingProperty (boxUnion ∂Δ[m] ∂Δ[n]).ι f

/-- Naive fibrations: each `X^{Δ^m} → Y^{Δ^m} ×_{Y^{∂Δ^m}} X^{∂Δ^m}` is a Kan fibration,
i.e. `f` lifts against `∂Δ^m ⊠ Δ^n ∪ Δ^m ⊠ Λ^n_k → Δ^m ⊠ Δ^n`.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §5.2, Lemma 5.2.1 (i),
(iii), (vii); Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Proposition 2.10;
Lurie, Higher Topos Theory, arXiv:math/0608040, Example A.2.9.21.
Catalogue: ht-con-model-category-structure-on-bisimplicial-sets-from-the-inter. -/
def naiveFibrations : MorphismProperty BisSet.{u} := fun _ _ f =>
  ∀ (m n : ℕ) (k : Fin (n + 2)), HasLiftingProperty (boxUnion ∂Δ[m] Λ[n + 1, k]).ι f

/-- The model structure of the cylinder `(−) × (Δ^0 ⊠ Δ^1)`: cofibrations the monomorphisms,
fibrant objects the `X` with `X → ∗` a naive fibration.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024), §5.2, Lemma 5.2.1 (i),
(iii), (vii); Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Proposition 2.10;
Lurie, Higher Topos Theory, arXiv:math/0608040, Example A.2.9.21.
Catalogue: ht-con-model-category-structure-on-bisimplicial-sets-from-the-inter. -/
structure DiagonalModelStructure where
  /-- The model category structure. -/
  model : HomotopicalAlgebra.ModelCategory BisSet.{u}
  /-- The cofibrations are the monomorphisms. -/
  cofibrations_eq : @HomotopicalAlgebra.cofibrations _ _ model.categoryWithCofibrations =
    MorphismProperty.monomorphisms BisSet.{u}
  /-- The fibrant objects are the naive-fibrant ones. -/
  fibrant_iff (X : BisSet.{u}) : @HomotopicalAlgebra.fibrations _ _
    model.categoryWithFibrations _ _ (terminal.from X) ↔ naiveFibrations (terminal.from X)

end BisSet
