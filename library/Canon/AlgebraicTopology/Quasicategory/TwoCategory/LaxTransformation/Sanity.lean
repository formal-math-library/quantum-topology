import Canon.AlgebraicTopology.Quasicategory.TwoCategory.LaxTransformation
import Canon.Lemmas.InfinityTwo.LaxCells
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Canon.Lemmas.ComplementaryLemmas.LaxMonoid.LeftLax

namespace LaxTransformationSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CategoryTheory.SimplicialObject

/-- The cofaces `Δ[0] ⟶ Δ[1]` are constant maps. -/
lemma stdSimplex_δ_eq (i : Fin 2) :
    SSet.stdSimplex.map (SimplexCategory.δ i) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm i.rev) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
  apply SSet.stdSimplex.objEquiv.injective
  ext j
  fin_cases i <;> fin_cases j <;> rfl

/-- Restricting `lift (const φ) 𝟙 ≫ c` to an endpoint of `Δ[1]`. -/
lemma lift_const_comp {X Y : SSet.{u}} (φ : X _⦋0⦌) (c : X ⊗ Δ[1] ⟶ Y) (i : Fin 2) :
    SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ i) ≫
      lift (SSet.const φ) (𝟙 Δ[1]) ≫ c) =
    (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev)) ≫ c).app _ φ := by
  have : SSet.stdSimplex.map (SimplexCategory.δ i) ≫ lift (SSet.const φ) (𝟙 Δ[1]) =
      SSet.yonedaEquiv.symm φ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm
          i.rev)) := by
    rw [stdSimplex_δ_eq, SSet.yonedaEquiv_symm_zero]
    ext : 1 <;> simp
  rw [reassoc_of% this, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]

/-- The source of the cell of a lax map over `θ`, at `x`, is `(θ^* ∘ F_m)(x)`. -/
lemma laxMap_cell_δ_one {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop}
    {S T : SimplicialObject SSet.{u}} (F : DeltaMap W S T) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (x : (S.obj m) _⦋0⦌) :
    (T.obj n).δ 1 (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell θ)) =
      (F.app m ≫ T.map θ).app _ x := by
  rw [SimplicialObject.δ, SSet.yonedaEquiv_naturality, lift_const_comp]
  exact congr($(F.cell_zero θ).app _ x)

/-- The degeneracy `σ⁰ : [1] → [0]` is idle. -/
lemma isIdle_σ_zero : SimplexCategory.IsIdle (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌) := by
  unfold SimplexCategory.IsIdle; decide

/-- The coface `δ⁰ : [0] → [1]` (image `{1}`) is inert. -/
lemma isInert_δ_zero : SimplexCategory.IsInert (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) :=
  ⟨1, by decide, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
    fin_cases i; rfl))⟩

/-- Orientation: the 2-cell of a left-lax functor over `θ`, read in `T`, ends at
`(θ^* ∘ F_m)(x)`: it runs `F_n ∘ θ^* ⇒ θ^* ∘ F_m`, the reverse of a right-lax cell.
Catalogue: rt-def-left-lax-functor-between-categories. -/
theorem leftLaxFunctor_cell_δ_zero {S T : SimplicialObject SSet.{u}} (F : LeftLaxFunctor S T)
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : _) :
    (T.obj n).δ 0 (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell θ) :) =
      (T.map θ).app _ ((F.app m).app _ x) := by
  have h₁ := SSet.op_δ (T.obj n) (1 : Fin 2)
    (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell θ))
  have h₂ := laxMap_cell_δ_one F θ x
  exact h₁.symm.trans h₂

/-- The 2-opposite of a simplicial object of quasicategories is one. -/
lemma quasicategory_twoOp {S : SimplicialObject SSet.{u}}
    (hS : ∀ n, SSet.Quasicategory (S.obj n)) (n : SimplexCategoryᵒᵖ) :
    SSet.Quasicategory ((twoOpFunctor.obj S).obj n) :=
  have := hS n
  SSet.JoyalHorn.quasicategory_op

/-- Unitality: the cell of a left-lax functor over the degeneracy `σ⁰ : [1] → [0]` (comparing
`F(id_{x})` with `id_{F(x)}`) is invertible at every object `x`.
Catalogue: rt-def-left-lax-functor-between-categories. -/
theorem leftLaxFunctor_isInvertible_unit {S T : SimplicialObject SSet.{u}}
    (hS : ∀ n, SSet.Quasicategory (S.obj n)) (hT : ∀ n, SSet.Quasicategory (T.obj n))
    (F : LeftLaxFunctor S T) (x : _) :
    SSet.IsInvertibleEdge _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
      F.cell (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌).op)) :=
  F.isInvertibleEdge_cell _ (quasicategory_twoOp hS) (quasicategory_twoOp hT) isIdle_σ_zero x

/-- Orientation: the 2-cell of a non-unital left-lax functor over `θ`, read in `T`, ends at
`(θ^* ∘ F_m)(x)`.
Catalogue: rt-def-non-unital-left-lax-functor-between-categories. -/
theorem nonUnitalLeftLaxFunctor_cell_δ_zero {S T : SimplicialObject SSet.{u}}
    (F : NonUnitalLeftLaxFunctor S T) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : _) :
    (T.obj n).δ 0 (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell θ) :) =
      (T.map θ).app _ ((F.app m).app _ x) := by
  have h₁ := SSet.op_δ (T.obj n) (1 : Fin 2)
    (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell θ))
  have h₂ := laxMap_cell_δ_one F θ x
  exact h₁.symm.trans h₂

/-- Inert cells are invertible: the cell of a non-unital left-lax functor over the inert
`δ⁰ : [0] → [1]` (the target map `Seq₁ → Seq₀`) is invertible at every 1-morphism `x`.
Catalogue: rt-def-non-unital-left-lax-functor-between-categories. -/
theorem nonUnitalLeftLaxFunctor_isInvertible_target {S T : SimplicialObject SSet.{u}}
    (hS : ∀ n, SSet.Quasicategory (S.obj n)) (hT : ∀ n, SSet.Quasicategory (T.obj n))
    (F : NonUnitalLeftLaxFunctor S T) (x : _) :
    SSet.IsInvertibleEdge _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
      F.cell (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).op)) :=
  F.isInvertibleEdge_cell _ (quasicategory_twoOp hS) (quasicategory_twoOp hT) isInert_δ_zero x

/-- Non-unital right-lax functors `S^{2-op} ⇢ T^{2-op}` are non-unital left-lax functors
`S ⇢ T`, with the same functors and cells: only the cells over inert maps are required to be
invertible, and the unit cells over degeneracies are left unconstrained.
Catalogue: rt-def-non-unital-left-lax-functor-between-categories. -/
theorem exists_nonUnitalLeftLaxFunctor_of_nonUnitalRightLaxFunctor
    {S T : SimplicialObject SSet.{u}}
    (F : NonUnitalRightLaxFunctor (twoOpFunctor.obj S) (twoOpFunctor.obj T)) :
    ∃ G : NonUnitalLeftLaxFunctor S T, G.app = F.app ∧ G.cell = F.cell :=
  ⟨F, rfl, rfl⟩

section Monoids

open HigherCat

variable (M N : Type u) [Monoid M] [Preorder M] [Monoid N] [PartialOrder N] [MulLeftMono N]
  [MulRightMono N]

/-- Between ordered monoids, seen as 2-categories with one object, the left-lax functors are the
monotone functions `h` with `h 1 = 1` and `h (a * b) ≤ h a * h b`. -/
theorem nonempty_leftLaxFunctor_equiv :
    Nonempty (LeftLaxFunctor (monoidChainNerve M) (monoidChainNerve N) ≃
      {h : M → N // Monotone h ∧ h 1 = 1 ∧ ∀ a b, h (a * b) ≤ h a * h b}) :=
  ⟨ComplementaryLemmas.leftLaxFunctorEquiv⟩

/-- Between ordered monoids the non-unital left-lax functors are the monotone functions `h` with
`h 1 ≤ 1` and `h (a * b) ≤ h a * h b`. -/
theorem nonempty_nonUnitalLeftLaxFunctor_equiv :
    Nonempty (NonUnitalLeftLaxFunctor (monoidChainNerve M) (monoidChainNerve N) ≃
      {h : M → N // Monotone h ∧ h 1 ≤ 1 ∧ ∀ a b, h (a * b) ≤ h a * h b}) :=
  ⟨ComplementaryLemmas.nonUnitalLeftLaxFunctorEquiv⟩

end Monoids

/-- The empty bisimplicial set. -/
abbrev emptyBi : SimplicialObject SSet.{u} :=
  (Functor.const _).obj ((Functor.const _).obj PEmpty.{u + 1})

/-- The point. -/
abbrev ptBi : SimplicialObject SSet.{u} :=
  (Functor.const _).obj ((Functor.const _).obj PUnit.{u + 1})

/-- The morphism out of a presheaf with no sections. -/
def homOfEmpty {C : Type*} [Category C] {X Y : C ⥤ Type u} (h : ∀ k, IsEmpty (X.obj k)) :
    X ⟶ Y where
  app k := ↾fun x => (h k).elim x
  naturality _ _ _ := by ext x; exact (h _).elim x

lemma homOfEmpty_ext {C : Type*} [Category C] {X Y : C ⥤ Type u}
    (h : ∀ k, IsEmpty (X.obj k)) (f g : X ⟶ Y) : f = g := by
  ext k x; exact (h k).elim x

lemma isEmpty_tensor {C : Type*} [Category C] {X : C ⥤ Type u} (Y : C ⥤ Type u)
    (h : ∀ k, IsEmpty (X.obj k)) :
    ∀ k, IsEmpty ((X ⊗ Y).obj k) :=
  fun k => ⟨fun p => (h k).elim p.1⟩

lemma isEmpty_twoOp_emptyBi (n k) : IsEmpty (((twoOpFunctor.obj emptyBi.{u}).obj n).obj k) :=
  ⟨fun x => PEmpty.elim (SSet.opObjEquiv x)⟩

/-- The total space of a bisimplicial set with no simplices has none. -/
lemma isEmpty_totalSpace {X : SimplicialObject SSet.{u}}
    (hX : ∀ n k, IsEmpty ((X.obj n).obj k)) (k : SimplexCategoryᵒᵖ) :
    IsEmpty ((AdditionalLemmas.totalSpace X).obj k) :=
  ⟨fun s => (hX _ _).elim (s.family k.unop (𝟙 _))⟩

/-- The lax map out of a bisimplicial set with no simplices. -/
noncomputable def laxMapOfEmpty (W : ⦃m n : SimplexCategory⦄ → (m ⟶ n) → Prop)
    {X : SimplicialObject SSet.{u}} (hX : ∀ n k, IsEmpty ((X.obj n).obj k))
    (T : SimplicialObject SSet.{u}) : DeltaMap W X T :=
  ⟨homOfEmpty (isEmpty_totalSpace hX), homOfEmpty_ext (isEmpty_totalSpace hX) _ _,
    fun e => (isEmpty_totalSpace hX _).elim e⟩

lemma laxMap_subsingleton (W : ⦃m n : SimplexCategory⦄ → (m ⟶ n) → Prop)
    {X : SimplicialObject SSet.{u}} (hX : ∀ n k, IsEmpty ((X.obj n).obj k))
    (T : SimplicialObject SSet.{u}) : Subsingleton (DeltaMap W X T) := by
  constructor
  intro F G
  cases F; cases G
  congr 1
  exact homOfEmpty_ext (isEmpty_totalSpace hX) _ _

lemma laxMap_isEmpty (W : ⦃m n : SimplexCategory⦄ → (m ⟶ n) → Prop)
    {X Y : SimplicialObject SSet.{u}} (x : (X.obj (op ⦋0⦌)).obj (op ⦋0⦌))
    (hY : ∀ k, IsEmpty ((Y.obj (op ⦋0⦌)).obj k)) : IsEmpty (DeltaMap W X Y) :=
  ⟨fun F => (hY _).elim ((F.app (op ⦋0⦌)).app _ x)⟩

/-- Degenerate case: there is exactly one left-lax functor out of the empty bisimplicial set.
Catalogue: rt-def-left-lax-functor-between-categories. -/
theorem leftLaxFunctor_unique_of_empty (T : SimplicialObject SSet.{u}) :
    Nonempty (Unique (LeftLaxFunctor emptyBi.{u} T)) :=
  ⟨{ default := laxMapOfEmpty _ isEmpty_twoOp_emptyBi _
     uniq := fun _ => (laxMap_subsingleton _ isEmpty_twoOp_emptyBi _).elim _ _ }⟩

/-- Degenerate case: there is no left-lax functor from the point (a bisimplicial set with an
object) into the empty bisimplicial set.
Catalogue: rt-def-left-lax-functor-between-categories. -/
theorem isEmpty_leftLaxFunctor_pt_empty :
    IsEmpty (LeftLaxFunctor ptBi.{u} emptyBi.{u}) :=
  laxMap_isEmpty _ (X := twoOpFunctor.obj ptBi) (SSet.opObjEquiv.symm PUnit.unit)
    (isEmpty_twoOp_emptyBi _)

/-- Degenerate case: there is exactly one non-unital left-lax functor out of the empty
bisimplicial set.
Catalogue: rt-def-non-unital-left-lax-functor-between-categories. -/
theorem nonUnitalLeftLaxFunctor_unique_of_empty (T : SimplicialObject SSet.{u}) :
    Nonempty (Unique (NonUnitalLeftLaxFunctor emptyBi.{u} T)) :=
  ⟨{ default := laxMapOfEmpty _ isEmpty_twoOp_emptyBi _
     uniq := fun _ => (laxMap_subsingleton _ isEmpty_twoOp_emptyBi _).elim _ _ }⟩

/-- Degenerate case: there is no non-unital left-lax functor from the point into the empty
bisimplicial set.
Catalogue: rt-def-non-unital-left-lax-functor-between-categories. -/
theorem isEmpty_nonUnitalLeftLaxFunctor_pt_empty :
    IsEmpty (NonUnitalLeftLaxFunctor ptBi.{u} emptyBi.{u}) :=
  laxMap_isEmpty _ (X := twoOpFunctor.obj ptBi) (SSet.opObjEquiv.symm PUnit.unit)
    (isEmpty_twoOp_emptyBi _)

end LaxTransformationSanity
