import Canon.AlgebraicTopology.HomotopyColimit.Replacement
import Mathlib.Topology.Category.TopCat.Adjunctions
import Mathlib.Topology.Category.TopCat.Limits.Products

open CategoryTheory Limits Opposite Simplicial

universe u

namespace ReplacementSanity

/-- A colimit of objectwise empty spaces is empty. -/
lemma isEmpty_colimit {K : Type u} [SmallCategory K] (F : K ⥤ TopCat.{u})
    (h : ∀ k, IsEmpty (F.obj k)) : IsEmpty (colimit F : TopCat.{u}) := by
  refine ⟨fun z => ?_⟩
  have e := colimit.hom_ext (F := F) (X := TopCat.of (ULift.{u} Bool))
    (f := TopCat.ofHom (ContinuousMap.const _ (ULift.up true)))
    (f' := TopCat.ofHom (ContinuousMap.const _ (ULift.up false)))
    (fun k => by ext x; exact (h k).elim x)
  have := congrArg (fun g => (ConcreteCategory.hom g z).down) e
  have h₂ : true = false := this
  exact absurd h₂ (by decide)

/-- The realization of a levelwise empty simplicial space is empty. -/
lemma isEmpty_geometricRealization (Y : SimplicialObject TopCat.{u})
    (h : ∀ n, IsEmpty (Y.obj n)) : IsEmpty (SimplicialObject.geometricRealization.obj Y) := by
  refine ⟨fun z => ?_⟩
  have e := coend.hom_ext (F := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y)
    (X := TopCat.of (ULift.{u} Bool))
    (f := TopCat.ofHom (ContinuousMap.const _ (ULift.up true)))
    (g := TopCat.ofHom (ContinuousMap.const _ (ULift.up false)))
    (fun n => by
      ext x
      exact (h (op n)).elim (ConcreteCategory.hom
        (SemiCartesianMonoidalCategory.fst (Y.obj (op n)) (SimplexCategory.toTop.obj n)) x))
  have := congrArg (fun g => (ConcreteCategory.hom g z).down) e
  have h₂ : true = false := this
  exact absurd h₂ (by decide)

/-- A point of `Y₀` gives a point of `|Y|`. -/
lemma nonempty_geometricRealization (Y : SimplicialObject TopCat.{u}) (y : Y.obj (op ⦋0⦌)) :
    Nonempty (SimplicialObject.geometricRealization.obj Y) :=
  ⟨ConcreteCategory.hom (coend.ι ((SimplexCategory.realizationBifunctor
    (𝟭 SimplexCategory)).obj Y) ⦋0⦌)
      (y, @Classical.arbitrary (SimplexCategory.toTop.{u}.obj ⦋0⦌) inferInstance)⟩

variable {K : Type u} [SmallCategory K] (D : K ⥤ TopCat.{u})

/-- `srep(D)` is levelwise empty when `D` is objectwise empty. -/
lemma isEmpty_topSimplicialReplacement (h : ∀ k, IsEmpty (D.obj k)) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (D.topSimplicialReplacement.obj n) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨σ, y⟩ := (TopCat.sigmaIsoSigma (fun σ : ComposableArrows Kᵒᵖ n.unop.len =>
    D.obj (σ.obj (Fin.last _)).unop)).hom x
  exact (h _).elim y

/-- `srep'(D)` is levelwise empty when `D` is objectwise empty. -/
lemma isEmpty_simplicialReplacement' (h : ∀ k, IsEmpty (D.obj k)) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (D.simplicialReplacement'.obj n) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨σ, y⟩ := (TopCat.sigmaIsoSigma (fun σ : ComposableArrows K n.unop.len =>
    D.obj (σ.obj 0))).hom x
  exact (h _).elim y

/-- A point of `D(k)` gives a point of `|srep(D)|`. -/
lemma nonempty_realization_topSimplicialReplacement (k : K) (x : D.obj k) :
    Nonempty (SimplicialObject.geometricRealization.obj D.topSimplicialReplacement) :=
  nonempty_geometricRealization _ (ConcreteCategory.hom (Sigma.ι
    (fun σ : ComposableArrows Kᵒᵖ 0 => D.obj (σ.obj (Fin.last 0)).unop)
    (ComposableArrows.mk₀ (op k))) x)

/-- A point of `D(k)` gives a point of `|srep'(D)|`. -/
lemma nonempty_realization_simplicialReplacement' (k : K) (x : D.obj k) :
    Nonempty (SimplicialObject.geometricRealization.obj D.simplicialReplacement') :=
  nonempty_geometricRealization _ (ConcreteCategory.hom (Sigma.ι
    (fun σ : ComposableArrows K 0 => D.obj (σ.obj 0)) (ComposableArrows.mk₀ k)) x)

/-- The step diagram `∅ → ∗` on `0 ⟶ 1`, `j ↦ {k : Fin 2 // k < j}`. -/
def stepDiagram : Fin 2 ⥤ TopCat.{0} where
  obj j := TopCat.of {k : Fin 2 // k < j}
  map f := TopCat.ofHom ⟨fun k => ⟨k.1, lt_of_lt_of_le k.2 (leOfHom f)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The step diagram is empty at every `j ≤ 0`. -/
lemma stepDiagram_isEmpty (j : Fin 2) (hj : j ≤ 0) : IsEmpty (stepDiagram.obj j) :=
  ⟨fun k => Fin.not_lt_zero _ (lt_of_lt_of_le k.2 hj)⟩

/-- The point of the step diagram at `1`. -/
def stepPoint : stepDiagram.obj 1 := ⟨0, by decide⟩

/-- Test (Dugger §9.2): `(QX)_j = hocolim_{(I↓j)} u_j^*X` is empty for `j ≤ 0` when
`X = (∅ → ∗)`, since the slice over `0` sees only `X_0 = ∅`. Catches the constant replacement
`hocolim_I X` (slice forgotten) and `B(I↓j)` (diagram forgotten).
Catalogue: ht-con-the-diagram-qx. -/
theorem overHocolim_stepDiagram_isEmpty (j : Fin 2) (hj : j ≤ 0) :
    IsEmpty (stepDiagram.overHocolim.obj j) :=
  isEmpty_geometricRealization _ (isEmpty_topSimplicialReplacement _ fun Y =>
    stepDiagram_isEmpty _ (le_trans (leOfHom (Y.hom : Y.left ⟶ j)) hj))

/-- `(QX)_1` of `X = (∅ → ∗)` is nonempty (it contains `X_1` at the terminal object
`[1, 𝟙]` of `(I ↓ 1)`). Catches an empty or undercategory-indexed replacement.
Catalogue: ht-con-the-diagram-qx. -/
theorem overHocolim_stepDiagram_one_nonempty : Nonempty (stepDiagram.overHocolim.obj 1) :=
  nonempty_realization_topSimplicialReplacement (Over.forget 1 ⋙ stepDiagram)
    (Over.mk (𝟙 (1 : Fin 2))) stepPoint

/-- Characterisation (Dugger §9.2): on the `0`-simplices `X(k) × Δ⁰` of `(QX)_i` at an object
`[k, g : k → i]` of `(I ↓ i)`, the augmentation `QX ⟶ X` is `X(g)`. Catches an augmentation
through the wrong vertex or the wrong cocone (e.g. one forgetting `g`).
Catalogue: ht-con-the-diagram-qx. -/
theorem overHocolimToSelf_app_zeroSimplex (i : K) (k : Over i) :
    Sigma.ι (fun σ : ComposableArrows (Over i)ᵒᵖ 0 => D.obj (σ.obj (Fin.last 0)).unop.left)
        (ComposableArrows.mk₀ (op k)) ≫
      CartesianMonoidalCategory.lift (𝟙 _) (TopCat.ofHom (ContinuousMap.const _
        (default : SimplexCategory.toTop.{u}.obj ⦋0⦌))) ≫
      coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
        (Over.forget i ⋙ D).topSimplicialReplacement) ⦋0⦌ ≫
      D.overHocolimToSelf.app i = D.map k.hom := by
  have h1 : coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
      (Over.forget i ⋙ D).topSimplicialReplacement) ⦋0⦌ ≫ D.overHocolimToSelf.app i =
        CartesianMonoidalCategory.fst _ _ ≫
          (Over.forget i ⋙ D).topSimplicialReplacement.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ≫
            coequalizer.π _ _ ≫ (Over.forget i ⋙ D).simplicialReplacementToColimit ≫
              colimit.desc _ (D.mapCocone (Over.forgetCocone i)) := by
    change _ ≫ ((SimplicialObject.realizationToCoequalizer _ ≫ _) ≫ _) = _
    erw [Category.assoc]
    exact coend.ι_desc_assoc _ _ _ _
  erw [h1, CartesianMonoidalCategory.lift_fst_assoc,
    show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.Hom.ext_zero_left _ _,
    op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  dsimp only [Functor.simplicialReplacementToColimit]
  erw [coequalizer.π_desc_assoc, Limits.Sigma.ι_desc_assoc, colimit.ι_desc]
  rfl

/-- The inclusion `X_i → (QX)_i` of `X_i = (u_i^*X)([i, 𝟙 i])` at the terminal object
`[i, 𝟙 i]` of `(I↓i)`: the summand `X(i)` of the `0`-chain `[i, 𝟙 i]` in `srep(u_i^*X)_0`,
paired with the point of `Δ⁰`, in the realization. -/
noncomputable def toOverHocolim (X : K ⥤ TopCat.{u}) (i : K) : X.obj i ⟶ X.overHocolim.obj i :=
  Limits.Sigma.ι (fun σ : ComposableArrows (Over i)ᵒᵖ 0 ↦ X.obj (σ.obj (Fin.last 0)).unop.left)
      (ComposableArrows.mk₀ (Opposite.op (Over.mk (𝟙 i)))) ≫
    CartesianMonoidalCategory.lift (𝟙 _) (TopCat.ofHom (ContinuousMap.const _
      (default : SimplexCategory.toTop.{u}.obj (SimplexCategory.mk 0)))) ≫
    coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
      (Over.forget i ⋙ X).topSimplicialReplacement) (SimplexCategory.mk 0)

/-- Characterisation (Dugger §9.2): `X_i → (QX)_i → colim_{(I↓i)} u_i^*X → X_i`, the inclusion
at the terminal object `[i, 𝟙 i]` followed by the augmentation, is the identity. Catches an
inclusion at another object or a constant inclusion.
Catalogue: ht-con-the-diagram-qx. -/
theorem toOverHocolim_overHocolimToSelf_app (i : K) :
    toOverHocolim D i ≫ D.overHocolimToSelf.app i = 𝟙 (D.obj i) := by
  dsimp only [toOverHocolim]
  erw [Category.assoc, Category.assoc, overHocolimToSelf_app_zeroSimplex D i (Over.mk (𝟙 i))]
  exact D.map_id i

/-- Degenerate: `hocolim'` of an objectwise empty diagram is empty. Catches a carrier depending
only on the index category (`B I`, the realization of the nerve).
Catalogue: ht-con-the-alternate-homotopy-colimit-formula-hocolim-x. -/
theorem hocolim'_isEmpty (h : ∀ k, IsEmpty (D.obj k)) : IsEmpty D.hocolim' :=
  isEmpty_geometricRealization _ (isEmpty_simplicialReplacement' D h)

/-- A point of some `D(k)` gives a point of `hocolim' D` (the `0`-simplices contain
`⊔_k D(k)`). Catches an empty or basepoint-only carrier.
Catalogue: ht-con-the-alternate-homotopy-colimit-formula-hocolim-x. -/
theorem hocolim'_nonempty (k : K) (x : D.obj k) : Nonempty D.hocolim' :=
  nonempty_realization_simplicialReplacement' D k x

/-- Check (Dugger, Remark 9.12): `(Q'X)_j = hocolim'_{(I↓j)} u_j^*X` is empty for `j ≤ 0` when
`X = (∅ → ∗)`. This rules out a replacement that ignores the slice `(I↓j)` and is constant
in `j`.
Catalogue: ht-con-the-diagram-q-x. -/
theorem overHocolim'_stepDiagram_isEmpty (j : Fin 2) (hj : j ≤ 0) :
    IsEmpty (stepDiagram.overHocolim'.obj j) :=
  isEmpty_geometricRealization _ (isEmpty_simplicialReplacement' _ fun Y =>
    stepDiagram_isEmpty _ (le_trans (leOfHom (Y.hom : Y.left ⟶ j)) hj))

/-- `(Q'X)_1` of `X = (∅ → ∗)` is nonempty. Catches an empty replacement.
Catalogue: ht-con-the-diagram-q-x. -/
theorem overHocolim'_stepDiagram_one_nonempty : Nonempty (stepDiagram.overHocolim'.obj 1) :=
  nonempty_realization_simplicialReplacement' (Over.forget 1 ⋙ stepDiagram)
    (Over.mk (𝟙 (1 : Fin 2))) stepPoint

/-- Characterisation (Dugger Remark 9.12): on the `0`-simplices `X(k) × Δ⁰` of `(Q'X)_i` at an
object `[k, g : k → i]` of `(I ↓ i)`, the augmentation `Q'X ⟶ X` is `X(g)`; at `[i, 𝟙 i]` it is
the identity of `X_i`. Catches an augmentation forgetting `g`.
Catalogue: ht-con-the-diagram-q-x. -/
theorem overHocolim'ToSelf_app_zeroSimplex (i : K) (k : Over i) :
    Sigma.ι (fun σ : ComposableArrows (Over i) 0 => D.obj (σ.obj 0).left)
        (ComposableArrows.mk₀ k) ≫
      CartesianMonoidalCategory.lift (𝟙 _) (TopCat.ofHom (ContinuousMap.const _
        (default : SimplexCategory.toTop.{u}.obj ⦋0⦌))) ≫
      coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
        (Over.forget i ⋙ D).simplicialReplacement') ⦋0⦌ ≫
      D.overHocolim'ToSelf.app i = D.map k.hom := by
  have h1 : coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
      (Over.forget i ⋙ D).simplicialReplacement') ⦋0⦌ ≫ D.overHocolim'ToSelf.app i =
        CartesianMonoidalCategory.fst _ _ ≫
          Limits.Sigma.desc fun σ : ComposableArrows (Over i) 0 ↦ D.map (σ.obj 0).hom := by
    dsimp only [Functor.overHocolim'ToSelf]
    exact coend.ι_desc _ _ _
  erw [h1, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, Limits.Sigma.ι_desc]
  rfl

/-- Degenerate: along a functor from an empty category, `hocolim_{I→J} A` is empty at every
`j` (a colimit over the empty `(α ↓ j)`). Catches a homotopy right Kan extension (a point there).
Catalogue: ht-con-homotopy-left-kan-extension. -/
theorem relativeHocolim_isEmpty {I J : Type u} [SmallCategory I] [SmallCategory J] [IsEmpty I]
    (α : I ⥤ J) (A : I ⥤ TopCat.{u}) (j : J) : IsEmpty ((α.relativeHocolim A).obj j) :=
  isEmpty_colimit (CostructuredArrow.proj α j ⋙ A.overHocolim) fun k => isEmptyElim k.left

/-- Along `𝟭`, `(hocolim_{𝟭} X)_0 = colim_{(I↓0)} QX` is empty for `X = (∅ → ∗)`.
Catches the global `hocolim_I X` (constant in `j`) and `Ran`-type extensions.
Catalogue: ht-con-homotopy-left-kan-extension. -/
theorem relativeHocolim_id_stepDiagram_zero_isEmpty :
    IsEmpty (((𝟭 (Fin 2)).relativeHocolim stepDiagram).obj 0) :=
  isEmpty_colimit (CostructuredArrow.proj (𝟭 (Fin 2)) 0 ⋙ stepDiagram.overHocolim) fun k =>
    overHocolim_stepDiagram_isEmpty k.left (leOfHom (k.hom : k.left ⟶ 0))

/-- `(hocolim_{𝟭} X)_1` is nonempty for `X = (∅ → ∗)` (it receives `(QX)_1`).
Catches an extension along the wrong slice.
Catalogue: ht-con-homotopy-left-kan-extension. -/
theorem relativeHocolim_id_stepDiagram_one_nonempty :
    Nonempty (((𝟭 (Fin 2)).relativeHocolim stepDiagram).obj 1) := by
  obtain ⟨p⟩ := overHocolim_stepDiagram_one_nonempty
  exact ⟨ConcreteCategory.hom (colimit.ι (CostructuredArrow.proj (𝟭 (Fin 2)) 1 ⋙
    stepDiagram.overHocolim) (CostructuredArrow.mk (𝟙 (1 : Fin 2)))) p⟩

/-- A weighted sum over the vertices of a pushed-forward barycentric vector. -/
theorem sum_map_mul {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y) (t : stdSimplex ℝ X)
    (a : Y → ℝ) : ∑ l, stdSimplex.map g t l * a l = ∑ k, t k * a (g k) := by
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := g) (f := fun k => t k * a (g k))]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.1 hk).2]

/-- A function, as a map to a space without proper open sets. -/
noncomputable def toTrivial {X : TopCat.{u}} {α : Type u} (g : X → α) :
    X ⟶ TopCat.trivial.obj α :=
  TopCat.adj₂.homEquiv X α (TypeCat.ofHom g)

/-- The chain of objects indexing the summand of a point of `srep(D)`. -/
noncomputable def chainOf (n : SimplexCategoryᵒᵖ) :
    D.topSimplicialReplacement.obj n ⟶ TopCat.trivial.obj (ComposableArrows Kᵒᵖ n.unop.len) :=
  Limits.Sigma.desc fun σ => toTrivial fun _ => σ

/-- The summand of `σ` has the chain `σ`. -/
theorem ι_chainOf (n : SimplexCategoryᵒᵖ) (σ : ComposableArrows Kᵒᵖ n.unop.len)
    (y : D.obj (σ.obj (Fin.last _)).unop) :
    chainOf D n (ConcreteCategory.hom (Limits.Sigma.ι
      (fun σ : ComposableArrows Kᵒᵖ n.unop.len => D.obj (σ.obj (Fin.last _)).unop) σ) y) = σ := by
  have h : Limits.Sigma.ι
      (fun σ : ComposableArrows Kᵒᵖ n.unop.len => D.obj (σ.obj (Fin.last _)).unop) σ ≫
        chainOf D n = toTrivial fun _ => σ := Limits.Sigma.ι_desc _ _
  exact ConcreteCategory.congr_hom h y

/-- A simplicial operator restricts the chain. -/
theorem chainOf_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : D.topSimplicialReplacement.obj n) (k : Fin (m.unop.len + 1)) :
    (chainOf D m (D.topSimplicialReplacement.map θ x)).obj k = (chainOf D n x).obj (θ.unop.toOrderHom k) := by
  have h : D.topSimplicialReplacement.map θ ≫ chainOf D m ≫ toTrivial (fun c => c.obj k) =
      chainOf D n ≫ toTrivial (fun c => c.obj (θ.unop.toOrderHom k)) := by
    refine Limits.Sigma.hom_ext _ _ fun σ => ?_
    dsimp only [chainOf, Functor.topSimplicialReplacement, SimplicialObject.twoSidedBar]
    erw [Limits.Sigma.ι_desc_assoc, Category.assoc, Limits.Sigma.ι_desc_assoc,
      Limits.Sigma.ι_desc_assoc]
    rfl
  exact ConcreteCategory.congr_hom h x

/-- The barycentric mean of a function of the objects along the chain of a point of
`|srep(D)|`. -/
noncomputable def weight (f : K → ℝ) :
    SimplicialObject.geometricRealization.obj D.topSimplicialReplacement ⟶
      TopCat.trivial.obj (ULift.{u} ℝ) :=
  coend.desc (F := (SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
      D.topSimplicialReplacement)
    (fun n => toTrivial fun p => ⟨∑ k : Fin (n.len + 1),
      (show stdSimplex ℝ (Fin (n.len + 1)) from p.2.down) k *
        f ((chainOf D (op n) p.1).obj k).unop⟩)
    fun i j g => by
      ext p
      obtain ⟨x, t⟩ := p
      refine ULift.ext _ _ ?_
      change (∑ k : Fin (i.len + 1), (show stdSimplex ℝ (Fin (i.len + 1)) from t.down) k *
          f ((chainOf D (op i) (D.topSimplicialReplacement.map g.op x)).obj k).unop) =
        ∑ l : Fin (j.len + 1),
          (stdSimplex.map g.toOrderHom (show stdSimplex ℝ (Fin (i.len + 1)) from t.down)) l *
            f ((chainOf D (op j) x).obj l).unop
      simp only [chainOf_map]
      exact (sum_map_mul g.toOrderHom _ fun l => f ((chainOf D (op j) x).obj l).unop).symm

/-- The value on the simplices. -/
theorem ι_weight (f : K → ℝ) (n : SimplexCategory) :
    coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
        D.topSimplicialReplacement) n ≫ weight D f =
      toTrivial fun p => ⟨∑ k : Fin (n.len + 1),
        (show stdSimplex ℝ (Fin (n.len + 1)) from p.2.down) k *
          f ((chainOf D (op n) p.1).obj k).unop⟩ :=
  coend.ι_desc _ _ _

/-- The two arrows `0 ≤ 1` over `1`, seen in `QX` of the constant point. -/
noncomputable def endPoint (k : Fin 2) :
    ((Functor.const (Fin 2)).obj (TopCat.of PUnit.{1})).overHocolim.obj 1 :=
  ConcreteCategory.hom (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
      (Over.forget (1 : Fin 2) ⋙ (Functor.const (Fin 2)).obj
        (TopCat.of PUnit.{1})).topSimplicialReplacement) ⦋0⦌)
    (ConcreteCategory.hom (Limits.Sigma.ι
      (fun σ : ComposableArrows (Over (1 : Fin 2))ᵒᵖ 0 =>
        ((Functor.const (Fin 2)).obj (TopCat.of PUnit.{1})).obj (σ.obj (Fin.last 0)).unop.left)
      (ComposableArrows.mk₀ (op (Over.mk (homOfLE (Fin.le_last k) : k ⟶ (1 : Fin 2)))))) PUnit.unit,
      (default : SimplexCategory.toTop.{0}.obj ⦋0⦌))

/-- The weights of the two vertices differ. -/
theorem endPoint_ne : endPoint 0 ≠ endPoint 1 := by
  let D := Over.forget (1 : Fin 2) ⋙ (Functor.const (Fin 2)).obj (TopCat.of PUnit.{1})
  let f : Over (1 : Fin 2) → ℝ := fun k => ((k.left : Fin 2) : ℕ)
  intro h
  have e : ∀ k : Fin 2, weight D f (endPoint k) = ULift.up ((k : ℕ) : ℝ) := fun k => by
    refine (ConcreteCategory.congr_hom (ι_weight D f ⦋0⦌) _).trans ?_
    refine ULift.ext _ _ ?_
    have hc : chainOf D (op ⦋0⦌) (ConcreteCategory.hom (Limits.Sigma.ι
        (fun σ : ComposableArrows (Over (1 : Fin 2))ᵒᵖ 0 => D.obj (σ.obj (Fin.last 0)).unop)
        (ComposableArrows.mk₀ (op (Over.mk (homOfLE (Fin.le_last k) : k ⟶ (1 : Fin 2))))))
          PUnit.unit) = ComposableArrows.mk₀ (op (Over.mk (homOfLE (Fin.le_last k)))) :=
      ι_chainOf D (op ⦋0⦌) _ _
    change ∑ i : Fin 1, (show stdSimplex ℝ (Fin 1) from
      (default : SimplexCategory.toTop.{0}.obj ⦋0⦌).down) i * f (_ : Over (1 : Fin 2)) = _
    rw [Fin.sum_univ_one]
    erw [hc]
    have h1 := stdSimplex.sum_eq_one (show stdSimplex ℝ (Fin 1) from
      (default : SimplexCategory.toTop.{0}.obj ⦋0⦌).down)
    rw [Fin.sum_univ_one] at h1
    rw [h1, one_mul]
    rfl
  have h' := congrArg (fun z => ULift.down (weight D f z)) h
  simp only [e] at h'
  norm_num at h'

/-- Value (Dugger §9.2): on the constant point over `0 → 1` the space `(QX)_1`, the classifying
space of `(I ↓ 1)`, has distinct points over the vertices `[0 → 1]` and `[1 → 1]`, so `QX` is not
`X`.  Catches the colimit in place of the homotopy colimit.
Catalogue: ht-con-the-diagram-qx. -/
theorem exists_ne_overHocolim_point : ∃ p q :
    ((Functor.const (Fin 2)).obj (TopCat.of PUnit.{1})).overHocolim.obj 1, p ≠ q :=
  ⟨endPoint 0, endPoint 1, endPoint_ne⟩

/-- Value (Dugger §9.2): the augmentation of the constant point over `0 → 1` collapses the two
distinct vertices of `(QX)_1`: it is no isomorphism, only a map from the homotopy colimit onto
the value of `X`.  Catches the augmentation of the strict colimit, which is an isomorphism.
Catalogue: ht-con-the-diagram-qx. -/
theorem exists_ne_overHocolimToSelf_eq : ∃ p q :
    ((Functor.const (Fin 2)).obj (TopCat.of PUnit.{1})).overHocolim.obj 1, p ≠ q ∧
      ((Functor.const (Fin 2)).obj (TopCat.of PUnit.{1})).overHocolimToSelf.app 1 p =
        ((Functor.const (Fin 2)).obj (TopCat.of PUnit.{1})).overHocolimToSelf.app 1 q := by
  obtain ⟨p, q, h⟩ := exists_ne_overHocolim_point
  exact ⟨p, q, h, Subsingleton.elim (α := PUnit.{1}) _ _⟩

/-- The constant point over `0 → 1`, restricted to the slice over `1`. -/
noncomputable abbrev sliceDiagram : Over (1 : Fin 2) ⥤ TopCat.{0} :=
  Over.forget (1 : Fin 2) ⋙ (Functor.const (Fin 2)).obj (TopCat.of PUnit.{1})

/-- The object `[k → 1]` of the slice over `1`. -/
def overOne (k : Fin 2) : Over (1 : Fin 2) :=
  Over.mk (homOfLE (Fin.le_last k) : k ⟶ (1 : Fin 2))

/-- A vertex of the replacement of the constant point is given by its object. -/
theorem zeroSimplex_eq (x : sliceDiagram.topSimplicialReplacement.obj (op ⦋0⦌)) (k : Fin 2)
    (h : (chainOf sliceDiagram (op ⦋0⦌) x).obj 0 = op (overOne k)) :
    x = ConcreteCategory.hom (Limits.Sigma.ι
      (fun σ : ComposableArrows (Over (1 : Fin 2))ᵒᵖ 0 =>
        sliceDiagram.obj (σ.obj (Fin.last 0)).unop)
      (ComposableArrows.mk₀ (op (overOne k)))) PUnit.unit := by
  obtain ⟨⟨σ⟩, y, rfl⟩ := Concrete.colimit_exists_rep _ x
  erw [ι_chainOf sliceDiagram (op ⦋0⦌) σ y] at h
  obtain rfl : σ = ComposableArrows.mk₀ (op (overOne k)) := ComposableArrows.ext₀ h
  rfl

/-- The one-simplex of `(QX)_1` over the arrow `[0 → 1] → [1 → 1]` of the slice. -/
noncomputable def edge : sliceDiagram.topSimplicialReplacement.obj (op ⦋1⦌) :=
  ConcreteCategory.hom (Limits.Sigma.ι
    (fun σ : ComposableArrows (Over (1 : Fin 2))ᵒᵖ 1 =>
      sliceDiagram.obj (σ.obj (Fin.last 1)).unop)
    (ComposableArrows.mk₁ ((Over.homMk (homOfLE (by decide)) :
      overOne 0 ⟶ overOne 1)).op)) PUnit.unit

/-- A vertex of that simplex is the corresponding end point. -/
theorem ι_edge_vertex (j : Fin 2) :
    ConcreteCategory.hom (coend.ι ((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj sliceDiagram.topSimplicialReplacement) ⦋1⦌)
      (edge, ULift.up ⟨_, single_mem_stdSimplex ℝ j⟩) = endPoint (Fin.rev j) := by
  have w := ConcreteCategory.congr_hom (coend.condition ((SimplexCategory.realizationBifunctor
    (𝟭 SimplexCategory)).obj sliceDiagram.topSimplicialReplacement)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) (edge, (default : SimplexCategory.toTop.{0}.obj ⦋0⦌))
  have hv : (SimplexCategory.toTop.{0}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))
      (default : SimplexCategory.toTop.{0}.obj ⦋0⦌) =
        ULift.up ⟨_, single_mem_stdSimplex ℝ j⟩ := by
    refine ULift.ext _ _ ?_
    change stdSimplex.map (fun _ : Fin 1 => j) _ = stdSimplex.vertex j
    exact (congrArg (stdSimplex.map fun _ : Fin 1 => j)
      (Subsingleton.elim _ (stdSimplex.vertex (S := ℝ) 0))).trans
      (stdSimplex.map_vertex (fun _ : Fin 1 => j) 0)
  have hx : sliceDiagram.topSimplicialReplacement.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op edge =
      ConcreteCategory.hom (Limits.Sigma.ι
        (fun σ : ComposableArrows (Over (1 : Fin 2))ᵒᵖ 0 =>
          sliceDiagram.obj (σ.obj (Fin.last 0)).unop)
        (ComposableArrows.mk₀ (op (overOne (Fin.rev j))))) PUnit.unit := by
    refine zeroSimplex_eq _ _ ?_
    rw [chainOf_map]
    erw [ι_chainOf]
    fin_cases j <;> rfl
  rw [← hv]
  refine Eq.trans w.symm ?_
  exact congrArg (fun z => ConcreteCategory.hom (coend.ι ((SimplexCategory.realizationBifunctor
    (𝟭 SimplexCategory)).obj sliceDiagram.topSimplicialReplacement) ⦋0⦌)
      (z, (default : SimplexCategory.toTop.{0}.obj ⦋0⦌))) hx

/-- The one-simplex over the arrow `[0 → 1] → [1 → 1]` of the slice joins the end points. -/
theorem joined_overHocolim_endPoints : Joined (endPoint 0) (endPoint 1) := by
  let c : C(stdSimplex ℝ (Fin 2),
      ((Functor.const (Fin 2)).obj (TopCat.of PUnit.{1})).overHocolim.obj 1) :=
    ⟨fun t => ConcreteCategory.hom (coend.ι ((SimplexCategory.realizationBifunctor
      (𝟭 SimplexCategory)).obj sliceDiagram.topSimplicialReplacement) ⦋1⦌) (edge, ULift.up t),
      (ConcreteCategory.hom (coend.ι ((SimplexCategory.realizationBifunctor
        (𝟭 SimplexCategory)).obj sliceDiagram.topSimplicialReplacement) ⦋1⦌)).continuous.comp
          (continuous_const.prodMk continuous_uliftUp)⟩
  refine Joined.symm ⟨⟨c.comp ⟨stdSimplexHomeomorphUnitInterval.symm,
    stdSimplexHomeomorphUnitInterval.symm.continuous⟩, ?_, ?_⟩⟩
  · change c (stdSimplexHomeomorphUnitInterval.symm 0) = endPoint 1
    rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply]
    exact ι_edge_vertex 0
  · change c (stdSimplexHomeomorphUnitInterval.symm 1) = endPoint 0
    rw [← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply]
    exact ι_edge_vertex 1

/-- Value (Dugger §9.2): on the constant point over `0 → 1` the space `(QX)_1 = B(I ↓ 1)` has two
distinct points, its vertices, with a path between them, along the simplex of the arrow
`[0 → 1] → [1 → 1]` of the slice.  Catches the disjoint union over the objects of the slice, with
no simplices between them.
Catalogue: ht-con-the-diagram-qx. -/
theorem exists_ne_joined_overHocolim_point : ∃ p q :
    ((Functor.const (Fin 2)).obj (TopCat.of PUnit.{1})).overHocolim.obj 1, p ≠ q ∧ Joined p q :=
  ⟨endPoint 0, endPoint 1, endPoint_ne, joined_overHocolim_endPoints⟩

end ReplacementSanity
