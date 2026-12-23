import Canon.InfinityCat.CompositeAlgebra
import Canon.InfinityCat.Models.TypeFamiliesBoxes
import Canon.InfinityCat.Models.TypeFamiliesComposite
import Canon.InfinityCat.RelativeTensor.Sanity
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.KanExtension
import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.ShortShapes
import Canon.Lemmas.InfinityCat.LastVertex
import Canon.Lemmas.InfinityCat.TrivialTensor
import Canon.Lemmas.InfinityCat.TruthValuesComposite
import Canon.Lemmas.FurtherNotions.CompositeChains.Witnesses.Bisets
import Mathlib.Algebra.Module.PUnit

/-!
# Tests for composite algebras

In the truth values with `n` compatible tensor products, all equal to disjunction, an algebra
over `Δⁿ_{/I}` is a predicate on the boxes of `I`, monotone for the inclusion of boxes, and it
is composite exactly when its value at every box is the disjunction of its values at the cells
of the cellular subdivisions of the box.  For `n = 1` and `I = [2]` this says that the value at
`(0, 2)` is the disjunction, the tensor product, of the values at `(0, 1)` and `(1, 2)`.  So
the constant algebras are composite, and the algebra of the boxes with a side of length at
least two is an algebra that is not composite as soon as `I` has such a box.  Over the identity
of the base, the trivial infinity-category with `n` compatible tensor products, the unique
algebra of each shape is composite.  Over the active morphisms into the cellular objects over
`[2]`, which do not have good relative tensor products, no algebra is composite; nor is any map
to the horn `Λ[2, 1]` over the base with no tensor products, since the horn is not an
infinity-category.  The category of factorisations over which the colimit is taken contains the
two-sided bar construction: for `I = [2]` it has a factorisation whose cellular morphism is not
injective, with two different morphisms to it.

In the types with one tensor product, the disjoint union, a model that is not thin, the
constant algebra at a type `W` over `Δ_{/[2]}` is composite: its value `W` at `(0, 2)` is the
tensor product of its values at `(0, 1)` and `(1, 2)` over its value at `(1, 1)`, the pushout
of two identities of `W`, and not their plain tensor product, the disjoint union of two copies
of `W`.

In the same model an algebra over `Δ_{/[2]}` with different values is given by subsets of a
type `S`, one for each interval of `[2]` and increasing with the interval, all structure maps
being inclusions.  There every type is an algebra in one way, by the fold map, a bimodule is a
type with maps from the two algebras, and the tensor product of two bimodules over an algebra
is the pushout.  The algebra of subsets is composite exactly when the subset at `(0, 2)` is
the pushout of the subsets at `(0, 1)` and `(1, 2)` along the subset at `(1, 1)`: their union,
with intersection the subset at `(1, 1)`.  So it is not composite when the subset at `(0, 2)`
is the union but the two subsets meet outside the subset at `(1, 1)`, as they do for the plain
tensor product, nor when the subset at `(0, 2)` only contains the union.

In the types with the product an algebra is a monoid, which need not be commutative, and a bimodule
is a type with two commuting actions.  A balanced pairing of two bimodules `M` and `N` over a monoid
`B` is an algebra over `Δ_{/[2]}`, composite exactly when it makes its target the balanced product
`M ×_B N`, their relative tensor product.

An algebra is composite exactly when its values are weak operadic colimits over the cellular
objects.  If tensoring with objects preserves these colimits, this is the source's condition: the
algebra is the operadic left Kan extension of its restriction to the cellular objects.  With good
relative tensor products, as in the source, every associative algebra and every bimodule is
composite: there is nothing to compose.
-/

namespace InfinityCat

namespace CompositeAlgebraSanity

universe u

open CategoryTheory SSet Simplicial Opposite Limits

open PropFam

open ComparisonTheorems.CompositeAlgebra (IsConeAt IsWeakDeltaOperadicColimit IsCellularKanExtension
  cellularSlice isComposite_iff isComposite_iff_of_preservesColimitsOfShape)

variable {n : ℕ} {I : Fin n → SimplexCategory}

/-- A composite algebra is an algebra. -/
theorem isDeltaAlg_of_isComposite {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {M : NDelta.over.{u} I ⟶ C} (h : DeltaAlg.IsComposite p I M) :
    IsDeltaAlg (NDelta.overProj I) p M :=
  h.2.2.1

/-- Composite algebras exist only over an infinity-category with `n` compatible tensor
products each of whose underlying monoidal infinity-categories is a monoidal infinity-category
with good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isComposite {C D : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {M : NDelta.over.{u} I ⟶ C} (h : DeltaAlg.IsComposite p I M) {k : Fin n}
    {r : D ⟶ NDelta.{u} 1} (hr : IsUnderlyingMonoidal p k r) :
    IsDeltaMonoidal n p ∧ IsDeltaMonoidal 1 r ∧ HasGoodRelativeTensorProducts r :=
  ⟨h.1, RelativeTensorSanity.isDeltaMonoidal_of_isUnderlyingMonoidal hr, h.2.1 k D r hr⟩

/-- An algebra in an infinity-category with `n` compatible tensor products and good relative tensor
products is composite exactly when, for every morphism `ξ` from the corolla, its value at `ξ` is the
weak operadic colimit of its values at the cellular objects with an active morphism to `ξ`. -/
theorem isComposite_iff_isWeakDeltaOperadicColimit {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {M : NDelta.over.{u} I ⟶ C} (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hM : IsDeltaAlg (NDelta.overProj I) p M) :
    DeltaAlg.IsComposite p I M ↔ ∀ ξ F, IsConeAt p M ξ F → IsWeakDeltaOperadicColimit p F :=
  isComposite_iff hp hgood hM

/-- The source's definition: if tensoring with an object on either side preserves colimits of the
shapes in question, an algebra is composite exactly when it is the operadic left Kan extension of
its restriction to the cellular objects. -/
theorem isComposite_iff_isCellularKanExtension {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {M : NDelta.over.{u} I ⟶ C} (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hT : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1) (t : D ⟶ C)
      (Y : (deltaUnderlying 1 r : SSet.{u}) _⦋0⦌)
      (T : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r),
      IsPullback t r p (NDelta.incl k) →
        IsBinaryTensor r (𝟙 _) (const Y) T ∨ IsBinaryTensor r (const Y) (𝟙 _) T →
          ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I,
            PreservesColimitsOfShape (cellularSlice ξ : SSet.{u}) T)
    (hM : IsDeltaAlg (NDelta.overProj I) p M) :
    DeltaAlg.IsComposite p I M ↔ IsCellularKanExtension p I M :=
  isComposite_iff_of_preservesColimitsOfShape hp hgood hT hM

/-- In a shape with all sides of length at most one there is nothing to compose: if `p` has good
relative tensor products, every algebra of such a shape is composite.  For `n = 1` these are the
associative algebras, of shape `[0]`, and the bimodules, of shape `[1]`. -/
theorem isComposite_iff_isDeltaAlg_of_le_one {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {M : NDelta.over.{u} I ⟶ C} (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (hI : ∀ k, (I k).len ≤ 1) :
    DeltaAlg.IsComposite p I M ↔ IsDeltaAlg (NDelta.overProj I) p M :=
  ⟨isDeltaAlg_of_isComposite, ComparisonTheorems.TCPresentation.isComposite_of_le_one hp hgood hI⟩

/-- Over the identity of the base, the trivial infinity-category with `n` compatible tensor
products, the projection from the nerve of the opposite of `Δⁿ_{/I}`, the unique algebra of
shape `I`, is composite. -/
theorem isComposite_id_overProj (I : Fin n → SimplexCategory) :
    DeltaAlg.IsComposite (𝟙 (NDelta.{u} n)) I (NDelta.overProj.{u} I) :=
  InfinityCat.isComposite_id_overProj I

/-- Over the active morphisms into the cellular objects over `[2]`, with the functor keeping
the source, no algebra of any shape is composite: if they are a monoidal infinity-category,
they are their own underlying monoidal infinity-category, and they do not have good relative
tensor products. -/
theorem not_isComposite_actArrow (I : Fin 1 → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ nerve ActArrow.{u}) :
    ¬ DeltaAlg.IsComposite (nerveMap ActArrow.proj.{u}) I M := fun h =>
  RelativeTensorSanity.not_hasGoodRelativeTensorProducts_actArrow.1
    (h.2.1 0 _ _ (RelativeTensorSanity.isUnderlyingMonoidal_self _ h.1))

/-- In the truth values with `n` compatible tensor products, the algebra over `Δⁿ_{/I}` of a
monotone predicate on boxes is composite exactly when the predicate holds at a morphism `ξ`
from the corolla only if it holds at a cell of the middle object of some factorisation of `ξ`
into an active and a cellular morphism: the value at `ξ` is the disjunction, the tensor
product, of the values at these cells. -/
theorem isComposite_boxAlg_iff (Pval : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ') :
    DeltaAlg.IsComposite (deltaProj.{u} n) I (boxAlg (isPullback_deltaProj n) I Pval hmono) ↔
      ∀ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I, Pval ξ →
        ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
          Pval (DeltaN.cellHom.{u} a.mid.shape c ≫ a.cell) :=
  PropFam.isComposite_boxAlg_iff _ hmono

/-- In the truth values with `n` compatible tensor products, the constant algebra over
`Δⁿ_{/I}` at a truth value is composite. -/
theorem isComposite_boxAlg_const (P : Prop) :
    DeltaAlg.IsComposite (deltaProj.{u} n) I
      (boxAlg (isPullback_deltaProj n) I (fun _ => P) fun _ _ _ h => h) :=
  (PropFam.isComposite_boxAlg_iff _ _).2 fun ξ h =>
    ⟨DeltaN.ActCell.padded ξ, fun _ => (⟨0, Nat.succ_pos _⟩ : Fin (_ + 1)), h⟩

/-- Over the horn `Λ[2, 1]`, two composable edges without a composite, with any map to the base
with no tensor products, no map from the nerve of the opposite of `Δ⁰_{/I}` is a composite
algebra: the horn is not an infinity-category. -/
theorem not_isComposite_horn (p : (Λ[2, 1] : SSet.{u}) ⟶ NDelta.{u} 0)
    (I : Fin 0 → SimplexCategory) (M : NDelta.over.{u} I ⟶ (Λ[2, 1] : SSet.{u})) :
    ¬ DeltaAlg.IsComposite p I M := fun h =>
  not_isDeltaMonoidal_zero_horn p h.1

/-- In the truth values with `n` compatible tensor products, the boxes of `I` with a side of
length at least two form an algebra over `Δⁿ_{/I}`. -/
theorem isDeltaAlg_boxAlg_long :
    IsDeltaAlg (NDelta.overProj I) (deltaProj.{u} n)
      (boxAlg (isPullback_deltaProj n) I
        (fun ξ => ∃ k, ((ξ k).toOrderHom (0 : Fin 2) : ℕ) + 2 ≤ (ξ k).toOrderHom (1 : Fin 2))
        DeltaN.exists_long_of_boxLE) :=
  isDeltaAlg_boxAlg _ _

/-- In the truth values with `n` compatible tensor products, the algebra of the boxes of `I`
with a side of length at least two is not composite when `I` has a coordinate of length at
least two: its value at the whole of `I` holds, and its values at the cells of a cellular
morphism do not. -/
theorem not_isComposite_boxAlg_long (hI : ∃ k, 2 ≤ (I k).len) :
    ¬ DeltaAlg.IsComposite (deltaProj.{u} n) I
      (boxAlg (isPullback_deltaProj n) I
        (fun ξ => ∃ k, ((ξ k).toOrderHom (0 : Fin 2) : ℕ) + 2 ≤ (ξ k).toOrderHom (1 : Fin 2))
        DeltaN.exists_long_of_boxLE) := by
  intro hc
  obtain ⟨k, hk⟩ := hI
  obtain ⟨a, c, k', hk'⟩ := (PropFam.isComposite_boxAlg_iff _ _).1 hc
    (fun j => SimplexCategory.mkOfLe 0 (Fin.last _) (Fin.zero_le _)) ⟨k, by
      change (0 : ℕ) + 2 ≤ ((Fin.last (I k).len : Fin ((I k).len + 1)) : ℕ)
      rw [Fin.val_last]
      omega⟩
  have hcell : (((a.cell k').toOrderHom (c k').succ : Fin _) : ℕ) ≤
      ((a.cell k').toOrderHom (c k').castSucc : Fin _) + 1 := a.2.2.1 k' (c k')
  change (((a.cell k').toOrderHom ((SimplexCategory.mkOfSucc (c k')).toOrderHom 0) : Fin _) : ℕ)
    + 2 ≤ (a.cell k').toOrderHom ((SimplexCategory.mkOfSucc (c k')).toOrderHom 1) at hk'
  rw [SimplexCategory.mkOfSucc_homToOrderHom_zero, SimplexCategory.mkOfSucc_homToOrderHom_one]
    at hk'
  omega

/-- In the truth values with one tensor product, the disjunction, the algebra over `Δ_{/[2]}`
of a monotone predicate on the intervals of `[2]` is composite exactly when its value at
`(0, 2)` is the disjunction of its values at `(0, 1)` and `(1, 2)`: for `n = 1` and `I = [2]`,
composite means that the value at `(0, 2)` is the tensor product of the values at `(0, 1)` and
`(1, 2)` over the value at `(1, 1)`, which among the truth values, where the value at `(1, 1)`
implies both, is their plain tensor product. -/
theorem isComposite_boxAlg_two_iff
    (Pval : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two) → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ') :
    DeltaAlg.IsComposite (deltaProj.{u} 1) DeltaN.two
        (boxAlg (isPullback_deltaProj 1) DeltaN.two Pval hmono) ↔
      (Pval (fun _ => SimplexCategory.mkOfLe (n := 2) 0 2 (by decide)) ↔
        Pval (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) ∨
          Pval (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide))) := by
  have hk : ∀ k : Fin 1, k = 0 := fun k => Subsingleton.elim k 0
  -- a box inside `(0, 1)` or inside `(1, 2)`
  have hsub : ∀ ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two,
      (((ξ 0).toOrderHom 1 : Fin 3) : ℕ) ≤ ((ξ 0).toOrderHom 0 : Fin 3) + 1 → Pval ξ →
        Pval (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) ∨
          Pval (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) := by
    intro ξ hle hξ
    have h01 : ((ξ 0).toOrderHom 0 : Fin 3) ≤ (ξ 0).toOrderHom 1 :=
      (ξ 0).toOrderHom.monotone (Fin.zero_le _)
    rw [Fin.le_def] at h01
    have h2 : (((ξ 0).toOrderHom 1 : Fin 3) : ℕ) < 3 := ((ξ 0).toOrderHom 1 : Fin 3).isLt
    by_cases h1 : (((ξ 0).toOrderHom 1 : Fin 3) : ℕ) ≤ 1
    · refine Or.inl (hmono ξ _ (fun k => ?_) hξ)
      obtain rfl := hk k
      exact ⟨Fin.zero_le _, Fin.le_def.2 h1⟩
    · refine Or.inr (hmono ξ _ (fun k => ?_) hξ)
      obtain rfl := hk k
      refine ⟨Fin.le_def.2 ?_, Fin.le_def.2 ?_⟩
      · change (1 : ℕ) ≤ ((ξ 0).toOrderHom 0 : Fin 3)
        omega
      · change (((ξ 0).toOrderHom 1 : Fin 3) : ℕ) ≤ 2
        omega
  rw [isComposite_boxAlg_iff]
  constructor
  · intro h
    refine ⟨fun h02 => ?_, fun h' => h'.elim (hmono _ _ fun k => ?_) (hmono _ _ fun k => ?_)⟩
    · obtain ⟨a, c, hc⟩ := h _ h02
      refine hsub _ ?_ hc
      have hcell : (((a.cell 0).toOrderHom (c 0).succ : Fin _) : ℕ) ≤
          ((a.cell 0).toOrderHom (c 0).castSucc : Fin _) + 1 := a.2.2.1 0 (c 0)
      change (((a.cell 0).toOrderHom ((SimplexCategory.mkOfSucc (c 0)).toOrderHom 1) : Fin _) : ℕ)
        ≤ ((a.cell 0).toOrderHom ((SimplexCategory.mkOfSucc (c 0)).toOrderHom 0) : Fin _) + 1
      rw [SimplexCategory.mkOfSucc_homToOrderHom_zero, SimplexCategory.mkOfSucc_homToOrderHom_one]
      exact hcell
    · obtain rfl := hk k
      exact ⟨le_refl _, by decide⟩
    · obtain rfl := hk k
      exact ⟨by decide, le_refl _⟩
  · intro h ξ hξ
    by_cases hcel : DeltaN.IsCellular ξ
    · refine ⟨DeltaN.ActCell.ofCellular.{u} ξ hcel, fun _ => (0 : Fin 1), ?_⟩
      exact (congrArg Pval ((congrArg (· ≫ ξ) (DeltaN.cellHom_corolla _)).trans
        (Category.id_comp ξ))).mpr hξ
    · obtain ⟨h₀, h₁⟩ := DeltaN.ActCell.toOrderHom_eq_of_not_isCellular ξ hcel
      have e : ξ = fun _ => SimplexCategory.mkOfLe (n := 2) 0 2 (by decide) := by
        funext k
        obtain rfl := hk k
        apply SimplexCategory.Hom.ext
        refine OrderHom.ext _ _ (funext fun i => ?_)
        fin_cases i
        · exact h₀
        · exact h₁
      rcases h.1 (e ▸ hξ) with h' | h'
      · refine ⟨DeltaN.ActCell.ofEnds.{u} ξ h₀ h₁, fun _ => (0 : Fin 2), ?_⟩
        refine (congrArg Pval ?_).mpr h'
        funext k
        apply SimplexCategory.Hom.ext
        refine OrderHom.ext _ _ (funext fun i => ?_)
        fin_cases i <;> rfl
      · refine ⟨DeltaN.ActCell.ofEnds.{u} ξ h₀ h₁, fun _ => (1 : Fin 2), ?_⟩
        refine (congrArg Pval ?_).mpr h'
        funext k
        apply SimplexCategory.Hom.ext
        refine OrderHom.ext _ _ (funext fun i => ?_)
        fin_cases i <;> rfl

/-! ### The category of factorisations -/

/-- For `n = 1`, `I = [2]` and the morphism `ξ` from `[1]` onto the end points of `[2]`, the
category of factorisations of `ξ` into an active and a cellular morphism is not a set of
subdivisions into cells: besides the factorisation through `[2]` by the identity, the two
cells `(0, 1)` and `(1, 2)`, it has the factorisation through `[3]` whose cellular morphism
has the values `(0, 1, 1, 2)` and is not injective, the cells `(0, 1)`, `(1, 1)`, `(1, 2)`,
and two different morphisms from the first to the second, the face maps `[2] ⟶ [3]` that
miss `1` and `2`.  These are the two actions of the algebra at `(1, 1)`, so the colimit over
this category is the tensor product over that algebra and not the plain tensor product. -/
theorem exists_actCell_hom_ne (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two)
    (h₀ : (ξ 0).toOrderHom 0 = 0) (h₁ : (ξ 0).toOrderHom 1 = 2) :
    ∃ (a b : DeltaN.ActCell ξ) (g g' : a ⟶ b),
      IsIso a.cell ∧ ¬ Function.Injective (b.cell 0).toOrderHom ∧ g ≠ g' := by
  have hσ₁ : SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.σ (1 : Fin 3) = 𝟙 ⦋2⦌ :=
    SimplexCategory.δ_comp_σ_self (i := (1 : Fin 3))
  have hσ₂ : SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.σ (1 : Fin 3) = 𝟙 ⦋2⦌ :=
    SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 3))
  have hc₂ : IsCellularMap (𝟙 ⦋2⦌) := by
    intro i
    fin_cases i <;> decide
  have hc₃ : IsCellularMap (SimplexCategory.σ (1 : Fin 3)) := by
    intro i
    fin_cases i <;> decide
  have hk : ∀ k : Fin 1, k = 0 := fun k => Subsingleton.elim k 0
  have hξ : ∀ (m : ℕ) (f : ⦋1⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋2⦌), g.toOrderHom (f.toOrderHom 0) = 0 →
      g.toOrderHom (f.toOrderHom 1) = 2 → ∀ k : Fin 1, f ≫ g = ξ k := by
    intro m f g hf₀ hf₁ k
    obtain rfl := hk k
    apply SimplexCategory.Hom.ext
    refine OrderHom.ext _ _ (funext fun i => ?_)
    fin_cases i
    · exact hf₀.trans h₀.symm
    · exact hf₁.trans h₁.symm
  have hact : ∀ k : Fin 1, IsActiveMap (ξ k) := fun k => by
    obtain rfl := hk k
    exact ⟨h₀, h₁⟩
  refine ⟨⟨⟨DeltaN.of DeltaN.two, ξ, 𝟙 _⟩, hact, fun _ => hc₂, Category.comp_id _⟩,
    ⟨⟨DeltaN.of fun _ => ⦋3⦌, fun _ => SimplexCategory.mkOfLe (n := 3) 0 3 (by decide),
      fun _ => SimplexCategory.σ (1 : Fin 3)⟩, fun _ => ⟨rfl, rfl⟩, fun _ => hc₃,
      funext fun k => hξ 3 (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
        (SimplexCategory.σ (1 : Fin 3)) (by decide) (by decide) k⟩,
    ⟨fun _ => SimplexCategory.δ (1 : Fin 4), ?_, funext fun _ => hσ₁⟩,
    ⟨fun _ => SimplexCategory.δ (2 : Fin 4), ?_, funext fun _ => hσ₂⟩, ?_, ?_, ?_⟩
  · funext k
    obtain rfl := hk k
    apply SimplexCategory.Hom.ext
    refine OrderHom.ext _ _ (funext fun i => ?_)
    fin_cases i
    · exact (congrArg (SimplexCategory.δ (1 : Fin 4)).toOrderHom h₀).trans
        (show (SimplexCategory.δ (1 : Fin 4)).toOrderHom (0 : Fin 3) =
          (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)).toOrderHom (0 : Fin 2) by decide)
    · exact (congrArg (SimplexCategory.δ (1 : Fin 4)).toOrderHom h₁).trans
        (show (SimplexCategory.δ (1 : Fin 4)).toOrderHom (2 : Fin 3) =
          (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)).toOrderHom (1 : Fin 2) by decide)
  · funext k
    obtain rfl := hk k
    apply SimplexCategory.Hom.ext
    refine OrderHom.ext _ _ (funext fun i => ?_)
    fin_cases i
    · exact (congrArg (SimplexCategory.δ (2 : Fin 4)).toOrderHom h₀).trans
        (show (SimplexCategory.δ (2 : Fin 4)).toOrderHom (0 : Fin 3) =
          (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)).toOrderHom (0 : Fin 2) by decide)
    · exact (congrArg (SimplexCategory.δ (2 : Fin 4)).toOrderHom h₁).trans
        (show (SimplexCategory.δ (2 : Fin 4)).toOrderHom (2 : Fin 3) =
          (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)).toOrderHom (1 : Fin 2) by decide)
  · change IsIso (𝟙 (DeltaN.of.{u} DeltaN.two))
    infer_instance
  · intro hinj
    have h12 : (SimplexCategory.σ (1 : Fin 3)).toOrderHom (1 : Fin 4) =
        (SimplexCategory.σ (1 : Fin 3)).toOrderHom (2 : Fin 4) := by decide
    exact absurd (hinj h12) (show ¬ ((1 : Fin 4) = 2) by decide)
  · intro h
    have h1 : (SimplexCategory.δ (1 : Fin 4)).toOrderHom (1 : Fin 3) =
        (SimplexCategory.δ (2 : Fin 4)).toOrderHom (1 : Fin 3) :=
      congrArg (fun g : ⦋2⦌ ⟶ ⦋3⦌ => g.toOrderHom (1 : Fin 3))
        (congrFun (congrArg Subtype.val h) (0 : Fin 1))
    exact absurd h1 (by decide)

/-! ### The types with disjoint union -/

/-- In the types with one tensor product, the disjoint union, the constant algebra at a type
`W` over `Δ_{/[2]}` is composite, and its value at an object over `[2]` is the family with one
copy of `W` for each cell of the object.  So its value at every morphism from `[1]` to `[2]`,
in particular at `(0, 1)`, `(1, 1)`, `(1, 2)` and `(0, 2)`, is `W`. -/
theorem isComposite_constAlg_typeFam (W : Type) :
    DeltaAlg.IsComposite (TypeFam.deltaProj 1) DeltaN.two (TypeFam.constAlg W) ∧
      (∀ X : Over (DeltaN.of.{1} DeltaN.two),
        TypeFam.deltaVal ((TypeFam.constAlg W).app (op ⦋0⦌) (nerveEquiv.symm (op X))) =
          ⟨DeltaN.numCells X.left.shape, fun _ => W⟩) ∧
      ∀ ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two,
        TypeFam.deltaVal ((TypeFam.constAlg W).app (op ⦋0⦌)
          (nerveEquiv.symm (op (Over.mk ξ)))) = TypeFam.single.obj W := by
  refine ⟨⟨TypeFam.isDeltaMonoidal_deltaProj 1, fun k D r hr =>
      RelativeTensorSanity.hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_typeFam hr,
    TypeFam.isDeltaAlg_constAlg W, fun ξ => ?_⟩, TypeFam.deltaVal_constAlg W, fun ξ =>
    (TypeFam.deltaVal_constAlg W _).trans
      (congrArg (fun k => (⟨k, fun _ => W⟩ : TypeFam)) (DeltaN.numCells_corolla.{1} 1))⟩
  obtain ⟨G, h, x, h₁, h₂, h₀, hcol, -⟩ :=
    TypeFam.exists_composite_constMap (TypeFam.isPullback_deltaProj 1) W ξ
      (DeltaN.ActCell.nonempty_cell_two ξ) (DeltaN.ActCell.eqvGen_cellRel_two ξ)
  exact ⟨G, h, x, h₁, h₂, h₀, hcol⟩

/-- The value at `(0, 2)` of the composite algebra constant at a type `W` is the tensor product
of its values at `(0, 1)` and `(1, 2)` over its value at `(1, 1)`, and not their plain tensor
product: the two-sided bar construction of its restriction to the cellular objects over `[2]`
has an active pushforward `d` whose value at `[0]`, the plain tensor product, is the disjoint
union of two copies of `W`, while the colimit of `d` is `W`, the pushout of two identities of
`W`, which is the value of the algebra at `(0, 2)`. -/
theorem isComposite_constAlg_typeFam_bar (W : Type) :
    DeltaAlg.IsComposite (TypeFam.deltaProj 1) DeltaN.two (TypeFam.constAlg W) ∧
      ∃ (d : NDelta.{1} 1 ⟶ (deltaUnderlying 1 (TypeFam.deltaProj 1) : SSet.{1}))
        (x : (deltaUnderlying 1 (TypeFam.deltaProj 1) : SSet.{1}) _⦋0⦌),
        RelativeTensorSanity.IsBarColimit (TypeFam.deltaProj 1)
            (nerveMap (DeltaN.cellular.{1} DeltaN.two).ι.op ≫ TypeFam.constAlg W) d x ∧
          TypeFam.deltaVal (d.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌)).1 =
            TypeFam.single.obj (Fin 2 × W) ∧
          TypeFam.deltaVal x.1 = TypeFam.single.obj W := by
  obtain ⟨-, d, x, hbar, hd, hx⟩ := RelativeTensorSanity.exists_isBarColimit_typeFam W
  refine ⟨(isComposite_constAlg_typeFam W).1, d, x, ?_, hd, hx⟩
  rw [TypeFam.nerveMap_comp_constAlg]
  exact hbar

/-! ### Subsets of a type in the types with disjoint union -/

/-- In the types with one tensor product, the disjoint union, the algebra over `Δ_{/[2]}` of
subsets of a type `S`, one for each interval of `[2]` and increasing with the interval, takes
the subset at an interval as its value there. -/
theorem deltaVal_setAlg_typeFam {S : Type}
    (P : (DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) → Set S)
    (hP : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ ⊆ P ξ')
    (ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) :
    TypeFam.deltaVal ((TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two P hP).app
      (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk ξ)))) = TypeFam.single.obj ↥(P ξ) :=
  TypeFam.deltaVal_setAlg hP ξ

/-- In the types with one tensor product, the disjoint union, the algebra over `Δ_{/[2]}` of
subsets of a type `S`, one for each interval of `[2]` and increasing with the interval, is
composite exactly when the subset at `(0, 2)` is the union of the subsets at `(0, 1)` and
`(1, 2)` and the intersection of these two is the subset at `(1, 1)`.  This is the pushout of
the subsets at `(0, 1)` and `(1, 2)` along the subset at `(1, 1)`, and the pushout is the
relative tensor product here: every type is an algebra for the disjoint union in one way, by
the fold map, and the module structures are the inclusions.  So for `n = 1` and `I = [2]` a
composite algebra has the relative tensor product of its values at `(0, 1)` and `(1, 2)` over
its value at `(1, 1)` as its value at `(0, 2)`, in a case where the four values differ. -/
theorem isComposite_setAlg_typeFam_iff {S : Type}
    (P : (DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) → Set S)
    (hP : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ ⊆ P ξ') :
    DeltaAlg.IsComposite (TypeFam.deltaProj 1) DeltaN.two
        (TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two P hP) ↔
      P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 2 (by decide)) =
          P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) ∪
            P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) ∧
        P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) ∩
          P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) =
            P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 1 (by decide)) :=
  ⟨fun h => (TypeFam.forall_setCellRel_two_iff hP).1 fun ξ =>
      (TypeFam.exists_composite_setAlg_iff (TypeFam.isPullback_deltaProj 1) hP ξ).1 (h.2.2.2 ξ),
    fun h => ⟨TypeFam.isDeltaMonoidal_deltaProj 1, fun _ _ _ hr =>
        RelativeTensorSanity.hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_typeFam hr,
      TypeFam.isDeltaAlg_setAlg (TypeFam.isPullback_deltaProj 1) hP, fun ξ =>
        (TypeFam.exists_composite_setAlg_iff (TypeFam.isPullback_deltaProj 1) hP ξ).2
          ((TypeFam.forall_setCellRel_two_iff hP).2 h ξ)⟩⟩

/-- In the types with one tensor product, let `A` and `B` be subsets of a type `S`, `W` a
subset of both and `X` a subset that contains both.  The algebra over `Δ_{/[2]}` with the
values `A` at `(0, 1)`, `B` at `(1, 2)`, `W` at `(1, 1)` and `X` at `(0, 2)` is composite
exactly when `X` is the pushout of `A` and `B` along `W`: the union of `A` and `B`, with
`W` their intersection. -/
theorem isComposite_setAlg_twoSets_iff {S : Type} (A B W X : Set S) (hW : W ⊆ A ∩ B)
    (hX : A ∪ B ⊆ X) :
    DeltaAlg.IsComposite (TypeFam.deltaProj 1) DeltaN.two
        (TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two (TypeFam.twoSets A B W X)
          (TypeFam.twoSets_mono A B W X)) ↔ X = A ∪ B ∧ A ∩ B = W := by
  rw [isComposite_setAlg_typeFam_iff,
    TypeFam.twoSets_zero_one (fun _ h => (hW h).1), TypeFam.twoSets_one_two (fun _ h => (hW h).2),
    TypeFam.twoSets_one_one,
    TypeFam.twoSets_zero_two (fun _ h => hX (Or.inl (hW h).1)) (fun _ h => hX (Or.inl h))
      (fun _ h => hX (Or.inr h))]

/-- Among the subsets of `{0, 1, 2}`, the algebra with the values `{0, 1}` at `(0, 1)`,
`{1, 2}` at `(1, 2)`, `{1}` at `(1, 1)` and the whole set at `(0, 2)` is composite: the whole
set is the pushout of `{0, 1}` and `{1, 2}` along `{1}`, a tensor product over an algebra that
is neither empty nor one of the two bimodules. -/
theorem isComposite_setAlg_fin_three :
    DeltaAlg.IsComposite (TypeFam.deltaProj 1) DeltaN.two
      (TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
        (TypeFam.twoSets ({0, 1} : Set (Fin 3)) {1, 2} {1} Set.univ)
        (TypeFam.twoSets_mono _ _ _ _)) := by
  refine (isComposite_setAlg_twoSets_iff _ _ _ _ ?_ (Set.subset_univ _)).2 ⟨?_, ?_⟩
  · rintro x rfl
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  · ext x
    fin_cases x <;> simp
  · ext x
    fin_cases x <;> simp

/-- Among the subsets of `{0, 1}`, the algebra with the values `{0}` at `(0, 1)`, `{1}` at
`(1, 2)`, the empty set at `(1, 1)` and the whole set at `(0, 2)` is composite: over the empty
algebra, the unit, the relative tensor product is the plain tensor product, the disjoint
union. -/
theorem isComposite_setAlg_disjoint :
    DeltaAlg.IsComposite (TypeFam.deltaProj 1) DeltaN.two
      (TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
        (TypeFam.twoSets ({0} : Set (Fin 2)) {1} ∅ Set.univ)
        (TypeFam.twoSets_mono _ _ _ _)) := by
  refine (isComposite_setAlg_twoSets_iff _ _ _ _ (Set.empty_subset _)
    (Set.subset_univ _)).2 ⟨?_, ?_⟩
  · ext x
    fin_cases x <;> simp
  · ext x
    fin_cases x <;> simp

/-- Among the subsets of `{0, 1}`, the algebra with the value `{0}` at `(0, 1)`, at `(1, 2)`
and at `(0, 2)` and the empty set at `(1, 1)` is an algebra that is not composite: its value
at `(0, 2)` is the union of its values at `(0, 1)` and `(1, 2)`, but their tensor product over
the empty algebra is the disjoint union of two points. -/
theorem not_isComposite_setAlg_of_inter :
    IsDeltaAlg (NDelta.overProj DeltaN.two) (TypeFam.deltaProj 1)
        (TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
          (TypeFam.twoSets ({0} : Set (Fin 2)) {0} ∅ {0}) (TypeFam.twoSets_mono _ _ _ _)) ∧
      ¬ DeltaAlg.IsComposite (TypeFam.deltaProj 1) DeltaN.two
        (TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
          (TypeFam.twoSets ({0} : Set (Fin 2)) {0} ∅ {0}) (TypeFam.twoSets_mono _ _ _ _)) := by
  refine ⟨TypeFam.isDeltaAlg_setAlg _ _, fun h => ?_⟩
  have h2 := ((isComposite_setAlg_twoSets_iff _ _ _ _ (Set.empty_subset _)
    (by simp)).1 h).2
  have h3 : (0 : Fin 2) ∈ (({0} : Set (Fin 2)) ∩ {0}) := ⟨rfl, rfl⟩
  rw [h2] at h3
  exact h3

/-- Among the subsets of `{0, 1}`, the algebra with the value `{0}` at `(0, 1)`, at `(1, 2)`
and at `(1, 1)` and the whole set at `(0, 2)` is an algebra that is not composite: its value
at `(0, 2)` contains the tensor product `{0}` of its values at `(0, 1)` and `(1, 2)` over its
value at `(1, 1)`, and is larger. -/
theorem not_isComposite_setAlg_of_union :
    IsDeltaAlg (NDelta.overProj DeltaN.two) (TypeFam.deltaProj 1)
        (TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
          (TypeFam.twoSets ({0} : Set (Fin 2)) {0} {0} Set.univ)
          (TypeFam.twoSets_mono _ _ _ _)) ∧
      ¬ DeltaAlg.IsComposite (TypeFam.deltaProj 1) DeltaN.two
        (TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
          (TypeFam.twoSets ({0} : Set (Fin 2)) {0} {0} Set.univ)
          (TypeFam.twoSets_mono _ _ _ _)) := by
  refine ⟨TypeFam.isDeltaAlg_setAlg _ _, fun h => ?_⟩
  have h2 := ((isComposite_setAlg_twoSets_iff _ _ _ _ (by simp)
    (Set.subset_univ _)).1 h).1
  have h3 : (1 : Fin 2) ∈ (Set.univ : Set (Fin 2)) := Set.mem_univ _
  rw [h2] at h3
  rcases h3 with h3 | h3 <;> exact absurd h3 (by decide)

/-! ### Bimodules in the types with the product -/

section Bisets

open FurtherNotions.CompositeChains

variable {A B C M N Q : Type} [Monoid A] [Monoid B] [Monoid C]
  [MulAction A M] [MulAction Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [MulAction B N] [MulAction Cᵐᵒᵖ N] [SMulCommClass B Cᵐᵒᵖ N]
  [MulAction A Q] [MulAction Cᵐᵒᵖ Q] [SMulCommClass A Cᵐᵒᵖ Q]

/-- In the types with the product an algebra is a monoid and a bimodule a type with two commuting
actions.  A balanced pairing of bimodules `M` and `N` over a monoid `B`, with values in `Q`, is an
algebra over `Δ_{/[2]}` with the values `M` at `(0, 1)`, `N` at `(1, 2)`, `Q` at `(0, 2)` and the
three monoids at `(0, 0)`, `(1, 1)` and `(2, 2)`.  It is composite exactly when the pairing makes
`Q` the balanced product of `M` and `N` over `B`, the quotient of `M × N` by
`(m b, n) ∼ (m, b n)`. -/
theorem isComposite_bisets_iff (μ : BisetPairing A B C M N Q) :
    IsDeltaAlg (NDelta.overProj DeltaN.two) (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) μ.alg ∧
      (∀ (i j : Fin 3) (h : i ≤ j),
        nerveEquiv ((pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋0⦌)
          (μ.alg.app (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk (Y := DeltaN.corolla.{1} 1)
            (X := DeltaN.of DeltaN.two) fun _ => SimplexCategory.mkOfLe (n := 2) i j h))))) =
          TypeProd.single.obj (![![A, M, Q], ![PEmpty, B, N], ![PEmpty, PEmpty, C]] i j)) ∧
      (DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two μ.alg ↔
        Function.Bijective μ.lift) := by
  refine ⟨μ.isDeltaAlg_alg, fun i j h =>
    (μ.alg_value fun _ => SimplexCategory.mkOfLe (n := 2) i j h).trans ?_, μ.isComposite_alg_iff⟩
  change TypeProd.single.obj (BisetPairing.Hom A B C M N Q (![.left, .middle, .right] i)
    (![.left, .middle, .right] j)) = _
  fin_cases i <;> fin_cases j <;> rfl

variable (A B C M N) in
/-- A real example of the source's kind: for three monoids, commutative or not, two bimodules over
the middle one and their balanced product form a composite algebra, and the balanced product is
their relative tensor product. -/
theorem isComposite_balancedPairing :
    DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two
        (balancedPairing A B C M N).alg ∧
      ∃ x : (deltaUnderlying 1 (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) : SSet.{1}) _⦋0⦌,
        IsRelativeTensorProduct (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
          (nerveMap (DeltaN.cellular.{1} DeltaN.two).ι.op ≫ (balancedPairing A B C M N).alg) x ∧
        nerveEquiv ((pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋0⦌) x.1) =
          TypeProd.single.obj (FoundationalLemmas.Balanced B M N) :=
  ⟨isComposite_alg_balancedPairing A B C M N,
    (balancedPairing A B C M N).exists_isRelativeTensorProduct_of_isComposite
      (isComposite_alg_balancedPairing A B C M N)⟩

/-- A map `f : N → X` of bimodules over `B` and `C` as a pairing of `B`, a bimodule over itself,
with `N`: the value at `(b, n)` is `f (b n)`. -/
def mapPairing {X : Type} [MulAction B X] [MulAction Cᵐᵒᵖ X] [SMulCommClass B Cᵐᵒᵖ X] (f : N → X)
    (hB : ∀ (b : B) n, f (b • n) = b • f n)
    (hC : ∀ (c : C) n, f (MulOpposite.op c • n) = MulOpposite.op c • f n) :
    BisetPairing B B C B N X where
  pair b n := f (b • n)
  pair_smul_left b b' n := by rw [← hB, ← mul_smul, smul_eq_mul]
  pair_smul_mid b b' n := by rw [← mul_smul, op_smul_eq_mul]
  pair_smul_right c b n := by rw [smul_comm, hC]

/-- The algebra of a map `f : N → X` of bimodules, with the values `B` at `(0, 1)`, `N` at `(1, 2)`
and `X` at `(0, 2)`, is composite exactly when `f` is bijective: the tensor product of `B` and `N`
over `B` is `N`. -/
theorem isComposite_mapPairing_iff {X : Type} [MulAction B X] [MulAction Cᵐᵒᵖ X]
    [SMulCommClass B Cᵐᵒᵖ X] {f : N → X} (hB : ∀ (b : B) n, f (b • n) = b • f n)
    (hC : ∀ (c : C) n, f (MulOpposite.op c • n) = MulOpposite.op c • f n) :
    DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two
      (mapPairing f hB hC).alg ↔ Function.Bijective f := by
  have h : Function.Bijective (FoundationalLemmas.Balanced.mk B B N 1) := by
    refine ⟨fun n n' h => ?_, fun z => ?_⟩
    · have h1 := congrArg (mapPairing (C := C) (id : N → N) (fun _ _ => rfl) fun _ _ => rfl).lift h
      exact (one_smul B n).symm.trans (h1.trans (one_smul B n'))
    · obtain ⟨b, n⟩ := z
      exact ⟨b • n, Quot.sound ⟨b, one_mul b, rfl⟩⟩
  refine (BisetPairing.isComposite_alg_iff _).trans
    ((Function.Bijective.of_comp_iff _ h).symm.trans ?_)
  have h2 : (mapPairing f hB hC).lift ∘ FoundationalLemmas.Balanced.mk B B N 1 = f :=
    funext fun n => congrArg f (one_smul B n)
  rw [h2]

/-- So with `N` at `(0, 2)` the algebra is composite.  If `N` has two different elements it is not
composite with a point there, which is smaller than the tensor product, nor with `N × N`, which is
larger. -/
theorem isComposite_mapPairing_id :
    DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two
        (mapPairing (B := B) (C := C) (id : N → N) (fun _ _ => rfl) fun _ _ => rfl).alg ∧
      ∀ n n' : N, n ≠ n' →
        ¬ DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two
            (mapPairing (B := B) (C := C) (fun _ : N => PUnit.unit.{1}) (fun _ _ => rfl)
              fun _ _ => rfl).alg ∧
          ¬ DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) DeltaN.two
            (mapPairing (B := B) (C := C) (fun n : N => (n, n)) (fun _ _ => rfl)
              fun _ _ => rfl).alg := by
  refine ⟨(isComposite_mapPairing_iff _ _).2 Function.bijective_id, fun n n' h =>
    ⟨fun hc => h (((isComposite_mapPairing_iff _ _).1 hc).1 rfl), fun hc => ?_⟩⟩
  obtain ⟨m, hm⟩ := ((isComposite_mapPairing_iff _ _).1 hc).2 (n, n')
  exact h ((congrArg Prod.fst hm).symm.trans (congrArg Prod.snd hm))

end Bisets

end CompositeAlgebraSanity

end InfinityCat
