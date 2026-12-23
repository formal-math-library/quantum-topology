import Canon.AlgebraicTopology.Theta.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Maps that generate the anodyne extensions of `Θ_n`-sets

The interval `J` is the free-living isomorphism seen as a `Θ_{n+1}`-set. The suspension of a
`Θ_n`-set has two vertices and, from the first to the second, the given `Θ_n`-set of cells. So the
`k`-fold suspension of `J` is the free-living invertible `(k + 1)`-cell. These `Θ_{n+1}`-sets, the
Segal maps and pushout-products define the anodyne extensions in `Theta/Enrichment`.

## Main definitions

* `CategoryTheory.Theta.interval`: the interval `J`, with its boundary and end points.
* `CategoryTheory.Theta.suspension`: the suspension of a `Θ_n`-set.
* `CategoryTheory.Theta.invertibleCell`: the free-living invertible `(k + 1)`-cell `J_{k+1}`.
* `CategoryTheory.Theta.invertibleCellSource`: its source, a `k`-cell.
* `CategoryTheory.Theta.segalMap`: the Segal map of a square.
* `CategoryTheory.Theta.pushoutProduct`: the pushout-product of two maps.
-/

open CategoryTheory Limits Opposite

namespace CategoryTheory

namespace Theta

variable (n : ℕ)

/-- `Θ_{n+1} → Δ`, `[m](θ_1, …, θ_m) ↦ [m]`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
def baseFunctor : Theta (n + 1) ⥤ SimplexCategory :=
  (Wreath.proj (p := SimplexCategory.intervalModBoundary) (C := thetaOp n)).op ⋙ unopUnop _

/-- Ara's interval `J`: the nerve of the free-living isomorphism pulled back along `Θ_{n+1} → Δ`
(which is its left Kan extension along `Δ ⊂ Θ_{n+1}`); `point` and `boundary` likewise.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
def interval (α : Type) [Category.{0} α] : (Theta (n + 1))ᵒᵖ ⥤ Type :=
  (baseFunctor n).op ⋙ nerve α

/-- The end points `{ε} → J` and the boundary `∂J → J` of Ara's interval.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
def intervalMap {α : Type} (f : α → Bool) :
    interval n (Discrete α) ⟶ interval n (Codiscrete Bool) :=
  Functor.whiskerLeft _ (nerveMap (Discrete.functor fun a => (⟨f a⟩ : Codiscrete Bool)))

variable {n}

/-- A cell of shape `T` of the suspension of a `Θ_n`-set `X`: a map `base` from the vertices of `T`
to the two vertices of the suspension and, where it passes from the first to the second, a cell of
`X` of the shape that `T` has at that place. -/
structure SuspensionCell (X : (Theta n)ᵒᵖ ⥤ Type) (T : Theta (n + 1)) where
  base : op (SimplexCategory.mk 1) ⟶ T.toWreath.base
  fiber (i : (SimplexCategory.intervalModBoundary.obj (op (.mk 1))).obj.Nonbase)
    (j : (SimplexCategory.intervalModBoundary.obj T.toWreath.base).obj.Nonbase) :
    (SimplexCategory.intervalModBoundary.map base).hom.toFun i.1 = j.1 →
      X.obj (op (op (T.toWreath.fiber j)))

namespace SuspensionCell

variable {X : (Theta n)ᵒᵖ ⥤ Type} {S T U : Theta (n + 1)}

theorem ext' {x y : SuspensionCell X T} (hb : x.base = y.base)
    (hf : ∀ i j h h', x.fiber i j h = y.fiber i j h') : x = y := by
  obtain ⟨b, f⟩ := x
  obtain ⟨b', g⟩ := y
  dsimp only at hb
  subst hb
  congr 1
  funext i j h
  exact hf i j h h

/-- The restriction of a cell of the suspension along a map of shapes. -/
def restrict (φ : S ⟶ T) (x : SuspensionCell X T) : SuspensionCell X S where
  base := x.base ≫ (toWreathHom φ).base
  fiber i k h :=
    have hc : (SimplexCategory.intervalModBoundary.map (toWreathHom φ).base).hom.toFun
        ((SimplexCategory.intervalModBoundary.map x.base).hom.toFun i.1) = k.1 := by
      rw [← h, Functor.map_comp]
      rfl
    X.map ((toWreathHom φ).fiber ⟨_, fun e => k.2 (hc.symm.trans ((congrArg _ e).trans
      (SimplexCategory.intervalModBoundary.map (toWreathHom φ).base).hom.map_point))⟩ k hc).op.op
      (x.fiber i _ rfl)

theorem restrict_id (x : SuspensionCell X T) : x.restrict (𝟙 T) = x := by
  refine ext' (Category.comp_id _) ?_
  rintro i ⟨j, hj⟩ h h'
  dsimp only at h'
  subst h'
  exact X.map_id_apply _ _

/-- Restriction takes the piece of a cell at one place to its piece at another. -/
theorem restrict_fiber (φ : S ⟶ T) (x : SuspensionCell X T) {i j k} (hij : _) (hjk : _) (hik) :
    (x.restrict φ).fiber i k hik = X.map ((toWreathHom φ).fiber j k hjk).op.op (x.fiber i j hij) := by
  obtain ⟨j, hj⟩ := j
  dsimp only at hij
  subst hij
  rfl

theorem restrict_comp (φ : S ⟶ T) (χ : T ⟶ U) (x : SuspensionCell X U) :
    x.restrict (φ ≫ χ) = (x.restrict χ).restrict φ := by
  refine ext' (Category.assoc _ _ _).symm fun i k h h' => ?_
  have key : ∀ (i : (SimplexCategory.intervalModBoundary.obj U.toWreath.base).obj.Nonbase)
      (j : (SimplexCategory.intervalModBoundary.obj T.toWreath.base).obj.Nonbase) (hij hjk hik)
      (y : X.obj (op (op (U.toWreath.fiber i)))),
      X.map ((toWreathHom (φ ≫ χ)).fiber i k hik).op.op y =
        X.map ((toWreathHom φ).fiber j k hjk).op.op
          (X.map ((toWreathHom χ).fiber i j hij).op.op y) := by
    rintro i ⟨j, hj⟩ hij hjk hik y
    dsimp only at hij
    subst hij
    exact X.map_comp_apply ((toWreathHom χ).fiber i ⟨_, hj⟩ rfl).op.op
      ((toWreathHom φ).fiber _ k hjk).op.op y
  exact key _ _ _ _ _ _

end SuspensionCell

/-- The suspension of a `Θ_n`-set `X`, a `Θ_{n+1}`-set with two vertices: the cells from the first
to the second are those of `X`, one dimension up, and all others are degenerate. -/
def suspension (X : (Theta n)ᵒᵖ ⥤ Type) : (Theta (n + 1))ᵒᵖ ⥤ Type where
  obj T := SuspensionCell X T.unop
  map φ := TypeCat.ofHom fun x => x.restrict φ.unop
  map_id _ := ConcreteCategory.hom_ext _ _ SuspensionCell.restrict_id
  map_comp f g := ConcreteCategory.hom_ext _ _ (SuspensionCell.restrict_comp g.unop f.unop)

/-- The free-living invertible `(k + 1)`-cell `J_{k+1}` in `Θ_{n+1}`-sets, the `k`-fold suspension
of the interval `J`. -/
def invertibleCell : (k n : ℕ) → k ≤ n → (Theta (n + 1))ᵒᵖ ⥤ Type
  | 0, n, _ => interval n (Codiscrete Bool)
  | k + 1, n + 1, h => suspension (invertibleCell k n (Nat.le_of_succ_le_succ h))

/-- The source of the free-living invertible `(k + 1)`-cell, as a `k`-cell of it. -/
def invertibleCellSource : (k n : ℕ) → (h : k ≤ n) →
    (invertibleCell k n h).obj (op (cell (n + 1) k (h.trans n.le_succ)))
  | 0, _, _ => ComposableArrows.mk₀ (⟨false⟩ : Codiscrete Bool)
  | k + 1, n + 1, h => ⟨𝟙 _, fun _ _ _ => invertibleCellSource k n (Nat.le_of_succ_le_succ h)⟩

/-- The Segal map `Θ[X₂] ⊔_{Θ[X₁]} Θ[X₃] → Θ[X₄]` of a square in `Θ_n`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
noncomputable def segalMap {n : ℕ} (sq : Square (Theta n)) :
    pushout (yoneda.map sq.f₁₂) (yoneda.map sq.f₁₃) ⟶ yoneda.obj sq.X₄ :=
  pushout.desc (yoneda.map sq.f₂₄) (yoneda.map sq.f₃₄)
    (by rw [← Functor.map_comp, ← Functor.map_comp, sq.fac])

/-- The pushout-product `K × B ⊔_{K × A} L × A → L × B` of `e : K → L` and `i : A → B`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
noncomputable def pushoutProduct {K L A B : (Theta (n + 1))ᵒᵖ ⥤ Type} (e : K ⟶ L) (i : A ⟶ B) :
    pushout (prod.map (𝟙 K) i) (prod.map e (𝟙 A)) ⟶ L ⨯ B :=
  pushout.desc (prod.map e (𝟙 B)) (prod.map (𝟙 L) i)
    (by simp only [prod.map_map, Category.id_comp, Category.comp_id])

end Theta

end CategoryTheory
