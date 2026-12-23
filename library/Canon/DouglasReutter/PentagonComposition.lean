import Canon.DouglasReutter.PentagonSpace
import Canon.Lemmas.Bicategory.Semistrict.TraceNondegenerate
import Canon.Lemmas.DouglasReutter.StateSumIndependence
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Contraction

/-!
# Composition along the two sides of the pentagon

For a labelled 4-simplex the 2-morphisms on the two tetrahedra of the short side of the pentagon,
or on the three tetrahedra of the long side, compose to an element of a pentagon hom-space.  The
inner labels run over a simplicial skeleton, in which the labelling of the 4-simplex takes its
values.  The transposes of these maps under the trace pairings express the partially dualized 10j
symbols.

## Main definitions

* `DouglasReutter.SimplexLabel.IsIn`: the labellings with values in a simplicial skeleton.
* `DouglasReutter.SimplexLabel.shortSide`, `DouglasReutter.SimplexLabel.longSide`: the maps
  `SC±` and `LC±`.
* `DouglasReutter.SimplexLabel.shortSideDual`, `DouglasReutter.SimplexLabel.longSideDual`: their
  transposes.
* `DouglasReutter.SimplexLabel.zPos`, `DouglasReutter.SimplexLabel.zNeg`: the components `Z±`.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal
open scoped TensorProduct DirectSum

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

section Halves

variable (M : SemistrictMonoidal B) {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₂₄ : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)

/-- The short side in the positive direction: `a₁` on `0234`, the inverse interchanger of
`[012]` and `[234]`, and `a₃` on `0124`, each whiskered with 1-morphisms. -/
def composeShortPos (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄) :
    pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ :=
  eqToHom (pentagon_eq₆ M t₀₁₂ t₀₂₃ t₀₃₄).symm ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ◁ a₁)) ≫
    eqToHom (pentagon_eq₅ M t₀₁₂ t₂₃₄ t₀₂₄).symm ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.interchange t₀₁₂ t₂₃₄).inv ▷ t₀₂₄)) ≫
    eqToHom (pentagon_eq₄ M t₀₁₂ t₂₃₄ t₀₂₄).symm ≫
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorLeft O₀₁).obj ((M.tensorLeft O₁₂).obj t₂₃₄) ◁ a₃)) ≫
    eqToHom (pentagon_eq₃ M t₂₃₄ t₁₂₄ t₀₁₄).symm

/-- The short side in the negative direction: `b₃` on `0124`, the interchanger of `[012]` and
`[234]`, and `b₁` on `0234`, each whiskered with 1-morphisms. -/
def composeShortNeg (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄) :
    eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ ⟶
      pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ :=
  eqToHom (pentagon_eq₃ M t₂₃₄ t₁₂₄ t₀₁₄) ≫
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorLeft O₀₁).obj ((M.tensorLeft O₁₂).obj t₂₃₄) ◁ b₃)) ≫
    eqToHom (pentagon_eq₄ M t₀₁₂ t₂₃₄ t₀₂₄) ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.interchange t₀₁₂ t₂₃₄).hom ▷ t₀₂₄)) ≫
    eqToHom (pentagon_eq₅ M t₀₁₂ t₂₃₄ t₀₂₄) ≫
    (eqToHom (pentagon_assoc' M O₀₁ O₁₂ O₂₃ O₃₄) ◁
      ((M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ◁ b₁)) ≫
    eqToHom (pentagon_eq₆ M t₀₁₂ t₀₂₃ t₀₃₄)

/-- The long side in the positive direction: `a₄` on `0123`, `a₂` on `0134` and `a₀` on `1234`,
each whiskered with 1-morphisms. -/
def composeLongPos (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄) :
    pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ :=
  ((M.tensorRight O₃₄).map a₄ ▷ t₀₃₄) ≫ eqToHom (pentagon_eq₁ M t₁₂₃ t₀₁₃ t₀₃₄) ≫
    ((M.tensorRight O₃₄).obj ((M.tensorLeft O₀₁).obj t₁₂₃) ◁
      (eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ◁ a₂)) ≫
    eqToHom (pentagon_eq₂ M t₁₂₃ t₁₃₄ t₀₁₄) ≫
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁ ((M.tensorLeft O₀₁).map a₀ ▷ t₀₁₄))

/-- The long side in the negative direction: `b₀` on `1234`, `b₂` on `0134` and `b₄` on `0123`,
each whiskered with 1-morphisms. -/
def composeLongNeg (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄) :
    eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ ⟶
      pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ :=
  (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ◁ ((M.tensorLeft O₀₁).map b₀ ▷ t₀₁₄)) ≫
    eqToHom (pentagon_eq₂ M t₁₂₃ t₁₃₄ t₀₁₄).symm ≫
    ((M.tensorRight O₃₄).obj ((M.tensorLeft O₀₁).obj t₁₂₃) ◁
      (eqToHom (M.tensorObj_assoc O₀₁ O₁₃ O₃₄) ◁ b₂)) ≫
    eqToHom (pentagon_eq₁ M t₁₂₃ t₀₁₃ t₀₃₄).symm ≫ ((M.tensorRight O₃₄).map b₄ ▷ t₀₃₄)

end Halves

variable [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}

section Linear

variable {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)
  {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)

/-- `composeLongPos` with the first 2-morphism fixed, as a linear map in the other two. -/
noncomputable def composeLongPosRight (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃) :
    (assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄) ⊗[k]
      (assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄) →ₗ[k]
    (pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄) :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun a₂ a₀ => composeLongPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ a₀)
    (fun _ _ _ => by
      have := h.locallyLinear
      simp only [composeLongPos, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
        Preadditive.comp_add])
    (fun _ _ _ => by
      have := h.locallyLinear
      simp only [composeLongPos, LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul])
    (fun _ _ _ => by
      have := h.locallyLinear
      simp only [composeLongPos, h.tensorLeft_map_add, LocallyLinear.add_whiskerRight (k := k),
        LocallyLinear.whiskerLeft_add (k := k), Preadditive.comp_add])
    (fun _ _ _ => by
      have := h.locallyLinear
      simp only [composeLongPos, h.tensorLeft_map_smul, LocallyLinear.smul_whiskerRight,
        LocallyLinear.whiskerLeft_smul, Linear.comp_smul])

/-- `composeLongPos` as a linear map on the tensor product of the three spaces of 2-morphisms. -/
noncomputable def composeLongPosLinear :
    (assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃) ⊗[k]
      ((assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄) ⊗[k]
        (assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)) →ₗ[k]
    (pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄) :=
  TensorProduct.lift
    { toFun := composeLongPosRight h t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄
      map_add' := fun a a' => TensorProduct.ext' fun b c => by
        have := h.locallyLinear
        simp only [composeLongPosRight, LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          composeLongPos, h.tensorRight_map_add, LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp]
      map_smul' := fun r a => TensorProduct.ext' fun b c => by
        have := h.locallyLinear
        simp only [composeLongPosRight, LinearMap.smul_apply, RingHom.id_apply, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, composeLongPos, h.tensorRight_map_smul, LocallyLinear.smul_whiskerRight,
          Linear.smul_comp] }

/-- `composeLongNeg` with the first 2-morphism fixed, as a linear map in the other two. -/
noncomputable def composeLongNegRight (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    (assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄) ⊗[k]
      (assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄) →ₗ[k]
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ ⟶
      pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄) :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun b₂ b₀ => composeLongNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ b₄ b₂ b₀)
    (fun _ _ _ => by
      have := h.locallyLinear
      simp only [composeLongNeg, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
        Preadditive.comp_add])
    (fun _ _ _ => by
      have := h.locallyLinear
      simp only [composeLongNeg, LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul])
    (fun _ _ _ => by
      have := h.locallyLinear
      simp only [composeLongNeg, h.tensorLeft_map_add, LocallyLinear.add_whiskerRight (k := k),
        LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp])
    (fun _ _ _ => by
      have := h.locallyLinear
      simp only [composeLongNeg, h.tensorLeft_map_smul, LocallyLinear.smul_whiskerRight,
        LocallyLinear.whiskerLeft_smul, Linear.smul_comp])

/-- `composeLongNeg` as a linear map on the tensor product of the three spaces of 2-morphisms. -/
noncomputable def composeLongNegLinear :
    (assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) ⊗[k]
      ((assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄) ⊗[k]
        (assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)) →ₗ[k]
    (eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄ ⟶
      pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄) :=
  TensorProduct.lift
    { toFun := composeLongNegRight h t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄
      map_add' := fun a a' => TensorProduct.ext' fun b c => by
        have := h.locallyLinear
        simp only [composeLongNegRight, LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
          composeLongNeg, h.tensorRight_map_add, LocallyLinear.add_whiskerRight (k := k), Preadditive.comp_add]
      map_smul' := fun r a => TensorProduct.ext' fun b c => by
        have := h.locallyLinear
        simp only [composeLongNegRight, LinearMap.smul_apply, RingHom.id_apply, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, composeLongNeg, h.tensorRight_map_smul, LocallyLinear.smul_whiskerRight,
          Linear.comp_smul] }

end Linear

namespace SimplexLabel

/-- The 2-morphisms of a sign between two parallel 1-morphisms: from `L` to `R` for `true` and
from `R` to `L` for `false`. -/
abbrev SignHom {A X : B} (s : Bool) (L R : A ⟶ X) : Type w := cond s L R ⟶ cond s R L

/-- A labelling of a simplex takes its values in a simplicial skeleton when its objects and its
1-morphisms are chosen ones. -/
def IsIn {n : ℕ} (τ : SimplexLabel M n) (ω : Skeleton M) : Prop :=
  (∀ a b hab, (τ.obj a b hab).1 ∈ ω.obj) ∧
    ∀ a b c hab hbc, (τ.hom a b c hab hbc).1 ∈ ω.hom _ _ _

variable (σ : SimplexLabel M 4)

/-- The object `[ab]` of a labelled 4-simplex. -/
abbrev edge (a b : Fin 5) (hab : a < b := by decide) : B := (σ.obj a b hab).1

/-- The 1-morphism `[abc]` of a labelled 4-simplex. -/
abbrev tri (a b c : Fin 5) (hab : a < b := by decide) (hbc : b < c := by decide) :
    M.tensorObj (σ.edge a b hab) (σ.edge b c hbc) ⟶ σ.edge a c (hab.trans hbc) :=
  (σ.hom a b c hab hbc).1

variable (ω : Skeleton M)

/-- The labels over which the short side sums: a simple 1-morphism of the skeleton on the
triangle `024`. -/
abbrev ShortLabel : Type v := ω.hom (σ.edge 0 2) (σ.edge 2 4) (σ.edge 0 4)

/-- The labels over which the long side sums: an object `X` of the skeleton on the edge `13` and
simple 1-morphisms of the skeleton on the triangles `013`, `123` and `134`. -/
abbrev LongLabel : Type (max u v) :=
  Σ X : ω.obj, ω.hom (σ.edge 0 1) X.1 (σ.edge 0 3) × ω.hom (σ.edge 1 2) (σ.edge 2 3) X.1 ×
    ω.hom X.1 (σ.edge 3 4) (σ.edge 1 4)

variable (k : Type w') [Field k] [∀ a b : B, Linear k (a ⟶ b)]

/-- A summand of the short side: `V^s(0234) ⊗ V^s(0124)`. -/
abbrev ShortSpace (s : Bool) (g : σ.ShortLabel ω) : Type _ :=
  SignHom s (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1) ⊗[k]
    SignHom s (assocLeft M (σ.tri 0 1 2) g.1) (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))

/-- A summand of the long side: `V^s(0123) ⊗ V^s(0134) ⊗ V^s(1234)`. -/
abbrev LongSpace (s : Bool) (l : σ.LongLabel ω) : Type _ :=
  SignHom s (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3)) (assocRight M l.2.2.1.1 l.2.1.1) ⊗[k]
    (SignHom s (assocLeft M l.2.1.1 (σ.tri 0 3 4)) (assocRight M l.2.2.2.1 (σ.tri 0 1 4)) ⊗[k]
      SignHom s (assocLeft M l.2.2.1.1 l.2.2.2.1) (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)))

variable {k} (h : M.IsPrefusion k)

open scoped Classical in
/-- The *short side composition maps* `SC±(01234)` of a labelled 4-simplex, as the map of a sign
`s`: from the direct sum over the labels `[024]` of `V^s(0234) ⊗ V^s(0124)` to `V^s(01234)`,
on a summand the composite of the two 2-morphisms and the interchanger of `[012]` and `[234]`
along the short side of the pentagon, each whiskered with the other 1-morphisms.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.88
See more: douglas-reutter-fusion-2-categories-4-manifolds p.89
See more: douglas-reutter-fusion-2-categories-4-manifolds p.90
Convention: the labels `[024]` are the 1-morphisms of a simplicial skeleton `ω` in which `σ` takes its values; no pivotal structure is used, so sphericality is not assumed. -/
noncomputable def shortSide (_hσ : σ.IsIn ω) : (s : Bool) →
    (⨁ g : σ.ShortLabel ω, σ.ShortSpace ω k s g) →ₗ[k] σ.PentagonSpace s
  | true => DirectSum.toModule k _ _ fun g => TensorProduct.lift <| LinearMap.mk₂ k
      (fun a₁ a₃ => composeShortPos M (σ.tri 0 1 2) (σ.tri 2 3 4) (σ.tri 0 2 3) (σ.tri 1 2 4)
        (σ.tri 0 1 4) g.1 (σ.tri 0 3 4) a₁ a₃)
      (fun _ _ _ => by
        have := h.locallyLinear
        simp only [composeShortPos, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
          Preadditive.comp_add]
        rfl)
      (fun _ _ _ => by
        have := h.locallyLinear
        simp only [composeShortPos, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
          Linear.comp_smul]
        rfl)
      (fun _ _ _ => by
        have := h.locallyLinear
        simp only [composeShortPos, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
          Preadditive.comp_add]
        rfl)
      (fun _ _ _ => by
        have := h.locallyLinear
        simp only [composeShortPos, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
          Linear.comp_smul]
        rfl)
  | false => DirectSum.toModule k _ _ fun g => TensorProduct.lift <| LinearMap.mk₂ k
      (fun b₁ b₃ => composeShortNeg M (σ.tri 0 1 2) (σ.tri 2 3 4) (σ.tri 0 2 3) (σ.tri 1 2 4)
        (σ.tri 0 1 4) g.1 (σ.tri 0 3 4) b₁ b₃)
      (fun _ _ _ => by
        have := h.locallyLinear
        simp only [composeShortNeg, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
          Preadditive.comp_add]
        rfl)
      (fun _ _ _ => by
        have := h.locallyLinear
        simp only [composeShortNeg, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
          Linear.comp_smul]
        rfl)
      (fun _ _ _ => by
        have := h.locallyLinear
        simp only [composeShortNeg, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
          Preadditive.comp_add]
        rfl)
      (fun _ _ _ => by
        have := h.locallyLinear
        simp only [composeShortNeg, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
          Linear.comp_smul]
        rfl)

open scoped Classical in
/-- The *long side composition maps* `LC±(01234)` of a labelled 4-simplex, as the map of a sign
`s`: from the direct sum over the labels `[13]`, `[013]`, `[123]`, `[134]` of
`V^s(0123) ⊗ V^s(0134) ⊗ V^s(1234)` to `V^s(01234)`, on a summand the composite of the three
2-morphisms along the long side of the pentagon, each whiskered with the other 1-morphisms.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.88
See more: douglas-reutter-fusion-2-categories-4-manifolds p.89
See more: douglas-reutter-fusion-2-categories-4-manifolds p.90
Convention: the labels are those of a simplicial skeleton `ω` in which `σ` takes its values; no pivotal structure is used, so sphericality is not assumed. -/
noncomputable def longSide (_hσ : σ.IsIn ω) : (s : Bool) →
    (⨁ l : σ.LongLabel ω, σ.LongSpace ω k s l) →ₗ[k] σ.PentagonSpace s
  | true => DirectSum.toModule k _ _ fun l =>
    composeLongPosLinear h (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1 (σ.tri 0 2 3)
      (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) (σ.tri 0 3 4)
  | false => DirectSum.toModule k _ _ fun l =>
    composeLongNegLinear h (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1 (σ.tri 0 2 3)
      (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) (σ.tri 0 3 4)

variable [IsAlgClosed k] {P : M.PlanarPivotal} (S : Pivotal P)

/-- The trace pairing identifies the 2-morphisms of the sign `!s` between two 1-morphisms with the
dual space of those of the sign `s`. -/
noncomputable def signDual {A X : B} (L R : A ⟶ X) :
    (s : Bool) → SignHom (!s) L R ≃ₗ[k] Module.Dual k (SignHom s L R)
  | true =>
    have := h.isPerfPair_tracePairing S R L
    (h.tracePairing S R L).toPerfPair
  | false =>
    have := h.isPerfPair_tracePairing S L R
    (h.tracePairing S L R).toPerfPair

omit [IsAlgClosed k] in
include h in
/-- Spaces of 2-morphisms of a prefusion 2-category are finite-dimensional. -/
theorem finite_signHom {A X : B} (s : Bool) (L R : A ⟶ X) : Module.Finite k (SignHom s L R) :=
  (h.isFiniteSemisimpleCategory A X).finiteDimensional_hom _ _

open scoped Classical in
/-- The *transpose* `SC∨` of the short side composition map of the sign `s` under the trace
pairings: from the pentagon hom-space of the other sign to the direct sum over the labels `[024]`
of the products of the tetrahedral spaces of the other sign.  Its component at a label pairs with
`a ⊗ b`, factor by factor, to the pairing with the image of `a ⊗ b`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.88
See more: douglas-reutter-fusion-2-categories-4-manifolds p.89
See more: douglas-reutter-fusion-2-categories-4-manifolds p.90
Convention: `k` is algebraically closed, the standing field of the source (p.59), so traces are scalars; `σ` takes its values in the skeleton `ω`; sphericality is not assumed: the pairings are those of the back 2-spherical trace, which is the front one when spherical. -/
noncomputable def shortSideDual (hσ : σ.IsIn ω) (s : Bool) :
    σ.PentagonSpace (!s) →ₗ[k] ⨁ g : σ.ShortLabel ω, σ.ShortSpace ω k (!s) g :=
  have : Finite (σ.ShortLabel ω) := (ω.finite_hom h _ _ _).to_subtype
  have := Fintype.ofFinite (σ.ShortLabel ω)
  (DirectSum.linearEquivFunOnFintype k _ _).symm.toLinearMap ∘ₗ LinearMap.pi fun g =>
    have := fun (A X : B) (L R : A ⟶ X) => finite_signHom h s L R
    ((TensorProduct.congr (signDual h S _ _ s) (signDual h S _ _ s)).trans
        (TensorProduct.dualDistribEquiv k _ _)).symm.toLinearMap ∘ₗ
      (σ.shortSide ω h hσ s ∘ₗ DirectSum.lof k _ _ g).dualMap ∘ₗ
      (signDual h S (σ.pentagonLabels 0) (σ.pentagonLabels 3) s).toLinearMap

open scoped Classical in
/-- The *transpose* `LC∨` of the long side composition map of the sign `s` under the trace
pairings: from the pentagon hom-space of the other sign to the direct sum over the labels `[13]`,
`[013]`, `[123]`, `[134]` of the products of the tetrahedral spaces of the other sign.  Its
component at a label pairs with `a ⊗ b ⊗ c`, factor by factor, to the pairing with the image of
`a ⊗ b ⊗ c`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.88
See more: douglas-reutter-fusion-2-categories-4-manifolds p.89
See more: douglas-reutter-fusion-2-categories-4-manifolds p.90
Convention: `k` is algebraically closed, the standing field of the source (p.59), so traces are scalars; `σ` takes its values in the skeleton `ω`; sphericality is not assumed: the pairings are those of the back 2-spherical trace, which is the front one when spherical. -/
noncomputable def longSideDual (hσ : σ.IsIn ω) (s : Bool) :
    σ.PentagonSpace (!s) →ₗ[k] ⨁ l : σ.LongLabel ω, σ.LongSpace ω k (!s) l :=
  have : Finite ω.obj := (ω.finite_obj h).to_subtype
  have := fun A X Y => (ω.finite_hom h A X Y).to_subtype
  have := Fintype.ofFinite (σ.LongLabel ω)
  (DirectSum.linearEquivFunOnFintype k _ _).symm.toLinearMap ∘ₗ LinearMap.pi fun l =>
    have := fun (A X : B) (L R : A ⟶ X) => finite_signHom h s L R
    ((TensorProduct.congr (signDual h S _ _ s)
          ((TensorProduct.congr (signDual h S _ _ s) (signDual h S _ _ s)).trans
            (TensorProduct.dualDistribEquiv k _ _))).trans
        (TensorProduct.dualDistribEquiv k _ _)).symm.toLinearMap ∘ₗ
      (σ.longSide ω h hσ s ∘ₗ DirectSum.lof k _ _ l).dualMap ∘ₗ
      (signDual h S (σ.pentagonLabels 0) (σ.pentagonLabels 3) s).toLinearMap

open scoped Classical in
/-- The map `Z+(01234)`, the partially dualized 10j symbol: the component from the summand of
the long side at `l` to that of the short side at `g` of `LC+` followed by `SC-∨`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.90
Convention: `k` is algebraically closed, the standing field of the source (p.59), so traces are scalars; `σ` takes its values in the skeleton `ω`; sphericality is not assumed: the pairings are those of the back 2-spherical trace, which is the front one when spherical. -/
noncomputable def zPos (hσ : σ.IsIn ω) (l : σ.LongLabel ω) (g : σ.ShortLabel ω) :
    σ.LongSpace ω k true l →ₗ[k] σ.ShortSpace ω k true g :=
  DirectSum.component k _ _ g ∘ₗ σ.shortSideDual ω h S hσ false ∘ₗ σ.longSide ω h hσ true ∘ₗ
    DirectSum.lof k _ _ l

open scoped Classical in
/-- The map `Z-(01234)`, the partially dualized 10j symbol: the component from the summand of
the short side at `g` to that of the long side at `l` of `SC+` followed by `LC-∨`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.90
Convention: `k` is algebraically closed, the standing field of the source (p.59), so traces are scalars; `σ` takes its values in the skeleton `ω`; sphericality is not assumed: the pairings are those of the back 2-spherical trace, which is the front one when spherical. -/
noncomputable def zNeg (hσ : σ.IsIn ω) (g : σ.ShortLabel ω) (l : σ.LongLabel ω) :
    σ.ShortSpace ω k true g →ₗ[k] σ.LongSpace ω k true l :=
  DirectSum.component k _ _ l ∘ₗ σ.longSideDual ω h S hσ false ∘ₗ σ.shortSide ω h hσ true ∘ₗ
    DirectSum.lof k _ _ g

end SimplexLabel

end DouglasReutter
