import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Restriction
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Topology.UnitInterval

/-!
# Smooth and continuous families

The common shape of the spaces of smooth families of bordisms over extended simplices and of
continuous families over topological simplices: families are functions to a type of members, of
which some are continuous, some smooth and some roomy, and every member shrinks along a real
parameter to a roomy one.  Restriction to topological simplices is a map from the simplicial set
of smooth families to that of continuous families.

## Main definitions

* `HigherBord.FamilyModel`: the data.
* `HigherBord.FamilyModel.smooth`, `HigherBord.FamilyModel.roomy`,
  `HigherBord.FamilyModel.cont`: the simplicial sets of families.
* `HigherBord.FamilyModel.restrict`: the restriction.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace HigherBord

/-- Families of members over spaces of parameters: a notion of continuous family which is local
for finite closed covers, one of smooth family over extended simplices, one of roomy family, and
a shrinking of members along a real parameter which makes families roomy.  A roomy family which
is smooth on some face hyperplanes deforms to a smooth one, keeping it on these hyperplanes. -/
structure FamilyModel where
  /-- The members of families. -/
  Member : Type
  /-- The continuous families over a space of parameters. -/
  IsFamily {P : Type} [TopologicalSpace P] : (P → Member) → Prop
  isFamily_comp {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {v : P → Member} :
    IsFamily v → ∀ φ : C(Q, P), IsFamily (v ∘ φ)
  isFamily_glue {P ι : Type} [TopologicalSpace P] [Finite ι] {v : P → Member} (C : ι → Set P) :
    (∀ j, IsClosed (C j)) → (∀ x, ∃ j, x ∈ C j) → (∀ j, IsFamily fun x : C j ↦ v x) → IsFamily v
  /-- The smooth families over extended simplices. -/
  IsSmooth {l : ℕ} : (ExtSimplex l → Member) → Prop
  isFamily_of_isSmooth {l : ℕ} {v : ExtSimplex l → Member} : IsSmooth v → IsFamily v
  isSmooth_comp {l l' : ℕ} {v : ExtSimplex l → Member} : IsSmooth v →
    ∀ f : Fin (l' + 1) → Fin (l + 1), IsSmooth (v ∘ ExtSimplex.map f)
  /-- The roomy families. -/
  IsRoomy {P : Type} [TopologicalSpace P] : (P → Member) → Prop
  isRoomy_comp {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {v : P → Member} :
    IsRoomy v → ∀ φ : C(Q, P), IsRoomy (v ∘ φ)
  isRoomy_glue {P ι : Type} [TopologicalSpace P] [Finite ι] {v : P → Member} (C : ι → Set P) :
    (∀ j, IsClosed (C j)) → (∀ x, ∃ j, x ∈ C j) → (∀ j, IsRoomy fun x : C j ↦ v x) → IsRoomy v
  /-- The shrinking of members. -/
  shrink : ℝ → Member → Member
  shrink_zero : ∀ a, shrink 0 a = a
  isFamily_shrink {P : Type} [TopologicalSpace P] {v : P → Member} : IsFamily v →
    ∀ θ : C(P, ℝ), IsFamily fun s ↦ shrink (θ s) (v s)
  isSmooth_shrink {l : ℕ} {v : ExtSimplex l → Member} : IsSmooth v →
    ∀ c : Fin (l + 1) → ℝ, IsSmooth fun s ↦ shrink (ExtSimplex.affine c s) (v s)
  isRoomy_shrink_one {P : Type} [TopologicalSpace P] {v : P → Member} : IsFamily v →
    IsRoomy fun s ↦ shrink 1 (v s)
  isRoomy_shrink {P : Type} [TopologicalSpace P] {v : P → Member} : IsFamily v → IsRoomy v →
    ∀ θ : C(P, ℝ), IsRoomy fun s ↦ shrink (θ s) (v s)
  exists_smoothing {l : ℕ} {v : ExtSimplex l → Member} (F : Finset (Fin (l + 1))) :
    IsFamily v → IsRoomy v →
    (∀ j ∈ F, ∀ (m : ℕ) (f : Fin (m + 1) →o Fin (l + 1)), j ∉ Set.range f →
      IsSmooth (v ∘ ExtSimplex.map f)) →
    ∃ W : ExtSimplex l × unitInterval → Member, IsFamily W ∧ (∀ s, W (s, 0) = v s) ∧
      IsSmooth (fun s ↦ W (s, 1)) ∧ IsRoomy (fun s ↦ W (s, 1)) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W (s, t) = v s

namespace FamilyModel

variable (F : FamilyModel)

/-- An affine function on an extended simplex, as a continuous map. -/
def affineMap {l : ℕ} (c : Fin (l + 1) → ℝ) : C(ExtSimplex l, ℝ) :=
  ⟨ExtSimplex.affine c, continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

/-- The simplicial set of smooth families. -/
def smooth : SSet.{0} where
  obj L := {v : ExtSimplex L.unop.len → F.Member // F.IsSmooth v}
  map α := ↾fun v ↦
    ⟨v.1 ∘ ExtSimplex.map α.unop.toOrderHom, F.isSmooth_comp v.2 _⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (ExtSimplex.map_id s)
  map_comp α β := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (ExtSimplex.map_comp β.unop.toOrderHom α.unop.toOrderHom s)

/-- The smooth roomy families. -/
def roomy : F.smooth.Subcomplex where
  obj _ := {v | F.IsRoomy v.1}
  map _ _ hv := F.isRoomy_comp hv ⟨_, ExtSimplex.continuous_map _⟩

/-- The simplicial set of continuous families over topological simplices. -/
noncomputable def cont : SSet.{0} where
  obj L := {v : Canon.TopologicalSimplex L.unop.len → F.Member // F.IsFamily v}
  map α := ↾fun v ↦
    ⟨v.1 ∘ Canon.TopologicalSimplex.map α.unop, F.isFamily_comp v.2 _⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (congrFun (congrArg DFunLike.coe (Canon.TopologicalSimplex.map_id L.unop)) s)
  map_comp α β := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (congrFun (congrArg DFunLike.coe
      (Canon.TopologicalSimplex.map_comp β.unop α.unop)) s)

/-- The restriction of smooth families to the topological simplices. -/
noncomputable def restrict : F.smooth ⟶ F.cont where
  app _ := ↾fun v ↦
    ⟨v.1 ∘ stdToExt, F.isFamily_comp (F.isFamily_of_isSmooth v.2) ⟨_, continuous_stdToExt⟩⟩
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (stdToExt_map α.unop s).symm

/-- The values at the vertices of a function of the two ends of an edge. -/
def edgeValue (e : Fin 2 → ℝ) {L : SimplexCategoryᵒᵖ} (φ : (Δ[1] : SSet.{0}).obj L) :
    Fin (L.unop.len + 1) → ℝ :=
  e ∘ SSet.stdSimplex.asOrderHom φ

/-- The homotopy which shrinks smooth families by the parameters `e 0` and `e 1` at its ends. -/
def smoothShrink (e : Fin 2 → ℝ) : F.smooth ⊗ Δ[1] ⟶ F.smooth where
  app _ := ↾fun z ↦
    ⟨fun s ↦ F.shrink (ExtSimplex.affine (edgeValue e z.2) s) (z.1.1 s),
      F.isSmooth_shrink z.1.2 _⟩
  naturality L M α := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| funext fun s ↦ by
    exact congrArg (F.shrink · (z.1.1 (ExtSimplex.map α.unop.toOrderHom s)))
      (ExtSimplex.affine_map α.unop.toOrderHom (edgeValue e z.2) s).symm

/-- The homotopy which shrinks continuous families by the parameters `e 0` and `e 1` at its
ends. -/
noncomputable def continuousShrink (e : Fin 2 → ℝ) : F.cont ⊗ Δ[1] ⟶ F.cont where
  app _ := ↾fun z ↦
    ⟨fun s ↦ F.shrink (ExtSimplex.affine (edgeValue e z.2) (stdToExt s)) (z.1.1 s),
      F.isFamily_shrink z.1.2 ((affineMap _).comp ⟨_, continuous_stdToExt⟩)⟩
  naturality L M α := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| funext fun s ↦ by
    refine congrArg (F.shrink · (z.1.1 (Canon.TopologicalSimplex.map α.unop s))) ?_
    exact ((congrArg (ExtSimplex.affine (edgeValue e z.2)) (stdToExt_map α.unop s)).trans
      (ExtSimplex.affine_map α.unop.toOrderHom (edgeValue e z.2) _)).symm

/-- The start of the shrinking homotopy of smooth families. -/
theorem ι₀_smoothShrink (e : Fin 2 → ℝ) (L : SimplexCategoryᵒᵖ) (v : F.smooth.obj L)
    (s : ExtSimplex L.unop.len) :
    ((SSet.ι₀ ≫ F.smoothShrink e).app L v).1 s = F.shrink (e 0) (v.1 s) := by
  refine congrArg (F.shrink · (v.1 s)) ?_
  show ∑ i, s.1 i * e 0 = e 0
  rw [← Finset.sum_mul, s.2, one_mul]

/-- The end of the shrinking homotopy of smooth families. -/
theorem ι₁_smoothShrink (e : Fin 2 → ℝ) (L : SimplexCategoryᵒᵖ) (v : F.smooth.obj L)
    (s : ExtSimplex L.unop.len) :
    ((SSet.ι₁ ≫ F.smoothShrink e).app L v).1 s = F.shrink (e 1) (v.1 s) := by
  refine congrArg (F.shrink · (v.1 s)) ?_
  show ∑ i, s.1 i * e 1 = e 1
  rw [← Finset.sum_mul, s.2, one_mul]

/-- The start of the shrinking homotopy of continuous families. -/
theorem ι₀_continuousShrink (e : Fin 2 → ℝ) (L : SimplexCategoryᵒᵖ) (v : F.cont.obj L)
    (s : Canon.TopologicalSimplex L.unop.len) :
    ((SSet.ι₀ ≫ F.continuousShrink e).app L v).1 s = F.shrink (e 0) (v.1 s) := by
  refine congrArg (F.shrink · (v.1 s)) ?_
  show ∑ i, s.1 i * e 0 = e 0
  rw [← Finset.sum_mul, show ∑ i, s.1 i = 1 from s.2.2, one_mul]

/-- The end of the shrinking homotopy of continuous families. -/
theorem ι₁_continuousShrink (e : Fin 2 → ℝ) (L : SimplexCategoryᵒᵖ) (v : F.cont.obj L)
    (s : Canon.TopologicalSimplex L.unop.len) :
    ((SSet.ι₁ ≫ F.continuousShrink e).app L v).1 s = F.shrink (e 1) (v.1 s) := by
  refine congrArg (F.shrink · (v.1 s)) ?_
  show ∑ i, s.1 i * e 1 = e 1
  rw [← Finset.sum_mul, show ∑ i, s.1 i = 1 from s.2.2, one_mul]

/-- Shrinking keeps roomy families roomy. -/
theorem smoothShrink_mem_roomy (e : Fin 2 → ℝ) (L : SimplexCategoryᵒᵖ)
    (z : (F.smooth ⊗ Δ[1]).obj L) (hz : z.1 ∈ F.roomy.obj L) :
    (F.smoothShrink e).app L z ∈ F.roomy.obj L :=
  F.isRoomy_shrink (F.isFamily_of_isSmooth z.1.2) hz (affineMap _)

/-- The shrinking homotopy of roomy families. -/
def roomyShrink (e : Fin 2 → ℝ) : (F.roomy : SSet.{0}) ⊗ Δ[1] ⟶ (F.roomy : SSet.{0}) :=
  SSet.Subcomplex.lift (F.roomy.ι ▷ Δ[1] ≫ F.smoothShrink e) (by
    rintro L _ ⟨z, rfl⟩
    exact F.smoothShrink_mem_roomy e L _ z.1.2)

end FamilyModel

end HigherBord
