import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.ArrowLevels
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.BimoduleFibre
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Basic
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.OverPair

/-!
# Objects over the shape of a level

The shape of the algebras at a level of the uple space of composite algebras has a first index and
others.  The objects over it are pairs, and with a parameter they are triples.

## Main definitions and results

* `Checks.MoritaMapping.levelPair`: objects over the shape of a level as pairs
* `Checks.MoritaMapping.arrowAssoc`: objects over `([1], I')` with a parameter as triples
* `Checks.MoritaMapping.overMap_comp_eq_iff`: values at an end of the interval
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C T : SSet.{u}}

/-- Pairs of an object over the first index and an object over the others, as objects over the
shape of a level. -/
def levelPair (a : SimplexCategory) (k : Fin (m + 1) → SimplexCategory) :
    NDelta.over.{u} (fun _ : Fin 1 => a) ⊗ NDelta.over.{u} ((initFunctor m).obj k) ⟶
      NDelta.over.{u} (levelShape a k) :=
  HigherCat.NDelta.overPair.{u} (levelShape a k)

instance (a : SimplexCategory) (k : Fin (m + 1) → SimplexCategory) : IsIso (levelPair.{u} a k) :=
  inferInstanceAs (IsIso (HigherCat.NDelta.overPair.{u} (levelShape a k)))

/-- The object of `Δᵐ⁺¹` of a pair. -/
theorem levelPair_comp_overProj (a : SimplexCategory) (k : Fin (m + 1) → SimplexCategory) :
    levelPair.{u} a k ≫ NDelta.overProj _ =
      (NDelta.overProj _ ⊗ₘ NDelta.overProj _) ≫ inv (NDelta.split.{u} m) :=
  HigherCat.NDelta.overPair_comp_overProj.{u} (levelShape a k)

/-- Pairs are natural in the level. -/
theorem levelPair_comp_overMap {a a' : SimplexCategory} (f : a ⟶ a')
    {k k' : Fin (m + 1) → SimplexCategory} (g : k ⟶ k') :
    levelPair.{u} a k ≫ overMap.{u} (levelMap f g) =
      (overMap.{u} (fun _ => f) ⊗ₘ overMap.{u} ((initFunctor m).map g)) ≫ levelPair a' k' :=
  HigherCat.NDelta.overPair_comp_map.{u} (levelMap f g)

/-- Pairs of an object over the interval and an object over the other coordinates, as objects over
the shape of a level of arrows. -/
abbrev arrowPair (k : Fin (m + 1) → SimplexCategory) :
    interval.{u} ⊗ NDelta.over.{u} ((initFunctor m).obj k) ⟶ NDelta.over.{u} (levelShape ⦋1⦌ k) :=
  levelPair ⦋1⦌ k

/-- The object of `Δᵐ⁺¹` of a pair. -/
theorem arrowPair_comp_overProj (k : Fin (m + 1) → SimplexCategory) :
    arrowPair.{u} k ≫ NDelta.overProj _ =
      interval.{u} ◁ NDelta.overProj _ ≫ intervalBase.{u} m := by
  rw [intervalBase, ← Category.assoc, ← tensorHom_def', levelPair_comp_overProj]

/-- Pairs of an object of `Δ` and an object over the other coordinates, as objects over the shape
of a level of the ends of arrows. -/
def endPair (k : Fin (m + 1) → SimplexCategory) :
    NDelta.{u} 1 ⊗ NDelta.over.{u} ((initFunctor m).obj k) ⟶ NDelta.over.{u} (levelShape ⦋0⦌ k) :=
  have := NDelta.isIso_overProj_zero.{u} 1
  inv (NDelta.overProj.{u} fun _ : Fin 1 => ⦋0⦌) ▷ _ ≫ levelPair ⦋0⦌ k

instance (k : Fin (m + 1) → SimplexCategory) : IsIso (endPair.{u} k) :=
  have := NDelta.isIso_overProj_zero.{u} 1
  inferInstanceAs (IsIso (inv (NDelta.overProj.{u} fun _ : Fin 1 => ⦋0⦌) ▷ _ ≫
    levelPair.{u} ⦋0⦌ k))

/-- The object of `Δᵐ⁺¹` of a pair. -/
theorem endPair_comp_overProj (k : Fin (m + 1) → SimplexCategory) :
    endPair.{u} k ≫ NDelta.overProj _ =
      NDelta.{u} 1 ◁ NDelta.overProj _ ≫ inv (NDelta.split.{u} m) := by
  have := NDelta.isIso_overProj_zero.{u} 1
  rw [endPair, Category.assoc, levelPair_comp_overProj, tensorHom_def_assoc,
    inv_hom_whiskerRight'_assoc]

/-- The ends of the interval in a level are those of the interval. -/
theorem endPair_comp_overMap (k : Fin (m + 1) → SimplexCategory) (v : Fin 2) :
    endPair.{u} k ≫ overMap.{u} (levelEnd k v) =
      NDelta.endpoint.{u} v ▷ _ ≫ arrowPair.{u} k := by
  have := NDelta.isIso_overProj_zero.{u} 1
  have h : overMap.{u} ((initFunctor m).map (𝟙 k)) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id]
    exact (NDelta.overFunctor.{u} m).map_id _
  rw [endPair, Category.assoc, levelPair_comp_overMap, ← overProj_endpoint, h, tensorHom_id,
    comp_whiskerRight, Category.assoc, inv_hom_whiskerRight'_assoc]

/-- Objects over the shape of a level, with a parameter, as triples. -/
def arrowAssoc (k : Fin (m + 1) → SimplexCategory) (T : SSet.{u}) :
    NDelta.over.{u} (levelShape ⦋1⦌ k) ⊗ T ⟶
      interval.{u} ⊗ NDelta.over.{u} ((initFunctor m).obj k) ⊗ T :=
  inv (arrowPair.{u} k) ▷ T ≫ (α_ _ _ _).hom

instance (k : Fin (m + 1) → SimplexCategory) : IsIso (arrowAssoc.{u} k T) := by
  unfold arrowAssoc
  infer_instance

/-- The object of `Δᵐ⁺¹` of a triple. -/
theorem arrowAssoc_comp (k : Fin (m + 1) → SimplexCategory) :
    arrowAssoc.{u} k T ≫ interval.{u} ◁ (fst _ T ≫ NDelta.overProj.{u} _) ≫ intervalBase.{u} m =
      fst _ T ≫ NDelta.overProj.{u} _ := by
  have e : inv (arrowPair.{u} k) ≫ interval.{u} ◁ NDelta.overProj.{u} _ ≫ intervalBase.{u} m =
      NDelta.overProj.{u} _ := by
    rw [IsIso.inv_comp_eq, arrowPair_comp_overProj]
  have e' : (α_ interval.{u} (NDelta.over.{u} ((initFunctor m).obj k)) T).hom ≫
      interval.{u} ◁ fst _ T = fst _ T :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [← e, ← CartesianMonoidalCategory.whiskerRight_fst_assoc, arrowAssoc, Category.assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% e']

/-- The triples at a vertex of the parameter. -/
theorem lift_comp_arrowAssoc (k : Fin (m + 1) → SimplexCategory) (t : T _⦋0⦌) :
    lift (𝟙 _) (SSet.const t) ≫ arrowAssoc.{u} k T =
      inv (arrowPair.{u} k) ≫ interval.{u} ◁ lift (𝟙 _) (SSet.const t) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [arrowAssoc]

/-- Triples are natural in the level. -/
theorem overMap_comp_arrowAssoc {k k' : Fin (m + 1) → SimplexCategory} (g : k' ⟶ k) :
    overMap.{u} (levelMap (𝟙 ⦋1⦌) g) ▷ T ≫ arrowAssoc.{u} k T =
      arrowAssoc.{u} k' T ≫ interval.{u} ◁ overMap.{u} ((initFunctor m).map g) ▷ T := by
  have h : levelPair.{u} ⦋1⦌ k' ≫ overMap.{u} (levelMap (𝟙 ⦋1⦌) g) =
      interval.{u} ◁ overMap.{u} ((initFunctor m).map g) ≫ levelPair ⦋1⦌ k := by
    rw [levelPair_comp_overMap, ← id_tensorHom]
    exact congrArg (fun t => (t ⊗ₘ overMap.{u} ((initFunctor m).map g)) ≫ levelPair ⦋1⦌ k)
      ((NDelta.overFunctor.{u} 1).map_id _)
  have h' : overMap.{u} (levelMap (𝟙 ⦋1⦌) g) ≫ inv (levelPair.{u} ⦋1⦌ k) =
      inv (levelPair.{u} ⦋1⦌ k') ≫ interval.{u} ◁ overMap.{u} ((initFunctor m).map g) := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← h, IsIso.inv_hom_id_assoc]
  rw [arrowAssoc, arrowAssoc, ← comp_whiskerRight_assoc, h', comp_whiskerRight_assoc,
    associator_naturality_middle, Category.assoc]

/-- A map of two variables is constant at an algebra over an end of the interval exactly when this
is so for triples. -/
theorem overMap_comp_eq_iff (k : Fin (m + 1) → SimplexCategory) (v : Fin 2)
    (G : interval.{u} ⊗ NDelta.over.{u} ((initFunctor m).obj k) ⊗ T ⟶ C)
    (A : NDelta.{u} (m + 1) ⟶ C) :
    overMap.{u} (levelEnd k v) ▷ T ≫ arrowAssoc.{u} k T ≫ G =
        fst _ T ≫ NDelta.overProj.{u} _ ≫ A ↔
      NDelta.endpoint.{u} v ▷ _ ≫ G =
        NDelta.{u} 1 ◁ (fst _ T ≫ NDelta.overProj.{u} _) ≫ inv (NDelta.split.{u} m) ≫ A := by
  let e := (α_ (NDelta.{u} 1) (NDelta.over.{u} ((initFunctor m).obj k)) T).inv ≫ endPair.{u} k ▷ T
  have h₁ : e ≫ overMap.{u} (levelEnd k v) ▷ T ≫
      arrowAssoc.{u} k T = NDelta.endpoint.{u} v ▷ _ := by
    rw [Category.assoc, ← comp_whiskerRight_assoc, endPair_comp_overMap, arrowAssoc,
      comp_whiskerRight_assoc, hom_inv_whiskerRight'_assoc, ← associator_inv_naturality_left_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h₂ : e ≫ fst _ T ≫ NDelta.overProj.{u} _ =
      NDelta.{u} 1 ◁ (fst _ T ≫ NDelta.overProj.{u} _) ≫ inv (NDelta.split.{u} m) := by
    have e' : (α_ (NDelta.{u} 1) (NDelta.over.{u} ((initFunctor m).obj k)) T).inv ≫ fst _ T =
        NDelta.{u} 1 ◁ fst _ T :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc, endPair_comp_overProj,
      MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% e']
  rw [← cancel_epi e, ← reassoc_of% h₁, ← reassoc_of% h₂]

/-- A pair of an inert morphism and an identity is inert. -/
theorem isInertEdge_intervalBase {e : interval.{u} _⦋1⦌}
    (he : NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e)) (j : (NDelta.{u} m) _⦋0⦌) :
    NDelta.IsInertEdge ((intervalBase.{u} m).app _ (e, (NDelta.{u} m).σ 0 j)) := by
  let z : (NDelta.{u} (m + 1)) _⦋1⦌ := (intervalBase.{u} m).app _ (e, (NDelta.{u} m).σ 0 j)
  have hz : (NDelta.split.{u} m).app _ z =
      ((NDelta.overProj.{u} _).app _ e, (NDelta.{u} m).σ 0 j) := by
    have h : intervalBase.{u} m ≫ NDelta.split.{u} m = NDelta.overProj.{u} _ ▷ NDelta.{u} m := by
      rw [intervalBase, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact congrArg (fun t => t.app (op ⦋1⦌) (e, (NDelta.{u} m).σ 0 j)) h
  have h₀ : NDelta.IsInertEdge (((NDelta.split.{u} m).app _ z).1) := by rwa [hz]
  have h₁ : NDelta.IsInertEdge (((NDelta.split.{u} m).app _ z).2) := by
    have h : (ComposableArrows.hom ((NDelta.{u} m).σ 0 j)).unop = 𝟙 _ :=
      congrArg Quiver.Hom.unop (j.map_id _)
    rw [hz]
    intro k i
    change (((ComposableArrows.hom ((NDelta.{u} m).σ 0 j)).unop k).toOrderHom i : ℕ) =
      (((ComposableArrows.hom ((NDelta.{u} m).σ 0 j)).unop k).toOrderHom 0 : ℕ) + i
    rw [h]
    exact (Nat.zero_add _).symm
  exact Fin.cases (h₀ 0) h₁

end Checks.MoritaMapping

end
