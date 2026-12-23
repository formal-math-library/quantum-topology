import Canon.CobordismLow.Structured.Proofs.Local.Setting
import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# Reversing one direction of a multisimplex

The covariant involution of the simplex category, applied in one of the directions, gives an
involution of the indices of diagrams.  A diagram composed with it is the diagram that is opposite
in that direction.

## Main definitions

* `CobordismGeneral.Values.revDirections i`: reversing one direction.
* `CobordismGeneral.Values.revIndex i`: the induced involution of indices.

## Main results

* `CobordismGeneral.Values.revIndexInvolution i`: reversing twice is the identity.
-/

open CategoryTheory Opposite CobordismLow

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} (i : Fin n)

/-- The functor of one direction: order reversal there and the identity elsewhere. -/
def revMap {a b : Fin n → SimplexCategory} (f : a ⟶ b) : a ⟶ b :=
  fun j ↦ if j = i then SimplexCategory.rev.map (f j) else f j

/-- In the reversed direction the map is conjugated by order reversal. -/
@[simp]
theorem revMap_self {a b : Fin n → SimplexCategory} (f : a ⟶ b) :
    revMap i f i = SimplexCategory.rev.map (f i) :=
  if_pos rfl

/-- In another direction the map is unchanged. -/
theorem revMap_of_ne {a b : Fin n → SimplexCategory} (f : a ⟶ b) {j : Fin n} (h : j ≠ i) :
    revMap i f j = f j :=
  if_neg h

/-- Reversing one direction of a multisimplex. -/
def revDirections : (Fin n → SimplexCategory) ⥤ (Fin n → SimplexCategory) where
  obj a := a
  map f := revMap i f
  map_id a := funext fun j ↦ by
    unfold revMap
    split_ifs
    · exact SimplexCategory.rev.map_id (a j)
    · rfl
  map_comp f g := funext fun j ↦ by
    rw [Pi.comp_apply]
    unfold revMap
    split_ifs
    · exact SimplexCategory.rev.map_comp (f j) (g j)
    · rfl

/-- Reversing one direction of an index. -/
def revIndex : Local.Index n ⥤ Local.Index n :=
  (𝟭 HigherCat.SegalGamma).prod (revDirections i).op

/-- Reversing a direction keeps the indices. -/
@[simp]
theorem revIndex_obj (d : Local.Index n) : (revIndex i).obj d = d := rfl

/-- Reversing twice leaves maps of indices unchanged. -/
theorem revIndex_map_revIndex_map {d d' : Local.Index n} (u : d ⟶ d') :
    (revIndex i).map ((revIndex i).map u) = u := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
  change revMap i (revMap i u.2.unop) j = _
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [revMap_of_ne i _ h]

/-- **Reversing a direction twice is the identity.** -/
def revIndexInvolution : revIndex i ⋙ revIndex i ≅ 𝟭 (Local.Index n) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun u ↦
    (Category.comp_id _).trans ((revIndex_map_revIndex_map i u).trans (Category.id_comp u).symm)

end CobordismGeneral.Values
