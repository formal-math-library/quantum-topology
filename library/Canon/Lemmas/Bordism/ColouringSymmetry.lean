/-
Symmetries of the colouring theory: renaming the colours, and a sign action.
-/
import Canon.Lemmas.Bordism.Colouring
import Mathlib.RepresentationTheory.Basic

/-!
# Actions on the modules of the colouring theory

The colouring theory `BordismB.colouringTQFT k κ m` sends a closed manifold `S` to the functions on
the colourings of `S` with the colours `κ`.

* The permutations of the colours act on these functions by renaming the colours:
  `(σ · f) c = f (σ⁻¹ ∘ c)` (`BordismB.Colouring.renameAction`).  The map of every bordism
  commutes with this action (`BordismB.Colouring.map_renameAction`).
* The group `ℤˣ = {1, -1}` acts by its elements as scalars on the module of every non-empty
  manifold, and trivially on the module of the empty manifold
  (`BordismB.Colouring.signAction`).
-/

open CategoryTheory

noncomputable section

namespace BordismB

namespace Colouring

universe u

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- Renaming the colours of the colourings of a space by a permutation of the colours. -/
def renameEquiv {κ : Type*} (σ : Equiv.Perm κ) (T : Type*) [TopologicalSpace T] :
    LocallyConstant T κ ≃ LocallyConstant T κ where
  toFun c := c.map σ
  invFun c := c.map σ.symm
  left_inv c := by ext x; simp
  right_inv c := by ext x; simp

/-- Renaming the colours commutes with the colouring map of a bordism. -/
theorem funLeft_renameEquiv_comp_colourMap (k : Type*) [CommSemiring k] {κ : Type*} [Finite κ]
    (σ : Equiv.Perm κ) (W : BordismB M N) :
    LinearMap.funLeft k k (renameEquiv σ N.carrier) ∘ₗ colourMap k κ W =
      colourMap k κ W ∘ₗ LinearMap.funLeft k k (renameEquiv σ M.carrier) := by
  unfold colourMap
  rw [← LinearMap.spanMap_comp_right, ← LinearMap.spanMap_comp_left]
  exact LinearMap.spanMap_congr (renameEquiv σ W.carrier).symm
    (fun c => by ext x; simp [renameEquiv]) (fun c => by ext x; simp [renameEquiv])

variable (k : Type u) [CommRing k] (κ : Type) [Finite κ]

/-- The action of the permutations of the colours on the module of a closed manifold `S` in the
colouring theory, the functions on the colourings of `S`: `(σ · f) c = f (σ⁻¹ ∘ c)`. -/
def renameAction (m : ℕ) (S : ClosedOrientedManifold m) :
    Representation k (Equiv.Perm κ) ((colouringTQFT k κ m).obj S) where
  toFun σ := LinearMap.funLeft k k (renameEquiv σ⁻¹ S.carrier)
  map_one' := LinearMap.ext fun f => funext fun _ => congrArg f (LocallyConstant.ext fun _ => rfl)
  map_mul' _ _ :=
    LinearMap.ext fun f => funext fun _ => congrArg f (LocallyConstant.ext fun _ => rfl)

variable {k κ}

/-- The renaming action on values: `(σ · f) c = f (σ⁻¹ ∘ c)`. -/
theorem renameAction_apply (S : ClosedOrientedManifold m) (σ : Equiv.Perm κ)
    (f : (colouringTQFT k κ m).obj S) (c : LocallyConstant S.carrier κ) :
    (renameAction k κ m S σ f : LocallyConstant S.carrier κ → k) c =
      (f : LocallyConstant S.carrier κ → k) (c.map σ.symm) :=
  rfl

/-- In the colouring theory the map of every bordism commutes with the renaming of the
colours. -/
theorem map_renameAction {S T : ClosedOrientedManifold m} (W : S ⟶ T) (σ : Equiv.Perm κ)
    (v : (colouringTQFT k κ m).obj S) :
    ((colouringTQFT k κ m).map W).hom (renameAction k κ m S σ v) =
      renameAction k κ m T σ (((colouringTQFT k κ m).map W).hom v) := by
  obtain ⟨W', rfl⟩ := Hom.exists_rep W
  exact (LinearMap.congr_fun (funLeft_renameEquiv_comp_colourMap k σ⁻¹ W') v).symm

variable (k κ)

open Classical in
/-- The sign action of the group `ℤˣ = {1, -1}` on the modules of the colouring theory: an element
acts as the scalar it is on the module of a non-empty manifold, and as the identity on the
module of the empty manifold. -/
def signAction (m : ℕ) (S : ClosedOrientedManifold m) :
    Representation k ℤˣ ((colouringTQFT k κ m).obj S) :=
  if IsEmpty S.carrier then 1
  else (algebraMap k (Module.End k ((colouringTQFT k κ m).obj S))).toMonoidHom.comp
    ((Int.castRingHom k).toMonoidHom.comp (Units.coeHom ℤ))

variable {k κ}

/-- On the module of the empty manifold the sign action is trivial. -/
theorem signAction_empty (m : ℕ) (g : ℤˣ)
    (v : (colouringTQFT k κ m).obj (ClosedOrientedManifold.empty m)) :
    signAction k κ m (ClosedOrientedManifold.empty m) g v = v := by
  unfold signAction
  rw [if_pos (inferInstance : IsEmpty (ClosedOrientedManifold.empty m).carrier)]
  rfl

/-- On the module of a non-empty manifold an element of `ℤˣ` acts as a scalar. -/
theorem signAction_of_nonempty (S : ClosedOrientedManifold m) [Nonempty S.carrier] (g : ℤˣ)
    (v : (colouringTQFT k κ m).obj S) :
    signAction k κ m S g v = (((g : ℤ) : k)) • v := by
  unfold signAction
  rw [if_neg (not_isEmpty_of_nonempty _)]
  rfl

end Colouring

end BordismB
