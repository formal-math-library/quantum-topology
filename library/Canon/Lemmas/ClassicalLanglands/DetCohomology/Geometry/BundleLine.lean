import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundlePullback
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame

/-!
# Line bundles as vector bundles

An invertible module is the same as a module with frames of one member. So invertible modules are
vector bundles, the top exterior power of a bundle of rank `r` is invertible, and the comparison
map of the structure sheaf with pullback is an isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsInvertible.isVectorBundle`.
* `AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank.isInvertible_det`.
* `AlgebraicGeometry.Scheme.Modules.isIso_unitPullback`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

open ClassicalLanglands.CurveBridge

variable {X Y : Scheme.{u}} {L : X.Modules}

/-- A generator is the same as a frame of one member. -/
theorem isGenerator_iff_isFrame {U : X.Opens} {e : Γ(L, U)} :
    IsGenerator L e ↔ IsFrame L fun _ : Fin 1 => e := by
  refine forall₂_congr fun V h => ?_
  have : (frameMap L (fun _ : Fin 1 => e) h) =
      (fun r : Γ(X, V) => r • L.res h e) ∘ Equiv.funUnique (Fin 1) Γ(X, V) := funext fun a => by
    simp [frameMap]
  rw [this]
  exact ((Equiv.funUnique (Fin 1) Γ(X, V)).bijective).of_comp_iff _ |>.symm

/-- A module with frames of one member around every point is invertible. -/
theorem isInvertible_of_frames
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (e : Γ(L, U)), IsFrame L fun _ : Fin 1 => e) :
    L.IsInvertible :=
  isInvertible_of_isGenerator fun x => by
    obtain ⟨U, hxU, e, he⟩ := h x
    exact ⟨U, hxU, e, isGenerator_iff_isFrame.2 he⟩

/-- An invertible module is a vector bundle. -/
theorem IsInvertible.isVectorBundle (hL : L.IsInvertible) : L.IsVectorBundle :=
  isVectorBundle_of_frames fun x => by
    obtain ⟨U, hxU, e, he⟩ := hL.exists_isGenerator x
    exact ⟨U, hxU, 1, _, isGenerator_iff_isFrame.1 he⟩

/-- The determinant of a bundle of rank `r` is invertible. -/
theorem IsLocallyFreeOfRank.isInvertible_det {r : ℕ} {M : X.Modules}
    (hM : M.IsLocallyFreeOfRank r) : (Scheme.Modules.det M r).IsInvertible :=
  isInvertible_of_frames fun x => by
    obtain ⟨U, hxU, e, he⟩ := exists_frame_fin hM x
    exact ⟨U, hxU, _, he.det⟩

/-- The constant function one is a frame of the structure sheaf. -/
theorem isFrame_structureModule (U : X.Opens) :
    IsFrame (structureModule X) fun _ : Fin 1 => (show Γ(structureModule X, U) from (1 : Γ(X, U))) := by
  intro V h
  refine (congrArg Function.Bijective (funext fun a => ?_)).mp
    (Equiv.funUnique (Fin 1) Γ(X, V)).bijective
  rw [frameMap, Fintype.sum_unique]
  change a default = a default * resRing h 1
  rw [map_one, mul_one]

/-- The comparison map of the structure sheaf with pullback is an isomorphism. -/
theorem isIso_unitPullback (g : X ⟶ Y) : IsIso (unitPullback g) := by
  have hqc : (structureModule Y).IsQuasicoherent :=
    (isVectorBundle_of_frames fun y => ⟨⊤, trivial, 1, _, isFrame_structureModule (X := Y) ⊤⟩).isQuasicoherent
  refine isIso_of_frames _ fun x => ⟨g ⁻¹ᵁ ⊤, trivial, _, inferInstance, _,
    isFrame_pullbackSec g (isFrame_structureModule (X := Y) ⊤), ?_⟩
  refine (congrArg (IsFrame _) (funext fun _ => ?_)).mpr (isFrame_structureModule (X := X) (g ⁻¹ᵁ ⊤))
  refine Eq.trans ?_ (map_one (g.app ⊤).hom)
  exact congrArg (fun φ : structureModule Y ⟶ _ => φ.app ⊤ (1 : Γ(Y, ⊤)))
    (((pullbackPushforwardAdjunction g).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply ((pullbackPushforwardAdjunction g).homEquiv _ _) _))

end AlgebraicGeometry.Scheme.Modules
