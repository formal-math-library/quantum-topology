/-
A bordism between unoriented bordisms which is equivalent to the cylinder and is not the
cylinder.
-/
import Canon.Bordism.Unoriented.TwoCylinder
import Canon.Lemmas.Bordism.SqueezedCollar

/-!
# The cylinder with a squeezed collar, without orientations

The cylinder `[0, 1] × S` over a bordism `S`, with the collar of its source followed by a
diffeomorphism of the segment which fixes `[0, 1/8]` and carries `[0, 1/2)` into `[0, 1/4)`.
The new collar agrees with the collar of the cylinder where the half-line coordinate is at most
`1/6`, and not everywhere: this is another bordism from `S` to `S`, equivalent to the cylinder by
the identity map.

## Main definitions

* `Unoriented.BordismB.TwoBordism.squeezedCylinder S`: the cylinder over `S` with the squeezed collar of its
  source.

## Main results

* `Unoriented.BordismB.TwoBordism.cylinder_equiv_squeezedCylinder`: the cylinder is equivalent to the
  cylinder with the squeezed collar.
* `Unoriented.BordismB.TwoBordism.squeezedCylinder_ne_cylinder`: when `S` has a point, the two bordisms are
  different.
-/

namespace Unoriented

open scoped Manifold ContDiff
open Set Manifold _root_.BordismB

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m}

/-- The cylinder `[0, 1] × S` over a bordism `S` with the squeezed collar of its source: a
bordism from `S` to `S` with the manifold, the collar of the target and the collars of the two
sides of the cylinder. -/
def squeezedCylinder (S : BordismB M N) : TwoBordism S S :=
  { cylinder S with
    sourceCollar := squeezedCollar S.carrier
    isLocalDiffeomorph_sourceCollar := isLocalDiffeomorph_squeezedCollar
    injective_sourceCollar := injective_squeezedCollar
    disjoint_range_sourceCollar_targetCollar := disjoint_range_squeezedCollar
    exists_sourceCollar_inCollar := ⟨1 / 6, by norm_num, fun s t x hs _ =>
      (squeezedCollar_of_le (p := (s, S.inCollar (t, x))) (le_of_lt hs)).trans rfl⟩
    exists_sourceCollar_outCollar := ⟨1 / 6, by norm_num, fun s t y hs _ =>
      (squeezedCollar_of_le (p := (s, S.outCollar (t, y))) (le_of_lt hs)).trans rfl⟩
    boundary_eq := by
      have h := (cylinder S).boundary_eq
      change _ = cylinderInCollar S.carrier '' _ ∪ _ ∪ _ at h
      rw [← image_squeezedCollar] at h
      exact h }

/-- The cylinder is equivalent to the cylinder with the squeezed collar, by the identity: the
two collars of the source agree where the half-line coordinate is less than `1/6`. -/
theorem cylinder_equiv_squeezedCylinder (S : BordismB M N) :
    (cylinder S).Equiv (squeezedCylinder S) :=
  ⟨Diffeomorph.refl _ _ _, 1 / 6, by norm_num,
    fun _ hp => (squeezedCollar_of_le (le_of_lt hp)).symm, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- The cylinder with the squeezed collar is not the cylinder when `S` has a point: at half-line
coordinate `1` the collar of the source of the cylinder is at height `1/3`, and the squeezed
collar is below `1/4`. -/
theorem squeezedCylinder_ne_cylinder (S : BordismB M N) [Nonempty S.carrier] :
    squeezedCylinder S ≠ cylinder S := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty S.carrier›
  have hh : HEq (squeezedCylinder S).sourceCollar (cylinder S).sourceCollar := by rw [h]
  have he : squeezedCollar S.carrier = cylinderInCollar S.carrier := eq_of_heq hh
  have h1 := squeezedCollar_fst_lt (X := S.carrier) (halfLineMk 1, x)
  rw [he, cylinderInCollar_fst, halfLineCoord_mk_of_nonneg zero_le_one, collarProfile] at h1
  norm_num at h1

end TwoBordism

end BordismB

end

end Unoriented
