/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionLoop
import Canon.LoopGroup.ConnesFusion.Rotation

/-!
# The rotation of loops of unit quaternions

The rotation of loops on the product of the loop group of the unit quaternions with the circle.

## Main definition

* `ComplementaryLemmas.unitQuaternionRotation`
-/

open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

open UnitQuaternionLoop

attribute [local instance] Manifold.finrank_real_quaternion_fact
  Manifold.lieGroup_unitSphere_quaternion finrank_real_complex_fact'
  UnitQuaternionLoop.lieGroup_smooth

/-- The rotation of loops of unit quaternions that keeps the phase. -/
def unitQuaternionRotation : LoopRotation splitExtension where
  rotation := splitRotation
  continuous_rotation := continuous_rotation
  rightHom_rotation _ _ _ := rfl
  rotation_inl _ _ := rfl

end ComplementaryLemmas

end
