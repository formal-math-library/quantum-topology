/-
The Euler characteristic of bordisms between bordisms.
-/
import Canon.Bordism.TwoGluing
import Canon.Bordism.TwoMappingCylinder
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.Bordism.EulerChar
import Canon.Lemmas.Bordism.Oriented.TwoClassGlue

/-!
# The Euler characteristic of bordisms between bordisms

By the formula for a gluing along a collared face, the number `χ(W) - χ(T)` of a bordism `W`
from the bordism `S` to the bordism `T` depends only on its class, is additive under both the
vertical and the horizontal composition, and vanishes on mapping cylinders.

## Main results

* `BordismB.TwoBordism.IsVerticalGluing.eulerCharacteristic_add`,
  `BordismB.TwoBordism.IsHorizontalGluing.eulerCharacteristic_add`: its two cases.
* `BordismB.TwoBordism.Class.eulerDefect`: the number `χ(W) - χ(T)`, with
  `eulerDefect_vcomp`, `eulerDefect_hglue` and `eulerDefect_ofDiffeo`.
-/

open Set Function Manifold Topology AlgebraicTopology
open scoped unitInterval ContDiff

noncomputable section

namespace BordismB.TwoBordism

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The integral homology of a bordism between bordisms is of finite type. -/
theorem exists_isHomologyFinite {S T : BordismB M N} (W : TwoBordism S T) :
    ∃ n, IsHomologyFinite W.carrier n :=
  exists_isHomologyFinite_of_compactSpace ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier

/-- The Euler characteristic of a vertical gluing along `T`. -/
theorem IsVerticalGluing.eulerCharacteristic_add {S T U : BordismB M N} {W₁ : TwoBordism S T}
    {W₂ : TwoBordism T U} {X : TwoBordism S U} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsVerticalGluing W₁ W₂ X j₁ j₂) :
    eulerCharacteristic X.carrier + eulerCharacteristic T.carrier =
      eulerCharacteristic W₁.carrier + eulerCharacteristic W₂.carrier := by
  obtain ⟨⟨⟨hj₁, hj₂⟩, ⟨hi₁, hi₂⟩, ⟨hcov, heq⟩, -⟩, -⟩ := h
  obtain ⟨n₁, f₁⟩ := W₁.exists_isHomologyFinite
  obtain ⟨n₂, f₂⟩ := W₂.exists_isHomologyFinite
  obtain ⟨n₃, f₃⟩ := BordismB.exists_isHomologyFinite T
  exact eulerCharacteristic_add_of_collars
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      W₁.isLocalDiffeomorph_targetCollar.contMDiff.continuous W₁.injective_targetCollar
      W₁.isLocalDiffeomorph_targetCollar.isOpenMap)
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      W₂.isLocalDiffeomorph_sourceCollar.contMDiff.continuous W₂.injective_sourceCollar
      W₂.isLocalDiffeomorph_sourceCollar.isOpenMap) hj₁ hj₂ hi₁ hi₂ hcov heq f₁ f₂ f₃

/-- The Euler characteristic of a horizontal gluing along `[0, 1] × N`. -/
theorem IsHorizontalGluing.eulerCharacteristic_add {S T : BordismB M N} {S' T' : BordismB N P}
    {A B : BordismB M P} {W : TwoBordism S T} {W' : TwoBordism S' T'} {X : TwoBordism A B}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    (h : IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j') :
    eulerCharacteristic X.carrier + eulerCharacteristic N.carrier =
      eulerCharacteristic W.carrier + eulerCharacteristic W'.carrier := by
  obtain ⟨-, -, ⟨⟨hj, hj'⟩, ⟨hi, hi'⟩, ⟨hcov, heq⟩, -⟩, -⟩ := h
  obtain ⟨n₁, f₁⟩ := W.exists_isHomologyFinite
  obtain ⟨n₂, f₂⟩ := W'.exists_isHomologyFinite
  obtain ⟨n₃, f₃⟩ := BordismB.exists_isHomologyFinite (BordismB.cylinder N)
  rw [← eulerCharacteristic_cylinder N]
  exact eulerCharacteristic_add_of_collars
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      W.isLocalDiffeomorph_outCollar.contMDiff.continuous W.injective_outCollar
      W.isLocalDiffeomorph_outCollar.isOpenMap)
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      W'.isLocalDiffeomorph_inCollar.contMDiff.continuous W'.injective_inCollar
      W'.isLocalDiffeomorph_inCollar.isOpenMap) hj hj' hi hi' hcov heq f₁ f₂ f₃

/-- The cylinder over a bordism has the Euler characteristic of the bordism. -/
theorem eulerCharacteristic_cylinder (S : BordismB M N) :
    eulerCharacteristic (cylinder S).carrier = eulerCharacteristic S.carrier := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (Icc (0 : ℝ) 1)
  exact (eulerCharacteristic_eq_of_homotopyEquiv
    (e.prodCongr (ContinuousMap.HomotopyEquiv.refl S.carrier))).trans
    (eulerCharacteristic_eq_of_homeomorph (Homeomorph.punitProd S.carrier))

namespace Class

variable {S T U : BordismB M N}

/-- The Euler characteristic of a bordism between bordisms, less that of its target, on
classes. -/
def eulerDefect (c : Class S T) : ℤ :=
  Quotient.liftOn c (fun W => eulerCharacteristic W.carrier - eulerCharacteristic T.carrier)
    fun _ _ h => by
      obtain ⟨ψ, -⟩ := h
      simp only [eulerCharacteristic_eq_of_homeomorph ψ.toHomeomorph]

/-- The value of `eulerDefect` on a representative. -/
theorem eulerDefect_mk (W : TwoBordism S T) :
    eulerDefect (mk W) = eulerCharacteristic W.carrier - eulerCharacteristic T.carrier :=
  rfl

/-- The mapping cylinder of an isomorphism of bordisms has defect `0`. -/
theorem eulerDefect_ofDiffeo (p : CollarDiffeo S T) : eulerDefect (ofDiffeo p) = 0 := by
  rw [ofDiffeo, eulerDefect_mk, sub_eq_zero]
  exact (TwoBordism.eulerCharacteristic_cylinder S).trans
    (eulerCharacteristic_eq_of_homeomorph p.toDiffeomorph.toHomeomorph)

/-- The cylinder has defect `0`. -/
theorem eulerDefect_id (S : BordismB M N) : eulerDefect (Class.id S) = 0 := by
  rw [Class.id, eulerDefect_mk, TwoBordism.eulerCharacteristic_cylinder, sub_self]

/-- The defect is additive under vertical composition. -/
theorem eulerDefect_vcomp (f : Class S T) (g : Class T U) :
    eulerDefect (vcomp f g) = eulerDefect f + eulerDefect g := by
  obtain ⟨W₁, W₂, X, j₁, j₂, h₁, h₂, hX, h⟩ := isVComp_vcomp f g
  rw [← h₁, ← h₂] at hX ⊢
  rw [← hX, eulerDefect_mk, eulerDefect_mk, eulerDefect_mk]
  linarith [h.eulerCharacteristic_add]

/-- The defect is additive under horizontal composition. -/
theorem eulerDefect_hglue {S' T' : BordismB N P} (f : Class S T) (g : Class S' T') :
    eulerDefect (hglue f g) = eulerDefect f + eulerDefect g := by
  obtain ⟨W, W', X, j, j', h₁, h₂, hX, h⟩ := isHComp_hglue f g
  rw [← h₁, ← h₂] at hX ⊢
  rw [← hX, eulerDefect_mk, eulerDefect_mk, eulerDefect_mk]
  linarith [h.eulerCharacteristic_add,
    (isGluing_glueL_glueR T T').eulerCharacteristic_add]

end Class

end BordismB.TwoBordism
