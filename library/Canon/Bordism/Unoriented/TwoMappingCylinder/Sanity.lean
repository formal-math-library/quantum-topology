/-
Tests for mapping cylinders of diffeomorphisms of bordisms.
-/
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Bordism.TwoMappingCylinder
import Canon.Bordism.Unoriented.Monoidal
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Bordism.Unoriented.Witnesses.Circle
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoCollar
import Canon.Lemmas.Bordism.Unoriented.TwoMappingCylinderGluing

/-!
# Tests for `Canon.Bordism.Unoriented.TwoMappingCylinder`

The mapping cylinder of a diffeomorphism `ψ : S ≃ T` of bordisms is the cylinder `[0, 1] × S`
with its source face `{0} × S` read by `S` and its target face `{1} × S` read by `T` through
`ψ`: the point `ψ p` of the target is the point `(1, p)`.

Values: the faces and the four collars.  Properties: the mapping cylinder of the identity is
equivalent to the cylinder; the mapping cylinder of a composite `χ ∘ φ` is a vertical gluing of
the mapping cylinder of `φ` and the mapping cylinder of `χ`, in this order, so its class is a
vertical composite of their classes; equivalent bordisms are joined by a bordism; a
diffeomorphism of the cylinder which is the identity near the source and `φ` near the target
makes the mapping cylinders of `ψ` and of `ψ ∘ φ⁻¹` equivalent.  Examples: the bordism from the
interval to the interval with a squeezed collar; the mapping cylinder of the exchange of the two
copies of a closed manifold, such as two circles, whose target face at the first copy is the
second copy in `{1} × (S ⊔ S)`, and which is not equivalent to the cylinder.  The mapping
cylinder of oriented bordisms, `BordismB.TwoBordism.mappingCylinder`, lies over this one.
-/

namespace Unoriented

namespace BordismB.TwoMappingCylinderSanity

open scoped Manifold ContDiff
open Set _root_.BordismB

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N}
  (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
  (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    ψ (S.inCollar p) = T.inCollar p)
  (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    ψ (S.outCollar p) = T.outCollar p)

/-! ### Values -/

/-- The source face of the mapping cylinder of `ψ : S ≃ T` is `{0} × S`, read by `S`. -/
theorem mappingCylinder_sourceCollar_zero (p : S.carrier) :
    (show Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.mappingCylinder ψ hin hout).sourceCollar (Manifold.halfLineMk 0, p)) =
        (⊥, p) :=
  Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The target face of the mapping cylinder of `ψ : S ≃ T` is `{1} × S`, read by `T` through
`ψ`: the point `ψ p` of `T` is the point `(1, p)`. -/
theorem mappingCylinder_targetCollar_zero (p : S.carrier) :
    (show Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.mappingCylinder ψ hin hout).targetCollar (Manifold.halfLineMk 0, ψ p)) =
        (⊤, p) :=
  Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) (ψ.symm_apply_apply p)

/-- For a diffeomorphism `ψ` of `S` to itself, the point `ψ p` of the target is the point
`(1, p)`: the target is read through `ψ`, not through its inverse. -/
theorem mappingCylinder_self_targetCollar_zero
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = S.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = S.outCollar p) (p : S.carrier) :
    (show Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.mappingCylinder (S := S) (T := S) ψ hin hout).targetCollar
        (Manifold.halfLineMk 0, ψ p)) = (⊤, p) :=
  Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) (ψ.symm_apply_apply p)

/-- The collar of the target of the mapping cylinder is the collar of the target of the
cylinder, read through `ψ`. -/
theorem mappingCylinder_targetCollar (t : EuclideanHalfSpace 1) (p : S.carrier) :
    (TwoBordism.mappingCylinder ψ hin hout).targetCollar (t, ψ p) =
      (TwoBordism.cylinder S).targetCollar (t, p) :=
  congrArg (fun q => (TwoBordism.cylinder S).targetCollar (t, q)) (ψ.symm_apply_apply p)

/-- The collar of the source and the collars of the two sides of the mapping cylinder are those
of the cylinder. -/
theorem mappingCylinder_collars :
    (TwoBordism.mappingCylinder ψ hin hout).sourceCollar = (TwoBordism.cylinder S).sourceCollar ∧
      (TwoBordism.mappingCylinder ψ hin hout).inCollar = (TwoBordism.cylinder S).inCollar ∧
      (TwoBordism.mappingCylinder ψ hin hout).outCollar = (TwoBordism.cylinder S).outCollar :=
  ⟨rfl, rfl, rfl⟩

/-- The collar of the target of the mapping cylinder stays in the half `u > 1 / 2` of
`[0, 1] × S`, away from the collar of the source. -/
theorem mappingCylinder_targetCollar_fst_gt (q : EuclideanHalfSpace 1 × T.carrier) :
    1 / 2 < ((show Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.mappingCylinder ψ hin hout).targetCollar q).1 : ℝ) :=
  cylinderOutCollar_fst_gt (X := S.carrier) (q.1, ψ.symm q.2)

/-! ### Properties -/

/-- The mapping cylinder of the identity is equivalent to the cylinder, by the identity. -/
theorem cylinder_equiv_mappingCylinder_refl (S : BordismB M N) :
    (TwoBordism.cylinder S).Equiv
      (TwoBordism.mappingCylinder (S := S) (T := S) (Diffeomorph.refl _ _ _)
        ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩) :=
  ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- Equivalent bordisms are joined by a bordism: the mapping cylinder of a diffeomorphism of the
equivalence. -/
theorem nonempty_twoBordism_of_equiv (h : S.Equiv T) : Nonempty (TwoBordism S T) := by
  obtain ⟨ψ, hin, hout⟩ := h
  exact ⟨TwoBordism.mappingCylinder ψ hin hout⟩

/-- A diffeomorphism `Φ` of the cylinder `[0, 1] × S` which agrees with the collar of the source
and with the collars of the two sides, and which near the target face is `φ` on each slice,
makes the mapping cylinder of `ψ` equivalent to the mapping cylinder of `ψ ∘ φ⁻¹`: the class of
a mapping cylinder does not change when the diffeomorphism is changed in this way. -/
theorem mappingCylinder_equiv_of_cylinder_diffeomorph
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      (φ.symm.trans ψ) (S.inCollar p) = T.inCollar p)
    (hout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      (φ.symm.trans ψ) (S.outCollar p) = T.outCollar p)
    (Φ : (TwoBordism.cylinder S).carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (TwoBordism.cylinder S).carrier)
    {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      Φ ((TwoBordism.cylinder S).sourceCollar p) = (TwoBordism.cylinder S).sourceCollar p)
    (ht : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      Φ ((TwoBordism.cylinder S).targetCollar p) =
        (TwoBordism.cylinder S).targetCollar (p.1, φ p.2))
    (hi : ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
      Φ ((TwoBordism.cylinder S).inCollar p) = (TwoBordism.cylinder S).inCollar p)
    (ho : ∀ p : EuclideanHalfSpace 1 × (cylinder N).carrier, p.1.1 0 < ε →
      Φ ((TwoBordism.cylinder S).outCollar p) = (TwoBordism.cylinder S).outCollar p) :
    (TwoBordism.mappingCylinder ψ hin hout).Equiv
      (TwoBordism.mappingCylinder (φ.symm.trans ψ) hin' hout') :=
  ⟨Φ, ε, hε, hs, fun p hp => ht (p.1, ψ.symm p.2) hp, hi, ho⟩

/-- The mapping cylinder of a composite is a vertical gluing of the mapping cylinders: for
diffeomorphisms `φ : S ≃ T` and `χ : T ≃ U`, the mapping cylinder of `χ ∘ φ`, a bordism from `S`
to `U`, is a vertical gluing along `T` of the mapping cylinder of `φ` and the mapping cylinder
of `χ`. -/
theorem exists_isVGluing_mappingCylinder_trans {U : BordismB M N}
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = T.inCollar p)
    (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = T.outCollar p)
    (χ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U.carrier)
    (hχin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      χ (T.inCollar p) = U.inCollar p)
    (hχout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      χ (T.outCollar p) = U.outCollar p)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      (φ.trans χ) (S.inCollar p) = U.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      (φ.trans χ) (S.outCollar p) = U.outCollar p) :
    ∃ (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
      (j₁ : (TwoBordism.mappingCylinder φ hφin hφout).carrier →
        (TwoBordism.mappingCylinder (φ.trans χ) hin hout).carrier)
      (j₂ : (TwoBordism.mappingCylinder χ hχin hχout).carrier →
        (TwoBordism.mappingCylinder (φ.trans χ) hin hout).carrier),
      TwoBordism.IsVGluing k₁ k₂ (TwoBordism.mappingCylinder φ hφin hφout)
        (TwoBordism.mappingCylinder χ hχin hχout)
        (TwoBordism.mappingCylinder (φ.trans χ) hin hout) j₁ j₂ := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, _, _,
    TwoBordism.isVGluing_mappingCylinder_stack φ hφin hφout χ hχin hχout hin hout hσ hβ⟩

/-- The class of the mapping cylinder of a composite `χ ∘ φ` is the vertical composite of the
class of the mapping cylinder of `φ` and the class of the mapping cylinder of `χ`, for some
identification of two stacked segments with one. -/
theorem isVComp_mk_mappingCylinder {U : BordismB M N}
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = T.inCollar p)
    (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = T.outCollar p)
    (χ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U.carrier)
    (hχin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      χ (T.inCollar p) = U.inCollar p)
    (hχout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      χ (T.outCollar p) = U.outCollar p)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      (φ.trans χ) (S.inCollar p) = U.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      (φ.trans χ) (S.outCollar p) = U.outCollar p) :
    ∃ k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
      TwoBordism.Class.IsVComp k₁ k₂
        (TwoBordism.Class.mk (TwoBordism.mappingCylinder φ hφin hφout))
        (TwoBordism.Class.mk (TwoBordism.mappingCylinder χ hχin hχout))
        (TwoBordism.Class.mk (TwoBordism.mappingCylinder (φ.trans χ) hin hout)) := by
  obtain ⟨k₁, k₂, j₁, j₂, h⟩ :=
    exists_isVGluing_mappingCylinder_trans φ hφin hφout χ hχin hχout hin hout
  exact ⟨k₁, k₂, _, _, _, j₁, j₂, rfl, rfl, rfl, h⟩

/-- For diffeomorphisms `φ` and `χ` of `S` to itself, the mapping cylinder of "first `φ`, then
`χ`" is a vertical gluing of the mapping cylinder of `φ`, below, and the mapping cylinder of
`χ`, above: a mapping cylinder reads its target through the diffeomorphism, not through its
inverse, for otherwise the order of the two would be exchanged. -/
theorem exists_isVGluing_mappingCylinder_self
    (φ χ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hφin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = S.inCollar p)
    (hφout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = S.outCollar p)
    (hχin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      χ (S.inCollar p) = S.inCollar p)
    (hχout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      χ (S.outCollar p) = S.outCollar p)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      (φ.trans χ) (S.inCollar p) = S.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      (φ.trans χ) (S.outCollar p) = S.outCollar p) :
    ∃ (k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
      (j₁ j₂ : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier),
      TwoBordism.IsVGluing k₁ k₂ (TwoBordism.mappingCylinder (S := S) (T := S) φ hφin hφout)
        (TwoBordism.mappingCylinder (S := S) (T := S) χ hχin hχout)
        (TwoBordism.mappingCylinder (S := S) (T := S) (φ.trans χ) hin hout) j₁ j₂ :=
  exists_isVGluing_mappingCylinder_trans φ hφin hφout χ hχin hχout hin hout

/-- The mapping cylinder of an orientation-preserving diffeomorphism `ψ` of oriented bordisms,
`BordismB.TwoBordism.mappingCylinder`, lies over the mapping cylinder of `ψ`: forgetting the
orientations gives the same manifold with the same four collars. -/
theorem forget_mappingCylinder {M N : ClosedOrientedManifold m} {S T : _root_.BordismB M N}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hψ : S.orientation.Preserves T.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = T.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = T.outCollar p) :
    (_root_.BordismB.TwoBordism.mappingCylinder ψ hψ hin hout).forget =
      TwoBordism.mappingCylinder (S := S.forget) (T := T.forget) ψ hin hout :=
  rfl

/-! ### Examples -/

/-- The interval and the interval with a squeezed collar, two bordisms between the same points,
are joined by a bordism. -/
theorem nonempty_twoBordism_interval_squeezedInterval :
    Nonempty (TwoBordism interval squeezedInterval) :=
  nonempty_twoBordism_of_equiv interval_equiv_squeezedInterval

/-- The exchange of the two copies of a bordism `S` between empty manifolds in `S ⊔ S` agrees
with the collars of the incoming end, there being none. -/
theorem sumComm_inCollar (S : BordismB M N) [IsEmpty M.carrier] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (M.sum M).carrier, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier ((S.sum S).inCollar p) =
        (S.sum S).inCollar p :=
  ⟨1, one_pos, fun p _ => by rcases p.2 with x | x <;> exact isEmptyElim x⟩

/-- The exchange of the two copies of a bordism `S` between empty manifolds in `S ⊔ S` agrees
with the collars of the outgoing end, there being none. -/
theorem sumComm_outCollar (S : BordismB M N) [IsEmpty N.carrier] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (N.sum N).carrier, p.1.1 0 < ε →
      Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier ((S.sum S).outCollar p) =
        (S.sum S).outCollar p :=
  ⟨1, one_pos, fun p _ => by rcases p.2 with y | y <;> exact isEmptyElim y⟩

/-- In the mapping cylinder of the exchange of the two copies of a closed manifold `S`, the
first copy of the target is the second copy of `{1} × (S ⊔ S)`. -/
theorem mappingCylinder_sumComm_targetCollar_zero (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] (x : S.carrier) :
    (show Icc (0 : ℝ) 1 × (S.carrier ⊕ S.carrier) from
      (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) (sumComm_inCollar S)
        (sumComm_outCollar S)).targetCollar (Manifold.halfLineMk 0, Sum.inl x)) =
      (⊤, Sum.inr x) :=
  Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- A mapping cylinder remembers its diffeomorphism: over two copies of a closed manifold with
a point, the cylinder and the mapping cylinder of the exchange of the two copies are the same
manifold with the same collar of the source, and they are not equivalent. -/
theorem not_equiv_cylinder_mappingCylinder_sumComm (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] [Nonempty S.carrier] :
    ¬ (TwoBordism.cylinder (S.sum S)).Equiv
      (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) (sumComm_inCollar S)
        (sumComm_outCollar S)) := by
  obtain ⟨x⟩ := ‹Nonempty S.carrier›
  have hbot : cylinderInCollar (S.carrier ⊕ S.carrier) (Manifold.halfLineMk 0, Sum.inl x) =
      (⊥, Sum.inl x) :=
    Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have htop : cylinderOutCollar (S.carrier ⊕ S.carrier) (Manifold.halfLineMk 0, Sum.inl x) =
      (⊤, Sum.inl x) :=
    Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  refine TwoBordism.not_equiv_of_path_of_continuous_bool (Sum.inl x) (Sum.inl x)
    (fun u => (u, Sum.inl x)) (Continuous.prodMk_left (Sum.inl x : S.carrier ⊕ S.carrier))
    hbot.symm htop.symm (fun q : Icc (0 : ℝ) 1 × (S.carrier ⊕ S.carrier) => q.2.isLeft)
    ((continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
      Continuous (Sum.isLeft : S.carrier ⊕ S.carrier → Bool)).comp continuous_snd) ?_
  exact Bool.noConfusion

/-- Over two circles, the cylinder and the mapping cylinder of the exchange of the two circles
are not equivalent. -/
theorem not_equiv_cylinder_mappingCylinder_sumComm_circle :
    ¬ (TwoBordism.cylinder (circleBordism.sum circleBordism)).Equiv
      (TwoBordism.mappingCylinder (S := circleBordism.sum circleBordism)
        (T := circleBordism.sum circleBordism)
        (Diffeomorph.sumComm (𝓡∂ (0 + 1)) circleBordism.carrier ∞ circleBordism.carrier)
        (sumComm_inCollar circleBordism) (sumComm_outCollar circleBordism)) :=
  haveI := nonempty_circleBordism
  not_equiv_cylinder_mappingCylinder_sumComm circleBordism

end BordismB.TwoMappingCylinderSanity

end Unoriented
