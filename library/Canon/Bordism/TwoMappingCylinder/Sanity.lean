/-
Tests for mapping cylinders of diffeomorphisms of oriented bordisms.
-/
import Canon.Bordism.TwoMappingCylinder
import Canon.Bordism.DisjointUnion
import Canon.Bordism.Witnesses.AnnulusTwist
import Canon.Bordism.Witnesses.Interval
import Canon.Bordism.Witnesses.SwapCylinder
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Bordism.PantsComm
import Canon.Lemmas.Bordism.TwoMappingCylinderComp
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Tests for `Canon.Bordism.TwoMappingCylinder`

The mapping cylinder of an orientation-preserving diffeomorphism `ψ : S ≃ T` of bordisms is the
oriented cylinder `[0, 1] × S` with its source face `{0} × S` read by `S` and its target face
`{1} × S` read by `T` through `ψ`: the point `ψ p` of the target is the point `(1, p)`.

Values: the oriented manifold, the two faces and the four collars.  Properties: the mapping
cylinder of the identity is equivalent to the cylinder; the mapping cylinder of a diffeomorphism
of `S` to itself is equivalent to the cylinder whose source face is read through it; equivalent
bordisms are joined by a bordism; an orientation-preserving diffeomorphism of the cylinder which is the identity near the
source and `φ` near the target makes the mapping cylinders of `ψ` and of `ψ ∘ φ⁻¹` equivalent.
Examples: the bordism from the interval to the interval with a squeezed collar; the mapping
cylinder of the exchange of the two copies of a closed oriented manifold, such as two spheres,
whose target face at the first copy is the second copy in `{1} × (S ⊔ S)`, and which is not
equivalent to the cylinder; the two generators of Bartlett, Douglas, Schommer-Pries and Vicary
which are mapping cylinders, that of an exchange of the legs of the pair of pants, and that of
the Dehn twist of the annulus, whose powers compose as integers add and are not equivalent to the
cylinder.
-/

namespace BordismB.TwoMappingCylinderSanity

open scoped Manifold ContDiff
open Set

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}
  (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
  (hψ : S.orientation.Preserves T.orientation ψ)
  (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    ψ (S.inCollar p) = T.inCollar p)
  (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    ψ (S.outCollar p) = T.outCollar p)

/-! ### Values -/

/-- The source face of the mapping cylinder of `ψ : S ≃ T` is `{0} × S`, read by `S`. -/
theorem mappingCylinder_sourceCollar_zero (p : S.carrier) :
    (show Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.mappingCylinder ψ hψ hin hout).sourceCollar (Manifold.halfLineMk 0, p)) =
        (⊥, p) :=
  Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- The target face of the mapping cylinder of `ψ : S ≃ T` is `{1} × S`, read by `T` through
`ψ`: the point `ψ p` of `T` is the point `(1, p)`. -/
theorem mappingCylinder_targetCollar_zero (p : S.carrier) :
    (show Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.mappingCylinder ψ hψ hin hout).targetCollar (Manifold.halfLineMk 0, ψ p)) =
        (⊤, p) :=
  Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) (ψ.symm_apply_apply p)

/-- For a diffeomorphism `ψ` of `S` to itself, the point `ψ p` of the target is the point
`(1, p)`: the target is read through `ψ`, not through its inverse. -/
theorem mappingCylinder_self_targetCollar_zero
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hψ : S.orientation.Preserves S.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = S.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = S.outCollar p) (p : S.carrier) :
    (show Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.mappingCylinder (S := S) (T := S) ψ hψ hin hout).targetCollar
        (Manifold.halfLineMk 0, ψ p)) = (⊤, p) :=
  Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) (ψ.symm_apply_apply p)

/-- The collar of the target of the mapping cylinder is the collar of the target of the
cylinder, read through `ψ`. -/
theorem mappingCylinder_targetCollar (t : EuclideanHalfSpace 1) (p : S.carrier) :
    (TwoBordism.mappingCylinder ψ hψ hin hout).targetCollar (t, ψ p) =
      (TwoBordism.cylinder S).targetCollar (t, p) :=
  congrArg (fun q => (TwoBordism.cylinder S).targetCollar (t, q)) (ψ.symm_apply_apply p)

/-- The mapping cylinder is the cylinder `[0, 1] × S` with its orientation; the collar of the
source and the collars of the two sides are those of the cylinder. -/
theorem mappingCylinder_collars :
    (TwoBordism.mappingCylinder ψ hψ hin hout).orientation = (TwoBordism.cylinder S).orientation ∧
      (TwoBordism.mappingCylinder ψ hψ hin hout).sourceCollar =
        (TwoBordism.cylinder S).sourceCollar ∧
      (TwoBordism.mappingCylinder ψ hψ hin hout).inCollar = (TwoBordism.cylinder S).inCollar ∧
      (TwoBordism.mappingCylinder ψ hψ hin hout).outCollar = (TwoBordism.cylinder S).outCollar :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The collar of the target of the mapping cylinder stays in the half `u > 1 / 2` of
`[0, 1] × S`, away from the collar of the source. -/
theorem mappingCylinder_targetCollar_fst_gt (q : EuclideanHalfSpace 1 × T.carrier) :
    1 / 2 < ((show Icc (0 : ℝ) 1 × S.carrier from
      (TwoBordism.mappingCylinder ψ hψ hin hout).targetCollar q).1 : ℝ) :=
  cylinderOutCollar_fst_gt (X := S.carrier) (q.1, ψ.symm q.2)

/-! ### Properties -/

/-- The mapping cylinder of the identity is equivalent to the cylinder, by the identity. -/
theorem cylinder_equiv_mappingCylinder_refl (S : BordismB M N) :
    (TwoBordism.cylinder S).Equiv
      (TwoBordism.mappingCylinder (S := S) (T := S) (Diffeomorph.refl _ _ _)
        (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
        ⟨1, one_pos, fun _ _ => rfl⟩) :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A mapping cylinder may be read from its other end: for a diffeomorphism `ψ` of `S` to
itself, the mapping cylinder of `ψ`, which is `[0, 1] × S` with its target face read through
`ψ`, is equivalent to `[0, 1] × S` with its source face read through `ψ`, by the diffeomorphism
`(u, p) ↦ (u, ψ p)`. -/
theorem mappingCylinder_self_equiv_relabelSource
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hψ : S.orientation.Preserves S.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = S.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = S.outCollar p) :
    (TwoBordism.mappingCylinder (S := S) (T := S) ψ hψ hin hout).Equiv
      ((TwoBordism.cylinder S).relabelSource ψ hψ hin hout) := by
  obtain ⟨ε, hε, h⟩ := hin
  obtain ⟨δ, hδ, h'⟩ := hout
  exact ⟨(Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr ψ,
    Manifold.Orientation.Preserves.prodMap
      (fun x => (Manifold.Orientation.icc 0 1).preservesAt_id x) hψ mdifferentiable_id
      (ψ.mdifferentiable (by simp)),
    min ε δ, lt_min hε hδ, fun _ _ => rfl,
    fun p _ => Prod.ext rfl (ψ.apply_symm_apply p.2),
    fun p hp => Prod.ext rfl (h (p.1, _) (lt_of_lt_of_le hp (min_le_left _ _))),
    fun p hp => Prod.ext rfl (h' (p.1, _) (lt_of_lt_of_le hp (min_le_right _ _)))⟩

/-- Equivalent bordisms are joined by a bordism: the mapping cylinder of a diffeomorphism of the
equivalence. -/
theorem nonempty_twoBordism_of_equiv (h : S.Equiv T) : Nonempty (TwoBordism S T) := by
  obtain ⟨ψ, hψ, hin, hout⟩ := h
  exact ⟨TwoBordism.mappingCylinder ψ hψ hin hout⟩

/-- An orientation-preserving diffeomorphism `Φ` of the cylinder `[0, 1] × S` which agrees with
the collar of the source and with the collars of the two sides, and which near the target face
is `φ` on each slice, makes the mapping cylinder of `ψ` equivalent to the mapping cylinder of
`ψ ∘ φ⁻¹`: the class of a mapping cylinder does not change when the diffeomorphism is changed in
this way. -/
theorem mappingCylinder_equiv_of_cylinder_diffeomorph
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hφψ : S.orientation.Preserves T.orientation (φ.symm.trans ψ))
    (hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      (φ.symm.trans ψ) (S.inCollar p) = T.inCollar p)
    (hout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      (φ.symm.trans ψ) (S.outCollar p) = T.outCollar p)
    (Φ : (TwoBordism.cylinder S).carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (TwoBordism.cylinder S).carrier)
    (hΦ : (TwoBordism.cylinder S).orientation.Preserves (TwoBordism.cylinder S).orientation Φ)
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
    (TwoBordism.mappingCylinder ψ hψ hin hout).Equiv
      (TwoBordism.mappingCylinder (φ.symm.trans ψ) hφψ hin' hout') :=
  ⟨Φ, hΦ, ε, hε, hs, fun p hp => ht (p.1, ψ.symm p.2) hp, hi, ho⟩

/-! ### Composition -/

/-- An orientation-preserving diffeomorphism `φ : S ≃ T` of bordisms which carries the collars
of `S` to the collars of `T` near the boundary: the three conditions under which `φ` has a
mapping cylinder. -/
def IsBordismDiffeomorph {S T : BordismB M N}
    (φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier) : Prop :=
  S.orientation.Preserves T.orientation φ ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S.inCollar p) = T.inCollar p) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S.outCollar p) = T.outCollar p

/-- Mapping cylinders compose: for diffeomorphisms `φ : S ≃ T` and `χ : T ≃ U` of bordisms, the
class of the mapping cylinder of `χ ∘ φ`, a bordism from `S` to `U`, is a vertical composite of
the class of the mapping cylinder of `φ`, below, and the class of the mapping cylinder of `χ`,
above.  A mapping cylinder reads its target through the diffeomorphism, not through its
inverse, for otherwise the order of the two would be exchanged. -/
theorem isVComp_mk_mappingCylinder {U : BordismB M N}
    {φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier}
    {χ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U.carrier}
    (hφ : IsBordismDiffeomorph φ) (hχ : IsBordismDiffeomorph χ)
    (hφχ : IsBordismDiffeomorph (φ.trans χ)) :
    TwoBordism.Class.IsVComp
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder φ hφ.1 hφ.2.1 hφ.2.2))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder χ hχ.1 hχ.2.1 hχ.2.2))
      (TwoBordism.Class.mk
        (TwoBordism.mappingCylinder (φ.trans χ) hφχ.1 hφχ.2.1 hφχ.2.2)) :=
  TwoBordism.Class.isVComp_mk_mappingCylinder φ hφ.1 hφ.2.1 hφ.2.2 χ hχ.1 hχ.2.1 hχ.2.2
    hφχ.1 hφχ.2.1 hφχ.2.2

/-- The mapping cylinder of the inverse is an inverse: the class of the cylinder over `S`, the
identity of `S`, is a vertical composite of the class of the mapping cylinder of `φ : S ≃ T`,
below, and the class of the mapping cylinder of `φ⁻¹`, above. -/
theorem isVComp_mk_mappingCylinder_symm
    {φ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier}
    (hφ : IsBordismDiffeomorph φ) (hφs : IsBordismDiffeomorph φ.symm) :
    TwoBordism.Class.IsVComp
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder φ hφ.1 hφ.2.1 hφ.2.2))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder φ.symm hφs.1 hφs.2.1 hφs.2.2))
      (TwoBordism.Class.mk (TwoBordism.cylinder S)) := by
  have h : IsBordismDiffeomorph (φ.trans φ.symm) :=
    ⟨hφs.1.comp hφ.1 (φ.symm.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
      ⟨1, one_pos, fun p _ => φ.symm_apply_apply _⟩, ⟨1, one_pos, fun p _ => φ.symm_apply_apply _⟩⟩
  have e : (TwoBordism.mappingCylinder (φ.trans φ.symm) h.1 h.2.1 h.2.2).Equiv
      (TwoBordism.cylinder S) :=
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, 1, one_pos, fun _ _ => rfl,
      fun p _ => congrArg (fun q => cylinderOutCollar S.carrier (p.1, q))
        (φ.symm_apply_apply p.2), fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨W₁, W₂, X, j₁, j₂, h1, h2, h3, hg⟩ := isVComp_mk_mappingCylinder hφ hφs h
  exact ⟨W₁, W₂, X, j₁, j₂, h1, h2, h3.trans (TwoBordism.Class.mk_eq_mk_iff.2 e), hg⟩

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

/-- In the mapping cylinder of the exchange of the two copies of a closed oriented manifold `S`,
the first copy of the target is the second copy of `{1} × (S ⊔ S)`. -/
theorem mappingCylinder_sumComm_targetCollar_zero (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] (x : S.carrier) :
    (show Icc (0 : ℝ) 1 × (S.carrier ⊕ S.carrier) from
      (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
        (Manifold.Orientation.preserves_sumSwap _ _) (sumComm_inCollar S)
        (sumComm_outCollar S)).targetCollar (Manifold.halfLineMk 0, Sum.inl x)) =
      (⊤, Sum.inr x) :=
  Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl

/-- A mapping cylinder remembers its diffeomorphism: over two copies of a closed oriented
manifold with a point, the cylinder and the mapping cylinder of the exchange of the two copies
are the same oriented manifold with the same collar of the source, and they are not
equivalent. -/
theorem not_equiv_cylinder_mappingCylinder_sumComm (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] [Nonempty S.carrier] :
    ¬ (TwoBordism.cylinder (S.sum S)).Equiv
      (TwoBordism.mappingCylinder (S := S.sum S) (T := S.sum S)
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier)
        (Manifold.Orientation.preserves_sumSwap _ _) (sumComm_inCollar S)
        (sumComm_outCollar S)) :=
  TwoBordism.not_equiv_cylinder_swapCylinder S

/-- Over two spheres of any dimension, the cylinder and the mapping cylinder of the exchange of
the two spheres are not equivalent. -/
theorem not_equiv_cylinder_mappingCylinder_sumComm_sphere (k : ℕ) :
    ¬ (TwoBordism.cylinder ((sphere k).sum (sphere k))).Equiv
      (TwoBordism.mappingCylinder (S := (sphere k).sum (sphere k))
        (T := (sphere k).sum (sphere k))
        (Diffeomorph.sumComm (𝓡∂ (k + 1)) (sphere k).carrier ∞ (sphere k).carrier)
        (Manifold.Orientation.preserves_sumSwap _ _) (sumComm_inCollar (sphere k))
        (sumComm_outCollar (sphere k))) :=
  not_equiv_cylinder_mappingCylinder_sumComm (sphere k)

/-- The braiding generator exists: an orientation-preserving diffeomorphism from the pair of pants
with its legs exchanged to the pair of pants has a mapping cylinder, and in it the collar of the
first leg of the target lies over the collar of the second leg of the source. -/
theorem exists_mappingCylinder_pants_swap :
    ∃ (ψ : (pants.relabelIn (ClosedOrientedManifold.sumComm circle circle)
          (ClosedOrientedManifold.preserves_sumComm circle circle)).carrier
          ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ pants.carrier)
      (hψ : (pants.relabelIn (ClosedOrientedManifold.sumComm circle circle)
          (ClosedOrientedManifold.preserves_sumComm circle circle)).orientation.Preserves
          pants.orientation ψ)
      (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (circle.sum circle).carrier,
        p.1.1 0 < ε → ψ ((pants.relabelIn (ClosedOrientedManifold.sumComm circle circle)
          (ClosedOrientedManifold.preserves_sumComm circle circle)).inCollar p) =
            pants.inCollar p)
      (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × circle.carrier,
        p.1.1 0 < ε → ψ ((pants.relabelIn (ClosedOrientedManifold.sumComm circle circle)
          (ClosedOrientedManifold.preserves_sumComm circle circle)).outCollar p) =
            pants.outCollar p),
      ∀ z : circle.carrier,
        (TwoBordism.mappingCylinder ψ hψ hin hout).targetCollar
          (Manifold.halfLineMk 0, pants.inCollar (Manifold.halfLineMk 0, Sum.inl z)) =
        (TwoBordism.cylinder (pants.relabelIn (ClosedOrientedManifold.sumComm circle circle)
            (ClosedOrientedManifold.preserves_sumComm circle circle))).targetCollar
          (Manifold.halfLineMk 0, pants.inCollar (Manifold.halfLineMk 0, Sum.inr z)) := by
  obtain ⟨ψ, hψ, hin, hout⟩ := relabelIn_sumComm_pants_equiv
  refine ⟨ψ, hψ, hin, hout, fun z => ?_⟩
  obtain ⟨ε, hε, h⟩ := hin
  have hz : pants.inCollar (Manifold.halfLineMk 0, Sum.inl z) =
      ψ (pants.inCollar (Manifold.halfLineMk 0, Sum.inr z)) :=
    (h (Manifold.halfLineMk 0, Sum.inl z) (by simpa [Manifold.halfLineMk] using hε)).symm
  rw [hz]
  exact mappingCylinder_targetCollar ψ hψ ⟨ε, hε, h⟩ hout _ _

/-- The twist generator: the mapping cylinder of the Dehn twist of the annulus, and of each of its
non-zero powers, is a bordism from the annulus to itself which is not equivalent to the cylinder,
although it differs from it only in the interior of the target face. -/
theorem not_equiv_cylinder_mappingCylinder_annulusTwist {n : ℤ} (hn : n ≠ 0) :
    ¬ (TwoBordism.cylinder (cylinder circle)).Equiv
      (TwoBordism.mappingCylinder (S := cylinder circle) (T := cylinder circle)
        (annulusTwist n) (preserves_annulusTwist n) (annulusTwist_inCollar n)
        (annulusTwist_outCollar n)) :=
  TwoBordism.not_equiv_cylinder_annulusTwistCylinder hn

/-- The mapping cylinders of the powers of the Dehn twist compose as integers add. -/
theorem isVComp_mk_mappingCylinder_annulusTwist (n k : ℤ) :
    TwoBordism.Class.IsVComp
      (TwoBordism.Class.mk (TwoBordism.annulusTwistCylinder n))
      (TwoBordism.Class.mk (TwoBordism.annulusTwistCylinder k))
      (TwoBordism.Class.mk (TwoBordism.annulusTwistCylinder (n + k))) := by
  have hn : IsBordismDiffeomorph (annulusTwist n) :=
    ⟨preserves_annulusTwist n, annulusTwist_inCollar n, annulusTwist_outCollar n⟩
  have hk : IsBordismDiffeomorph (annulusTwist k) :=
    ⟨preserves_annulusTwist k, annulusTwist_inCollar k, annulusTwist_outCollar k⟩
  have e : (annulusTwist n).trans (annulusTwist k) = annulusTwist (n + k) := by
    apply Diffeomorph.ext
    intro p
    show (cylinderDiffeomorph circle).symm (Circle.levelTwist (annulusTwistAngle k)
      (Circle.levelTwist (annulusTwistAngle n) (cylinderDiffeomorph circle p))) =
      (cylinderDiffeomorph circle).symm (Circle.levelTwist (annulusTwistAngle (n + k))
        (cylinderDiffeomorph circle p))
    refine congrArg _ ((Circle.levelTwist_levelTwist (annulusTwistAngle_add_int_mul k) _).trans ?_)
    congr 1
    funext q
    simp only [annulusTwistAngle]
    push_cast
    ring
  have hnk : IsBordismDiffeomorph ((annulusTwist n).trans (annulusTwist k)) := by
    rw [e]
    exact ⟨preserves_annulusTwist _, annulusTwist_inCollar _, annulusTwist_outCollar _⟩
  have h := isVComp_mk_mappingCylinder hn hk hnk
  simp only [e] at h
  exact h

end BordismB.TwoMappingCylinderSanity
