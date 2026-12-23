/-
Changing the parametrisation of the source or of the target of a bordism between bordisms.
-/
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Lemmas.Bordism.Unoriented.GluingCongr
import Canon.Lemmas.Bordism.Unoriented.TwoCylinderUnit
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueSegments

/-!
# Relabelling the source and the target of a bordism between bordisms

A bordism `W` from the bordism `S` to the bordism `T` may be seen as a bordism from `S'` to `T`
through a diffeomorphism `S ≃ S'`, and as a bordism from `S` to `T'` through a diffeomorphism
`T ≃ T'` (`Unoriented.BordismB.TwoBordism.relabelTarget`).  The class of the result is the
vertical composite of the class of `W` with the class of a mapping cylinder, and a horizontal
gluing stays a horizontal gluing when its source or its target is relabelled, for the
presentations of the composite bordisms moved by the diffeomorphism.

## Main definitions

* `Unoriented.BordismB.TwoBordism.relabelSource W ψ hin hout`: for a diffeomorphism
  `ψ : S ≃ S'` which agrees with the collars near the ends, the bordism from `S'` to `T` with
  source collar `(t, q) ↦ W.sourceCollar (t, ψ⁻¹ q)`.

## Main results

* `Unoriented.BordismB.TwoBordism.Class.isVComp_relabelTarget`,
  `Unoriented.BordismB.TwoBordism.Class.isVComp_relabelSource`: the class of a relabelled
  bordism is a vertical composite with the class of a mapping cylinder.
* `Unoriented.BordismB.TwoBordism.IsHGluing.relabelSource`,
  `Unoriented.BordismB.TwoBordism.IsHGluing.relabelTarget`: horizontal gluings are stable under
  relabelling.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N P : ClosedManifold m}

section Relabel

variable {S S' T T' : BordismB M N}

/-- The bordism `W` from `S` to `T`, seen as a bordism from `S'` to `T` through a
diffeomorphism `ψ : S ≃ S'` which agrees with the collars of the two ends near the boundary: the
manifold, the collar of the target and the collars of the two sides are unchanged, and the
collar of the source becomes `(t, q) ↦ W.sourceCollar (t, ψ⁻¹ q)`. -/
def relabelSource (W : TwoBordism S T)
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S'.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = S'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = S'.outCollar p) : TwoBordism S' T where
  carrier := W.carrier
  sourceCollar := W.sourceCollar ∘ Prod.map id ψ.symm
  targetCollar := W.targetCollar
  inCollar := W.inCollar
  outCollar := W.outCollar
  isLocalDiffeomorph_sourceCollar :=
    _root_.BordismB.isLocalDiffeomorph_collar_comp ψ.symm W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar :=
    _root_.BordismB.injective_collar_comp ψ.symm.toEquiv W.injective_sourceCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  injective_outCollar := W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar :=
    (_root_.BordismB.range_collar_comp ψ.symm.toEquiv).symm ▸
      W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar := W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
    obtain ⟨δ, hδ, h'⟩ := hin
    refine ⟨min ε δ, lt_min hε hδ, fun s t x hs ht => ?_⟩
    have h1 : ψ.symm (S'.inCollar (t, x)) = S.inCollar (t, x) := by
      rw [← h' (t, x) (lt_of_lt_of_le ht (min_le_right _ _)), ψ.symm_apply_apply]
    exact (congrArg (fun q => W.sourceCollar (s, q)) h1).trans
      (h s t x (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le ht (min_le_left _ _)))
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
    obtain ⟨δ, hδ, h'⟩ := hout
    refine ⟨min ε δ, lt_min hε hδ, fun s t y hs ht => ?_⟩
    have h1 : ψ.symm (S'.outCollar (t, y)) = S.outCollar (t, y) := by
      rw [← h' (t, y) (lt_of_lt_of_le ht (min_le_right _ _)), ψ.symm_apply_apply]
    exact (congrArg (fun q => W.sourceCollar (s, q)) h1).trans
      (h s t y (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le ht (min_le_left _ _)))
  exists_targetCollar_inCollar := W.exists_targetCollar_inCollar
  exists_targetCollar_outCollar := W.exists_targetCollar_outCollar
  boundary_eq :=
    (_root_.BordismB.image_collar_comp (c := W.sourceCollar) ψ.symm.toEquiv).symm ▸ W.boundary_eq

variable {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}

/-- The class of a bordism whose target is relabelled by a diffeomorphism `ψ` is the vertical
composite of its class and the class of the mapping cylinder of `ψ`. -/
theorem Class.isVComp_relabelTarget
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (W : TwoBordism S T) (ψ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (T.inCollar p) = T'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (T.outCollar p) = T'.outCollar p) :
    Class.IsVComp k₁ k₂ (Class.mk W) (Class.mk (mappingCylinder ψ hin hout))
      (Class.mk (W.relabelTarget ψ hin hout)) := by
  obtain ⟨δ, hδ, h⟩ := W.exists_isVGluing_cylinder_right
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := _root_.BordismB.exists_isCylinderReparam
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, ⟨ε, hε, h8⟩, h9, h10, h11⟩ :=
    h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ
  -- the same two maps present the relabelled bordism: only the clause of the target collar
  -- changes, and it is the old one at the point `(p.1, ψ.symm p.2)`
  have hV : IsVGluing (_root_.BordismB.segmentSqueezeOut δ Φ) (_root_.BordismB.segmentFillOut δ β)
      W (mappingCylinder ψ hin hout) (W.relabelTarget ψ hin hout)
      (collarTwist (shrunkCollar W.targetCollar δ) Φ)
      (shrunkCollar W.targetCollar δ ∘ _root_.BordismB.cylinderChartDown β T.carrier) :=
    ⟨h1, h2, h3, h4, h5, h6, h7, ⟨ε, hε, fun p hp => h8 (p.1, ψ.symm p.2) hp⟩, h9, h10, h11⟩
  exact Class.IsVComp.of_segments ⟨W, _, _, _, _, rfl, rfl, rfl, hV⟩ hM hN

/-- The class of a bordism whose source is relabelled by a diffeomorphism `ψ` is the vertical
composite of the class of the mapping cylinder of the inverse of `ψ` and its class. -/
theorem Class.isVComp_relabelSource
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (W : TwoBordism S T) (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S'.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = S'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = S'.outCollar p)
    (hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ.symm (S'.inCollar p) = S.inCollar p)
    (hout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ.symm (S'.outCollar p) = S.outCollar p) :
    Class.IsVComp k₁ k₂ (Class.mk (mappingCylinder ψ.symm hin' hout')) (Class.mk W)
      (Class.mk (W.relabelSource ψ hin hout)) := by
  obtain ⟨δ, hδ, h⟩ := W.exists_isVGluing_cylinder_left
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
  obtain ⟨β, hβ⟩ := _root_.BordismB.exists_isCylinderReparam
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨ε, hε, h7⟩, h8, h9, h10, h11⟩ :=
    h δ hδ le_rfl Φ hmono hΦ0 (1 + 2) hΦR β hβ
  -- the same two maps present the relabelled bordism as a gluing of the relabelled cylinder
  -- and `W`: only the clause of the source collar changes
  have hV : IsVGluing (_root_.BordismB.segmentFillIn δ β) (_root_.BordismB.segmentSqueezeIn δ Φ)
      ((TwoBordism.cylinder S).relabelSource ψ hin hout) W (W.relabelSource ψ hin hout)
      (shrunkCollar W.sourceCollar δ ∘ _root_.BordismB.cylinderChartUp β S.carrier)
      (collarTwist (shrunkCollar W.sourceCollar δ) Φ) :=
    ⟨h1, h2, h3, h4, h5, h6, ⟨ε, hε, fun p hp => h7 (p.1, ψ.symm p.2) hp⟩, h8, h9, h10, h11⟩
  -- the mapping cylinder of `ψ⁻¹` is the relabelled cylinder, through `(u, w) ↦ (u, ψ⁻¹ w)`
  have hE : (mappingCylinder ψ.symm hin' hout').Equiv
      ((TwoBordism.cylinder S).relabelSource ψ hin hout) := by
    obtain ⟨ε₁, hε₁, hi⟩ := hin'
    obtain ⟨ε₂, hε₂, ho⟩ := hout'
    refine ⟨(Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr ψ.symm, min ε₁ ε₂,
      lt_min hε₁ hε₂, fun p _ => rfl, fun p _ => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · exact Prod.ext rfl (ψ.symm_apply_apply p.2)
    · exact Prod.ext rfl (hi (p.1, ((cylinderDiffeomorph M) p.2).2)
        (lt_of_lt_of_le hp (min_le_left _ _)))
    · exact Prod.ext rfl (ho (p.1, ((cylinderDiffeomorph N) p.2).2)
        (lt_of_lt_of_le hp (min_le_right _ _)))
  rw [Class.mk_eq_mk_iff.2 hE]
  exact Class.IsVComp.of_segments ⟨_, W, _, _, _, rfl, rfl, rfl, hV⟩ hM hN

end Relabel

section Horizontal

variable {S T : BordismB M N} {S' T' : BordismB N P} {A A' B B' : BordismB M P}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
  {b₂ : T'.carrier → B.carrier} {W : TwoBordism S T} {W' : TwoBordism S' T'}
  {X : TwoBordism A B} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}

/-- A horizontal gluing whose source is relabelled by a diffeomorphism `p` is a horizontal
gluing for the presentation of the source moved by `p`. -/
theorem IsHGluing.relabelSource (h : IsHGluing W W' X a₁ a₂ b₁ b₂ j j')
    (p : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ A'.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
      p (A.inCollar q) = A'.inCollar q)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × P.carrier, q.1.1 0 < ε →
      p (A.outCollar q) = A'.outCollar q) :
    IsHGluing W W' (X.relabelSource p hin hout) (p ∘ a₁) (p ∘ a₂) b₁ b₂ j j' := by
  obtain ⟨⟨hA, hB⟩, h2, h3, h4, h5, h6, h7, ⟨ε, hε, hs, hs', ht, ht'⟩, h9, h10⟩ := h
  refine ⟨⟨hA.of_equiv_target p hin hout, hB⟩, h2, h3, h4, h5, h6, h7,
    ⟨ε, hε, fun q hq => ?_, fun q hq => ?_, ht, ht'⟩, h9, h10⟩
  · exact (hs q hq).trans
      (congrArg (fun z => X.sourceCollar (q.1, z)) (p.symm_apply_apply (a₁ q.2)).symm)
  · exact (hs' q hq).trans
      (congrArg (fun z => X.sourceCollar (q.1, z)) (p.symm_apply_apply (a₂ q.2)).symm)

/-- A horizontal gluing whose target is relabelled by a diffeomorphism `q` is a horizontal
gluing for the presentation of the target moved by `q`. -/
theorem IsHGluing.relabelTarget (h : IsHGluing W W' X a₁ a₂ b₁ b₂ j j')
    (q : B.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B'.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      q (B.inCollar p) = B'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      q (B.outCollar p) = B'.outCollar p) :
    IsHGluing W W' (X.relabelTarget q hin hout) a₁ a₂ (q ∘ b₁) (q ∘ b₂) j j' := by
  obtain ⟨⟨hA, hB⟩, h2, h3, h4, h5, h6, h7, ⟨ε, hε, hs, hs', ht, ht'⟩, h9, h10⟩ := h
  refine ⟨⟨hA, hB.of_equiv_target q hin hout⟩, h2, h3, h4, h5, h6, h7,
    ⟨ε, hε, hs, hs', fun p hp => ?_, fun p hp => ?_⟩, h9, h10⟩
  · exact (ht p hp).trans
      (congrArg (fun z => X.targetCollar (p.1, z)) (q.symm_apply_apply (b₁ p.2)).symm)
  · exact (ht' p hp).trans
      (congrArg (fun z => X.targetCollar (p.1, z)) (q.symm_apply_apply (b₂ p.2)).symm)

end Horizontal

end TwoBordism

end BordismB

end

end Unoriented
