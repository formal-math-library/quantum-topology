/-
Real projective three-space with two bounding 4-manifolds of opposite signatures.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.Bordism.SignatureQuadricModel
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.Manifold3.Quadric.Bordism
import Canon.Lemmas.Manifold3.Quadric.Signature
import Canon.Lemmas.Skein.ProjectiveSpace.Symmetries
import Canon.Manifold.Orientation.ModelChange

/-!
# Real projective three-space bounds with signatures `1` and `-1`

The disc bundle of the tangent bundle of the sphere bounds real projective three-space and has
signature `1` or `-1`.  With the opposite orientation, and its boundary identified through an
orientation-reversing reflection of projective space, it bounds the same oriented 3-manifold with
the opposite signature.  Both are read here over the model `[0, ∞) × [0, ∞) × ℝ` of the closed-up
3-manifolds of the componentwise-signature bordism bicategory.

## Main definitions

* `BordismB.SignatureQuadric.Projective`: real projective three-space over that model.

## Main results

* `BordismB.SignatureQuadric.exists_bounding`: an orientation of projective space and two connected
  bounding 4-manifolds, of signatures `1` and `-1`.
-/

open scoped Manifold ContDiff
open Set Function Module AlgebraicTopology

noncomputable section

namespace BordismB.SignatureQuadric

/-- Real projective three-space, charted over the model of closed-up 3-manifolds. -/
abbrev Projective : Type :=
  Manifold.ModelChange threeModel Skein.RP3.Space fun _ => mem_source_threeModel _

instance : IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ Projective :=
  Manifold.ModelChange.isManifold (𝓡 3) _ contMDiffOn_threeModel contMDiffOn_threeModel_symm _ _

/-- The change of model of projective space. -/
def projectiveDiffeomorph :
    Skein.RP3.Space ≃ₘ^∞⟮𝓡 3, (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ Projective :=
  Manifold.ModelChange.diffeomorph _ _ contMDiffOn_threeModel contMDiffOn_threeModel_symm _ _

instance : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Projective :=
  ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 <| by
    rw [← projectiveDiffeomorph.image_boundary (by simp),
      ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]

/-- The orientation of projective space over the model of closed-up 3-manifolds. -/
def orientation (o : Manifold.Orientation (𝓡 3) Skein.RP3.Space) :
    Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Projective :=
  Manifold.ModelChange.orientation (contMDiffOn_threeModel.of_le (by simp))
    (contMDiffOn_threeModel_symm.of_le (by simp)) o

variable {o : Manifold.Orientation (𝓡 3) Skein.RP3.Space}
  (W : BordismB (ClosedOrientedManifold.empty 3) { carrier := Skein.RP3.Space, orientation := o })

/-- The bordism over the four-dimensional model. -/
abbrev Carrier : Type :=
  Manifold.ModelChange fourModel W.carrier fun _ => mem_source_fourModel _

instance : IsManifold ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ (Carrier W) :=
  Manifold.ModelChange.isManifold (𝓡∂ (3 + 1)) _ contMDiffOn_fourModel contMDiffOn_fourModel_symm
    _ _

/-- The change of model of the bordism. -/
def carrierDiffeomorph :
    W.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))⟯ Carrier W :=
  Manifold.ModelChange.diffeomorph _ _ contMDiffOn_fourModel contMDiffOn_fourModel_symm _ _

/-- The orientation of the bordism over the four-dimensional model. -/
def carrierOrientation :
    Manifold.Orientation ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) (Carrier W) :=
  Manifold.ModelChange.orientation (contMDiffOn_fourModel.of_le (by simp))
    (contMDiffOn_fourModel_symm.of_le (by simp)) W.orientation

/-- An oriented bordism of dimension four has at most one signature: two fundamental cycles
differ by a boundary and a chain in the boundary. -/
theorem eq_of_isSignature {S S' : ClosedOrientedManifold 3} (X : BordismB S S') {s t : ℤ}
    (hs : Manifold.IsSignature 1 X.orientation s) (ht : Manifold.IsSignature 1 X.orientation t) :
    s = t := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
  obtain ⟨z', Q', hz', hQ', rfl⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 ht
  obtain ⟨b, c, hc, hb⟩ := X.exists_boundary_eq_sub_sub rfl hz hz'
  suffices hQQ : Q = Q' by rw [hQQ]
  ext x
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h1 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℝ ℝ) (2 * 1) (2 * 1) φ.1 φ.1)
      (singularChainBoundary X.carrier (2 * 1 + 2 * 1 + 1) b) = 0 := by
    rw [Manifold.IntersectionForm.linearCombination_singularChainBoundary_real,
      mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2.2 φ.2.2),
      Finsupp.linearCombination_zero, LinearMap.zero_apply]
  have h2 : Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℝ ℝ) (2 * 1) (2 * 1) φ.1 φ.1) c = 0 :=
    Manifold.IntersectionForm.linearCombination_eq_zero_of_mem_singularChainsIn (fun σ hσ => by
      rw [cochainCup_apply, Manifold.IntersectionForm.apply_eq_zero_of_mem_relativeCochains φ.2.1 _
        fun u => by
          rw [Manifold.IntersectionForm.toMap_map]
          exact hσ _, map_zero, LinearMap.zero_apply]) hc
  rw [hb, map_sub, map_sub, h2, sub_zero, sub_eq_zero] at h1
  rw [hQ, hQ', h1]

/-- A bordism from the empty 3-manifold to projective space is a bounding manifold of it. -/
theorem exists_bounding_of_bordism :
    ∃ B : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Projective (orientation o),
      (ConnectedSpace W.carrier → ConnectedSpace B.carrier) ∧
        ∀ s, Manifold.IsSignature 1 W.orientation s ↔ Manifold.IsSignature 1 B.orientation s := by
  let g : EuclideanHalfSpace 1 × Projective → EuclideanHalfSpace 1 × Skein.RP3.Space :=
    Prod.map id projectiveDiffeomorph.symm
  have hgd : IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
      ((𝓡∂ 1).prod (𝓡 3)) ∞ g := fun p =>
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1).prodMap
      (projectiveDiffeomorph.symm.isLocalDiffeomorph p.2)
  have hcd : IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
      ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ (carrierDiffeomorph W ∘ W.outCollar ∘ g) :=
    fun p => ((hgd p).comp _ _ (W.isLocalDiffeomorph_outCollar _)).comp _ _
      ((carrierDiffeomorph W).isLocalDiffeomorph _)
  have hWc := W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp)
  have hgc := hgd.contMDiff.mdifferentiable (by simp)
  refine ⟨{ carrier := Carrier W
            orientation := carrierOrientation W
            collar := carrierDiffeomorph W ∘ W.outCollar ∘ g
            isLocalDiffeomorph_collar := hcd
            injective_collar := (carrierDiffeomorph W).injective.comp
              (W.injective_outCollar.comp (injective_id.prodMap
                projectiveDiffeomorph.symm.injective))
            reverses_collar := ?_
            boundary_eq := ?_ }, fun h => (inferInstance : ConnectedSpace (Carrier W)), ?_⟩
  · intro p
    have hg : (BordismB.halfLine.prod (orientation o)).PreservesAt (BordismB.halfLine.prod o) g p :=
      Manifold.Orientation.Preserves.prodMap (fun t => BordismB.halfLine.preservesAt_id t)
        (Manifold.ModelChange.preserves_equiv_symm _ _ o) mdifferentiable_id
        (projectiveDiffeomorph.symm.mdifferentiable (by simp)) p
    have h1 : (BordismB.halfLine.prod (orientation o)).PreservesAt (-W.orientation)
        (W.outCollar ∘ g) p :=
      (W.reverses_outCollar (g p)).comp hg (hWc _) (hgc p)
    have h2 : (-W.orientation).PreservesAt (-carrierOrientation W) (carrierDiffeomorph W)
        (W.outCollar (g p)) :=
      (Manifold.ModelChange.preserves_equiv _ _ W.orientation _).neg_neg
    have h3 : MDifferentiableAt ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) (𝓡∂ (3 + 1))
        (W.outCollar ∘ g) p :=
      MDifferentiableAt.comp (I' := (𝓡∂ 1).prod (𝓡 3)) p (hWc (g p)) (hgc p)
    have h4 := Manifold.Orientation.PreservesAt.comp (f := W.outCollar ∘ g) h2 h1
      ((carrierDiffeomorph W).mdifferentiable (by simp) _) h3
    exact h4
  · rw [← (carrierDiffeomorph W).image_boundary (by simp), W.boundary_eq]
    ext w
    constructor
    · rintro ⟨v, ⟨q, -, -⟩ | ⟨q, hq, rfl⟩, rfl⟩
      · exact isEmptyElim q.2
      · refine ⟨(q.1, projectiveDiffeomorph q.2), hq, ?_⟩
        exact congrArg (carrierDiffeomorph W) (congrArg W.outCollar
          (Prod.ext rfl (projectiveDiffeomorph.symm_apply_apply q.2)))
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, Or.inr ⟨g p, hp, rfl⟩, rfl⟩
  · intro s
    constructor <;> intro hs
    · exact hs.map_diffeomorph (carrierDiffeomorph W)
        (Manifold.ModelChange.preserves_equiv _ _ W.orientation) (by simp)
    · exact hs.map_diffeomorph (carrierDiffeomorph W).symm
        (Manifold.ModelChange.preserves_equiv_symm _ _ W.orientation) (by simp)

/-- **Real projective three-space bounds two connected oriented 4-manifolds, one of signature `1`
and one of signature `-1`.** -/
theorem exists_bounding :
    ∃ (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Projective)
      (W W' : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Projective o),
      ConnectedSpace W.carrier ∧ ConnectedSpace W'.carrier ∧
        (∀ t, Manifold.IsSignature 1 W.orientation t ↔ t = 1) ∧
          ∀ t, Manifold.IsSignature 1 W'.orientation t ↔ t = -1 := by
  obtain ⟨X, j, hX, hj, hinj, hr, hjo, hint⟩ := Manifold3.Quadric.exists_bordism
  have hs := Manifold3.Quadric.isSignature X j hj hinj hr hjo hint
  obtain ⟨B, hBc, hBs⟩ := exists_bounding_of_bordism X
  obtain ⟨ρ, hρ, hρ', -⟩ := Skein.RP3.exists_reflection
  have hρo : (- -Manifold3.projectiveOrientation).Preserves (-Manifold3.projectiveOrientation)
      ρ := by
    rcases Skein.RP3.eq_or_eq_neg_modelOrientation (-Manifold3.projectiveOrientation) with h | h <;>
        rw [h]
    · exact hρ'
    · rw [Manifold.Orientation.neg_neg]
      exact hρ
  let r := projectiveDiffeomorph.symm.trans (ρ.trans projectiveDiffeomorph)
  have hr' : (-orientation (-Manifold3.projectiveOrientation)).Preserves
      (orientation (-Manifold3.projectiveOrientation)) r := fun p =>
    (Manifold.ModelChange.preserves_equiv _ _ (-Manifold3.projectiveOrientation) _).comp
      ((hρo _).comp ((Manifold.ModelChange.preserves_equiv_symm _ _
          (-Manifold3.projectiveOrientation) p).neg_neg)
        (ρ.mdifferentiable (by simp) _) (projectiveDiffeomorph.symm.mdifferentiable (by simp) p))
      (projectiveDiffeomorph.mdifferentiable (by simp) _)
      ((ρ.mdifferentiable (by simp) _).comp p
        (projectiveDiffeomorph.symm.mdifferentiable (by simp) p))
  have hBcol := B.isLocalDiffeomorph_collar.contMDiff.mdifferentiable (by simp)
  have hid : MDifferentiable ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
      ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
      (Prod.map id r : EuclideanHalfSpace 1 × Projective → _) :=
    mdifferentiable_id.prodMap (r.mdifferentiable (by simp))
  let B' : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Projective
      (orientation (-Manifold3.projectiveOrientation)) :=
    { carrier := B.carrier
      orientation := -B.orientation
      collar := B.collar ∘ Prod.map id r
      isLocalDiffeomorph_collar := ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr
        r).isLocalDiffeomorph_comp_diffeomorph_iff.2 B.isLocalDiffeomorph_collar
      injective_collar := B.injective_collar.comp (injective_id.prodMap r.injective)
      reverses_collar := fun p => by
        have h1 : (BordismB.halfLine.prod (-orientation
            (-Manifold3.projectiveOrientation))).PreservesAt (-B.orientation)
            (B.collar ∘ Prod.map id r) p :=
          (B.reverses_collar _).comp
            (Manifold.Orientation.Preserves.prodMap (fun t => BordismB.halfLine.preservesAt_id t)
              hr' mdifferentiable_id (r.mdifferentiable (by simp)) p) (hBcol _) (hid p)
        rw [Manifold.Orientation.prod_neg] at h1
        have h2 := h1.neg_neg
        rw [Manifold.Orientation.neg_neg, Manifold.Orientation.neg_neg] at h2
        show (BordismB.halfLine.prod (orientation (-Manifold3.projectiveOrientation))).PreservesAt
            (- -B.orientation) _ p
        rw [Manifold.Orientation.neg_neg]
        exact h2
      boundary_eq := by
        rw [B.boundary_eq, image_comp]
        congr 1
        ext p
        constructor
        · intro hp
          exact ⟨(p.1, r.symm p.2), hp, Prod.ext rfl (r.apply_symm_apply p.2)⟩
        · rintro ⟨q, hq, rfl⟩
          exact hq }
  have hB : ∀ t, Manifold.IsSignature 1 B.orientation t ↔ t = -1 := fun t =>
    ⟨fun h => eq_of_isSignature X ((hBs t).2 h) hs, fun h => h ▸ (hBs _).1 hs⟩
  have hB' : ∀ t, Manifold.IsSignature 1 B'.orientation t ↔ t = 1 := fun t => by
    refine ⟨fun h => ?_, fun h => h ▸ neg_neg (1 : ℤ) ▸ ((hBs _).1 hs).neg_orientation⟩
    have h' : Manifold.IsSignature 1 (-(-B.orientation)) (-t) := h.neg_orientation
    rw [Manifold.Orientation.neg_neg, hB] at h'
    omega
  exact ⟨_, B', B, hBc hX, hBc hX, hB', hB⟩

end BordismB.SignatureQuadric
