/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.KTheory.TwistedPairing.TwistedMaps

/-!
# Exterior products of twisted classes in all degrees

The twisted `K`-group in degree `-a` of a space is that of its product with `ℝ^a`.  For a pairing of
twistings over a homeomorphism of `X₁ × X₂` with `X`, the identification of `ℝ^a × ℝ^b` with
`ℝ^(a + b)` makes the exterior product of classes of degrees `-a` and `-b` one of degree `-(a + b)`.

## Main definitions

* `KTheory.CompactOperatorBundle.Pairing.suspended`: a pairing of the suspended twistings.
* `KTheory.CompactOperatorBundle.Pairing.degreeProduct`: the exterior product of two classes.
-/

noncomputable section

namespace KTheory

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]

/-- The map `((x, v), (y, w)) ↦ (f (x, y), v ⊕ w)`, the vector `v ⊕ w` of `ℝ^(a + b)` having the
coordinates of `v` first. -/
def EquivariantMap.suspended (f : EquivariantMap G (X₁ × X₂) X) (a b : ℕ) :
    EquivariantMap G (Suspended G X₁ a × Suspended G X₂ b) (Suspended G X (a + b)) :=
  ⟨⟨fun q => (f.1 (q.1.1, q.2.1), WithTrivialAction.mk
      (EuclideanSpace.finAddEquivProd.symm (q.1.2.out, q.2.2.out))),
    (f.1.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).prodMk
      (EuclideanSpace.finAddEquivProd.symm.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))⟩,
    fun g q => Prod.ext (f.2 g (q.1.1, q.2.1)) rfl⟩

namespace CompactOperatorBundle.Pairing

variable {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- The pairing of the pull-backs of the twistings to `X₁ × ℝ^a`, `X₂ × ℝ^b` and `X × ℝ^(a + b)`. -/
def suspended (μ : Pairing τ₁ τ₂ τ f) (a b : ℕ) :
    Pairing (τ₁.suspension a) (τ₂.suspension b) (τ.suspension (a + b)) (f.suspended a b) where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := ⟨((f.suspended a b).1 (p.1.1, q.1.1), μ.frame p.1.2 q.1.2),
    (congrArg₂ (fun x y => f.1 (x, y)) (p.2 : p.1.1.1 = τ₁.proj p.1.2)
      (q.2 : q.1.1.1 = τ₂.proj q.1.2)).trans (μ.proj_frame _ _).symm⟩
  continuous_frame := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (f.suspended a b).1.continuous.comp
        (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
          ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))
    · exact μ.continuous_frame.comp
        (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_subtype_val).comp continuous_snd))
  proj_frame _ _ := rfl
  frame_smul g p q := Subtype.ext (Prod.ext ((f.suspended a b).2 g (p.1.1, q.1.1))
    (μ.frame_smul g p.1.2 q.1.2))
  frame_act_left p q u := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_left p.1.2 q.1.2 u
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_right p.1.2 q.1.2 v
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩

end CompactOperatorBundle.Pairing

variable {G G₁ G₂ X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [CompactSpace G₂]
  [TopologicalSpace X₁] [MulAction G₁ X₁] [ContinuousSMul G₁ X₁]
  [TopologicalSpace X₂] [MulAction G₂ X₂] [ContinuousSMul G₂ X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G₁ P₁] [TopologicalSpace P₂] [MulAction G₂ P₂]
  [TopologicalSpace P] [MulAction G P] {φ₁ : G →ₜ* G₁} {φ₂ : G →ₜ* G₂}
  {τ₁ : CompactOperatorBundle G₁ X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G₂ X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (Along φ₁ X₁ × Along φ₂ X₂) X}

/-- The **exterior product** `K_{G₁}^{τ₁-a}(X₁) × K_{G₂}^{τ₂-b}(X₂) → K_G^{τ-(a+b)}(X)` of twisted
classes.  The group `G` acts on the two spaces through `φ₁` and `φ₂`, as `G₁ × G₂` does through its
projections, `f` identifies `X₁ × X₂` with `X`, and `μ` identifies `τ` with the sum of `τ₁` and
`τ₂`.  The first `a` coordinates of `ℝ^(a + b)` are those of the first class.  Characters multiply,
the exchange of the factors gives the sign `(-1)^(a b)`, and the product with the Bott class is
bijective: `KTheory.DegreeProductSanity.character_degreeProduct`,
`KTheory.CompactOperatorBundle.Pairing.degreeProduct_exchange`,
`KTheory.DegreeProductSanity.bijective_degreeProduct_bottClass`.

See more: fht-consistent-orientation-moduli p.21 -/
def CompactOperatorBundle.Pairing.degreeProduct (μ : Pairing (τ₁.along φ₁) (τ₂.along φ₂) τ f)
    (hf : IsHomeomorph f.1) (a b : ℕ) :
    τ₁.TwistedKDegree a →+ τ₂.TwistedKDegree b →+ τ.TwistedKDegree (a + b) :=
  (((μ.suspended a b).exteriorProduct ((hf.prodMap
    EuclideanSpace.finAddEquivProd.symm.toHomeomorph.isHomeomorph).comp
      (Homeomorph.prodProdProdComm _ _ _ _).isHomeomorph)).comp (τ₁.alongClass φ₁ a)).compl₂
        (τ₂.alongClass φ₂ b)

end KTheory

end
