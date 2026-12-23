/-
Disjoint unions of products with the circle.
-/
import Canon.Bordism.DisjointUnion
import Canon.Surface.Torus
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Disjoint unions of products with the circle

The product with the circle distributes over disjoint unions: `(M ⊔ N) × S¹` is the disjoint
union of `M × S¹` and `N × S¹`.  Identifications `e` of a surface `S` with `M × S¹` and `e'` of
`S'` with `N × S¹` therefore give an identification of `S ⊔ S'` with `(M ⊔ N) × S¹`, which
preserves orientation when `e` and `e'` do.

## Main definitions and results

* `BordismB.sumProdCircle M N`: the diffeomorphism `(M × S¹) ⊔ (N × S¹) → (M ⊔ N) × S¹`.
* `BordismB.sumCircleProd e e'`: the identification of `S ⊔ S'` with `(M ⊔ N) × S¹`.
* `BordismB.preserves_sumCircleProd`: it preserves orientation when `e` and `e'` do.
* `BordismB.sumProdCircleOf`, `BordismB.sumCircleMap`, `BordismB.preserves_sumCircleMap`: the same
  for manifolds of any dimension, with or without boundary, such as the 3-manifolds of bordisms.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {S S' : ClosedOrientedManifold 2} {M N : ClosedOrientedManifold 1}

/-- The product with the circle distributes over a disjoint union: the diffeomorphism
`(M × S¹) ⊔ (N × S¹) → (M ⊔ N) × S¹`. -/
def sumProdCircle (M N : ClosedOrientedManifold 1) :
    ((M.carrier × Circle) ⊕ (N.carrier × Circle)) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯
      (M.sum N).carrier × Circle :=
  (Diffeomorph.sumCongr (Diffeomorph.prodComm (𝓡 1) (𝓡 1) M.carrier Circle ∞)
    (Diffeomorph.prodComm (𝓡 1) (𝓡 1) N.carrier Circle ∞)).trans
    ((Diffeomorph.prodSumDistrib (𝓡 1) (𝓡 1) M.carrier N.carrier Circle ∞).symm.trans
      (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle (M.carrier ⊕ N.carrier) ∞))

/-- The identification of a disjoint union `S ⊔ S'` with `(M ⊔ N) × S¹` given by
identifications of `S` with `M × S¹` and of `S'` with `N × S¹`. -/
def sumCircleProd (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
    (e' : S'.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle) :
    (S.sum S').carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (M.sum N).carrier × Circle :=
  Diffeomorph.trans
    (M' := (M.carrier × Circle) ⊕ (N.carrier × Circle))
    { toEquiv := Equiv.sumCongr e.toEquiv e'.toEquiv
      contMDiff_toFun := ContMDiff.sumMap e.contMDiff e'.contMDiff
      contMDiff_invFun := ContMDiff.sumMap e.symm.contMDiff e'.symm.contMDiff }
    (sumProdCircle M N)

/-- The disjoint union of two orientation-preserving identifications with products with the
circle preserves orientation. -/
theorem preserves_sumCircleProd
    {e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    {e' : S'.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle}
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
    (he' : S'.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e') :
    (S.sum S').orientation.Preserves ((M.sum N).orientation.prod Surface.circleOrientation)
      (sumCircleProd e e') := by
  refine (Manifold.Orientation.preserves_sum_iff S.orientation S'.orientation _ _).2 ⟨?_, ?_⟩
  · intro p
    have h1 : (M.orientation.prod Surface.circleOrientation).PreservesAt
        ((M.sum N).orientation.prod Surface.circleOrientation)
        (Prod.map (Sum.inl : M.carrier → (M.sum N).carrier) (id : Circle → Circle)) (e p) :=
      Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preserves_inl M.orientation N.orientation _)
        (Surface.circleOrientation.preservesAt_id _)
        ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) _) mdifferentiableAt_id
    show S.orientation.PreservesAt ((M.sum N).orientation.prod Surface.circleOrientation)
      (Prod.map (Sum.inl : M.carrier → (M.sum N).carrier) (id : Circle → Circle) ∘ e) p
    exact Manifold.Orientation.PreservesAt.comp
      (o'' := (M.sum N).orientation.prod Surface.circleOrientation) (f := e)
      (g := Prod.map (Sum.inl : M.carrier → (M.sum N).carrier) (id : Circle → Circle))
      (x := p) h1 (he p)
      (((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) _).prodMap mdifferentiableAt_id)
      (e.mdifferentiable (by simp) p)
  · intro q
    have h1 : (N.orientation.prod Surface.circleOrientation).PreservesAt
        ((M.sum N).orientation.prod Surface.circleOrientation)
        (Prod.map (Sum.inr : N.carrier → (M.sum N).carrier) (id : Circle → Circle)) (e' q) :=
      Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preserves_inr M.orientation N.orientation _)
        (Surface.circleOrientation.preservesAt_id _)
        ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) _) mdifferentiableAt_id
    show S'.orientation.PreservesAt ((M.sum N).orientation.prod Surface.circleOrientation)
      (Prod.map (Sum.inr : N.carrier → (M.sum N).carrier) (id : Circle → Circle) ∘ e') q
    exact Manifold.Orientation.PreservesAt.comp
      (o'' := (M.sum N).orientation.prod Surface.circleOrientation) (f := e')
      (g := Prod.map (Sum.inr : N.carrier → (M.sum N).carrier) (id : Circle → Circle))
      (x := q) h1 (he' q)
      (((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) _).prodMap mdifferentiableAt_id)
      (e'.mdifferentiable (by simp) q)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace H X']
  {W : Type*} [TopologicalSpace W] [ChartedSpace H₃ W]
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace H₃ W']

variable (I X X') in
/-- The product with the circle distributes over a disjoint union of manifolds of any dimension,
with or without boundary: the diffeomorphism `(X × S¹) ⊔ (X' × S¹) → (X ⊔ X') × S¹`. -/
def sumProdCircleOf :
    ((X × Circle) ⊕ (X' × Circle)) ≃ₘ^∞⟮I.prod (𝓡 1), I.prod (𝓡 1)⟯ (X ⊕ X') × Circle :=
  (Diffeomorph.sumCongrModel (Diffeomorph.prodComm I (𝓡 1) X Circle ∞)
    (Diffeomorph.prodComm I (𝓡 1) X' Circle ∞)).trans
    ((Diffeomorph.prodSumDistrib I (𝓡 1) X X' Circle ∞).symm.trans
      (Diffeomorph.prodComm (𝓡 1) I Circle (X ⊕ X') ∞))

/-- The identification of a disjoint union `W ⊔ W'` with `(X ⊔ X') × S¹` given by
identifications of `W` with `X × S¹` and of `W'` with `X' × S¹`. -/
def sumCircleMap (ψ : W ≃ₘ^∞⟮I₃, I.prod (𝓡 1)⟯ X × Circle)
    (ψ' : W' ≃ₘ^∞⟮I₃, I.prod (𝓡 1)⟯ X' × Circle) :
    (W ⊕ W') ≃ₘ^∞⟮I₃, I.prod (𝓡 1)⟯ (X ⊕ X') × Circle :=
  (Diffeomorph.sumCongrModel ψ ψ').trans (sumProdCircleOf I X X')

variable [FiniteDimensional ℝ E] [IsManifold I ∞ X] [IsManifold I ∞ X'] [IsManifold I₃ ∞ W]
  [IsManifold I₃ ∞ W']

/-- The disjoint union of two orientation-preserving identifications with products with the
circle preserves orientation, in any dimension. -/
theorem preserves_sumCircleMap {o : Manifold.Orientation I₃ W} {o' : Manifold.Orientation I₃ W'}
    {oX : Manifold.Orientation I X} {oX' : Manifold.Orientation I X'}
    {ψ : W ≃ₘ^∞⟮I₃, I.prod (𝓡 1)⟯ X × Circle} {ψ' : W' ≃ₘ^∞⟮I₃, I.prod (𝓡 1)⟯ X' × Circle}
    (h : o.Preserves (oX.prod Surface.circleOrientation) ψ)
    (h' : o'.Preserves (oX'.prod Surface.circleOrientation) ψ') :
    (o.sum o').Preserves ((oX.sum oX').prod Surface.circleOrientation) (sumCircleMap ψ ψ') := by
  refine (Manifold.Orientation.preserves_sum_iff o o' _ _).2 ⟨?_, ?_⟩
  · intro p
    have h1 : (oX.prod Surface.circleOrientation).PreservesAt
        ((oX.sum oX').prod Surface.circleOrientation)
        (Prod.map (Sum.inl : X → X ⊕ X') (id : Circle → Circle)) (ψ p) :=
      Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preserves_inl oX oX' _)
        (Surface.circleOrientation.preservesAt_id _)
        ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) _) mdifferentiableAt_id
    show o.PreservesAt ((oX.sum oX').prod Surface.circleOrientation)
      (Prod.map (Sum.inl : X → X ⊕ X') (id : Circle → Circle) ∘ ψ) p
    exact Manifold.Orientation.PreservesAt.comp
      (o'' := (oX.sum oX').prod Surface.circleOrientation) (f := ψ)
      (g := Prod.map (Sum.inl : X → X ⊕ X') (id : Circle → Circle))
      (x := p) h1 (h p)
      (((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) _).prodMap mdifferentiableAt_id)
      (ψ.mdifferentiable (by simp) p)
  · intro q
    have h1 : (oX'.prod Surface.circleOrientation).PreservesAt
        ((oX.sum oX').prod Surface.circleOrientation)
        (Prod.map (Sum.inr : X' → X ⊕ X') (id : Circle → Circle)) (ψ' q) :=
      Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preserves_inr oX oX' _)
        (Surface.circleOrientation.preservesAt_id _)
        ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) _) mdifferentiableAt_id
    show o'.PreservesAt ((oX.sum oX').prod Surface.circleOrientation)
      (Prod.map (Sum.inr : X' → X ⊕ X') (id : Circle → Circle) ∘ ψ') q
    exact Manifold.Orientation.PreservesAt.comp
      (o'' := (oX.sum oX').prod Surface.circleOrientation) (f := ψ')
      (g := Prod.map (Sum.inr : X' → X ⊕ X') (id : Circle → Circle))
      (x := q) h1 (h' q)
      (((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) _).prodMap mdifferentiableAt_id)
      (ψ'.mdifferentiable (by simp) q)

end General

end BordismB
