/-
The product of a bordism with the circle, as a bordism of one dimension more.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.CircleCollar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# The product of a bordism with the circle

For a bordism `Y` of dimension `m + 1` from the closed manifold `M` to `N`, and identifications
`e : S ≅ M × S¹` and `e' : S' ≅ N × S¹` of closed manifolds which preserve orientation, the
manifold `Y × S¹`, charted over the half-space of dimension `m + 2` and oriented as this product,
is a bordism from `S` to `S'`, whose collars are those of `Y` times the circle, read through `e`
and `e'`.

## Main definitions and results

* `BordismB.CircleBordism.carrier Y`: the manifold `Y × S¹`, charted over the half-space, and
  `BordismB.CircleBordism.toProd Y`: its identification with the product.
* `BordismB.prodCircleBordism Y e he e' he'`: the bordism from `S` to `S'`.
* `BordismB.toProd_inCollar_prodCircleBordism`, `BordismB.toProd_outCollar_prodCircleBordism`:
  its collars are the collars of `Y` times the circle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S S' : ClosedOrientedManifold (m + 1)}

/-- The collar of the incoming end of a bordism times the circle is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inCollarProdCircle (Y : BordismB M N) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡 m).prod (𝓡 1))) ((𝓡∂ (m + 1)).prod (𝓡 1)) ∞
      (inCollarProdCircle Y) := by
  rw [inCollarProdCircle_eq]
  exact fun q => ((halfLineProdCircleAssoc M).symm.isLocalDiffeomorph q).comp _ _ (Y.isLocalDiffeomorph_inCollar.prodMap
      (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _)

/-- The collar of the incoming end of a bordism times the circle is injective. -/
theorem injective_inCollarProdCircle (Y : BordismB M N) :
    Function.Injective (inCollarProdCircle Y) := by
  rintro ⟨t, x, z⟩ ⟨t', x', z'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Y.injective_inCollar h1)
  obtain rfl : z = z' := h2
  rfl

namespace CircleBordism

/-- The coordinates of `S¹ × Y` over the half-space: the coordinates of `Y` first. -/
def coord : Fin 1 ⊕ Fin (m + 1) ≃ Fin (m + 1 + 1) :=
  (Equiv.sumComm (Fin 1) (Fin (m + 1))).trans finSumFinEquiv

/-- The coordinate `0` of `Y` is the coordinate `0` of the product. -/
theorem coord_inr_zero : coord (m := m) (Sum.inr 0) = 0 := rfl

/-- The manifold `S¹ × Y`, charted over the half-space of dimension three. -/
abbrev carrier (Y : BordismB M N) : Type :=
  Manifold.EuclideanProdOverHalfSpace (coord (m := m)) coord_inr_zero (Circle × Y.carrier)

/-- The orientation of `S¹ × Y` which the exchange of the factors carries to the product
orientation of `Y × S¹`. -/
def swapOrientation (Y : BordismB M N) :
    Manifold.Orientation ((𝓡 1).prod (𝓡∂ (m + 1))) (Circle × Y.carrier) :=
  (Y.orientation.prod Surface.circleOrientation).comap
    (Diffeomorph.prodComm (𝓡 1) (𝓡∂ (m + 1)) Circle Y.carrier ∞)
    ((Diffeomorph.prodComm (𝓡 1) (𝓡∂ (m + 1)) Circle Y.carrier ∞).contMDiff.of_le (by simp))
    fun x => ((Diffeomorph.prodComm (𝓡 1) (𝓡∂ (m + 1)) Circle Y.carrier
      ∞).isLocalDiffeomorph x).bijective_mfderiv (by simp)

/-- The orientation of the product of `Y` and the circle. -/
def orientation (Y : BordismB M N) : Manifold.Orientation (𝓡∂ (m + 1 + 1)) (carrier Y) :=
  Manifold.EuclideanProdOverHalfSpace.orientation (coord (m := m)) coord_inr_zero (swapOrientation Y)

/-- The identification of the manifold over the half-space with `Y × S¹`. -/
def toProd (Y : BordismB M N) :
    carrier Y ≃ₘ^∞⟮𝓡∂ (m + 1 + 1), (𝓡∂ (m + 1)).prod (𝓡 1)⟯ Y.carrier × Circle :=
  (Manifold.EuclideanProdOverHalfSpace.diffeomorph (coord (m := m)) coord_inr_zero (Circle × Y.carrier)
    ∞).symm.trans (Diffeomorph.prodComm (𝓡 1) (𝓡∂ (m + 1)) Circle Y.carrier ∞)

/-- The identification with `Y × S¹` preserves orientation. -/
theorem preserves_toProd (Y : BordismB M N) :
    (orientation Y).Preserves (Y.orientation.prod Surface.circleOrientation) (toProd Y) := by
  have h1 : (swapOrientation Y).Preserves (orientation Y)
      (Manifold.EuclideanProdOverHalfSpace.diffeomorph (coord (m := m)) coord_inr_zero
        (Circle × Y.carrier) ∞) :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have h2 : (swapOrientation Y).Preserves (Y.orientation.prod Surface.circleOrientation)
      (Diffeomorph.prodComm (𝓡 1) (𝓡∂ (m + 1)) Circle Y.carrier ∞) :=
    Manifold.Orientation.preserves_comap _ _ _ _
  exact Manifold.Orientation.Preserves.diffeomorph_trans h1.diffeomorph_symm h2

/-- The collar of the end over `M`: the collar of the bordism times the circle, read through the
identification of the end. -/
def collar (Y : BordismB M N) (e : S.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ M.carrier × Circle)
    (q : EuclideanHalfSpace 1 × S.carrier) : carrier Y :=
  (toProd Y).symm (inCollarProdCircle Y (q.1, e q.2))

variable (Y : BordismB M N) (e : S.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ M.carrier × Circle)

/-- In the product, the collar is the collar of the bordism times the circle. -/
theorem toProd_collar (t : EuclideanHalfSpace 1) (p : S.carrier) :
    toProd Y (collar Y e (t, p)) = (Y.inCollar (t, (e p).1), (e p).2) :=
  (toProd Y).apply_symm_apply _

/-- The collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 (m + 1))) (𝓡∂ (m + 1 + 1)) ∞ (collar Y e) :=
  fun q => (((Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)
    e).isLocalDiffeomorph q).comp _ _ (isLocalDiffeomorph_inCollarProdCircle Y _)).comp _ _
      ((toProd Y).symm.isLocalDiffeomorph _)

/-- The collar is injective. -/
theorem injective_collar : Function.Injective (collar Y e) :=
  ((toProd Y).symm.injective.comp (injective_inCollarProdCircle Y)).comp
    (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞) e).injective

/-- The collar preserves orientation when the identification of the end does. -/
theorem preserves_collar
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e) :
    (halfLine.prod S.orientation).Preserves (orientation Y) (collar Y e) := by
  intro q
  have h1 : (halfLine.prod S.orientation).PreservesAt
      (halfLine.prod (M.orientation.prod Surface.circleOrientation))
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) e) q :=
    Manifold.Orientation.PreservesAt.prodMap (halfLine.preservesAt_id q.1) (he q.2)
      mdifferentiableAt_id (e.mdifferentiable (by simp) q.2)
  have h2 : (halfLine.prod S.orientation).PreservesAt
      (Y.orientation.prod Surface.circleOrientation)
      (inCollarProdCircle Y ∘ Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) e) q :=
    Manifold.Orientation.PreservesAt.comp (x := q) (preserves_inCollarProdCircle Y _) h1
      (mdifferentiable_inCollarProdCircle Y _)
      (mdifferentiableAt_id.prodMap (e.mdifferentiable (by simp) q.2))
  exact Manifold.Orientation.PreservesAt.comp (x := q) ((preserves_toProd Y).diffeomorph_symm _) h2
    ((toProd Y).symm.mdifferentiable (by simp) _)
    ((mdifferentiable_inCollarProdCircle Y _).comp q
      (mdifferentiableAt_id.prodMap (e.mdifferentiable (by simp) q.2)))

/-- The points of the collar, in the product. -/
theorem mem_image_collar_iff (s : Set (EuclideanHalfSpace 1)) (w : carrier Y) :
    w ∈ collar Y e '' {q | q.1 ∈ s} ↔ (toProd Y w).1 ∈ Y.inCollar '' {q | q.1 ∈ s} := by
  constructor
  · rintro ⟨⟨t, p⟩, hq, rfl⟩
    rw [toProd_collar]
    exact ⟨(t, (e p).1), hq, rfl⟩
  · rintro ⟨⟨t, x⟩, hq, hx⟩
    refine ⟨(t, e.symm (x, (toProd Y w).2)), hq, (toProd Y).injective ?_⟩
    change toProd Y (collar Y e _) = toProd Y w
    rw [toProd_collar, e.apply_symm_apply, hx]

/-- The range of the collar, in the product. -/
theorem toProd_fst_mem_range {w : carrier Y} (hw : w ∈ range (collar Y e)) :
    (toProd Y w).1 ∈ range Y.inCollar := by
  obtain ⟨⟨t, p⟩, rfl⟩ := hw
  rw [toProd_collar]
  exact ⟨_, rfl⟩

end CircleBordism

open CircleBordism in
/-- **The product of a bordism with the circle**, as a bordism of dimension three: the 3-manifold
`Y × S¹` from `S` to `S'`, for orientation-preserving identifications of `S` with `M × S¹` and of
`S'` with `N × S¹`. -/
def prodCircleBordism (Y : BordismB M N)
    (e : S.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ M.carrier × Circle)
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
    (e' : S'.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ N.carrier × Circle)
    (he' : S'.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e') :
    BordismB S S' where
  carrier := CircleBordism.carrier Y
  orientation := CircleBordism.orientation Y
  inCollar := collar Y e
  outCollar := collar Y.reverse e'
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_collar Y e
  injective_inCollar := injective_collar Y e
  preserves_inCollar := preserves_collar Y e he
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_collar Y.reverse e'
  injective_outCollar := injective_collar Y.reverse e'
  reverses_outCollar := by
    have h := preserves_collar Y.reverse e' he'
    have h' : CircleBordism.orientation Y.reverse = -(CircleBordism.orientation Y) := by
      have h2 := Manifold.Orientation.preserves_neg_neg_iff.2 (preserves_toProd Y)
      rw [← Manifold.Orientation.neg_prod] at h2
      exact Manifold.Orientation.eq_of_preserves_of_surjective (f := (toProd Y).symm)
        (o := Y.reverse.orientation.prod Surface.circleOrientation) (toProd Y).symm.surjective
            (preserves_toProd Y.reverse).diffeomorph_symm
        h2.diffeomorph_symm
    rw [h'] at h
    exact h
  disjoint_range := Set.disjoint_left.2 fun w h h' =>
    Set.disjoint_left.1 Y.disjoint_range (toProd_fst_mem_range Y e h)
      (toProd_fst_mem_range Y.reverse e' h')
  boundary_eq := by
    ext w
    have h1 := mem_image_collar_iff Y e {t | t.1 0 = 0} w
    have h2 := mem_image_collar_iff Y.reverse e' {t | t.1 0 = 0} w
    have h3 : w ∈ (𝓡∂ (m + 1 + 1)).boundary (CircleBordism.carrier Y) ↔
        (toProd Y w).1 ∈ (𝓡∂ (m + 1)).boundary Y.carrier := by
      rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq,
        ModelWithCorners.boundary_of_boundaryless_left]
      constructor
      · rintro ⟨⟨z, y⟩, hy, rfl⟩
        exact hy.2
      · intro hw
        exact ⟨((toProd Y w).2, (toProd Y w).1), ⟨mem_univ _, hw⟩,
          (toProd Y).injective ((toProd Y).apply_symm_apply (toProd Y w))⟩
    rw [h3, Y.boundary_eq, mem_union, mem_union]
    exact or_congr h1.symm h2.symm

variable (Y : BordismB M N) (e : S.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ M.carrier × Circle)
  (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
  (e' : S'.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ N.carrier × Circle)
  (he' : S'.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e')

/-- The incoming collar of the product is the incoming collar of the bordism times the circle. -/
theorem toProd_inCollar_prodCircleBordism (t : EuclideanHalfSpace 1) (p : S.carrier) :
    CircleBordism.toProd Y ((prodCircleBordism Y e he e' he').inCollar (t, p)) =
      (Y.inCollar (t, (e p).1), (e p).2) :=
  CircleBordism.toProd_collar Y e t p

/-- The outgoing collar of the product is the outgoing collar of the bordism times the circle. -/
theorem toProd_outCollar_prodCircleBordism (t : EuclideanHalfSpace 1) (q : S'.carrier) :
    CircleBordism.toProd Y ((prodCircleBordism Y e he e' he').outCollar (t, q)) =
      (Y.outCollar (t, (e' q).1), (e' q).2) :=
  CircleBordism.toProd_collar Y.reverse e' t q

end BordismB
