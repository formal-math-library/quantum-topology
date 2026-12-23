/-
Identifications of a bordism with a product with the circle: orientation at the incoming collar.
-/
import Canon.Bordism.Basic
import Canon.Surface.Torus
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Products with the circle: orientation at the incoming collar

Let `ψ` identify a bordism `B` of dimension three with the product `Y × S¹` of a surface `Y`, a
bordism from `M`, and the circle, and let it carry the incoming collar of `B`, near the end, to
the incoming collar of `Y` times the circle, the incoming end of `B` being identified with
`M × S¹` by a diffeomorphism `e`.  Then `ψ` preserves orientation at a point of the incoming
collar near the end exactly when `e` preserves orientation at the corresponding point of the end.

## Main results

* `BordismB.inCollarProdCircle Y`: the incoming collar of `Y`, a bordism of any dimension, times
  the circle, with
  `BordismB.preserves_inCollarProdCircle`: it preserves the product orientations.
* `BordismB.preservesAt_inCollar_prodCircle_iff`: `ψ` preserves orientation at a point of the
  collar near the end exactly when `e` does at the point of the end.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

section AnyDimension

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The reassociation `([0, ∞) × M) × S¹ → [0, ∞) × (M × S¹)`. -/
def halfLineProdCircleAssoc (M : ClosedOrientedManifold m) :
    ((EuclideanHalfSpace 1 × M.carrier) × Circle) ≃ₘ^∞⟮((𝓡∂ 1).prod (𝓡 m)).prod (𝓡 1),
      (𝓡∂ 1).prod ((𝓡 m).prod (𝓡 1))⟯ EuclideanHalfSpace 1 × (M.carrier × Circle) where
  toEquiv := Equiv.prodAssoc _ _ _
  contMDiff_toFun :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  contMDiff_invFun :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

/-- The collar of the incoming end of a bordism `Y` times the circle: the map
`(t, (x, z)) ↦ (Y.inCollar (t, x), z)`. -/
def inCollarProdCircle (Y : BordismB M N) (q : EuclideanHalfSpace 1 × (M.carrier × Circle)) :
    Y.carrier × Circle :=
  (Y.inCollar (q.1, q.2.1), q.2.2)

/-- The collar of the incoming end of a bordism times the circle is the reassociation
`[0, ∞) × (M × S¹) → ([0, ∞) × M) × S¹` followed by the product of the collar and the
identity. -/
theorem inCollarProdCircle_eq (Y : BordismB M N) :
    inCollarProdCircle Y = Prod.map Y.inCollar (id : Circle → Circle) ∘
      (halfLineProdCircleAssoc M).symm :=
  rfl

/-- The collar of the incoming end of a bordism times the circle is differentiable. -/
theorem mdifferentiable_inCollarProdCircle (Y : BordismB M N) :
    MDifferentiable ((𝓡∂ 1).prod ((𝓡 m).prod (𝓡 1))) ((𝓡∂ (m + 1)).prod (𝓡 1))
      (inCollarProdCircle Y) := by
  intro q
  have h1 : MDifferentiableAt ((𝓡∂ 1).prod ((𝓡 m).prod (𝓡 1)))
      (((𝓡∂ 1).prod (𝓡 m)).prod (𝓡 1))
      (halfLineProdCircleAssoc M).symm q :=
    (halfLineProdCircleAssoc M).symm.mdifferentiable (by simp) q
  have h2 : MDifferentiableAt (((𝓡∂ 1).prod (𝓡 m)).prod (𝓡 1)) ((𝓡∂ (m + 1)).prod (𝓡 1))
      (Prod.map Y.inCollar (id : Circle → Circle)) ((q.1, q.2.1), q.2.2) :=
    ((Y.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id
  rw [inCollarProdCircle_eq]
  exact h2.comp q h1

/-- The collar of the incoming end of a bordism times the circle preserves the product
orientations. -/
theorem preserves_inCollarProdCircle (Y : BordismB M N) :
    (halfLine.prod (M.orientation.prod Surface.circleOrientation)).Preserves
      (Y.orientation.prod Surface.circleOrientation) (inCollarProdCircle Y) := by
  have h3 : ((halfLine.prod M.orientation).prod Surface.circleOrientation).Preserves
      (halfLine.prod (M.orientation.prod Surface.circleOrientation))
      (halfLineProdCircleAssoc M) :=
    Manifold.Orientation.preserves_prodAssoc _ _ _
  intro q
  have h2 : ((halfLine.prod M.orientation).prod Surface.circleOrientation).PreservesAt
      (Y.orientation.prod Surface.circleOrientation)
      (Prod.map Y.inCollar (id : Circle → Circle)) ((q.1, q.2.1), q.2.2) :=
    Manifold.Orientation.PreservesAt.prodMap (Y.preserves_inCollar _)
      (Surface.circleOrientation.preservesAt_id _)
      ((Y.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp)) mdifferentiableAt_id
  rw [inCollarProdCircle_eq]
  exact Manifold.Orientation.PreservesAt.comp (x := q) h2 (h3.diffeomorph_symm q)
    (((Y.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id)
    ((halfLineProdCircleAssoc M).symm.mdifferentiable (by simp) q)

end AnyDimension

variable {M N : ClosedOrientedManifold 1} {S S' : ClosedOrientedManifold 2}

/-- The end point of the half-line has a coordinate smaller than every positive number. -/
theorem halfLineMk_zero_lt {ε : ℝ} (hε : 0 < ε) : (Manifold.halfLineMk 0).1 0 < ε := by
  change Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
  rw [Manifold.halfLineCoord_mk, max_self]
  exact hε

/-- Let the diffeomorphism `ψ` from a bordism `B` onto `Y × S¹` carry the incoming collar of `B`,
where the half-line coordinate is smaller than `ε`, to the incoming collar of `Y` times the
circle, the incoming end of `B` being identified with `M × S¹` by `e`.  If `e` carries the
orientation of the end to `o₁` at a point `p`, and the collar of `Y` times the circle carries the
product of the half-line with `o₁` to `o₂`, then `ψ` carries the orientation of `B` to `o₂` at
the points of the collar over `p` with coordinate smaller than `ε`. -/
theorem preservesAt_of_inCollar_prodCircle (B : BordismB S S') (Y : BordismB M N)
    (ψ : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ (1 + 1)).prod (𝓡 1)⟯ Y.carrier × Circle)
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle) {ε : ℝ}
    (hin : ∀ (t : EuclideanHalfSpace 1) (p : S.carrier), t.1 0 < ε →
      ψ (B.inCollar (t, p)) = (Y.inCollar (t, (e p).1), (e p).2))
    {o₁ : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (M.carrier × Circle)}
    {o₂ : Manifold.Orientation ((𝓡∂ (1 + 1)).prod (𝓡 1)) (Y.carrier × Circle)}
    (t : EuclideanHalfSpace 1) (ht : t.1 0 < ε) (p : S.carrier)
    (hG : (halfLine.prod o₁).PreservesAt o₂ (inCollarProdCircle Y) (t, e p))
    (he : S.orientation.PreservesAt o₁ e p) :
    B.orientation.PreservesAt o₂ ψ (B.inCollar (t, p)) := by
  have hψc : inCollarProdCircle Y ∘
      Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) e =ᶠ[nhds (t, p)]
        (ψ ∘ B.inCollar) := by
    have hopen : IsOpen {q : EuclideanHalfSpace 1 × S.carrier | q.1.1 0 < ε} :=
      isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
    filter_upwards [hopen.mem_nhds ht] with q hq
    exact (hin q.1 q.2 hq).symm
  have h1 : (halfLine.prod S.orientation).PreservesAt (halfLine.prod o₁)
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) e) (t, p) :=
    Manifold.Orientation.PreservesAt.prodMap (halfLine.preservesAt_id t) he mdifferentiableAt_id
      (e.mdifferentiable (by simp) p)
  have h2 : (halfLine.prod S.orientation).PreservesAt o₂ (ψ ∘ B.inCollar) (t, p) :=
    (Manifold.Orientation.PreservesAt.comp
      (f := Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) e) (x := (t, p)) hG h1
      (mdifferentiable_inCollarProdCircle Y _)
      (mdifferentiableAt_id.prodMap (e.mdifferentiable (by simp) p))).congr_of_eventuallyEq hψc
  exact Manifold.Orientation.PreservesAt.of_comp_right (B.preserves_inCollar (t, p)) h2
    (ψ.mdifferentiable (by simp) _) ((B.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))

/-- Let the diffeomorphism `ψ` from a bordism `B` onto `Y × S¹` carry the incoming collar of `B`,
where the half-line coordinate is smaller than `ε`, to the incoming collar of `Y` times the
circle, the incoming end of `B` being identified with `M × S¹` by `e`.  Then `ψ` preserves
orientation at a point of the collar over `p` with coordinate smaller than `ε` exactly when `e`
preserves orientation at `p`. -/
theorem preservesAt_inCollar_prodCircle_iff (B : BordismB S S') (Y : BordismB M N)
    (ψ : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ (1 + 1)).prod (𝓡 1)⟯ Y.carrier × Circle)
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle) {ε : ℝ}
    (hin : ∀ (t : EuclideanHalfSpace 1) (p : S.carrier), t.1 0 < ε →
      ψ (B.inCollar (t, p)) = (Y.inCollar (t, (e p).1), (e p).2))
    (t : EuclideanHalfSpace 1) (ht : t.1 0 < ε) (p : S.carrier) :
    B.orientation.PreservesAt (Y.orientation.prod Surface.circleOrientation) ψ
        (B.inCollar (t, p)) ↔
      S.orientation.PreservesAt (M.orientation.prod Surface.circleOrientation) e p := by
  refine ⟨fun h => ?_, fun he =>
    preservesAt_of_inCollar_prodCircle B Y ψ e hin t ht p (preserves_inCollarProdCircle Y _) he⟩
  have hbij : Function.Bijective (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) e p) :=
    ((e.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases Manifold.Orientation.preservesAt_or_neg S.orientation
    (M.orientation.prod Surface.circleOrientation) hbij with he | he
  · exact he
  · exfalso
    have hG : (halfLine.prod (-(M.orientation.prod Surface.circleOrientation))).PreservesAt
        (-(Y.orientation.prod Surface.circleOrientation)) (inCollarProdCircle Y) (t, e p) := by
      rw [Manifold.Orientation.prod_neg]
      exact (preserves_inCollarProdCircle Y (t, e p)).neg_neg
    exact h.not_neg (preservesAt_of_inCollar_prodCircle B Y ψ e hin t ht p hG he)

end BordismB
