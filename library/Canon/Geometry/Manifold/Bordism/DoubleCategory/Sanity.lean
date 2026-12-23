import Canon.Geometry.Manifold.Bordism.Cobordism.Sanity
import Canon.Geometry.Manifold.Bordism.DoubleCategory
import Canon.Geometry.Manifold.Bordism.TwoBordism.Sanity
import Canon.Lemmas.Manifold.CylinderEnd

/-!
# Tests for twisted 2-bordisms

* Along the identities the twisted 2-bordisms are the 2-bordisms.
* A diffeomorphism `p` of 1-dimensional cobordisms from `W'` to `W` that preserves orientation and
  carries the ends of `W'` to those of `W` by the inverses of `h₀` and `h₁` makes the cylinder over
  `W` a 2-bordism from `W` to `W'` twisted by `h₀` and `h₁`.
* The cylinder over a curve is none from the curve to the curve with the opposite orientation.
-/

noncomputable section

namespace ComplementaryLemmas.TwistedTwoBordism

open Set Topology Manifold Module CurveCylinder Checks ClosedOrientedManifold
open scoped ContDiff

universe u

section Untwisted

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n} {W W' : Cobordism Y₀ Y₁}

/-- Along the identities of `Y₀` and `Y₁` the twisted 2-bordisms are the 2-bordisms. -/
def equivTwoBordism :
    TwistedTwoBordism W W' (OrientedDiffeomorph.refl Y₀) (OrientedDiffeomorph.refl Y₁) ≃
      TwoBordism W W' where
  toFun S :=
    { S := S.S
      faces := S.faces
      g₀ := S.g₀
      g₁ := S.g₁
      f₀ := S.f₀
      f₁ := S.f₁
      isSmoothEmbedding_g₀ := S.isSmoothEmbedding_g₀
      isSmoothEmbedding_g₁ := S.isSmoothEmbedding_g₁
      isSmoothEmbedding_f₀ := S.isSmoothEmbedding_f₀
      isSmoothEmbedding_f₁ := S.isSmoothEmbedding_f₁
      range_g := S.range_g
      range_f := S.range_f
      g₀_inclIn := S.g₀_inclIn
      g₀_inclOut := S.g₀_inclOut
      g₁_inclIn := S.g₁_inclIn
      g₁_inclOut := S.g₁_inclOut
      exists_orientation := S.exists_orientation }
  invFun S :=
    { S := S.S
      faces := S.faces
      g₀ := S.g₀
      g₁ := S.g₁
      f₀ := S.f₀
      f₁ := S.f₁
      isSmoothEmbedding_g₀ := S.isSmoothEmbedding_g₀
      isSmoothEmbedding_g₁ := S.isSmoothEmbedding_g₁
      isSmoothEmbedding_f₀ := S.isSmoothEmbedding_f₀
      isSmoothEmbedding_f₁ := S.isSmoothEmbedding_f₁
      range_g := S.range_g
      range_f := S.range_f
      g₀_inclIn := S.g₀_inclIn
      g₀_inclOut := S.g₀_inclOut
      g₁_inclIn := S.g₁_inclIn
      g₁_inclOut := S.g₁_inclOut
      exists_orientation := S.exists_orientation }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Along the identities the isomorphisms of twisted 2-bordisms are those of 2-bordisms. -/
theorem isomorphic_equivTwoBordism_iff
    (S S' : TwistedTwoBordism W W' (OrientedDiffeomorph.refl Y₀) (OrientedDiffeomorph.refl Y₁)) :
    (equivTwoBordism S).Isomorphic (equivTwoBordism S') ↔ S.Isomorphic S' :=
  Iff.rfl

end Untwisted

section Cylinder

variable {Y₀ Y₁ Y₀' Y₁' : ClosedOrientedManifold.{u} 0}

/-- A boundary orientation is carried along by a diffeomorphism of the source that preserves
orientation. -/
theorem isQuadrantBoundaryOrientation_comp {V X X' : Type u} [TopologicalSpace V]
    [ChartedSpace (EuclideanQuadrant 2) V] [IsManifold (𝓠 2) 1 V] [TopologicalSpace X]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) X]
    [TopologicalSpace X']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) X']
    [IsManifold ((𝓡 0).prod (𝓡∂ 1)) 1 X] [IsManifold ((𝓡 0).prod (𝓡∂ 1)) 1 X']
    {o : TangentOrientation (𝓠 2) V 2} {ι : X → V}
    {τ : TangentOrientation ((𝓡 0).prod (𝓡∂ 1)) X 1}
    {τ' : TangentOrientation ((𝓡 0).prod (𝓡∂ 1)) X' 1}
    (h : o.IsQuadrantBoundaryOrientation (m := 1) ((𝓡 0).prod (𝓡∂ 1)) ι τ.toFun)
    (hι : MDifferentiable ((𝓡 0).prod (𝓡∂ 1)) (𝓠 2) ι)
    (p : X' ≃ₘ^∞⟮(𝓡 0).prod (𝓡∂ 1), (𝓡 0).prod (𝓡∂ 1)⟯ X) (hp : τ'.IsPreservedBy τ p) :
    o.IsQuadrantBoundaryOrientation (m := 1) ((𝓡 0).prod (𝓡∂ 1)) (ι ∘ p) τ'.toFun := by
  intro x c e hc hle hlt
  let A := (p.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  refine (h (p x) c (e.map A) (fun i => ?_) hle hlt).trans (hp x e (e.map A) fun i => ?_).symm
  · rw [hc i, mfderiv_comp x (hι (p x)) (p.mdifferentiable (by simp) x)]
    rfl
  · rfl

/-- The cylinder over a 1-dimensional cobordism `W`, with its end `1` read as the cobordism `W'`
through a diffeomorphism `p : W' → W` that preserves orientation and carries the ends of `W'` to
those of `W` by the inverses of `h₀` and `h₁`: a 2-bordism from `W` to `W'` twisted by `h₀` and
`h₁`. -/
def cylinder {W : Cobordism Y₀ Y₁} {W' : Cobordism Y₀' Y₁'} (h₀ : OrientedDiffeomorph Y₀ Y₀')
    (h₁ : OrientedDiffeomorph Y₁ Y₁')
    (p : W'.W ≃ₘ^∞⟮(𝓡 0).prod (𝓡∂ 1), (𝓡 0).prod (𝓡∂ 1)⟯ W.W)
    (hp : W'.orientation.IsPreservedBy W.orientation p)
    (hp₀ : ∀ y, p (W'.inclIn (h₀.toDiffeomorph y)) = W.inclIn y)
    (hp₁ : ∀ y, p (W'.inclOut (h₁.toDiffeomorph y)) = W.inclOut y) :
    TwistedTwoBordism W W' h₀ h₁ where
  S := Cyl W.W
  isManifold := inferInstanceAs (IsManifold (𝓠 2) ∞ (Cyl W.W))
  faces := isTwoFaces.janichStructure
  g₀ x := toCyl W.W (x, 0)
  g₁ x := toCyl W.W (p x, 1)
  f₀ q := toCyl W.W (W.inclIn q.1, q.2)
  f₁ q := toCyl W.W (W.inclOut q.1, q.2)
  isSmoothEmbedding_g₀ := isSmoothEmbedding_toCyl_comp (isSmoothEmbedding_end (Or.inl rfl))
  isSmoothEmbedding_g₁ := isSmoothEmbedding_toCyl_comp (isSmoothEmbedding_prodMk_end p (Or.inr rfl))
  isSmoothEmbedding_f₀ := isSmoothEmbedding_toCyl_comp (W.isSmoothEmbedding_inclIn.prodMap .id)
  isSmoothEmbedding_f₁ := isSmoothEmbedding_toCyl_comp (W.isSmoothEmbedding_inclOut.prodMap .id)
  range_g := by
    rw [show range (fun x => toCyl W.W (p x, 1)) = range fun x => toCyl W.W (x, 1) from
      p.surjective.range_comp fun x => toCyl W.W (x, 1)]
    exact range_ends W.W
  range_f := range_sides W.range_union W.disjoint_range
  g₀_inclIn _ := rfl
  g₀_inclOut _ := rfl
  g₁_inclIn y := congrArg (fun x => toCyl W.W (x, 1)) (hp₀ y)
  g₁_inclOut y := congrArg (fun x => toCyl W.W (x, 1)) (hp₁ y)
  exists_orientation := by
    obtain ⟨o, ho₀, ho₁⟩ := exists_boundary_orientation W.orientation
    exact ⟨o, ho₀, isQuadrantBoundaryOrientation_comp ho₁
      ((isSmoothEmbedding_toCyl_comp (isSmoothEmbedding_end (Or.inr rfl))).contMDiff.mdifferentiable
        (by simp)) p hp⟩

/-- The cylinder over a 1-dimensional cobordism is a 2-bordism from the cobordism to itself, twisted
by the identities. -/
theorem exists_cylinder (W : Cobordism Y₀ Y₁) :
    ∃ (S : TwistedTwoBordism W W (OrientedDiffeomorph.refl Y₀) (OrientedDiffeomorph.refl Y₁))
      (φ : (W.W × unitInterval) ≃ₘ^∞⟮model, 𝓠 2⟯ S.S),
      (∀ x, S.g₀ x = φ (x, 0)) ∧ ∀ x, S.g₁ x = φ (x, 1) :=
  ⟨cylinder _ _ (Diffeomorph.refl _ _ _) (TangentOrientationSanity.isPreservedBy_id _)
    (fun _ => rfl) fun _ => rfl, toCyl W.W, fun _ => rfl, fun _ => rfl⟩

/-- A manifold of dimension `0` is discrete. -/
theorem discreteTopology_of_dim_zero (Y : ClosedOrientedManifold.{u} 0) :
    DiscreteTopology Y :=
  have := IntervalOverPoint.subsingleton_euclidean_zero
  ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) Y

/-- The exchange of two positive points, as a diffeomorphism that preserves orientation. -/
def swapDiffeomorph : OrientedDiffeomorph twoPoints twoPoints :=
  have := discreteTopology_of_dim_zero twoPoints
  { toDiffeomorph :=
      { toEquiv := swapPoints.toEquiv
        contMDiff_toFun := contMDiff_of_discreteTopology
        contMDiff_invFun := contMDiff_of_discreteTopology }
    isPreservedBy := fun _ b b' _ =>
      iff_of_true (Basis.orientation_isEmpty b) (Basis.orientation_isEmpty b') }

/-- Example: two parallel strands and two crossing strands are not diffeomorphic cobordisms, and
there is a 2-bordism from the first to the second that is twisted by the exchange of the two
outgoing points. -/
theorem exists_twisted_by_swap :
    Nonempty (TwistedTwoBordism (Cobordism.strands (Homeomorph.refl twoPoints))
      (Cobordism.strands swapPoints) (OrientedDiffeomorph.refl twoPoints) swapDiffeomorph) ∧
      ¬ (Cobordism.strands (Homeomorph.refl twoPoints)).Diffeomorphic
        (Cobordism.strands swapPoints) :=
  ⟨⟨cylinder _ _ (Diffeomorph.refl _ _ _) (TangentOrientationSanity.isPreservedBy_id _)
    (fun _ => rfl) (Cobordism.strands_inclOut swapPoints)⟩,
    Cobordism.not_diffeomorphic_strands_swapPoints⟩

/-- The cylinder over a curve is not a 2-bordism from the curve to the curve with the opposite
orientation. -/
theorem not_exists_cylinder_dual (W : Cobordism Y₀ Y₀) [Nonempty W.W] :
    ¬∃ (S : TwistedTwoBordism W W.dual (OrientedDiffeomorph.refl Y₀) (OrientedDiffeomorph.refl Y₀))
      (φ : (W.W × unitInterval) ≃ₘ^∞⟮model, 𝓠 2⟯ S.S),
      (∀ x, S.g₀ x = φ (x, 0)) ∧ ∀ x, S.g₁ x = φ (x, 1) := fun ⟨S, φ, h⟩ =>
  TwoBordism.not_exists_cylinder_dual W ⟨equivTwoBordism S, φ, h⟩

end Cylinder

end ComplementaryLemmas.TwistedTwoBordism

end
