/-
The laws of the values of topological walls between marked surfaces.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.DefectTQFT.RTDefect.Proofs.Value.States
import Canon.DefectTQFT.RTDefect.Proofs.Value.Transport

/-!
# The laws of values of walls

A value assigns to walls in a weighted bordism, and to states of the circles on its two ends, a
linear map between the spaces of the marked surfaces.  Its laws say that it composes along a
gluing through every intermediate state, that homeomorphisms relative to the ends which preserve
orientation and carry walls to walls keep it, that it is multiplicative for disjoint unions, that
it follows
the states when a diffeomorphism carries them or their circles are renumbered, and that the
weight counts by powers of the anomaly.

## Main definitions

* `FieldTheoryResults.RTDefect.IsOrientedRelEnds`: homeomorphisms of bordisms relative to the ends.
* `FieldTheoryResults.RTDefect.WallValues`: families of linear maps of walls.
* `FieldTheoryResults.RTDefect.IsWallValue`: their laws.
-/

open Set Function CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- A homeomorphism of bordisms which fixes both ends and preserves the orientation at an interior
point of every component. -/
structure IsOrientedRelEnds {P Q : ClosedOrientedManifold 2} {V V' : BordismB P Q}
    (e : V.carrier ≃ₜ V'.carrier) : Prop where
  apply_inEnd : ∀ x, e (V.inEnd x) = V'.inEnd x
  apply_outEnd : ∀ x, e (V.outEnd x) = V'.outEnd x
  preservesAt : ∀ x, ∃ y ∈ connectedComponent x, (𝓡∂ (2 + 1)).IsInteriorPoint y ∧
    MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) e y ∧
      V.orientation.PreservesAt V'.orientation e y

variable (Z : RTTheory k θ D)

/-- A family of linear maps, one for walls in a weighted bordism and states of the circles on
its two ends. -/
abbrev WallValues : Type _ :=
  ∀ ⦃S S' : BordismB.ExtendedSurface⦄ ⦃Wᵢ : WallPattern θ S.surface.carrier⦄
    ⦃Wₒ : WallPattern θ S'.surface.carrier⦄ (V : ExtendedBordismB S S'),
    WallPattern θ V.toBordismB.carrier → ∀ (a : CircleMarks Wᵢ) (b : CircleMarks Wₒ),
      Z.obj (a.model.marked true) ⟶ Z.obj (b.model.marked true)

/-- The laws of the values of walls. -/
structure IsWallValue (val : WallValues Z) : Prop where
  /-- Values compose along a gluing through any state. -/
  map_comp : ∀ {S S' S'' : BordismB.ExtendedSurface} {Wᵢ : WallPattern θ S.surface.carrier}
    {Wₘ : WallPattern θ S'.surface.carrier} {Wₒ : WallPattern θ S''.surface.carrier}
    (V : ExtendedBordismB S S') (V' : ExtendedBordismB S' S'') (X : ExtendedBordismB S S'')
    (W : WallPattern θ V.toBordismB.carrier) (W' : WallPattern θ V'.toBordismB.carrier)
    (W'' : WallPattern θ X.toBordismB.carrier) {j₁ : V.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : V'.toBordismB.carrier → X.toBordismB.carrier},
    IsWallBordism V.toBordismB W Wᵢ Wₘ → IsWallBordism V'.toBordismB W' Wₘ Wₒ →
    IsWallBordism X.toBordismB W'' Wᵢ Wₒ → V.IsGluing V' X j₁ j₂ →
    W.IsCarried j₁ W'' → W'.IsCarried j₂ W'' →
    ∀ (a : CircleMarks Wᵢ) (b : CircleMarks Wₘ) (c : CircleMarks Wₒ),
      val V W a b ≫ val V' W' b c = val X W'' a c
  /-- Homeomorphic walls of one weight have one value. -/
  map_congr : ∀ {S S' : BordismB.ExtendedSurface} {Wᵢ : WallPattern θ S.surface.carrier}
    {Wₒ : WallPattern θ S'.surface.carrier} (V V' : ExtendedBordismB S S')
    (W : WallPattern θ V.toBordismB.carrier) (W' : WallPattern θ V'.toBordismB.carrier)
    (e : V.toBordismB.carrier ≃ₜ V'.toBordismB.carrier),
    IsWallBordism V.toBordismB W Wᵢ Wₒ → IsWallBordism V'.toBordismB W' Wᵢ Wₒ →
    IsOrientedRelEnds e → W.IsCarried e W' → V.weight = V'.weight →
    ∀ (a : CircleMarks Wᵢ) (b : CircleMarks Wₒ), val V W a b = val V' W' a b
  /-- Values are multiplicative for disjoint unions. -/
  map_sum : ∀ {S S' T T' : BordismB.ExtendedSurface} {Wᵢ : WallPattern θ S.surface.carrier}
    {Wₒ : WallPattern θ S'.surface.carrier} {Uᵢ : WallPattern θ T.surface.carrier}
    {Uₒ : WallPattern θ T'.surface.carrier} (V : ExtendedBordismB S S')
    (V' : ExtendedBordismB T T') (W : WallPattern θ V.toBordismB.carrier)
    (W' : WallPattern θ V'.toBordismB.carrier),
    IsWallBordism V.toBordismB W Wᵢ Wₒ → IsWallBordism V'.toBordismB W' Uᵢ Uₒ →
    ∀ (a : CircleMarks Wᵢ) (b : CircleMarks Wₒ) (a' : CircleMarks Uᵢ) (b' : CircleMarks Uₒ),
      (val V W a b ⊗ₘ val V' W' a' b') ≫ (Z.μ _ _).hom ≫
          eqToHom (congrArg Z.obj (marked_circleModelSum b.model b'.model true).symm) =
        (Z.μ _ _).hom ≫
          eqToHom (congrArg Z.obj (marked_circleModelSum a.model a'.model true).symm) ≫
            val (V.sum V') (sumPattern W W') (circleMarksSum a a') (circleMarksSum b b')
  /-- Without walls the value is the map of the plain bordism, through states without circles. -/
  map_plain : ∀ {S S' : BordismB.ExtendedSurface} {Wᵢ : WallPattern θ S.surface.carrier}
    {Wₒ : WallPattern θ S'.surface.carrier} (V : ExtendedBordismB S S')
    (W : WallPattern θ V.toBordismB.carrier) (a : CircleMarks Wᵢ) (b : CircleMarks Wₒ),
    IsWallBordism V.toBordismB W Wᵢ Wₒ → W.support = ∅ →
    ∀ (G : CobordismGraph (S := a.model.marked true) (S' := b.model.marked true) V.toBordismB),
      G.figure = (∅, ∅) →
        val V W a b = Z.map (S := a.model.marked true) (T := b.model.marked true)
          ⟨V.toBordismB, G, V.weight⟩
  /-- Changing the weight multiplies the value by the power of the anomaly. -/
  map_reweight : ∀ {S S' : BordismB.ExtendedSurface} {Wᵢ : WallPattern θ S.surface.carrier}
    {Wₒ : WallPattern θ S'.surface.carrier} (V : ExtendedBordismB S S')
    (W : WallPattern θ V.toBordismB.carrier), IsWallBordism V.toBordismB W Wᵢ Wₒ →
    ∀ (j : ℤ) (a : CircleMarks Wᵢ) (b : CircleMarks Wₒ),
      val ⟨V.toBordismB, V.weight + j⟩ W a b =
        ReshetikhinTuraev.anomalyFactor k θ D j • val V W a b
  /-- Reading the incoming end through a diffeomorphism composes with its operator; the front
  sides matter near the walls only. -/
  map_relabelIn : ∀ {S S' S'' : BordismB.ExtendedSurface} {Wᵢ : WallPattern θ S.surface.carrier}
    {Wᵢ' : WallPattern θ S'.surface.carrier} {Wₒ : WallPattern θ S''.surface.carrier}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f),
    S.lagrangian.comap (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
      S'.lagrangian →
    ∀ (hc : Wᵢ.IsCarried f Wᵢ') (V : ExtendedBordismB S' S'')
      (W W₀ : WallPattern θ V.toBordismB.carrier),
    IsWallBordism (V.toBordismB.relabelIn f hf) W Wᵢ Wₒ → IsWallBordism V.toBordismB W₀ Wᵢ' Wₒ →
    W.IsCarried id W₀ →
    ∀ (a : CircleMarks Wᵢ) (c : CircleMarks Wₒ)
      (φ : Z.obj (a.model.marked true) ⟶ Z.obj ((circleMarksMap f hf hc a).model.marked true)),
      IsCylinderOperator Z.map (S := a.model.marked true)
          (T := (circleMarksMap f hf hc a).model.marked true) f φ →
        val ⟨V.toBordismB.relabelIn f hf, V.weight⟩ W a c =
          φ ≫ val V W₀ (circleMarksMap f hf hc a) c
  /-- Renumbering the circles of the incoming end does not change values. -/
  map_renumber_in : ∀ {S S' : BordismB.ExtendedSurface} {Wᵢ : WallPattern θ S.surface.carrier}
    {Wₒ : WallPattern θ S'.surface.carrier} (V : ExtendedBordismB S S')
    (W : WallPattern θ V.toBordismB.carrier), IsWallBordism V.toBordismB W Wᵢ Wₒ →
    ∀ (a a' : CircleMarks Wᵢ) (b : CircleMarks Wₒ) (h : IsRenumbering a a'),
      val V W a b = eqToHom (congrArg Z.obj (h.marked_eq true)) ≫ val V W a' b
  /-- Renumbering the circles of the outgoing end does not change values. -/
  map_renumber_out : ∀ {S S' : BordismB.ExtendedSurface} {Wᵢ : WallPattern θ S.surface.carrier}
    {Wₒ : WallPattern θ S'.surface.carrier} (V : ExtendedBordismB S S')
    (W : WallPattern θ V.toBordismB.carrier), IsWallBordism V.toBordismB W Wᵢ Wₒ →
    ∀ (a : CircleMarks Wᵢ) (b b' : CircleMarks Wₒ) (h : IsRenumbering b b'),
      val V W a b ≫ eqToHom (congrArg Z.obj (h.marked_eq true)) = val V W a b'

end FieldTheoryResults.RTDefect

end
