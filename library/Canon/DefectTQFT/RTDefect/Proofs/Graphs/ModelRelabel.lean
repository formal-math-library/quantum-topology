/-
Wall models and pictures read through other states of the circles on the ends.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Operator
import Canon.DefectTQFT.RTDefect.Proofs.Value.Transport

/-!
# Relabelled and renumbered models

A model between carried circles is a model in the bordism whose incoming end is read through the
diffeomorphism, and a model is one for every renumbering of the circles on its ends.  Sheets and
bicollars stay, so a picture keeps its figure; its map composes with the operator of the
diffeomorphism, respectively with the equalities of the marked surfaces.

## Main results

* `FieldTheoryResults.RTDefect.modelRelabelIn`, `FieldTheoryResults.RTDefect.exists_isPicture_relabelIn`.
* `FieldTheoryResults.RTDefect.modelRenumber`, `FieldTheoryResults.RTDefect.exists_isPicture_renumber`.
-/

open CategoryTheory MonoidalCategory Set Function BordismB DGGPR DefectTQFT DefectTQFT.RTDefect
  AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable {S S' S'' : BordismB.ExtendedSurface} {P : CircleModel θ S} {P' : CircleModel θ S''}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
  {hf : S.surface.orientation.Preserves S'.surface.orientation f}
  {V : BordismB S'.surface S''.surface}

/-- A model between carried circles, in the bordism whose incoming end is read through the
diffeomorphism. -/
def modelRelabelIn (M : WallModel k (circleModelMap f hf P) P' V) :
    WallModel k P P' (V.relabelIn f hf) where
  count := M.count
  algebra := M.algebra
  sheet := M.sheet
  isWallSheet := M.isWallSheet
  connectedSpace := M.connectedSpace
  band := M.band
  isLocalDiffeomorph_band := M.isLocalDiffeomorph_band
  preserves_band := M.preserves_band
  injective_band := M.injective_band
  owner := M.owner
  algebra_owner b := (M.algebra_owner b).trans (by rcases b with i | i <;> rfl)
  rim := M.rim
  isLocalDiffeomorph_rim := M.isLocalDiffeomorph_rim
  injective_rim := M.injective_rim
  boundary_eq := M.boundary_eq
  port := M.port
  bdryPt_port := M.bdryPt_port
  exists_port := M.exists_port
  exists_product := M.exists_product

/-- **A picture read through a diffeomorphism of the incoming end** is a picture of the relabelled
model, and its map composes with the operator of the diffeomorphism. -/
theorem exists_isPicture_relabelIn {D : k} (Z : RTTheory k θ D)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S'.lagrangian)
    (M : WallModel k (circleModelMap f hf P) P' V)
    {G : CobordismGraph (S := (circleModelMap f hf P).marked true) (S' := P'.marked false) V}
    (hG : M.IsPicture G) {φ : Z.obj (P.marked true) ⟶ Z.obj ((circleModelMap f hf P).marked true)}
    (hφ : IsCylinderOperator Z.map (S := P.marked true)
      (T := (circleModelMap f hf P).marked true) f φ) :
    ∃ G' : CobordismGraph (S := P.marked true) (S' := P'.marked false) (V.relabelIn f hf),
      (modelRelabelIn M).IsPicture G' ∧ ∀ n : ℤ,
        Z.map (S := P.marked true) (T := P'.marked false) ⟨V.relabelIn f hf, G', n⟩ =
          φ ≫ Z.map (S := (circleModelMap f hf P).marked true) (T := P'.marked false)
            ⟨V, G, n⟩ := by
  refine ⟨G.relabelIn (markedIso f hf P true hL), ?_, fun n => ?_⟩
  · obtain ⟨D', N, hN, hfig⟩ := hG
    exact ⟨D', N, hN, hfig⟩
  · obtain ⟨A, hA, rfl⟩ := hφ
    let M₀ : DecoratedCobordism ((circleModelMap f hf P).marked true) (P'.marked false) :=
      ⟨V, G, n⟩
    exact (MappingCylinder.map_relabelIn Z.isGraphTQFT.1 M₀ (markedIso f hf P true hL)).trans
      (congrArg (· ≫ Z.map M₀) (MappingCylinder.map_eq_operator Z.isGraphTQFT.1
          (g := markedIso f hf P true hL) hA).symm)

section Renumber

variable {P₁ : CircleModel θ S} {P₁' : CircleModel θ S''} {W : BordismB S.surface S''.surface}

/-- A model, as one for renumbered circles on both ends. -/
def modelRenumber (σ : Fin P.count ≃ Fin P₁.count) (τ : Fin P'.count ≃ Fin P₁'.count)
    (hσ : ∀ i, P₁.annulus (σ i) = P.annulus i ∧ P₁.algebra (σ i) = P.algebra i)
    (hτ : ∀ i, P₁'.annulus (τ i) = P'.annulus i ∧ P₁'.algebra (τ i) = P'.algebra i)
    (M : WallModel k P₁ P₁' W) : WallModel k P P' W where
  count := M.count
  algebra := M.algebra
  sheet := M.sheet
  isWallSheet := M.isWallSheet
  connectedSpace := M.connectedSpace
  band := M.band
  isLocalDiffeomorph_band := M.isLocalDiffeomorph_band
  preserves_band := M.preserves_band
  injective_band := M.injective_band
  owner b := M.owner (σ.sumCongr τ b)
  algebra_owner b := (M.algebra_owner _).trans
    (by rcases b with i | i <;> simp [(hσ _).2, (hτ _).2])
  rim b := M.rim (σ.sumCongr τ b)
  isLocalDiffeomorph_rim b := M.isLocalDiffeomorph_rim _
  injective_rim := by
    rintro ⟨b, q⟩ ⟨b', q'⟩ h
    obtain ⟨hb, hq⟩ := Sigma.mk.inj_iff.1
      (M.injective_rim (a₁ := ⟨σ.sumCongr τ b, q⟩) (a₂ := ⟨σ.sumCongr τ b', q'⟩) h)
    rw [(σ.sumCongr τ).injective hb, eq_of_heq hq]
  boundary_eq a x hx := by
    obtain ⟨b, z, h⟩ := M.boundary_eq a x hx
    obtain ⟨b, rfl⟩ := (σ.sumCongr τ).surjective b
    exact ⟨b, z, h⟩
  port b := M.port (σ.sumCongr τ b)
  bdryPt_port b := M.bdryPt_port _
  exists_port a i := by
    obtain ⟨b, h⟩ := M.exists_port a i
    obtain ⟨b, rfl⟩ := (σ.sumCongr τ).surjective b
    exact ⟨b, h⟩
  exists_product := by
    obtain ⟨δ, hδ, h⟩ := M.exists_product
    refine ⟨δ, hδ, fun u hu z r => ⟨fun i => ?_, fun i => ?_⟩⟩
    · exact ((h u hu z r).1 (σ i)).trans (by rw [(hσ i).1])
    · exact ((h u hu z r).2 (τ i)).trans (by rw [(hτ i).1])

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A graph between equal decorated surfaces has the same figure and, up to these equalities, the
same map. -/
theorem exists_graph_eqToHom {obj : DecoratedSurface C → ModuleCat.{v} k}
    (map : ∀ {A B : DecoratedSurface C}, DecoratedCobordism A B → (obj A ⟶ obj B))
    {a a₁ b b₁ : DecoratedSurface C} (ha : a = a₁) (hb : b = b₁)
    {X : BordismB a.surface b.surface} {X₁ : BordismB a₁.surface b₁.surface} (hX : HEq X X₁)
    (G₁ : CobordismGraph (S := a₁) (S' := b₁) X₁) :
    ∃ G : CobordismGraph (S := a) (S' := b) X, HEq G.figure G₁.figure ∧ ∀ n : ℤ,
      map (A := a) (B := b) ⟨X, G, n⟩ =
        eqToHom (congrArg obj ha) ≫ map (A := a₁) (B := b₁) ⟨X₁, G₁, n⟩ ≫
          eqToHom (congrArg obj hb.symm) := by
  subst ha hb
  obtain rfl := eq_of_heq hX
  exact ⟨G₁, HEq.rfl, fun n => by simp⟩

/-- **A picture for renumbered circles** has the same figure and, up to the equalities of the
marked surfaces, the same map. -/
theorem exists_isPicture_renumber {D : k} (Z : RTTheory k θ D) (σ : Fin P.count ≃ Fin P₁.count)
    (τ : Fin P'.count ≃ Fin P₁'.count)
    (hσ : ∀ i, P₁.annulus (σ i) = P.annulus i ∧ P₁.algebra (σ i) = P.algebra i)
    (hτ : ∀ i, P₁'.annulus (τ i) = P'.annulus i ∧ P₁'.algebra (τ i) = P'.algebra i)
    (hi : P.marked true = P₁.marked true) (ho : P'.marked false = P₁'.marked false)
    (M : WallModel k P₁ P₁' W)
    {G₁ : CobordismGraph (S := P₁.marked true) (S' := P₁'.marked false) W}
    (hG : M.IsPicture G₁) :
    ∃ G : CobordismGraph (S := P.marked true) (S' := P'.marked false) W,
      (modelRenumber σ τ hσ hτ M).IsPicture G ∧ ∀ n : ℤ,
        Z.map (S := P.marked true) (T := P'.marked false) ⟨W, G, n⟩ =
          eqToHom (congrArg Z.obj hi) ≫
            Z.map (S := P₁.marked true) (T := P₁'.marked false) ⟨W, G₁, n⟩ ≫
              eqToHom (congrArg Z.obj ho.symm) := by
  obtain ⟨D', N, hN, hfig⟩ := hG
  obtain ⟨G, hfigG, hmap⟩ :=
    exists_graph_eqToHom Z.map (X := W) (X₁ := W) hi ho HEq.rfl G₁
  exact ⟨G, ⟨D', N, hN, (eq_of_heq hfigG).trans hfig⟩, hmap⟩

end Renumber

end FieldTheoryResults.RTDefect

end
