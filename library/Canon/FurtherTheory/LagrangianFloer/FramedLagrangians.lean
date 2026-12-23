/-
The framed Lagrangians of a Heegaard splitting.
-/
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking
import Canon.FurtherTheory.LagrangianFloer.LagrangianPair
import Canon.FurtherTheory.LagrangianFloer.TorusSum
import Canon.FurtherTheory.LagrangianFloer.TwistedCharacterVariety
import Canon.FundamentalGroup.FreeLoop
import Canon.Manifold3.Heegaard

/-!
# The framed Lagrangians of a Heegaard splitting

Let `Y = U₀ ∪ U₁` be a Heegaard splitting with surface `Σ` and a base point `z` on `Σ`.  The
connected sum of `Y` and `T² × [0, 1]` at `z` is the union of two compression bodies `U₀#` and
`U₁#`, which meet in the surface `Σ# = Σ # T²`.  The representations of the group of `Σ#` without a
point `w` of `T²` in `SL₂(ℂ)` which take a loop around `w` to `-1` form, up to conjugation, a
complex symplectic manifold.  Those which extend over `U₀#` or `U₁#` without the line over `w` form
two complex Lagrangians, the framed Lagrangians of the splitting.

## Main definitions

* `FurtherTheory.LagrangianFloer.FramedLagrangians h`: the two Lagrangians of a splitting, with spin
  structures.
-/

open Set Topology FarTopology.SkeinFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}

/-- The framed Lagrangians of a Heegaard splitting `Y = U₀ ∪ U₁` of genus `g` with surface `Σ`: two
complex Lagrangians with spin structures in the twisted character variety of `Σ# = Σ # T²`, where
the torus is joined to `Σ` at a base point `z`.  They consist of the classes of the representations
of `π₁(Σ# ∖ {w})` that factor through `π₁(U₀# ∖ ℓ₀)` and `π₁(U₁# ∖ ℓ₁)`.  Here `U₀#` and `U₁#` are
the compression bodies in the connected sum of `Y` and `T² × [0, 1]`, and `ℓ₀` and `ℓ₁` are the
lines in them over a point `w` of `T²`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.16
See more: abouzaid-manolescu-sheaf-theoretic-model p.17
See more: abouzaid-manolescu-sheaf-theoretic-model p.31
Convention: `Y` is oriented by the coordinates of the ball around `z`, and `Σ` as the boundary of `U₀`; a product in a fundamental group runs along its second factor first, so that `∏ [aᵢ, bᵢ]` is the clockwise loop around `w`. -/
structure FramedLagrangians (_h : Manifold3.IsHeegaardSplitting g U₀ U₁) extends
    LagrangianPair (g * 3) where
  /-- A ball around the base point `z` of the surface `Σ`. -/
  ball : ℂ × ℝ → Y
  /-- The ball is open in `Y`. -/
  isOpenEmbedding_ball : IsOpenEmbedding ball
  /-- The surface splits it into a half ball of `U₀` and a half ball of `U₁`. -/
  ball_mem_iff : ∀ x, (ball x ∈ U₀ ↔ x.2 ≤ 0) ∧ (ball x ∈ U₁ ↔ 0 ≤ x.2)
  /-- The base point of the fundamental groups, on `Σ ∖ {z}`. -/
  basePoint : ↥((U₀ ∩ U₁) \ {ball 0})
  /-- Standard generators of `π₁(Σ)`. -/
  generators : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
    FundamentalGroup ↥(U₀ ∩ U₁) ⟨basePoint, basePoint.2.1⟩
  /-- Standard generators of `π₁(Σ# ∖ {w})`, two more. -/
  sumGenerators : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* FundamentalGroup
    (TorusSum.part ball (U₀ ∩ U₁) {1 / 2}) (TorusSum.inclusion ball _ _ basePoint)
  /-- The generators of `π₁(Σ)` and the first of `π₁(Σ# ∖ {w})` are given by loops in `Σ ∖ {z}`. -/
  sumGenerators_castSucc : ∀ s : Fin g ⊕ Fin g, ∃ c : FundamentalGroup _ basePoint,
    inclusionMap sdiff_subset basePoint c = generators (.of s) ∧
    FundamentalGroup.map (TorusSum.inclusion ball _ _) basePoint c =
      sumGenerators (.of (s.map Fin.castSucc Fin.castSucc))
  /-- The product of the commutators of the generators of `π₁(Σ# ∖ {w})` is the loop around `w`. -/
  sumGenerators_relator : FundamentalGroup.RepresentsLoop
    (sumGenerators (Surface.surfaceRelator (g + 1))) (TorusSum.meridian ball (U₀ ∩ U₁))
  /-- The class of a twisted representation of `π₁(Σ# ∖ {w})`. -/
  classOf : TwistedRep sumGenerators → ambient
  /-- The manifold is the twisted character variety of `Σ#`. -/
  isTwistedCharacterVariety : IsTwistedCharacterVariety form classOf
  /-- The first Lagrangian consists of the classes that factor through `π₁(U₀# ∖ ℓ₀)`. -/
  mem_fst_iff : ∀ ρ, classOf ρ ∈ fst.carrier ↔
    ∃ σ : FundamentalGroup (TorusSum.part ball U₀ (Iic (1 / 2))) _ →* SL(2, ℂ), ρ.1 = σ.comp
      (inclusionMap (TorusSum.part_mono ball inter_subset_left
        (singleton_subset_iff.2 self_mem_Iic)) _)
  /-- The second Lagrangian consists of the classes that factor through `π₁(U₁# ∖ ℓ₁)`. -/
  mem_snd_iff : ∀ ρ, classOf ρ ∈ snd.carrier ↔
    ∃ σ : FundamentalGroup (TorusSum.part ball U₁ (Ici (1 / 2))) _ →* SL(2, ℂ), ρ.1 = σ.comp
      (inclusionMap (TorusSum.part_mono ball inter_subset_right
        (singleton_subset_iff.2 self_mem_Ici)) _)

end FurtherTheory.LagrangianFloer

end
