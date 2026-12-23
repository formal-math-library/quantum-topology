/-
The state sum is functorial for gluing and absorbs cylinders.
-/
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.CGP.CylinderGluing
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGluing.Exponents
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Existence

/-!
# Gluing of state sums

When every dual graph computes one value, its map is read from the coloured system of the
tetrahedra and that map does not depend on the exponents with the dual weights, the values of
glued bordisms are composites.  So the values absorb cylinders.

## Main definitions

* `FieldTheoryResults.Orbifold.ReadsSystem Θ`: the maps of dual graphs are those of the systems.
* `FieldTheoryResults.Orbifold.IgnoresExponents D Z`: the maps of the systems ignore the exponents.

## Main results

* `FieldTheoryResults.Orbifold.value_comp`: values of glued bordisms are composites.
* `FieldTheoryResults.Orbifold.value_absorbs_cylinders`: cylinders are absorbed.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DGGPR DefectTQFT

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r}

/-- The map of every dual graph is, through the isomorphisms `Θ` of the surfaces, that of the
system of its triangulation with exponents of the dual weights. -/
def ReadsSystem
    (Θ : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface),
      Z.obj (halfDualSurface D S τ) ≅ Z.obj (D.dualSurface S τ)) : Prop :=
  ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W.toBordismB τ τ')
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
    D.IsDualGraph t G → ∃ n g, HasDualWeights t n ∧
      (orbifoldData D t n).IsGraphMap (S := halfDualSurface D S τ)
        (S' := halfDualSurface D S' τ') Z.map W.weight g ∧
      Z.map (graphCobordism W G) = (Θ S τ).inv ≫ g ≫ (Θ S' τ').hom

variable (D Z) in
/-- The map of the system of a triangulated bordism is the same for all exponents with the dual
weights. -/
def IgnoresExponents : Prop :=
  ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W.toBordismB τ τ')
    (n n' : t.toTriangulation.Simplex 3 → Fin 4 → Fin 4 → ℕ),
    HasDualWeights t n → HasDualWeights t n' → ∀ g,
      (orbifoldData D t n).IsGraphMap (S := halfDualSurface D S τ)
        (S' := halfDualSurface D S' τ') Z.map W.weight g →
      (orbifoldData D t n').IsGraphMap (S := halfDualSurface D S τ)
        (S' := halfDualSurface D S' τ') Z.map W.weight g

variable
  (hG : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB S.surface S'.surface)
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W τ τ'), t.IsFull →
    ∃ G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W,
      D.IsDualGraph t G)
  {Θ : ∀ (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface),
    Z.obj (halfDualSurface D S τ) ≅ Z.obj (D.dualSurface S τ)}
  (hΘ : ReadsSystem Θ) (hn : IgnoresExponents D Z)
  (V : StateValues D Z)
  (hV : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W.toBordismB τ τ')
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
    D.IsDualGraph t G → D.volumeFactor t • Z.map (graphCobordism W G) = V W τ τ')

include hG hΘ hn hV

/-- **The value of a glued bordism is the composite of the values of the pieces.** -/
theorem value_comp {S₁ S₂ S₃ : BordismB.ExtendedSurface} {W₁ : BordismB.ExtendedBordismB S₁ S₂}
    {W₂ : BordismB.ExtendedBordismB S₂ S₃} {W : BordismB.ExtendedBordismB S₁ S₃}
    {j₁ : W₁.toBordismB.carrier → W.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → W.toBordismB.carrier}
    (hg : BordismB.ExtendedBordismB.IsGluing W₁ W₂ W j₁ j₂)
    (τ₁ : OrderedTriangulation S₁.surface) (τ₂ : OrderedTriangulation S₂.surface)
    (τ₃ : OrderedTriangulation S₃.surface) :
    V W₁ τ₁ τ₂ ≫ V W₂ τ₂ τ₃ = V W τ₁ τ₃ := by
  obtain ⟨t₁, ht₁⟩ := exists_bordismTriangulation W₁.toBordismB τ₁ τ₂
  obtain ⟨t₂, ht₂⟩ := exists_bordismTriangulation W₂.toBordismB τ₂ τ₃
  obtain ⟨t, g₁, g₂, h⟩ := exists_isGluedTriangulation hg.1 ht₁ ht₂
  obtain ⟨G₁, hG₁⟩ := hG W₁.toBordismB τ₁ τ₂ t₁ ht₁
  obtain ⟨G₂, hG₂⟩ := hG W₂.toBordismB τ₂ τ₃ t₂ ht₂
  obtain ⟨G, hG₀⟩ := hG W.toBordismB τ₁ τ₃ t h.isFull
  obtain ⟨n₁, f₁, hn₁, hf₁, e₁⟩ := hΘ W₁ τ₁ τ₂ t₁ G₁ hG₁
  obtain ⟨n₂, f₂, hn₂, hf₂, e₂⟩ := hΘ W₂ τ₂ τ₃ t₂ G₂ hG₂
  obtain ⟨n, f, hn₀, hf, e⟩ := hΘ W τ₁ τ₃ t G hG₀
  obtain ⟨n', hl, hr, hn'⟩ := h.exists_hasDualWeights hn₁ hn₂
  have hcomp : f = f₁ ≫ f₂ :=
    h.graphMap_eq_comp hg hl hr hf₁ hf₂ (hn W τ₁ τ₃ t n n' hn₀ hn' f hf)
  rw [← hV W₁ τ₁ τ₂ t₁ G₁ hG₁, ← hV W₂ τ₂ τ₃ t₂ G₂ hG₂, ← hV W τ₁ τ₃ t G hG₀, e₁, e₂, e, hcomp,
    h.volumeFactor_eq D, Linear.smul_comp, Linear.comp_smul, smul_smul]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- **The values absorb cylinders on both sides.** -/
theorem value_absorbs_cylinders :
    (∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (τ σ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
      V (trivialCylinder S) τ σ ≫ V W σ τ' = V W τ τ') ∧
    ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (σ τ' : OrderedTriangulation S'.surface),
      V W τ σ ≫ V (trivialCylinder S') σ τ' = V W τ τ' := by
  refine ⟨fun {S S'} W τ σ τ' => ?_, fun {S S'} W τ σ τ' => ?_⟩
  · obtain ⟨j₁, j₂, hj⟩ := BordismB.exists_isGluing_cylinder_left W.toBordismB
      (BordismB.cylinder S.surface) (BordismB.cylinderDiffeomorph S.surface) (fun _ => rfl)
      fun _ => rfl
    obtain ⟨b, hb, hL⟩ := S.isLagrangian
    refine value_comp hG hΘ hn V hV (W₁ := trivialCylinder S) (W₂ := W) (W := W)
      (j₁ := j₁) (j₂ := j₂) ⟨hj, b, hb, ?_⟩ τ σ τ'
    have hpush : (BordismB.cylinder S.surface).pushLagrangian S.lagrangian = S.lagrangian := by
      have hcm : CGP.IsCylinderMap (BordismB.cylinder S.surface)
          (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
          (BordismB.cylinderDiffeomorph S.surface) :=
        CGP.isCylinderMap_cylinder S.surface
      rw [hcm.pushLagrangian_eq_iff S.lagrangian S.lagrangian]
      rw [show (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
          (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
            C(S.surface.carrier, S.surface.carrier)) = ContinuousMap.id S.surface.carrier from rfl,
        AlgebraicTopology.singularCohomologyB.map_id, Submodule.map_id]
    show W.weight = 0 + W.weight -
      b.maslovIndexB ((BordismB.cylinder S.surface).pushLagrangian S.lagrangian) _ _
    rw [hpush, LinearMap.BilinForm.maslovIndex_eq_zero_of_isotropic b hL.1, sub_zero, zero_add]
  · obtain ⟨s, hs⟩ := BordismB.exists_isCollarShift
    obtain ⟨β, hβ⟩ := BordismB.exists_isCylinderReparam
    have hj := BordismB.isGluing_collarTwist_cylinderToOutCollar W.toBordismB
      (BordismB.cylinder S'.surface) (BordismB.cylinderDiffeomorph S'.surface) hs hβ
      (fun _ => rfl) fun _ => rfl
    obtain ⟨b, hb, hL⟩ := S'.isLagrangian
    refine value_comp hG hΘ hn V hV (W₁ := W) (W₂ := trivialCylinder S') (W := W)
      ⟨hj, b, hb, ?_⟩ τ σ τ'
    have hpull : (BordismB.cylinder S'.surface).pullLagrangian S'.lagrangian = S'.lagrangian := by
      have hcm : CGP.IsCylinderMap (BordismB.cylinder S'.surface)
          (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞)
          (BordismB.cylinderDiffeomorph S'.surface) :=
        CGP.isCylinderMap_cylinder S'.surface
      rw [hcm.pullLagrangian_eq S'.lagrangian]
      rw [show (⟨Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞,
          (Diffeomorph.refl (𝓡 2) S'.surface.carrier ∞).continuous⟩ :
            C(S'.surface.carrier, S'.surface.carrier)) = ContinuousMap.id S'.surface.carrier
        from rfl, AlgebraicTopology.singularCohomologyB.map_id, Submodule.map_id]
    show W.weight = W.weight + 0 -
      b.maslovIndexB _ _ ((BordismB.cylinder S'.surface).pullLagrangian S'.lagrangian)
    rw [hpull, LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right b _ hL.1, sub_zero,
      add_zero]

end FieldTheoryResults.Orbifold

end
