/-
The colours with a meridian that is not contracted are killed by the step that cuts it.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabZero
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.KillingStep

/-!
# The kill at a meridian

Let a step be read in the bimodule functors of vector spaces as a transformation of a slab
whiskered by the two outer parts, and let the vector of each colour with a holonomy other than
one round a meridian be, in the same reading, the pasting of a cell of the slab between two ends
with no cell from the first to the second cut by the step.  Then the step takes the vector of every
colour that does not contract the meridian to zero: the kill asked of the first step of the tower
of that meridian.

## Main results

* `FusionFieldTheory.comp_map_eq_zero_of_meridian`: **the colours killed at a meridian.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat FiniteGauge FiniteGauge.PrincipalBundleB
  Manifold3
open Surface.StandardModel (carrier radius)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

open TensorCat.FinTensorCat (vect)

variable {G : Type} [Group G] {B : Type} [TopologicalSpace B] (E : PrincipalBundleB G B)
  [Nonempty E.TotalSpace]
  (hE : ∀ (m : ℕ) (w : E.TotalSpace), Subsingleton (HomotopyGroup.Pi m E.TotalSpace w))
  {k : Type} [Field k] {D : Type*} [Category D]
  (V : D ⥤ (regular (vect k) ⟶ regular (vect k)))

include hE in
/-- **The colours killed at a meridian.** If a step is a whiskered transformation of a slab in
whose reading the colours with a holonomy other than one round a meridian are pastings of cells
between ends with no cell from the first to the cut second, then the step takes the colours that
do not contract the meridian to zero. -/
theorem comp_map_eq_zero_of_meridian {g : ℕ} {i₀ : Fin g} {r : ℝ} (hr : |r| ≤ radius g)
    {S : Type} [TopologicalSpace S] (σ : C(S, carrier g)) {x₀ x₁ : D} (step : x₀ ⟶ x₁)
    (vec : BundleClass G S → (𝟙 (regular (vect k)) ⟶ V.obj x₀))
    (hslab : ∃ (Q₂ : FinBimodCat k (vect k) (vect k)) (p : regular (vect k) ⟶ Q₂)
      (d d' : Q₂ ⟶ Q₂) (q : Q₂ ⟶ regular (vect k)) (η : d ⟶ d')
      (u : V.obj x₀ ≅ p ≫ d ≫ q) (u' : V.obj x₁ ≅ p ≫ d' ≫ q),
      V.map step ≫ u'.hom = u.hom ≫ p ◁ η ▷ q ∧
      ∀ f : C(carrier g, B), (∀ e, E.holonomy e (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((Handles.meridian i₀ hr).map f.continuous))) ≠ 1) →
        ∃ (b₁ b₂ : Q₂ ⟶ regular (vect k))
          (gp : 𝟙 (regular (vect k)) ⟶ p ≫ b₁) (gq : b₂ ⟶ q) (γ : b₁ ⟶ d ≫ b₂),
          (∀ ψ : b₁ ⟶ d' ≫ b₂, ψ = 0) ∧
          vec (classPullback σ (classPullback f ⟦E⟧)) ≫ u.hom = Handles.slabVector gp gq γ)
    (f : C(carrier g, B))
    (hf : ¬((Handles.meridian i₀ hr).map f.continuous).Homotopic (Path.refl _)) :
    vec (classPullback σ (classPullback f ⟦E⟧)) ≫ V.map step = 0 := by
  obtain ⟨Q₂, p, d, d', q, η, u, u', hu, hread⟩ := hslab
  obtain ⟨b₁, b₂, gp, gq, γ, hcut, hv⟩ :=
    hread f fun e => Handles.holonomy_ne_one_of_not_homotopic E hE e hf
  exact Handles.Tower.comp_step_eq_zero_of_cut hcut η u u' (V.map step) hu hv

end FusionFieldTheory
