/-
The weighted defect of a space induced from a gadget with a ball centre.
-/
import Canon.Lemmas.CassonGordon.Gadget.InducedDefect
import Canon.Lemmas.CassonGordon.StarFilling.BallSignature

/-!
# The defect of an induced ball gadget

A gadget over `H` with a ball centre is copied openly and equivariantly along `ι : H →* G` into
a space covered by the translates of the copy, which are disjoint off the image of `ι`.  Wherever
that space lies openly in a closed manifold its weighted defect is zero, since the group `H`
fixes the classes of the gadget and their signature is zero.

## Main results

* `CassonGordon.BallCoords.weightDefect_induced_eq_zero`.
-/

open Set Function Topology Manifold AlgebraicTopology MonoidAlgebra LinearMap.BilinForm Pointwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {H : Type} [CommGroup H] {L : Fin 3 → Leg H} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction H C]
  {K : Centre L C} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [MulAction H W]
  {G : Type} [CommGroup G] [Fintype G] {A : Type} [TopologicalSpace A] [MulAction G A]
  {σ₀ : ℝ} {m : Fin 3 → ℕ}

/-- **The defect of an induced ball gadget is zero.**  See the module docstring. -/
theorem BallCoords.weightDefect_induced_eq_zero (D : BallCoords K σ₀ m) (Γ : Gadget K W)
    (hσ : 0 < σ₀) (hσ1 : σ₀ < 1) (hm : ∀ i, 0 < m i) (hN : ∀ i, (L i).order ≠ 1)
    (hsurj : ∀ i, Surjective (L i).char)
    (hf : ratio L m 0 * ratio L m 1 + ratio L m 1 * ratio L m 2 + ratio L m 2 * ratio L m 0 < 0)
    (ι : H →* G) {c : C(W, A)} (hc : IsOpenEmbedding c)
    (hcι : ∀ (h : H) (w : W), c (h • w) = ι h • c w)
    (hdisj : ∀ g ∉ ι.range, Disjoint (range c) (g • range c))
    (hcov : ∀ a : A, ∃ (g : G) (w : W), g • c w = a)
    {χ : G →* Circle} (hχ : Injective χ) {i : ℕ} (hi : i < Fintype.card G)
    (hH : ∃ h : H, (χ (ι h) : ℂ) ^ i ≠ 1)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {O : singularChain X 4 → X → Prop} (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    {j : C(A, X)} (hj : IsOpenEmbedding j) (hjg : ∀ (g : G) (a : A), j (g • a) = g • j a)
    {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w)
    (hneg : ∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0)
    (hpos : ∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) :
    weightDefect (Oriented.selfPairing hO (k := 2) rfl) (cohomologyRep G X 2) w
      (classesIn (range j) 2) = 4 * 0 := by
  classical
  let : MulAction H X := MulAction.compHom X ι
  have : ContinuousConstSMul H X := ⟨fun h => continuous_const_smul (ι h)⟩
  have hgH : ∀ h : H, MapsOrientation ((Homeomorph.smul h : X ≃ₜ X) : C(X, X)) O O := fun h =>
    hg (ι h)
  have hjW : ∀ (h : H) (v : W), (j.comp c) (h • v) = h • (j.comp c) v := fun h v =>
    (congrArg j (hcι h v)).trans (hjg _ _)
  have hjc : IsOpenEmbedding (j.comp c) := hj.comp hc
  rw [weightDefect_induced ι hc hcι hdisj hcov hχ hi hH hO hg hj hjg (fun h x hx => ?_) hw hneg hpos,
    D.signatureOn_classesIn_eq_zero Γ (j.comp c) hO hσ hσ1 hjc hm hN hsurj hf]
  have e : ((Homeomorph.smul h⁻¹ : X ≃ₜ X) : C(X, X)) = (Homeomorph.smul (ι h)⁻¹ : X ≃ₜ X) :=
    ContinuousMap.ext fun y => congrArg (· • y) (map_inv ι h)
  show singularCohomologyB.map ℚ ℚ 2 ((Homeomorph.smul (ι h)⁻¹ : X ≃ₜ X) : C(X, X)) x = x
  rw [← e]
  exact D.cohomologyRep_eq_self Γ (j.comp c) hO hgH hjc hjW hm hN hsurj h hx

end CassonGordon

end
