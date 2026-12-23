/-
The weighted defect of a space induced from a piece with fixed classes.
-/
import Canon.Lemmas.CassonGordon.Gadget.Equation

/-!
# The defect of an induced piece

A piece with an action of `H` is copied openly and equivariantly along `ι : H →* G` into a space
covered by the translates of the copy, which are disjoint off the image of `ι`.  Wherever the
space lies openly in a closed manifold in which `H` fixes the classes of the piece, its weighted
defect is four times their signature.

## Main results

* `CassonGordon.weightDefect_induced`.
-/

open Set Function Topology AlgebraicTopology MonoidAlgebra LinearMap.BilinForm Pointwise

noncomputable section

namespace CassonGordon

/-- **The defect of an induced piece.**  See the module docstring. -/
theorem weightDefect_induced {G H : Type} [CommGroup G] [Fintype G] [CommGroup H]
    {W A : Type} [TopologicalSpace W] [MulAction H W] [TopologicalSpace A] [MulAction G A]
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
    (hfix : ∀ h : H, ∀ x ∈ classesIn (range (j.comp c)) 2,
      cohomologyRep G X 2 (ι h) x = x)
    {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w)
    (hneg : ∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0)
    (hpos : ∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) :
    weightDefect (Oriented.selfPairing hO (k := 2) rfl) (cohomologyRep G X 2) w
        (classesIn (range j) 2) =
      4 * (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (range (j.comp c)) 2) := by
  classical
  have hsm : ∀ (g : G) (S : Set A), g • (j '' S) = j '' (g • S) := fun g S => by
    rw [← image_smul, ← image_smul, image_image, image_image]
    exact image_congr fun a _ => (hjg g a).symm
  have hkeep : ∀ g ∈ ι.range, g • range c = range c := by
    rintro _ ⟨h, rfl⟩
    rw [← image_smul, ← range_comp,
      show (fun a => ι h • a) ∘ c = c ∘ (h • ·) from funext fun v => (hcι h v).symm]
    exact (MulAction.surjective h).range_comp c
  have hU : range (j.comp c) = j '' range c := range_comp j c
  have hunion : range j = ⋃ g : G, g • range (j.comp c) := by
    simp only [hU, hsm, ← image_iUnion, ← image_univ (f := j)]
    refine congrArg (j '' ·) (eq_univ_of_forall fun a => ?_).symm
    obtain ⟨g, v, rfl⟩ := hcov a
    exact mem_iUnion.2 ⟨g, smul_mem_smul_set (mem_range_self v)⟩
  rw [hunion]
  refine weightDefect_translates hO hg hχ hi ι.range
    (let ⟨h, hh⟩ := hH; ⟨ι h, ⟨h, rfl⟩, hh⟩) hw hneg hpos (hj.comp hc).isOpen_range
    (fun g hgr => by rw [hU, hsm, hkeep g hgr]) (fun g hgr => by
      rw [hU, hsm]
      exact disjoint_image_of_injective hj.injective (hdisj g hgr)) ?_
  rintro _ ⟨h, rfl⟩ x hx
  exact hfix h x hx

end CassonGordon

end
