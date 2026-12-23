/-
The weighted defect of a space induced from a gadget with a pants centre.
-/
import Canon.Lemmas.CassonGordon.Gadget.InducedDefect
import Canon.Lemmas.CassonGordon.Gadget.PantsSignature

/-!
# The defect of an induced pants gadget

If one monodromy of the pants centre is prime to the order and the sum of the slopes is negative,
the group fixes the classes of a gadget over it and their signature is `-1`.  So the weighted
defect of a space induced from the gadget is `-4`.

## Main results

* `CassonGordon.PantsCentre.weightDefect_induced_eq_neg_four`.
-/

open Set Function Topology Manifold AlgebraicTopology MonoidAlgebra LinearMap.BilinForm Pointwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon.PantsCentre

variable {n : ℕ} [NeZero n] {a b : ℤ} {A : ∀ i, PantsArm n a b (endOf i)}
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction (rootsOfUnity n ℂ) W]
  {G : Type} [CommGroup G] [Fintype G] {M : Type} [TopologicalSpace M] [MulAction G M]

/-- **The defect of an induced pants gadget is `-4`.**  See the module docstring. -/
theorem weightDefect_induced_eq_neg_four (Γ : Gadget (centre A) W) {e' : PantsEnd}
    (he : IsUnit (e'.order a b : ZMod n))
    (hslope : ∑ i, ((A i).weight : ℚ) / (A i).order < 0)
    (ι : rootsOfUnity n ℂ →* G) {c : C(W, M)} (hc : IsOpenEmbedding c)
    (hcι : ∀ (h : rootsOfUnity n ℂ) (w : W), c (h • w) = ι h • c w)
    (hdisj : ∀ g ∉ ι.range, Disjoint (range c) (g • range c))
    (hcov : ∀ m : M, ∃ (g : G) (w : W), g • c w = m)
    {OM : singularChain M 4 → M → Prop}
    (hcO : MapsOrientation c (fun z x => IsLocalCycleAt Γ.orientation z x) OM)
    {χ : G →* Circle} (hχ : Injective χ) {i : ℕ} (hi : i < Fintype.card G)
    (hH : ∃ h, (χ (ι h) : ℂ) ^ i ≠ 1)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {O : singularChain X 4 → X → Prop} (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    {j : C(M, X)} (hj : IsOpenEmbedding j) (hjg : ∀ (g : G) (m : M), j (g • m) = g • j m)
    (hjO : MapsOrientation j OM O)
    {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w)
    (hneg : ∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0)
    (hpos : ∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) :
    weightDefect (Oriented.selfPairing hO (k := 2) rfl) (cohomologyRep G X 2) w
      (classesIn (range j) 2) = 4 * -1 := by
  classical
  let : MulAction (rootsOfUnity n ℂ) X := MulAction.compHom X ι
  have : ContinuousConstSMul (rootsOfUnity n ℂ) X := ⟨fun h => continuous_const_smul (ι h)⟩
  have hgH : ∀ h : rootsOfUnity n ℂ,
      MapsOrientation ((Homeomorph.smul h : X ≃ₜ X) : C(X, X)) O O := fun h => hg (ι h)
  have hjW : ∀ (h : rootsOfUnity n ℂ) (v : W), (j.comp c) (h • v) = h • (j.comp c) v :=
    fun h v => (congrArg j (hcι h v)).trans (hjg _ _)
  have hjcO : MapsOrientation (j.comp c) (fun z x => IsLocalCycleAt Γ.orientation z x) O :=
    fun z x hz => by
      rw [singularChainPush_comp]
      exact hjO _ _ (hcO z x hz)
  rw [weightDefect_induced ι hc hcι hdisj hcov hχ hi hH hO hg hj hjg (fun h x hx => ?_) hw hneg
      hpos, signatureOn_classesIn_eq_neg_one Γ he hslope hO (hj.comp hc) hjcO]
  have e : ((Homeomorph.smul h⁻¹ : X ≃ₜ X) : C(X, X)) = (Homeomorph.smul (ι h)⁻¹ : X ≃ₜ X) :=
    ContinuousMap.ext fun y => congrArg (· • y) (map_inv ι h)
  show singularCohomologyB.map ℚ ℚ 2 ((Homeomorph.smul (ι h)⁻¹ : X ≃ₜ X) : C(X, X)) x = x
  rw [← e]
  exact cohomologyRep_eq_self Γ he hO hgH (hj.comp hc) hjW h hx

end CassonGordon.PantsCentre

end
