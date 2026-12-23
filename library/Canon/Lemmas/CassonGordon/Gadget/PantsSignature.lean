/-
The signature of the gadget of the pants centre.
-/
import Canon.Lemmas.CassonGordon.Gadget.OnePeriodCover
import Canon.Lemmas.CassonGordon.Gadget.PantsArmChart
import Canon.Lemmas.CassonGordon.Gadget.PantsCohomology
import Canon.Lemmas.CassonGordon.Gadget.PantsDegree.NegativeClass
import Canon.Lemmas.CassonGordon.Gadget.PantsPeriods

/-!
# The signature of the pants gadget

The pants centre has no rational cohomology in degree two and, when the monodromy round one end is
prime to the order, at most one class at its three ends, fixed by the roots of unity.  So the group
fixes the classes in a gadget over it, and if the sum of the slopes of its arms is negative their
form has signature `-1`.

## Main results

* `CassonGordon.PantsCentre.hasOneClassAtArms_centre`.
* `CassonGordon.PantsCentre.cohomologyRep_eq_self`.
* `CassonGordon.PantsCentre.signatureOn_classesIn_eq_neg_one`.
-/

open Set Function Topology AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon.PantsCentre

variable {n : ℕ} [NeZero n] {a b : ℤ} {A : ∀ i, PantsArm n a b (endOf i)}

/-- The translates of the arms are the parts round the three ends. -/
theorem armsSet_centre : (centre A).armsSet = ends := by
  have hsurj : Surjective endOf := fun e => by
    cases e
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [Centre.armsSet, ends, ← hsurj.iUnion_comp (fun e => near (n := n) (a := a) (b := b) e)]
  exact iUnion_congr fun i => (A i).iUnion_smul_map_region

/-- **The classes at the arms are at most one line**, which is fixed. -/
theorem hasOneClassAtArms_centre {e' : PantsEnd} (he : IsUnit (e'.order a b : ZMod n)) :
    (centre A).HasOneClassAtArms := by
  show ∃ Θ ∈ cocyclesOn (centre A).armsSet 1, _
  rw [armsSet_centre]
  exact exists_extension he

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction (rootsOfUnity n ℂ) W] (Γ : Gadget (centre A) W)
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

include Γ in
/-- **The group fixes the classes in a pants gadget.** -/
theorem cohomologyRep_eq_self {e' : PantsEnd} (he : IsUnit (e'.order a b : ZMod n))
    {O : singularChain X 4 → X → Prop} [MulAction (rootsOfUnity n ℂ) X]
    [ContinuousConstSMul (rootsOfUnity n ℂ) X] (hO : IsOrientation O)
    (hgO : ∀ g : rootsOfUnity n ℂ,
      MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    {j : C(W, X)} (hj : IsOpenEmbedding j)
    (hjg : ∀ (g : rootsOfUnity n ℂ) w, j (g • w) = g • j w) (g : rootsOfUnity n ℂ)
    {x : singularCohomologyB ℚ X ℚ 2} (hx : x ∈ classesIn (range j) 2) :
    cohomologyRep (rootsOfUnity n ℂ) X 2 g x = x :=
  Γ.cohomologyRep_eq_self_of_oneClass j hO hgO hj hjg
    exists_coboundary_two (hasOneClassAtArms_centre he) g hx

include Γ in
/-- **The signature of a pants gadget** with negative sum of the slopes is `-1`. -/
theorem signatureOn_classesIn_eq_neg_one [T2Space W] {e' : PantsEnd}
    (he : IsUnit (e'.order a b : ZMod n))
    (hneg : ∑ i, ((A i).weight : ℚ) / (A i).order < 0)
    {O : singularChain X 4 → X → Prop} (hX : IsOrientation O)
    {j : C(W, X)} (hj : IsOpenEmbedding j)
    (hjO : MapsOrientation j (fun z x => IsLocalCycleAt Γ.orientation z x) O) :
    (Oriented.selfPairing hX (k := 2) rfl).signatureOn (classesIn (range j) 2) = -1 := by
  obtain ⟨x, hx, hx0⟩ :=
    PantsDegree.exists_mem_classesIn_selfPairing_neg Γ hneg hX hj hjO
  rw [Γ.signatureOn_classesIn_of_oneClass j hX hj exists_coboundary_two
    (hasOneClassAtArms_centre he) hx hx0.ne, sign_neg hx0]
  rfl

end CassonGordon.PantsCentre
