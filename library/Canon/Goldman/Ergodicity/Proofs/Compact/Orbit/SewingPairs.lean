/-
The pairs at which the sewing twist between two neighbouring handles is evaluated.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.CriticalCommutator

/-!
# Pairs for the sewing twist

Over a value off the exceptional values of a maximal torus there is a pair `(a, b)` with `b`
regular in the torus.  Inverting the value gives, through `(a, w) ↦ (a⁻¹, a w a⁻¹)`, a pair
`(c, e)` over every value whose inverse is off them, with `c e c⁻¹` regular in the torus.  Both
pairs fix only central vectors in common.

## Main results

* `Goldman.CompactErgodicity.Orbit.commutatorLift_inv_conj`: the lifts of inverse commutators.
* `Goldman.CompactErgodicity.Orbit.exists_pair_regular_left`: the pair `(a, b)`.
* `Goldman.CompactErgodicity.Orbit.exists_pair_regular_right`: the pair `(c, e)`.
-/

open Function Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

/-- A lift of the commutator map carries `(a⁻¹, a w a⁻¹)` to the inverse of the lift of `(a, w)`
times a fixed central element. -/
theorem commutatorLift_inv_conj {G P : Type*} [Group G] [TopologicalSpace G] [ConnectedSpace G]
    [IsTopologicalGroup G] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [ConnectedSpace P]
    {j : P →* G} [DiscreteTopology j.ker] {c : G → G → P}
    (hc : Continuous fun x : G × G => c x.1 x.2) (hjc : ∀ a b, j (c a b) = ⁅a, b⁆) (a w : G) :
    c a⁻¹ (a * w * a⁻¹) = c 1 1 * c 1 1 * (c a w)⁻¹ ∧ c 1 1 * c 1 1 ∈ Subgroup.center P := by
  let f : G × G → j.ker := fun x =>
    ⟨c x.1⁻¹ (x.1 * x.2 * x.1⁻¹) * c x.1 x.2, by
      rw [MonoidHom.mem_ker, map_mul, hjc, hjc, commutatorElement_def, commutatorElement_def]
      group⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have h2 : Continuous fun x : G × G => c x.1⁻¹ (x.1 * x.2 * x.1⁻¹) :=
      hc.comp (f := fun x : G × G => (x.1⁻¹, x.1 * x.2 * x.1⁻¹)) (by fun_prop)
    exact h2.mul hc
  have hfc := congrArg Subtype.val
    (PreconnectedSpace.constant (α := G × G) inferInstance hf (x := (a, w)) (y := (1, 1)))
  simp only [f, inv_one, mul_one] at hfc
  refine ⟨by rw [← hfc, mul_inv_cancel_right], Subgroup.mem_center_iff.2 fun x => ?_⟩
  let g : P → j.ker := fun y => ⟨y * (f (1, 1) : P) * y⁻¹,
    (MonoidHom.normal_ker j).conj_mem _ (f (1, 1)).2 y⟩
  have hg : Continuous g :=
    Continuous.subtype_mk ((continuous_id.mul continuous_const).mul continuous_inv) _
  have h := congrArg Subtype.val
    (PreconnectedSpace.constant (α := P) inferInstance hg (x := x) (y := 1))
  simp only [g, f, inv_one, mul_one, one_mul] at h
  calc x * (c 1 1 * c 1 1) = x * (c 1 1 * c 1 1) * x⁻¹ * x := by group
    _ = c 1 1 * c 1 1 * x := by rw [h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] [ConnectedSpace G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}
  (hφ : Continuous φ) (hinj : Injective φ) {ex : E → G}
  (hex : ∀ v, φ (ex v) = NormedSpace.exp (repDeriv φ v))
  (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex) (hex0 : ex 0 = 1)
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)
  {P : Type*} [Group P] [TopologicalSpace P] [T2Space P] [SimplyConnectedSpace P]
  {p : P →* G ⧸ Subgroup.center G} (hp : IsCoveringMap p) {j : P →* G} (hj : Continuous j)
  (hjp : ∀ z, ((j z : G) : G ⧸ Subgroup.center G) = p z) {c : G → G → P}
  (hc : Continuous fun x : G × G => c x.1 x.2) (hjc : ∀ a b, j (c a b) = ⁅a, b⁆)

include hφ hinj hex hexs hex0 hB hsym hpos habel hmax hp hj hjp hc hjc in
/-- **The left pair**: over a value off the exceptional values, `b` fixes exactly `t`, and only
central vectors are fixed by both letters. -/
theorem exists_pair_regular_left {m : P} (hm : j m ∉ exceptionalValues t ex) :
    ∃ a b : G, c a b = m ∧ (∀ y, chartAd 𝓘(ℝ, E) b y = y ↔ y ∈ t) ∧
      ∀ y, chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y →
        y ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
  obtain ⟨a, x, -, hcm, hreg, ha⟩ := exists_regular_pair hφ hinj hex hexs hex0 Bc hB hsym hpos
    habel hmax hp hj hjp hc hjc hm
  exact ⟨a, ex x, hcm, hreg, fun y hya hyb => ha y ((hreg y).1 hyb) hya⟩

include hφ hinj hex hexs hex0 hB hsym hpos habel hmax hp hj hjp hc hjc in
/-- **The right pair**: over a value whose inverse is off the exceptional values shifted by the
central element of `commutatorLift_inv_conj`, `a b a⁻¹` fixes exactly `t`, and only central
vectors are fixed by both letters. -/
theorem exists_pair_regular_right [IsTopologicalGroup P] [DiscreteTopology j.ker] {m : P}
    (hm : j (m⁻¹ * (c 1 1 * c 1 1)) ∉ exceptionalValues t ex) :
    ∃ a b : G, c a b = m ∧ (∀ y, chartAd 𝓘(ℝ, E) (a * b * a⁻¹) y = y ↔ y ∈ t) ∧
      ∀ y, chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y →
        y ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨a, w, hcm, hreg, hfix⟩ := exists_pair_regular_left hφ hinj hex hexs hex0 Bc hB hsym hpos
    habel hmax hp hj hjp hc hjc hm
  obtain ⟨hconj, hcen⟩ := commutatorLift_inv_conj hc hjc a w
  have hAd : ∀ (g h : G) y, chartAd 𝓘(ℝ, E) (g * h) y =
      chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) h y) := fun g h y => by rw [chartAd_mul]; rfl
  refine ⟨a⁻¹, a * w * a⁻¹, ?_, ?_, fun y hya hyb => ?_⟩
  · rw [hconj, hcm, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  · rw [show a⁻¹ * (a * w * a⁻¹) * a⁻¹⁻¹ = w by group]
    exact hreg
  · have ha : chartAd 𝓘(ℝ, E) a y = y := by
      conv_lhs => rw [← hya, chartAd_apply_inv]
    rw [hAd, hAd, hya] at hyb
    exact hfix y ha ((chartAd_apply_inv 𝓘(ℝ, E) a⁻¹ _).symm.trans (by rw [inv_inv, hyb, hya]))

end Goldman.CompactErgodicity.Orbit
