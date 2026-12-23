/-
The linearised equation of a regular curve of index one.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.WeakJets
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareFredholm
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak

/-!
# The linear equation of a regular curve

The linearised equation of a regular holomorphic curve of index one has a solution space of
dimension one.  It has exactly one solution once the integral of its product with a function that is
not orthogonal to this space is given.

## Main result

* `EmbeddedContact.isRegularTerm_of_hasSurfaceIndex`: the equation is regular.
-/

universe u

open Complex FarFloer.Taubes Filter MeasureTheory FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- The kernel of a linear map of index one that is onto is a line. -/
theorem exists_eq_smul_of_index_eq_one {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] {f : A →ₗ[ℝ] B} (hf : f.index = 1) (hs : Function.Surjective f) {a b : A}
    (ha : f a = 0) (ha0 : a ≠ 0) (hb : f b = 0) : ∃ r : ℝ, b = r • a := by
  have h1 : Module.finrank ℝ f.ker = 1 := by
    have := Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hs)
    have h2 : Module.finrank ℝ (B ⧸ f.range) = 0 := Module.finrank_zero_of_subsingleton
    rw [LinearMap.index, h2, Nat.cast_zero, sub_zero] at hf
    exact_mod_cast hf
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨a, ha⟩ : f.ker)
    fun h => ha0 (congrArg Subtype.val h)).1 h1 ⟨b, hb⟩
  exact ⟨r, (congrArg Subtype.val hr).symm⟩

variable {M : Type u} {v : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  (hY : IsSurfaceField v σ l Y)

/-- **The linear equation of a regular curve** of index one. -/
theorem isRegularTerm_of_hasSurfaceIndex {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hT : IsSurfacePotential v σ l T A) (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
    (hI : HasSurfaceIndex v σ Y T 1)
    (hs : ∀ g ∈ surfaceFields v σ, ∃ f ∈ surfaceFields v σ, surfaceOperator v Y T f = g)
    {t : v.Domain → ℂ} (ht : t ∈ surfaceFields v σ) (ht0 : surfaceOperator v Y T t = 0)
    {θ : v.Domain → ℂ} (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)
    (hθt : ∫ z : surface v, (θ z * t z).re ∂(surfaceMetric hY).volume ≠ 0) :
    IsRegularTerm hY θ fun z => -(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)) := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  set S := surfaceMap hY (hT.memLp hY)
  have h1 : Function.Surjective S := hT.surjective_surfaceMap hY hA hs
  obtain ⟨L, hL⟩ := exists_weakPairing hY hθ hθs
  obtain ⟨K₁, hK₁⟩ := hT.exists_isJet hY hA ht fun p hp => ⟨1, one_pos, by
    rw [ht0]
    exact Asymptotics.isBigO_zero _ _⟩
  have hS₁ : S K₁ = 0 := Lp.ext <| (surfaceMap_ae_eq hY (hT.memLp hY) hK₁).trans <| by
    rw [ht0]
    exact (Lp.coeFn_zero ..).symm
  have hL₁ : L K₁ ≠ 0 := by
    rw [hL]
    refine (integral_congr_ae ?_).trans_ne hθt
    filter_upwards [hK₁.fst_ae_eq] with z hz
    exact congrArg (fun w => (θ z * w).re) hz
  have hline (f : v.Domain → ℂ) (hf : f ∈ surfaceFields v σ) (hf0 : surfaceOperator v Y T f = 0) :
      ∃ r : ℝ, f = r • t := by
    obtain ⟨hD, -, -, hL⟩ := hasSurfaceIndex_iff.1 hI
    have h2 {u : v.Domain → ℂ} (hu : surfaceOperator v Y T u = 0) :
        surfaceOperator v Y T u ∈ surfaceSpace v σ :=
      (congrArg (· ∈ surfaceSpace v σ) hu).mpr (zero_mem _)
    obtain ⟨r, hr⟩ := exists_eq_smul_of_index_eq_one hL (fun g => by
      obtain ⟨u, hu, hug⟩ := hs g.1 g.2
      exact ⟨⟨⟨u, hu⟩, (congrArg (· ∈ surfaceSpace v σ) hug).mpr g.2⟩, Subtype.ext hug⟩)
      (a := ⟨⟨t, ht⟩, h2 ht0⟩) (b := ⟨⟨f, hf⟩, h2 hf0⟩) (Subtype.ext ht0)
      (fun h => hθt (by simp [show t = 0 from congrArg (fun u => u.1.1) h])) (Subtype.ext hf0)
    exact ⟨r, congrArg (fun u => u.1.1) hr⟩
  have hker {K : SobolevField hY} (hK : S K = 0) (hLK : L K = 0) : K = 0 := by
    obtain ⟨f, hf, hf0, hKf⟩ := hT.exists_mem_surfaceFields hY hA (g := 0)
      (zero_mem (surfaceSpace v σ)) (K := K) (by
        rw [show surfaceMap hY (hT.memLp hY) K = 0 from hK]
        exact Lp.coeFn_zero ..)
    obtain ⟨r, rfl⟩ := hline f hf hf0
    have h2 : K = r • K₁ := F.injective_jetValue <| Lp.ext <| hKf.trans <| by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul r (F.jetValue K₁), hK₁.fst_ae_eq] with z hz hz'
      rw [hz, Pi.smul_apply, Pi.smul_apply]
      exact congrArg (r • ·) hz'.symm
    rw [h2, map_smul, smul_eq_mul] at hLK
    rw [h2, (mul_eq_zero.1 hLK).resolve_right hL₁, zero_smul]
  have heq (K : SobolevField hY) (g : SquareField hY) : (∀ᵐ z ∂(surfaceMetric hY).volume,
      (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 =
        (-(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) (weakJet hY K z) + g z) ↔ S K = g := by
    refine ⟨fun h => Lp.ext ?_, fun h => ?_⟩
    · filter_upwards [h, surfaceMap_weakJet_ae (hT.memLp hY) K] with z h1 h2
      rw [h2, h1]
      exact neg_add_cancel_comm _ _
    · filter_upwards [surfaceMap_weakJet_ae (hT.memLp hY) K] with z h2
      rw [← h, h2]
      exact (neg_add_cancel_comm_assoc _ _).symm
  intro g c
  simp only [heq, ← hL]
  obtain ⟨K₀, hK₀⟩ := h1 g
  refine ⟨K₀ + ((c - L K₀) / L K₁) • K₁, ⟨?_, ?_⟩, fun K hK => ?_⟩
  · rw [map_add, map_smul, hS₁, smul_zero, add_zero, hK₀]
  · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hL₁, add_sub_cancel]
  · refine sub_eq_zero.1 (hker ?_ ?_)
    · rw [map_sub, map_add, map_smul, hS₁, smul_zero, add_zero, hK₀, hK.1, sub_self]
    · rw [map_sub, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hL₁, add_sub_cancel, hK.2,
        sub_self]

end EmbeddedContact
