/-
The dimensions of the coordinates of box charts.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.AnalyticFamily
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.HandleDifferential
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle

/-!
# The dimensions of box charts

A family with each cocycle exactly one velocity has the dimension of the space of cocycles, one
number at all representations with minimal infinitesimal centraliser.  If the motions of a group
of coordinates fix the commutator of a handle that fixes only central vectors and fill the kernel
of its linearised commutator, one for one, their number is that of this kernel.  So all box
charts have coordinates of the same dimensions.

## Main results

* `Goldman.CompactErgodicity.finrank_eq_finrank_ker_relatorDifferential`: the whole dimension.
* `Goldman.CompactErgodicity.finrank_eq_of_handle_kernel`: the dimension at one handle.
* `Goldman.CompactErgodicity.boxChart_dimensions`: the dimensions of a box chart; by
  `finrank_ker_relatorDifferential_eq` they are the same for all charts.
-/

open Filter Function Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)

/-- A family with each cocycle exactly one velocity has as many parameters as there are
cocycles. -/
theorem finrank_eq_finrank_ker_relatorDifferential {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {τ : X → (π →* G)} {z : X}
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun q => τ q γ) z)
    (hvel : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z a) (u b)) →
      ∃! w, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) z w = u γ) :
    finrank ℝ X = finrank ℝ (LinearMap.ker (relatorDifferential
      (adjointSurfaceRep (τ z) e (E := E)) (surfaceA g) (surfaceB g))) := by
  set ρ : Representation ℝ (SurfaceGroup g) E := adjointSurfaceRep (τ z) e (E := E)
  set d : X → SurfaceGroup g → E := fun w x =>
    rightLogDeriv 𝓘(ℝ, E) (fun q => τ q (e.symm x)) z w
  have hd : ∀ w x y, d w (x * y) = d w x + ρ x (d w y) := fun w x y => by
    simp only [d]
    rw [show (fun q => τ q (e.symm (x * y))) = fun q => τ q (e.symm x * e.symm y) by
      rw [map_mul]]
    exact DFunLike.congr_fun (rightLogDeriv_map_mul 𝓘(ℝ, E) hτ _ _) w
  let L : X →ₗ[ℝ] LinearMap.ker (relatorDifferential ρ (surfaceA g) (surfaceB g)) :=
    LinearMap.codRestrict _
      { toFun := fun w => (fun i => d w (surfaceA g i), fun i => d w (surfaceB g i))
        map_add' := fun v w => by
          simp only [d, map_add]
          rfl
        map_smul' := fun t w => by
          simp only [d, map_smul]
          rfl } fun w => LinearMap.mem_ker.2 <| by
      have h := relatorDifferential_apply_cocycle (a := surfaceA g) (b := surfaceB g) (hd w)
      rw [commutatorPrefix_surface] at h
      have h1 := hd w 1 1
      simp only [mul_one, map_one, Module.End.one_apply, left_eq_add] at h1
      exact h.symm.trans h1
  refine (LinearEquiv.ofBijective L ⟨(injective_iff_map_eq_zero L).2 fun w hw => ?_, ?_⟩).finrank_eq
  · have hzero : d w = fun _ => 0 := surfaceCocycle_ext (hd w) (fun x y => by simp) fun i =>
      ⟨congrFun (congrArg Prod.fst (congrArg Subtype.val hw)) i,
        congrFun (congrArg Prod.snd (congrArg Subtype.val hw)) i⟩
    refine (hvel (fun _ => 0) fun a b => by simp).unique (fun γ => ?_) fun γ => by simp
    simpa [d] using congrFun hzero (e γ)
  · rintro ⟨ξ, hξ⟩
    obtain ⟨u, hu, huξ⟩ := exists_surfaceCocycle ξ (LinearMap.mem_ker.1 hξ)
    obtain ⟨w, hw, -⟩ := hvel (fun γ => u (e γ)) fun a b => by simp [hu, ρ, adjointSurfaceRep]
    refine ⟨w, Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))⟩
    · show d w (surfaceA g i) = ξ.1 i
      simp [d, hw, (huξ i).1]
    · show d w (surfaceB g i) = ξ.2 i
      simp [d, hw, (huξ i).2]

variable [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ x, x ≠ 0 → 0 < Bc x x)

omit [T2Space G] [CompactSpace G] in
include hB hsym hpos in
/-- Coordinates whose motions fix the commutator of a pair and are one for one the kernel of its
linearised commutator are as many as the kernel at a pair that fixes only central vectors. -/
theorem finrank_eq_of_handle_kernel {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (inc : Y →ₗ[ℝ] X) {a b : X → G} {z : X}
    (ha : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ a z) (hb : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ b z)
    (hconst : ∀ w, ∀ᶠ t : ℝ in 𝓝 0, ⁅a (z + t • inc w), b (z + t • inc w)⁆ = ⁅a z, b z⁆)
    (hker : ∀ p : E × E, handleMap (chartAdRep 𝓘(ℝ, E)) (a z) (b z) p = 0 →
      ∃! w : Y, (rightLogDeriv 𝓘(ℝ, E) a z (inc w), rightLogDeriv 𝓘(ℝ, E) b z (inc w)) = p)
    (hfix : ∀ x, chartAd 𝓘(ℝ, E) (a z) x = x → chartAd 𝓘(ℝ, E) (b z) x = x →
      x ∈ centerSubmodule 𝓘(ℝ, E) G) :
    finrank ℝ Y = finrank ℝ (E × E) -
      finrank ℝ (Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G)) := by
  have hmem : ∀ w, handleMap (chartAdRep 𝓘(ℝ, E)) (a z) (b z)
      (rightLogDeriv 𝓘(ℝ, E) a z (inc w), rightLogDeriv 𝓘(ℝ, E) b z (inc w)) = 0 := fun w => by
    rw [← rightLogDeriv_commutator ha hb]
    have hl : DifferentiableAt ℝ (fun t : ℝ => z + t • inc w) 0 := by fun_prop
    have hline : HasDerivAt (fun t : ℝ => z + t • inc w) (inc w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (inc w)).const_add z
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    have hab : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun q => ⁅a q, b q⁆) (z + (0 : ℝ) • inc w) := by
      simp only [zero_smul, add_zero, commutatorElement_def]
      exact ((ha.mul hb).mul ha.inv).mul hb.inv
    have h := DFunLike.congr_fun (rightLogDeriv_comp 𝓘(ℝ, E) (y := fun q => ⁅a q, b q⁆)
      (f := fun t : ℝ => z + t • inc w) (q := (0 : ℝ)) hab hl) (1 : ℝ)
    rw [rightLogDeriv_congr 𝓘(ℝ, E) (hconst w), rightLogDeriv_const, zero_apply,
      ContinuousLinearMap.comp_apply, fderiv_apply_one_eq_deriv, hline.deriv, zero_smul,
      add_zero] at h
    exact h.symm
  let L : Y →ₗ[ℝ] LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E)) (a z) (b z)) :=
    LinearMap.codRestrict _ (((rightLogDeriv 𝓘(ℝ, E) a z).toLinearMap ∘ₗ inc).prod
      ((rightLogDeriv 𝓘(ℝ, E) b z).toLinearMap ∘ₗ inc)) fun w => LinearMap.mem_ker.2 (hmem w)
  rw [← finrank_ker_handleMap_of_fixed_le_center Bc hB hsym hpos hfix]
  refine (LinearEquiv.ofBijective L ⟨(injective_iff_map_eq_zero L).2 fun w hw => ?_,
    fun p => ?_⟩).finrank_eq
  · exact (hker 0 (map_zero _)).unique (congrArg Subtype.val hw) (by simp)
  · obtain ⟨w, hw, -⟩ := hker p (LinearMap.mem_ker.1 p.2)
    exact ⟨w, Subtype.ext hw⟩

omit [T2Space G] [CompactSpace G] in
include hB hsym hpos in
/-- **The dimensions of a box chart.**  In a family as given by `exists_boxChart`, at a parameter
where handle `i` fixes only central vectors. -/
theorem boxChart_dimensions {k l : ℕ}
    {τ : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l) → (π →* G)}
    {M : Fin g → EuclideanSpace ℝ (Fin l) → G} {δ : ℝ}
    {z : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)} (hz : z ∈ Metric.ball 0 δ)
    (i : Fin g)
    (hsm : ∀ γ, ContMDiffAt
      𝓘(ℝ, (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, E) ∞
      (fun q => τ q γ) z)
    (hvel : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z a) (u b)) →
      ∃! w, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) z w = u γ)
    (hM : ∀ y ∈ Metric.ball 0 δ,
      ⁅genValues e (τ y) (.inl i), genValues e (τ y) (.inr i)⁆ = M i y.2)
    (hker : ∀ p : E × E, handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i))
        (genValues e (τ z) (.inr i)) p = 0 →
      ∃! w : EuclideanSpace ℝ (Fin k),
        (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (Pi.single i w, 0),
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (Pi.single i w, 0)) = p)
    (hfix : ∀ x, chartAd 𝓘(ℝ, E) (genValues e (τ z) (.inl i)) x = x →
      chartAd 𝓘(ℝ, E) (genValues e (τ z) (.inr i)) x = x → x ∈ centerSubmodule 𝓘(ℝ, E) G) :
    k = finrank ℝ (E × E) - finrank ℝ (Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G)) ∧
      g * k + l = finrank ℝ (LinearMap.ker (relatorDifferential
        (adjointSurfaceRep (τ z) e (E := E)) (surfaceA g) (surfaceB g))) := by
  constructor
  · obtain ⟨inc, hinc⟩ : ∃ inc : EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
        (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l),
        ∀ w, inc w = (Pi.single i w, 0) :=
      ⟨(LinearMap.inl ℝ _ _) ∘ₗ LinearMap.single ℝ (fun _ : Fin g => EuclideanSpace ℝ (Fin k)) i,
        fun w => rfl⟩
    have ha : ContMDiffAt 𝓘(ℝ, (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l))
        𝓘(ℝ, E) ∞ (fun q => genValues e (τ q) (.inl i)) z := hsm _
    have hb : ContMDiffAt 𝓘(ℝ, (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l))
        𝓘(ℝ, E) ∞ (fun q => genValues e (τ q) (.inr i)) z := hsm _
    have hconst : ∀ w, ∀ᶠ t : ℝ in 𝓝 0, ⁅genValues e (τ (z + t • inc w)) (.inl i),
        genValues e (τ (z + t • inc w)) (.inr i)⁆ =
          ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆ := fun w => by
      have hc : Continuous fun t : ℝ => z + t • inc w := by fun_prop
      filter_upwards [(Metric.isOpen_ball.preimage hc).mem_nhds (x := 0)
        (by simpa only [mem_preimage, zero_smul, add_zero] using hz)] with t ht
      have hsnd : (z + t • inc w).2 = z.2 := by simp [hinc]
      rw [hM (z + t • inc w) ht, hM z hz, hsnd]
    have h := finrank_eq_of_handle_kernel Bc hB hsym hpos inc ha hb hconst
      (fun q hq => by simp only [hinc]; exact hker q hq) hfix
    rwa [finrank_euclideanSpace_fin] at h
  · rw [← finrank_eq_finrank_ker_relatorDifferential e hsm hvel, finrank_prod, finrank_pi_fintype]
    simp

end Goldman.CompactErgodicity
