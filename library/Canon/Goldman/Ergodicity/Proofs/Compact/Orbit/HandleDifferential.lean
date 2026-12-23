/-
The differential of the commutator of a handle along a smooth family of pairs.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.HandleFixed
import Canon.Goldman.Ergodicity.Proofs.Compact.AdjointSurfaceRep
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus

/-!
# The differential of a commutator

Along a smooth family of pairs the commutator moves by `handleMap` of the velocities of the pair.
For an invariant positive form the values of `handleMap` are orthogonal to the centre and fill
that orthogonal when the pair fixes only central vectors.  Hence the kernels of the commutators
are largest at the other pairs.

## Main results

* `Goldman.CompactErgodicity.rightLogDeriv_commutator`: the velocity of a commutator.
* `Goldman.CompactErgodicity.exists_cocycle_of_forall_handleMap_eq_zero`: tuples in the kernels
  extend to cocycles.
* `Goldman.CompactErgodicity.range_handleMap_le_orthogonal_center`: its values.
* `Goldman.CompactErgodicity.finrank_ker_handleMap_of_fixed_le_center`: the dimension of its
  kernel at a pair that fixes only central vectors, a lower bound at every pair.
-/

open Function Module LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The velocity of the commutator of two families. -/
theorem rightLogDeriv_commutator {a b : P → G} {p : P}
    (ha : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ a p) (hb : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ b p) (v : P) :
    rightLogDeriv 𝓘(ℝ, E) (fun q => ⁅a q, b q⁆) p v =
      handleMap (chartAdRep 𝓘(ℝ, E)) (a p) (b p)
        (rightLogDeriv 𝓘(ℝ, E) a p v, rightLogDeriv 𝓘(ℝ, E) b p v) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hinv : ∀ {c : P → G}, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ c p →
      rightLogDeriv 𝓘(ℝ, E) (fun q => (c q)⁻¹) p v =
        -chartAd 𝓘(ℝ, E) (c p)⁻¹ (rightLogDeriv 𝓘(ℝ, E) c p v) := fun {c} hc => by
    have h := DFunLike.congr_fun (rightLogDeriv_mul 𝓘(ℝ, E) hc.inv hc) v
    simp only [inv_mul_cancel, rightLogDeriv_const, zero_apply,
      add_apply, ContinuousLinearMap.comp_apply] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  simp only [commutatorElement_def]
  rw [rightLogDeriv_mul 𝓘(ℝ, E) (x := fun q => a q * b q * (a q)⁻¹) ((ha.mul hb).mul ha.inv)
      hb.inv,
    rightLogDeriv_mul 𝓘(ℝ, E) (x := fun q => a q * b q) (ha.mul hb) ha.inv,
    rightLogDeriv_mul 𝓘(ℝ, E) ha hb]
  simp only [add_apply, ContinuousLinearMap.comp_apply, hinv ha, hinv hb,
    handleMap, commutatorElement_def, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply,
    chartAdRep_apply, map_neg, chartAd_mul, ContinuousLinearMap.comp_apply]
  abel

/-- Pairs in the kernels of the linearised commutators of the handles are the values of a
cocycle. -/
theorem exists_cocycle_of_forall_handleMap_eq_zero {π : Type*} [Group π] {g : ℕ}
    (e : π ≃* SurfaceGroup g) (ψ : π →* G) (p : Fin g → E × E)
    (hp : ∀ i, handleMap (chartAdRep 𝓘(ℝ, E)) (ψ (e.symm (surfaceA g i)))
      (ψ (e.symm (surfaceB g i))) (p i) = 0) :
    ∃ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ψ a) (u b)) ∧
      ∀ i, u (e.symm (surfaceA g i)) = (p i).1 ∧ u (e.symm (surfaceB g i)) = (p i).2 := by
  have hsum : relatorDifferential (adjointSurfaceRep ψ e (E := E)) (surfaceA g) (surfaceB g)
      (fun i => (p i).1, fun i => (p i).2) = 0 := by
    simp only [relatorDifferential, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrArg (adjointSurfaceRep ψ e (E := E)
      (commutatorPrefix (surfaceA g) (surfaceB g) i)) (hp i)
    simp only [handleMap, map_zero, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply,
      chartAdRep_apply] at h
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, map_mul,
      Module.End.mul_apply]
    simpa [adjointSurfaceRep, chartAd_mul, map_commutatorElement] using h
  obtain ⟨u, hu, huv⟩ := exists_surfaceCocycle (ρ := adjointSurfaceRep ψ e (E := E)) _ hsum
  exact ⟨fun γ => u (e γ), fun a b => by simp [hu, adjointSurfaceRep],
    fun i => by simpa using huv i⟩

variable [FiniteDimensional ℝ E] [ConnectedSpace G] (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ x, x ≠ 0 → 0 < Bc x x) {a b : G}

include hB hsym hpos in
/-- The linearised commutator of any pair is orthogonal to the centre. -/
theorem range_handleMap_le_orthogonal_center :
    LinearMap.range (handleMap (chartAdRep 𝓘(ℝ, E)) a b) ≤
      Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G) := by
  rw [range_handleMap (B := Bc.toBilinForm) (fun k x y => hB k x y) ⟨hsym⟩ hpos]
  exact LinearMap.BilinForm.orthogonal_le fun z hz => mem_ker_handleDefect.2
    ⟨chartAd_apply_of_mem_centerSubmodule 𝓘(ℝ, E) hz a,
      chartAd_apply_of_mem_centerSubmodule 𝓘(ℝ, E) hz b⟩

include hB hsym hpos in
/-- The kernel of the linearised commutator is at least what the orthogonal of the centre
leaves. -/
theorem le_finrank_ker_handleMap :
    finrank ℝ (E × E) - finrank ℝ (Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G)) ≤
      finrank ℝ (LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E)) a b)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (handleMap (chartAdRep 𝓘(ℝ, E)) a b)
  have hle := Submodule.finrank_mono (range_handleMap_le_orthogonal_center Bc hB hsym hpos
    (a := a) (b := b))
  omega

include hB hsym hpos in
/-- At a pair that fixes only central vectors the linearised commutator has exactly that
kernel. -/
theorem finrank_ker_handleMap_of_fixed_le_center
    (hfix : ∀ z, chartAd 𝓘(ℝ, E) a z = z → chartAd 𝓘(ℝ, E) b z = z →
      z ∈ centerSubmodule 𝓘(ℝ, E) G) :
    finrank ℝ (LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E)) a b)) =
      finrank ℝ (E × E) - finrank ℝ (Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (handleMap (chartAdRep 𝓘(ℝ, E)) a b)
  have hr : LinearMap.range (handleMap (chartAdRep 𝓘(ℝ, E)) a b) =
      Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G) := by
    refine le_antisymm (range_handleMap_le_orthogonal_center Bc hB hsym hpos) ?_
    rw [range_handleMap (B := Bc.toBilinForm) (fun k x y => hB k x y) ⟨hsym⟩ hpos]
    exact LinearMap.BilinForm.orthogonal_le fun z hz =>
      hfix z (mem_ker_handleDefect.1 hz).1 (mem_ker_handleDefect.1 hz).2
  rw [hr] at h
  omega

end Goldman.CompactErgodicity
