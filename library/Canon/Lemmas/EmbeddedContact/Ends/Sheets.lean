/-
Holomorphic half-cylinders are graphs over height and angle.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Convergence
import Canon.Lemmas.EmbeddedContact.Ends.Inverse

/-!
# Half-cylinders are graphs

Far out the height and the angle of a holomorphic half-cylinder that converges to the cylinder over
a nondegenerate closed orbit are coordinates of it, because they are exponentially close to a
translation of the standard ones.  So its image is the graph of a function of height and angle.

## Main results

* `EmbeddedContact.Ends.IsHalfCylinder.exists_isSheet`
-/

open Filter Topology Asymptotics Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK : IsTubeStructure K)
  {u : ℝ × ℝ → ℝ × ℝ × ℂ} {s₀ : ℝ}

/-- **Half-cylinders are graphs** of functions that decay exponentially. -/
theorem IsHalfCylinder.exists_isSheet (hn : Function.Injective (loopOperator hK.isSymmetricLoop))
    (hu : IsHalfCylinder K s₀ u) : ∃ h : ℝ × ℝ → ℂ, IsSheet u h ∧ ∃ δ > 0, HasDecay δ h := by
  obtain ⟨δ, hδ, a₀, hd⟩ := hu.exists_hasDecay hK hn
  have hφ : HasDecay δ fun z => ((u z).1, (u z).2.1) - (z + (a₀, 0)) :=
    (hd.clm ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))))).congr
      (.of_forall fun z => by ext <;> simp)
  have hw : HasDecay δ fun z => (u z).2.2 :=
    (hd.clm ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))).congr
      (.of_forall fun z => by simp)
  obtain ⟨e, he, ⟨s₁, hs₁, hs⟩, -, hde⟩ := hφ.exists_openPartialHomeomorph hδ s₀
  have hes (z : ℝ × ℝ) (hz : s₁ < z.1) : e.symm ((u z).1, (u z).2.1) = z := by
    have h1 := e.left_inv (x := z) (hs ▸ hz)
    rwa [he] at h1
  have he0 : HasDecay 0 fun y => e.symm y - y :=
    ((hde.mono hδ.le).sub (hasDecay_const (a₀, 0))).congr
      (.of_forall fun y => by simp only [sub_sub, sub_add_cancel])
  refine ⟨fun y => (u (e.symm y)).2.2, ⟨?_, ?_, fun s => ?_⟩, δ, hδ, hw.comp he0⟩
  · obtain ⟨σ₀, hσ⟩ := eventually_atTop.1 (eventually_comap.1 (hφ.eventually_exists_eq hδ s₁))
    refine ⟨σ₀, fun σ τ hστ => ?_⟩
    obtain ⟨z, hz, hzy⟩ := hσ σ hστ.le (σ, τ) rfl
    have h1 := hu.map_add_one z.1 z.2 (hs₁.trans_lt hz)
    have h2 := hes (z.1, z.2 + 1) hz
    have h3 := hes z hz
    obtain ⟨h4, h5⟩ := Prod.mk.inj hzy
    rw [h1] at h2
    simp only [Prod.fst_add, Prod.snd_add, add_zero, h4, h5] at h2 h3
    rw [h2, h3, h1]
    simp
  · filter_upwards [eventually_lt_fst s₁] with z hz
    rw [hes z hz]
  · filter_upwards [hφ.eventually_exists_eq hδ (max s s₁)] with y ⟨z, hz, hzy⟩
    refine ⟨z, (le_max_left _ _).trans_lt hz, ?_⟩
    rw [← hzy, hes z ((le_max_right _ _).trans_lt hz)]

end EmbeddedContact.Ends
