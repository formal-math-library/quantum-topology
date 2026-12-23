import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Orthogonal projections onto tangent spaces, and inverses of bundle isomorphisms

The orthogonal projection onto the tangent space of the member varies continuously on a fibrewise
submanifold of a Euclidean space.  A continuous family of linear maps which is injective on the
tangent spaces has a continuous family of linear maps inverting it there: the Moore–Penrose
inverse.

## Main results

* `CobordismProgram.Emptying.continuous_tangentProjection`.
* `CobordismProgram.Emptying.pseudoInverse_apply`,
  `CobordismProgram.Emptying.continuousAt_pseudoInverse`.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The Gram map of a linear map `G` on the range of an orthogonal projection `Q`, completed by
the identity on the kernel of the projection. -/
def gram (Q : E →L[ℝ] E) (G : E →L[ℝ] F) : E →L[ℝ] E :=
  (G ∘L Q).adjoint ∘L (G ∘L Q) + (1 - Q)

/-- The linear map which inverts `G` on the range of the orthogonal projection `Q`. -/
def pseudoInverse (Q : E →L[ℝ] E) (G : E →L[ℝ] F) : F →L[ℝ] E :=
  Ring.inverse (gram Q G) ∘L (G ∘L Q).adjoint

variable {T : Submodule ℝ E} {G : E →L[ℝ] F}

/-- The Gram map is invertible when the map is injective on the subspace. -/
theorem isUnit_gram (hG : InjOn G T) : IsUnit (gram T.starProjection G) := by
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ?_
  have hinj : Function.Injective (gram T.starProjection G) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h : inner ℝ v (gram T.starProjection G v) = (0 : ℝ) := by rw [hv, inner_zero_right]
    simp only [gram, add_apply, ContinuousLinearMap.comp_apply,
      sub_apply, one_apply_eq_self, inner_add_right,
      ContinuousLinearMap.adjoint_inner_right] at h
    have h₂ : inner ℝ v (v - T.starProjection v) =
        ‖v - T.starProjection v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left v,
        Submodule.inner_right_of_mem_orthogonal (T.starProjection_apply_mem v)
          (T.sub_starProjection_mem_orthogonal v), sub_zero]
    rw [h₂, real_inner_self_eq_norm_sq] at h
    have hv₁ : v - T.starProjection v = 0 := by
      have := sq_nonneg ‖G (T.starProjection v)‖
      have := sq_nonneg ‖v - T.starProjection v‖
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    rw [hv₁, norm_zero, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff, norm_eq_zero,
      ← map_zero G] at h
    rw [sub_eq_zero.1 hv₁]
    exact hG (T.starProjection_apply_mem v) T.zero_mem h
  exact ⟨hinj, LinearMap.injective_iff_surjective (f := (gram T.starProjection G).toLinearMap).1
    hinj⟩

/-- The pseudo-inverse inverts the map on the subspace. -/
theorem pseudoInverse_apply (hG : InjOn G T) {v : E} (hv : v ∈ T) :
    pseudoInverse T.starProjection G (G v) = v := by
  have h : gram T.starProjection G v = (G ∘L T.starProjection).adjoint (G v) := by
    simp only [gram, add_apply, ContinuousLinearMap.comp_apply,
      sub_apply, one_apply_eq_self,
      Submodule.starProjection_eq_self_iff.2 hv, sub_self, add_zero]
  rw [pseudoInverse, ContinuousLinearMap.comp_apply, ← h, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, Ring.inverse_mul_cancel _ (isUnit_gram hG),
    one_apply_eq_self]

/-- The pseudo-inverse depends continuously on the projection and the map, where the map is
injective on the range of the projection. -/
theorem continuousAt_pseudoInverse {X : Type*} [TopologicalSpace X] {Q : X → E →L[ℝ] E}
    {H : X → E →L[ℝ] F} {x : X} (hQ : ContinuousAt Q x) (hH : ContinuousAt H x)
    (hu : IsUnit (gram (Q x) (H x))) : ContinuousAt (fun y ↦ pseudoInverse (Q y) (H y)) x := by
  have hc : ContinuousAt (fun y ↦ H y ∘L Q y) x := hH.clm_comp hQ
  have ha : ContinuousAt (fun y ↦ (H y ∘L Q y).adjoint) x :=
    ContinuousAt.comp' ContinuousLinearMap.adjoint.continuous.continuousAt hc
  have hg : ContinuousAt (fun y ↦ gram (Q y) (H y)) x :=
    (ha.clm_comp hc).add (continuousAt_const.sub hQ)
  obtain ⟨u, hu⟩ := hu
  have hi : ContinuousAt (fun y ↦ Ring.inverse (gram (Q y) (H y))) x :=
    ContinuousAt.comp' (by rw [← hu]; exact NormedRing.inverse_continuousAt u) hg
  exact hi.clm_comp ha

variable {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}

/-- The orthogonal projection onto the tangent space of the member varies continuously on a
fibrewise submanifold. -/
theorem continuous_tangentProjection (hS : IsFibrewiseSubmanifold d S) :
    Continuous fun p : S ↦
      (Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.1.2) ∈ S} p.1.1)).starProjection := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  obtain ⟨Φ, L, hpΦ, -, hsnd, hs, hs', hmem⟩ := hS p₀.1 p₀.2
  let B : E × P → E →L[ℝ] E := fun q ↦ fibreDeriv (fun x ↦ (Φ.symm x).1) (Φ q)
  have hB : ContinuousAt (fun p : S ↦ B p.1) p₀ := by
    have h₁ : ContinuousAt (fun q ↦ fibreDeriv (fun x ↦ (Φ.symm x).1) q) (Φ p₀.1) :=
      ((hs'.fibreDeriv Φ.open_target).continuousOn).continuousAt
        (Φ.open_target.mem_nhds (Φ.map_source hpΦ))
    exact (ContinuousAt.comp (g := fun q ↦ fibreDeriv (fun x ↦ (Φ.symm x).1) q) h₁
      (Φ.continuousAt hpΦ)).comp continuous_subtype_val.continuousAt
  let G : S → E →L[ℝ] E := fun p ↦ B p.1 ∘L L.starProjection
  let R : S → E →L[ℝ] E := fun p ↦ G p ∘L pseudoInverse L.starProjection (B p.1)
  have hinj : ∀ p : S, p.1 ∈ Φ.source → InjOn (B p.1) L := fun p hp x _ y _ hxy ↦ by
    have h := (span_tangentConeAt_eq_map p.2 hp hsnd hs hs' hmem).2
    have e := congrArg (fibreDeriv (fun x ↦ (Φ x).1) p.1) hxy
    exact (DFunLike.congr_fun h x).symm.trans (e.trans (DFunLike.congr_fun h y))
  have hR : ∀ p : S, p.1 ∈ Φ.source →
      (Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.1.2) ∈ S} p.1.1)).starProjection = R p := by
    intro p hp
    rw [(span_tangentConeAt_eq_map p.2 hp hsnd hs hs' hmem).1]
    refine ContinuousLinearMap.ext fun v ↦ Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · exact ⟨_, L.starProjection_apply_mem _, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hu := isUnit_gram (hinj p hp)
      set y := pseudoInverse L.starProjection (B p.1) v with hy
      have e₂ : (G p).adjoint (G p y) + (y - L.starProjection y) = (G p).adjoint v := by
        have h := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) ((G p).adjoint v)
        simpa [gram, hy, pseudoInverse, G] using h
      have hmemL : ∀ x, L.starProjection ((G p).adjoint x) = (G p).adjoint x := fun x ↦ by
        refine Submodule.starProjection_eq_self_iff.2 ?_
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
          (isStarProjection_starProjection (U := L)).isSelfAdjoint.adjoint_eq]
        exact L.starProjection_apply_mem _
      have e₃ : y - L.starProjection y = 0 := by
        have h := congrArg L.starProjection e₂
        rw [map_add, map_sub, hmemL, hmemL,
          Submodule.starProjection_eq_self_iff.2 (L.starProjection_apply_mem y), sub_self,
          add_zero] at h
        simpa [h] using e₂
      have h₂ : (G p).adjoint (R p v) = (G p).adjoint v := by
        rw [e₃, add_zero] at e₂
        exact e₂
      have e : B p.1 w = G p w := by simp [G, Submodule.starProjection_eq_self_iff.2 hw]
      change inner ℝ (B p.1 w) (v - R p v) = (0 : ℝ)
      rw [e, ← ContinuousLinearMap.adjoint_inner_right, map_sub, h₂, sub_self, inner_zero_right]
  have hev : (fun p : S ↦ (Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, p.1.2) ∈ S} p.1.1)).starProjection) =ᶠ[𝓝 p₀] R :=
    Filter.eventually_of_mem ((Φ.open_source.preimage continuous_subtype_val).mem_nhds hpΦ) hR
  exact ((hB.clm_comp continuousAt_const).clm_comp (continuousAt_pseudoInverse continuousAt_const
    hB (isUnit_gram (hinj p₀ hpΦ)))).congr hev.symm

end CobordismProgram.Emptying
