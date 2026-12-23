/-
The flow over the slab of the surface that a flow of a thin cut of the exterior gives.
-/
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.MeridianRim
import Canon.KnotFloer.Proofs.Fibred.TwoPartsDescent

/-!
# The flow over the slab

A flow on a thin cut of the exterior with two meridians as sutures passes over the slab of the
surface to a flow of the exterior at the end of the fingers, by a transfer whose states avoid the
middle fibres.  When the flow has no zeros, the image of a state is the only state off them.

## Main results

* `FarFloer.FibredDetection.exists_slabFlow_avoiding`
* `FarFloer.FibredDetection.surjective_mfderiv_half_sign`
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

open SideFlow (SlabIndex mid)

/-- The orientation of the three-sphere that side flows use. -/
abbrev slabFlowOrientation : Manifold.Orientation (𝓡 3) SphereThree :=
  Manifold.Orientation.ofOther (Canon.ManifoldOrientation.sphere 3)

variable {k : Canon.Knot} {F : SeifertSurface k.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E E₁ : Piece SphereThree} {φ : SphereThree → ℂ}

/-- **The flow over the slab.**  A flow on a cut of the meridian exterior has a transfer to a flow
of the exterior with a slab over the surface, with images off the middle fibres; if it has no
zeros, the image of a state is the only state there off them. -/
theorem exists_slabFlow_avoiding (hX : IsSurfaceExterior F τ E φ) (hh : E₁.height = E.height)
    (hsign : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → E₁.sign (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re)
    (hsheet : E₁.IsSheet φ) {ε : ℝ} (hadm : E₁.IsAdmissibleWidth φ ε)
    (F₁ : SideFlow slabFlowOrientation (E₁.cutHeight φ ε) (E₁.cutSign φ)) :
    ∃ (S : SphereThree → ℝ) (m : ℕ) (G : SheetFlow slabFlowOrientation E.height S φ)
      (F' : SideFlow slabFlowOrientation E.height S)
      (lo hi : SlabIndex m G.size ≃ Fin F'.size) (c : ℝ) (g : Set SphereThree → Set SphereThree)
      (U : ℝ → SphereThree → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S ∧
      (∀ x, E.height x = 0 → S x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (E.height y, S y)) x)) ∧
      IsTransfer F₁ F' g ∧
      (∀ y, F₁.IsState y → ∀ z, Disjoint (g y) (F'.connection (lo (mid z)) (hi (mid z)))) ∧
      (F₁.size = 0 → ∀ x, F₁.IsState x → ∀ y, F'.IsState y →
        (∀ z, Disjoint y (F'.connection (lo (mid z)) (hi (mid z)))) → y = g x) ∧
      (∀ z, IsConnected (F'.connection (lo (mid z)) (hi (mid z)))) ∧
      F'.IsSlabReading G lo hi c ∧
      E₁.IsFingerFamily φ U ∧ U 0 = E₁.sign ∧ U 1 = S := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  -- over the slab
  obtain ⟨Q, S', d, G₁, F', F₀, lo, hi, c, f, U, hQh, hQφ, hS', hQd, -, hE, hread, hf, hsize, hU,
    hU0, hU1⟩ := exists_slabTransfer_fingers hsheet (hX.meetsEdge_of_height_eq hh)
      (hX.hasReachingRim hh hsign) hadm F₁
  have hend : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S' 1) := hS'.contMDiff_apply 1
  have hh₀ := (hQd.2 d ⟨hQd.1, le_rfl⟩).1
  have hs₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun x => Piece.cutGauge φ x * S' 1 x - Q.height x * (φ x).im :=
    ((Piece.contMDiff_cutGauge hQφ.contMDiff).mul hend).sub
      (Q.isCompactSide.contMDiff.mul hQφ.contMDiff_im)
  have hext := (isTransfer_extendedState hE Q.isCompactSide hend hh₀ hs₀).comp hf
  obtain ⟨θ, hθ⟩ := exists_isFlowOf F'.contMDiff_field
  have havoid : ∀ y, F₁.IsState y → ∀ z,
      Disjoint ((F'.extendedState F₀ lo hi ∘ f) y) (F'.connection (lo (mid z)) (hi (mid z))) :=
    fun y hy => hE.disjoint_extendedState_middle hh₀ hs₀ hθ (hf.state y hy)
  have hlone : F₁.size = 0 → ∀ x, F₁.IsState x → ∀ y, F'.IsState y →
      (∀ z, Disjoint y (F'.connection (lo (mid z)) (hi (mid z)))) →
      y = (F'.extendedState F₀ lo hi ∘ f) x := fun h0 x hx y hy hav => by
    have : IsEmpty (Fin F₀.size) := by rw [hsize, h0]; infer_instance
    have hempty : ∀ z, F₀.IsState z → z = ∅ := by
      rintro _ ⟨σ, p, -, rfl⟩
      exact iUnion_of_empty _
    obtain ⟨y₀, hy₀, rfl⟩ := hE.exists_eq_extendedState hh₀ hs₀ hθ hy hav
    rw [comp_apply, hempty y₀ hy₀, hempty _ (hf.state x hx)]
  suffices ∀ (h : SphereThree → ℝ) (G₀ : SheetFlow slabFlowOrientation h (S' 1) φ)
      (F₂ : SideFlow slabFlowOrientation h (S' 1))
      (l₁ l₂ : SlabIndex F₀.size G₀.size ≃ Fin F₂.size)
      (g : Set SphereThree → Set SphereThree),
      h = E.height → IsTransfer F₁ F₂ g →
      (∀ y, F₁.IsState y → ∀ z, Disjoint (g y) (F₂.connection (l₁ (mid z)) (l₂ (mid z)))) →
      (F₁.size = 0 → ∀ x, F₁.IsState x → ∀ y, F₂.IsState y →
        (∀ z, Disjoint y (F₂.connection (l₁ (mid z)) (l₂ (mid z)))) → y = g x) →
      (∀ z, IsConnected (F₂.connection (l₁ (mid z)) (l₂ (mid z)))) →
      F₂.IsSlabReading G₀ l₁ l₂ c →
      (∀ y, h y = 0 → S' 1 y = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun u => (h u, S' 1 u)) y)) →
      ∃ (S : SphereThree → ℝ) (m : ℕ) (G : SheetFlow slabFlowOrientation E.height S φ)
        (F' : SideFlow slabFlowOrientation E.height S)
        (lo hi : SlabIndex m G.size ≃ Fin F'.size) (c : ℝ)
        (g : Set SphereThree → Set SphereThree) (U : ℝ → SphereThree → ℝ),
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S ∧
        (∀ x, E.height x = 0 → S x = 0 →
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (E.height y, S y)) x)) ∧
        IsTransfer F₁ F' g ∧
        (∀ y, F₁.IsState y → ∀ z, Disjoint (g y) (F'.connection (lo (mid z)) (hi (mid z)))) ∧
        (F₁.size = 0 → ∀ x, F₁.IsState x → ∀ y, F'.IsState y →
          (∀ z, Disjoint y (F'.connection (lo (mid z)) (hi (mid z)))) → y = g x) ∧
        (∀ z, IsConnected (F'.connection (lo (mid z)) (hi (mid z)))) ∧
        F'.IsSlabReading G lo hi c ∧
        E₁.IsFingerFamily φ U ∧ U 0 = E₁.sign ∧ U 1 = S
    from this Q.height G₁ F' lo hi _ (hQh.trans hh) hext havoid hlone hE.middle hread
      (hS'.transverse 1)
  rintro h G₀ F₂ l₁ l₂ g rfl hg' hav hone hmid hr ht
  exact ⟨S' 1, F₀.size, G₀, F₂, l₁, l₂, c, g, U, hend, ht, hg', hav, hone, hmid, hr, hU, hU0, hU1⟩

/-- Half the sign of a meridian exterior has the two meridians as transverse zeros on the edge. -/
theorem surjective_mfderiv_half_sign (hh : E₁.height = E.height) (x : SphereThree)
    (hx : E.height x = 0) (hx' : E₁.sign x / 2 = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (E.height y, E₁.sign y / 2)) x) := by
  have hs1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) E₁.sign x :=
    (E₁.contMDiff_sign x).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) E.height x :=
    (E.isCompactSide.contMDiff x).mdifferentiableAt (by simp)
  have h0 : E₁.sign x = 0 := by linarith
  have hp := (surjective_mfderiv_pair_iff hd hs1).1
    (hh ▸ E₁.transverse x (hh ▸ hx) (by simp [h0]))
  refine (surjective_mfderiv_pair_iff hd
    (((E₁.contMDiff_sign.div_const 2) x).mdifferentiableAt (by simp))).2 fun a b => ?_
  obtain ⟨w, hwa, hwb⟩ := hp a (2 * b)
  refine ⟨w, hwa, ?_⟩
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => E₁.sign y / 2) x w =
      (1 / 2 : ℝ) • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) E₁.sign x w := by
    rw [show (fun y => E₁.sign y / 2) = (1 / 2 : ℝ) • E₁.sign from funext fun y => by
      simp; ring]
    exact DFunLike.congr_fun (const_smul_mfderiv hs1 (1 / 2 : ℝ)) w
  exact h2.trans ((congrArg (fun v : ℝ => (1 / 2 : ℝ) * v) hwb).trans (by ring))

end FarFloer.FibredDetection

end
