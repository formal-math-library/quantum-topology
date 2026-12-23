/-
Change of the boundary word frame.
-/
import Canon.Casson.Morita.Proofs.Core.Bridge
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# Change of frame

Two frames at a point of the boundary whose boundary loops agree up to the direction read the
mapping classes by conjugate homomorphisms, so one is bijective when the other is.  Two
parametrisations of one circle that begin at one point give loops that agree up to the direction.

## Main results

* `FiniteTypeFoundations.MoritaCore.circleLoop_eq_or_inv`: two parametrisations of a circle;
* `FiniteTypeFoundations.MoritaCore.bijective_frameHom_of_frame`: the change of frame.
-/

open Set Function
open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

/-- The loops of two parametrisations of one circle that begin at one point agree up to the
direction. -/
theorem circleLoop_eq_or_inv {Y : Type*} [TopologicalSpace Y] [T2Space Y] {x₀ : Y}
    (c c' : C(Circle, Y)) (hc : c 1 = x₀) (hc' : c' 1 = x₀) (hi : Injective c) (hi' : Injective c')
    (hr : range c = range c') :
    fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm)) =
        fromPath (Path.Homotopic.Quotient.mk ((circleLoop c').cast hc'.symm hc'.symm)) ∨
      fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm)) =
        (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c').cast hc'.symm hc'.symm)))⁻¹ := by
  let e := (c.continuous.isClosedEmbedding hi).isEmbedding.toHomeomorph
  let e' := (c'.continuous.isClosedEmbedding hi').isEmbedding.toHomeomorph
  let u : Circle ≃ₜ Circle := (e.trans (Homeomorph.setCongr hr)).trans e'.symm
  have hu : c'.comp (u : C(Circle, Circle)) = c := ContinuousMap.ext fun z =>
    congrArg Subtype.val (e'.apply_symm_apply (Homeomorph.setCongr hr (e z)))
  have h : c (Circle.exp 0) = x₀ := by rw [Circle.exp_zero, hc]
  have h' : c' (Circle.exp 0) = x₀ := by rw [Circle.exp_zero, hc']
  have hu0 : u (Circle.exp 0) = Circle.exp 0 :=
    hi' ((DFunLike.congr_fun hu (Circle.exp 0)).trans (h.trans h'.symm))
  set ι := fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)) with hι
  have hgen : ∀ a, ∃ m : ℤ, a = ι ^ m := fun a =>
    ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv (Circle.exp 0) a),
      (Circle.fundamentalGroupEquiv (Circle.exp 0)).injective (by
        rw [map_zpow, hι, Circle.fundamentalGroupEquiv_loop, ← ofAdd_zsmul, zsmul_one, Int.cast_id,
          ofAdd_toAdd])⟩
  obtain ⟨k, hk⟩ := hgen (mapOfEq (u : C(Circle, Circle)) hu0 ι)
  obtain ⟨m, hm⟩ := hgen (mapOfEq (u.symm : C(Circle, Circle))
    (u.symm_apply_eq.2 hu0.symm) ι)
  have hkm : k * m = 1 := by
    have h1 : mapOfEq (u : C(Circle, Circle)) hu0
        (mapOfEq (u.symm : C(Circle, Circle)) (u.symm_apply_eq.2 hu0.symm) ι) = ι := by
      rw [← MonoidHom.comp_apply, mapOfEq_comp _ _ _ _ (congrArg u (u.symm_apply_eq.2 hu0.symm)
        |>.trans hu0)]
      have key : ∀ d : C(Circle, Circle), d = ContinuousMap.id _ → ∀ hd,
          mapOfEq d hd ι = ι := by
        rintro d rfl hd
        exact (mapOfEq_rfl_apply _ _).trans (map_id_apply _ _)
      exact key _ (ContinuousMap.ext u.apply_symm_apply) _
    rw [hm, map_zpow, hk, ← zpow_mul] at h1
    have h2 := congrArg (Circle.fundamentalGroupEquiv (Circle.exp 0)) h1
    rw [map_zpow, hι, Circle.fundamentalGroupEquiv_loop, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
      at h2
    exact Multiplicative.ofAdd.injective h2
  have hmap : ∀ (d : C(Circle, Y)) (hd : d 1 = x₀) (hd0 : d (Circle.exp 0) = x₀),
      mapOfEq d hd0 ι = fromPath (Path.Homotopic.Quotient.mk
        ((circleLoop d).cast hd.symm hd.symm)) := fun d hd hd0 => by
    rw [hι, mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg _
      (Path.ext (funext fun t => congrArg d (congrArg Circle.exp (by push_cast; ring))))
  rw [← hmap c hc h, ← hmap c' hc' h']
  have hc2 : mapOfEq c h ι = mapOfEq c' h' ι ^ k := by
    have key : ∀ d, d = c → ∀ hd, mapOfEq d hd ι = mapOfEq c h ι := by
      rintro d rfl hd
      rfl
    rw [← map_zpow, ← hk, ← MonoidHom.comp_apply,
      mapOfEq_comp _ _ _ _ ((DFunLike.congr_fun hu _).trans h), key _ hu]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkm with rfl | rfl
  · exact Or.inl (by rw [hc2, zpow_one])
  · exact Or.inr (by rw [hc2, zpow_neg_one])

variable {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}

/-- **The change of frame.**  Frames whose boundary loops agree up to the direction are bijective
together. -/
theorem bijective_frameHom_of_frame (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (E E' : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ γ' : Path x₀ x₀)
    (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S) (hγ' : ∀ t, γ' t ∈ (𝓡∂ 2).boundary S)
    (hE : E (fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)
    (hE' : E' (fromPath (Path.Homotopic.Quotient.mk γ')) = Surface.surfaceRelator g)
    (hdir : fromPath (Path.Homotopic.Quotient.mk γ') = fromPath (Path.Homotopic.Quotient.mk γ) ∨
      fromPath (Path.Homotopic.Quotient.mk γ') = (fromPath (Path.Homotopic.Quotient.mk γ))⁻¹)
    (hb : Bijective (frameHom o hx₀ E γ hγ hE)) :
    Bijective (frameHom o hx₀ E' γ' hγ' hE') := by
  let θ : Aut g := E.symm.trans E'
  have hθ : θ (Surface.surfaceRelator g) = Surface.surfaceRelator g ∨
      θ (Surface.surfaceRelator g) = (Surface.surfaceRelator g)⁻¹ := by
    have hz : θ (Surface.surfaceRelator g) = E' (fromPath (Path.Homotopic.Quotient.mk γ)) := by
      rw [← hE]
      exact congrArg E' (E.symm_apply_apply _)
    rcases hdir with h | h
    · exact Or.inl (by rw [hz, ← h, hE'])
    · refine Or.inr ?_
      rw [hz, ← hE', h, map_inv, inv_inv]
  have hfix : ∀ {β : Aut g}, β ∈ wordStabilizer g ↔ θ * β * θ⁻¹ ∈ wordStabilizer g := by
    intro β
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, MulAut.smul_def,
      MulAut.smul_def, MulAut.mul_apply, MulAut.mul_apply]
    change _ ↔ θ (β (θ.symm _)) = _
    rcases hθ with h | h
    · have h2 := θ.symm_apply_eq.2 h.symm
      rw [h2, ← θ.eq_symm_apply, h2]
    · have h2 : θ.symm (Surface.surfaceRelator g) = (Surface.surfaceRelator g)⁻¹ :=
        θ.symm_apply_eq.2 (by rw [map_inv, h, inv_inv])
      rw [h2, ← θ.eq_symm_apply, h2, map_inv, inv_inj]
  have hval : ∀ φ, (frameHom o hx₀ E' γ' hγ' hE' φ : Aut g) =
      θ * (frameHom o hx₀ E γ hγ hE φ : Aut g) * θ⁻¹ := fun φ => by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    refine MulEquiv.ext fun x => ?_
    show _ = θ ((frameHom o hx₀ E γ hγ hE (QuotientGroup.mk f) : Aut g) (θ.symm x))
    rw [frameHom_mk, frameHom_mk]
    simp [θ]
  refine ⟨fun φ ψ h => hb.1 (Subtype.ext ?_), fun β => ?_⟩
  · have := congrArg Subtype.val h
    rw [hval, hval] at this
    exact mul_left_cancel (mul_right_cancel this)
  · obtain ⟨φ, hφ⟩ := hb.2 ⟨θ⁻¹ * β * θ, hfix.2 (by simp [mul_assoc])⟩
    exact ⟨φ, Subtype.ext (by rw [hval, hφ]; simp [mul_assoc])⟩

end FiniteTypeFoundations.MoritaCore
