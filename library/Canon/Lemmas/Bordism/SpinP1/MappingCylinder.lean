/-
Mapping cylinders of spin surfaces with p₁-structure.
-/
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Bordism.SpinP1.Gluing
import Canon.Lemmas.SpinTQFT.P1.Bordisms
import Canon.Lemmas.SpinTQFT.Rigid.CollarSlide

/-!
# Mapping cylinders with both structures

Gluing the mapping cylinder of a diffeomorphism `f` to a bordism reads the incoming end of the
bordism through `f`.  So product cylinders are units, and mapping cylinders compose as the
diffeomorphisms do.

## Main definitions

* `BordismB.SpinP1Bordism.relabelIn`: a bordism, its incoming end read through a diffeomorphism.

## Main results

* `BordismB.SpinP1Bordism.IsMappingCylinder.equiv_relabelIn`: gluing a mapping cylinder.
* `BordismB.SpinP1Bordism.IsMappingCylinder.equiv_of_isGluing`: mapping cylinders compose.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

section Frames

variable {M N P : ClosedOrientedManifold 2} {W : BordismB N P}
  {f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier} (hf : M.orientation.Preserves N.orientation f)
include hf

/-- Frames of the incoming end, read through a diffeomorphism. -/
theorem isEndFrame_relabelIn_iff (hc : ContMDiff (𝓡 2) (𝓡 2) 1 f) {s : ℝ}
    {p : OrientedFrameBundle M.orientation} {a : OrientedFrameBundle W.orientation} :
    (W.relabelIn f hf).IsEndFrame (W.relabelIn f hf).inCollar s p a ↔
      W.IsEndFrame W.inCollar s (OrientedFrameBundle.push hf hc p) a := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  refine Eq.congr_right (tangentMap_comp_at (g := fun x => W.inCollar (halfLineMk 0, x)) (f := f)
    (p.1.2 (Fin.cast finrank_euclideanSpace_fin.symm i))
    ((W.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp) _).comp _
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) (hc.mdifferentiable (by simp) _))

/-- The frames of the ends are not changed when the incoming end is read through a
diffeomorphism. -/
theorem endFrames_relabelIn_subset : (W.relabelIn f hf).endFrames ⊆ W.endFrames :=
  fun _ h => h.imp_left fun ⟨_, hp⟩ => ⟨_, (isEndFrame_relabelIn_iff hf
    (f.contMDiff.of_le (by simp))).1 hp⟩

end Frames

namespace SpinP1Bordism

variable {R S T U : SpinP1Surface} {f : R.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.manifold.carrier}
  {hf : R.manifold.orientation.Preserves S.manifold.orientation f}

/-- The bordism `W`, its incoming end read through a diffeomorphism `f` that carries both
structures. -/
def relabelIn (W : SpinP1Bordism S T) (f : R.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.manifold.carrier)
    (hf : R.manifold.orientation.Preserves S.manifold.orientation f)
    (h : R.spin.IsPullback f S.spin univ ∧ R.p1Structure.IsPullback f S.p1Structure) :
    SpinP1Bordism R T where
  bordism := W.bordism.relabelIn f hf
  p1Structure := W.p1Structure
  p1_inCollar := (W.toP1Cobordism.relabelIn (M' := R.toP1Surface) f
    ⟨hf, fun y u => (h.2 y u).symm⟩).restrict_inCollar
  p1_outCollar := W.p1_outCollar
  spin := W.spin
  spin_inCollar := fun p₁ p₂ γ => by
    have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
    obtain ⟨a, b, δ, hδ, e⟩ :=
      W.spin_inCollar _ _ (γ.map (OrientedFrameBundle.push hf hc).continuous)
    refine ⟨a, b, δ, fun t => (isEndFrame_relabelIn_iff hf hc).2 (hδ t), e.trans ?_⟩
    rw [← h.1.comap_eq hf hc]
    rfl
  spin_outCollar := W.spin_outCollar

/-- Reading the incoming end through a diffeomorphism respects equivalence. -/
theorem Equiv.relabelIn {W W' : SpinP1Bordism S T} (e : W.Equiv W') (h) :
    (W.relabelIn f hf h).Equiv (W'.relabelIn f hf h) := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, hout, hσ, hα⟩ := e
  exact ⟨ψ, hψ, ⟨ε, hε, fun p hp => hin (p.1, f p.2) hp⟩, hout,
    hσ.mono (endFrames_relabelIn_subset hf), hα⟩

/-- Reading the incoming end of the first of two glued bordisms through a diffeomorphism. -/
theorem IsGluing.relabelIn {W₁ : SpinP1Bordism S T} {W₂ : SpinP1Bordism T U}
    {X : SpinP1Bordism S U} {j₁ j₂} (e : W₁.IsGluing W₂ X j₁ j₂) (h) :
    (W₁.relabelIn f hf h).IsGluing W₂ (X.relabelIn f hf h) j₁ j₂ :=
  ⟨⟨e.1.1.relabelIn f hf, e.1.2.1.mono (endFrames_relabelIn_subset hf), e.1.2.2⟩, e.2⟩

/-- **The left unit law.**  A product cylinder and a bordism glue to one that represents the same
morphism. -/
theorem exists_isGluing_cylinder (W : SpinP1Bordism S T) :
    ∃ X j₁ j₂, (cylinder S).IsGluing W X j₁ j₂ ∧ X.Equiv W := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  have h := W.toP1Cobordism.isGluing_cylinder_self hβ hσ
  obtain ⟨q, h₀, h₁, hq⟩ :=
    (cylinder S).toSpinBordism.exists_isGluing_of W.toSpinBordism W.bordism h.1
  exact ⟨⟨W.bordism, W.p1Structure, W.p1_inCollar, W.p1_outCollar, q, h₀, h₁⟩, _, _,
    isGluing_iff.2 ⟨h, hq⟩, (equiv_of_homotopic W (P1Lift.homotopic_equivalence.refl _)
      (isPullback_id_of_inCollar W.bordism hσ hβ h.1 (exists_isProductSpin S.spin).choose_spec
        hq.2.1 hq.2.2) _ _ _ _).symm⟩

/-- **The right unit law.**  A bordism and a product cylinder glue to one that represents the same
morphism. -/
theorem exists_isGluing_self_cylinder (W : SpinP1Bordism S T) :
    ∃ X j₁ j₂, W.IsGluing (cylinder T) X j₁ j₂ ∧ X.Equiv W := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  have h := W.toP1Cobordism.isGluing_self_cylinder hβ hσ
  obtain ⟨q, h₀, h₁, hq⟩ :=
    W.toSpinBordism.exists_isGluing_of (cylinder T).toSpinBordism W.bordism h.1
  exact ⟨⟨W.bordism, W.p1Structure, W.p1_inCollar, W.p1_outCollar, q, h₀, h₁⟩, _, _,
    isGluing_iff.2 ⟨h, hq⟩, (equiv_of_homotopic W (P1Lift.homotopic_equivalence.refl _)
      (isPullback_id_of_outCollar W.bordism hσ hβ h.1 (exists_isProductSpin T.spin).choose_spec
        hq.2.1 hq.2.2) _ _ _ _).symm⟩

/-- The diffeomorphism of a mapping cylinder carries both structures. -/
theorem IsMappingCylinder.isPullback {W : SpinP1Bordism R S} (h : W.IsMappingCylinder f hf) :
    R.spin.IsPullback f S.spin univ ∧ R.p1Structure.IsPullback f S.p1Structure := by
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
  obtain ⟨β, q, h₀, -, h₂, -, hβ, hq, rfl⟩ := h
  refine ⟨?_, fun y u => ?_⟩
  · have e : R.spin = .comap hf hc S.spin := RigidSpinStructure.transport_injective <|
      PathTransport.ext' fun {a b} γ => by
        obtain ⟨a', b', δ, hδ, e⟩ := h₂ _ _ γ
        have hδ := fun t => ((isEndFrame_relabelIn_iff hf hc).1 (hδ t)).eq
          (isEndFrame_cylinderFrame_zero _)
        refine e.symm.trans ((q.transport.toFun_congr δ (((Path.refl _).prod (γ.map
          (OrientedFrameBundle.push hf hc).continuous)).map (cylinderFrame S.manifold).continuous)
          hδ).trans (hq.toFun_cylinderFrame _ _))
    exact e ▸ RigidSpinStructure.isPullback_comap hf hc _
  · obtain rfl : β = (P1Cobordism.cylinder S.toP1Surface).p1Structure :=
      P1Lift.ext_toFun (funext fun w => LinearMap.ext (hβ w))
    refine (h₀ y u).symm.trans (Eq.trans ?_ ((P1Cobordism.cylinder S.toP1Surface).restrict_inCollar
      (f y) (u.1, mfderiv (𝓡 2) (𝓡 2) f y u.2)))
    exact congrArg (fun v => (P1Cobordism.cylinder S.toP1Surface).p1Structure.toFun _ (0, v))
      (stableEndMap_comp_prodMap 1 y ((BordismB.cylinder
        S.manifold).isLocalDiffeomorph_inCollar.mdifferentiable (by simp) _)
        (f.mdifferentiable (by simp) y) u)

/-- Two mapping cylinders of one diffeomorphism represent the same morphism. -/
theorem IsMappingCylinder.equiv {W W' : SpinP1Bordism R S} (h : W.IsMappingCylinder f hf)
    (h' : W'.IsMappingCylinder f hf) : W.Equiv W' := by
  obtain ⟨β, q, h₀, h₁, h₂, h₃, hβ, hq, rfl⟩ := h
  obtain ⟨β', q', h₀', h₁', h₂', h₃', hβ', hq', rfl⟩ := h'
  obtain rfl : β = β' := P1Lift.ext_toFun (funext fun w => LinearMap.ext fun u =>
    (hβ w u).trans (hβ' w u).symm)
  obtain ⟨u, hu, he⟩ := hq'.exists_gauge two_pos hq
  have e : q.IsPullback id q' (BordismB.cylinder S.manifold).endFrames :=
    RigidSpinStructure.isPullback_id_iff.2 ⟨u, fun a ha => by
      rcases ha with ⟨p, hp⟩ | ⟨p, hp⟩
      · rw [hp.eq (isEndFrame_cylinderFrame_zero p), hu]
      · rw [hp.eq (isEndFrame_cylinderFrame_one p), hu], RigidSpinStructure.transport_injective he⟩
  exact equiv_of_homotopic (⟨_, β, h₀, h₁, q, h₂, h₃⟩ : SpinP1Bordism R S)
    (P1Lift.homotopic_equivalence.refl β) (e.mono (endFrames_relabelIn_subset hf)) h₀' h₁' h₂' h₃'

/-- A mapping cylinder, its incoming end read through a diffeomorphism. -/
theorem IsMappingCylinder.relabelIn {g : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    {hg : S.manifold.orientation.Preserves T.manifold.orientation g} {W : SpinP1Bordism S T}
    (h : W.IsMappingCylinder g hg) (hf : R.manifold.orientation.Preserves S.manifold.orientation f)
    (h') {hfg} : (W.relabelIn f hf h').IsMappingCylinder (f.trans g) hfg := by
  obtain ⟨β, q, h₀, h₁, h₂, h₃, hβ, hq, rfl⟩ := h
  exact ⟨β, q, _, _, _, _, hβ, hq, rfl⟩

/-- The product cylinder, its incoming end read through `f`, is the mapping cylinder of `f`. -/
theorem isMappingCylinder_relabelIn_cylinder
    (hf : R.manifold.orientation.Preserves S.manifold.orientation f) (h) :
    ((cylinder S).relabelIn f hf h).IsMappingCylinder f hf :=
  (isMappingCylinder_cylinder S).relabelIn hf h

/-- **Gluing the mapping cylinder of `f` to a bordism** reads the incoming end of the bordism
through `f`. -/
theorem IsMappingCylinder.equiv_relabelIn {C : SpinP1Bordism R S} (h : C.IsMappingCylinder f hf)
    {W : SpinP1Bordism S T} {X : SpinP1Bordism R T} {j₁ j₂} (e : C.IsGluing W X j₁ j₂) :
    X.Equiv (W.relabelIn f hf h.isPullback) := by
  obtain ⟨Y, k₁, k₂, hY, hYW⟩ := exists_isGluing_cylinder W
  exact (e.equiv_of_equiv (hY.relabelIn h.isPullback)
    (h.equiv (isMappingCylinder_relabelIn_cylinder hf h.isPullback)) (.refl W)).trans
    (hYW.relabelIn h.isPullback)

/-- **Mapping cylinders compose as the diffeomorphisms do.** -/
theorem IsMappingCylinder.equiv_of_isGluing
    {g : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    {hg : S.manifold.orientation.Preserves T.manifold.orientation g} {W₁ : SpinP1Bordism R S}
    {W₂ : SpinP1Bordism S T} {X W : SpinP1Bordism R T} {j₁ j₂} (h₁ : W₁.IsMappingCylinder f hf)
    (h₂ : W₂.IsMappingCylinder g hg) (e : W₁.IsGluing W₂ X j₁ j₂) {hfg}
    (h : W.IsMappingCylinder (f.trans g) hfg) : X.Equiv W :=
  (h₁.equiv_relabelIn e).trans ((h₂.relabelIn hf h₁.isPullback).equiv h)

end SpinP1Bordism

end BordismB
