/-
A separating twist in a frame of a bordered surface, with the type of its curve.
-/
import Canon.Casson.Morita.Proofs.Core.Bridge
import Canon.Casson.Morita.Proofs.JohnsonKernel.TwistRealisation
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.Decomposition.TwistMappingClass
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BlockTwist
import Canon.Lemmas.Surface.IntervalCircle

/-!
# Separating twists in a frame and their types

In a frame of a surface with one boundary circle the positive twist about a separating curve is
conjugate to a fixed power `k` of the twist of the first `h` handles, where `h` is the genus of
the side of the curve away from the boundary.  The power is the same for all curves: it is the
intersection number of the two loops of a handle.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_handleTwist_of_intersection`,
  `FiniteTypeFoundations.MoritaCore.exists_handleTwist_of_separating`: the twist in the frame.
-/

open Set Topology Function AlgebraicTopology
open FundamentalGroup (mapOfEq circleLoop circleClass fromPath)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)
open Surface.AnnulusExtension (rescale)
open JohnsonKernel (preserves_rescale)

variable {g : ℕ} {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}

/-- **A separating twist in a frame** is conjugate to the `K`-th power of the twist of the first
`h` handles, where `h` is the genus of the side of its curve away from the boundary and `K` is the
intersection number of the two loops of a handle. -/
theorem exists_handleTwist_of_intersection (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (c : C(Circle, S)) (hc : c 1 = x₀) (hi : Injective c)
    (hr : range c = (𝓡∂ 2).boundary S) (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (γ : Path x₀ x₀) (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
    (hγc : fromPath (Path.Homotopic.Quotient.mk γ) =
      fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm)))
    (hE : E (fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) {K : ℤ}
    (hK : Q (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
        (Additive.ofMul (E.symm (FreeGroup.of (Sum.inl ⟨0, hg⟩)))))
      (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
        (Additive.ofMul (E.symm (FreeGroup.of (Sum.inr ⟨0, hg⟩))))) = K)
    {C : Set S} {φ : Surface.Mod o (∅ : Set S)} (hφ : Surface.IsPositiveDehnTwist o ∅ C φ)
    (hC : ∃ x ∈ C, ¬ _root_.IsPreconnected (connectedComponent x \ C)) :
    ∃ (q : wordStabilizer g) (h : ℕ) (hh : 0 + h ≤ g) (u : S → ℝ), Continuous u ∧
      {x | u x = 1 / 2} = C ∧ (∀ x ∈ (𝓡∂ 2).boundary S, u x < 1 / 2) ∧
      Surface.IsOfType {x | 1 / 2 ≤ u x} h 1 0 ∧
      frameHom o hx₀ E γ hγ hE φ = q * blockTwist 0 h hh ^ K * q⁻¹ := by
  subst hc
  have hEc : E (circleClass c) = Surface.surfaceRelator g :=
    ((congrArg E hγc).symm.trans hE)
  obtain ⟨b, h, f, hb, hsm, hpres, hmid, hbd, hfb, hfo, hfφ⟩ :=
    exists_band_height_of_isPositiveDehnTwist o hS hφ hC
  have hbij := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hpres
  have hfb' : ∀ p, ((f⁻¹ : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) (b p) =
      b (Surface.AnnulusTwist.twist 1 p) := fun p => by
    apply (f : S ≃ₜ S).injective
    rw [hfb, InvMemClass.coe_inv, ← Homeomorph.mul_apply, mul_inv_cancel, Homeomorph.one_apply,
      ← Homeomorph.mul_apply, ← Surface.AnnulusTwist.twist_add]
    simp [Surface.AnnulusTwist.twist_zero]
  have hfo' : ∀ x, x ∉ range b →
      ((f⁻¹ : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) x = x := fun x hx => by
    apply (f : S ≃ₜ S).injective
    rw [InvMemClass.coe_inv, ← Homeomorph.mul_apply, mul_inv_cancel, Homeomorph.one_apply,
      hfo x hx]
  -- the sub-band whose level `1 / 6` is the middle circle
  obtain ⟨f', hfb₁, hfo₁, hf'⟩ := Surface.AnnulusExtension.exists_twist_rescale o
    hb.isEmbedding.injective hsm hbij (disjoint_empty _) hfb' hfo'
    (α := 5 / 12) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hrs := Surface.AnnulusExtension.coe_rescale_snd (α := 5 / 12) (β := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  have hb' : BandTwist.IsHeight (b ∘ rescale (5 / 12) (1 / 2))
      fun x => (h x - 5 / 12) / (1 / 2) :=
    { isEmbedding := hb.isEmbedding.comp
        (Surface.AnnulusExtension.isEmbedding_rescale (by norm_num) (by norm_num) (by norm_num))
      continuous := (hb.continuous.sub continuous_const).div_const _
      apply_band := fun p => by
        simp only [comp_apply, hb.apply_band, hrs]
        ring
      mem_range := fun x hx => by
        obtain ⟨q, rfl⟩ := hb.mem_range x ⟨by linarith [hx.1], by linarith [hx.2]⟩
        simp only [hb.apply_band, mem_Icc] at hx
        obtain ⟨p, rfl⟩ := Surface.AnnulusExtension.mem_range_rescale (α := 5 / 12) (β := 1 / 2)
          (q := q) (by norm_num) (by linarith [hx.1]) (by linarith [hx.2])
        exact ⟨p, rfl⟩ }
  have hr' := Surface.AnnulusExtension.contMDiff_rescale (α := 5 / 12) (β := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hsm' := hsm.comp hr'
  have hpres' : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o
      (b ∘ rescale (5 / 12) (1 / 2)) := fun p =>
    Manifold.Orientation.PreservesAt.comp (hpres _)
      (preserves_rescale (by norm_num) (by norm_num) (by norm_num) p)
      (hsm.mdifferentiableAt (by simp)) (hr'.mdifferentiableAt (by simp))
  have hbij' := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hpres'
  have hbd' : ∀ x ∈ (𝓡∂ 2).boundary S, (h x - 5 / 12) / (1 / 2) ≤ 0 := fun x hx => by
    linarith [hbd x hx]
  -- the frame of the two sides
  let δA : C(Circle, {x | (h x - 5 / 12) / (1 / 2) ≤ 1 / 6}) :=
    ⟨fun z => ⟨c z, (hbd' _ (hr ▸ mem_range_self z)).trans (by norm_num)⟩,
      c.continuous.subtype_mk _⟩
  have hδi : Injective δA := fun z w hzw => hi (congrArg Subtype.val hzw)
  obtain ⟨n, m, e, ς, P, rfl, htype, heR, -, hς, hχ, htw⟩ :=
    BandTwist.exists_separating_frame o hS hb' hsm' hbij' hbd' δA hδi
      fun z => hr ▸ mem_range_self z
  obtain ⟨n', m', -, -, hA⟩ := BandTwist.exists_types_of_height o hS hb' hsm' hbij' hbd'
  have : PathConnectedSpace {x | (h x - 5 / 12) / (1 / 2) ≤ 1 / 6} := hA.pathConnectedSpace
  have hkς := BandTwist.sign_eq_intersection o hS hb' hsm' hpres' hbd' δA hδi hr E hEc Q hQ
    ⟨0, hg⟩ hK ς P hς hχ
  let q : wordStabilizer (n + m) := ⟨(e.trans E : Aut (n + m)), by
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, MulEquiv.trans_apply, heR]
    exact hEc⟩
  refine ⟨q, n, by omega, h, hb.continuous, ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [← hmid]
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := hb.mem_range x (by
        rw [show h x = 1 / 2 from hx]
        norm_num)
      exact ⟨p, (hb.apply_band p).symm.trans hx, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hb.apply_band p).trans hp
  · linarith [hbd x hx]
  · have hset : {x | 1 / 2 ≤ h x} = {x | 1 / 6 ≤ (h x - 5 / 12) / (1 / 2)} := by
      ext x
      change 1 / 2 ≤ h x ↔ 1 / 6 ≤ (h x - 5 / 12) / (1 / 2)
      constructor <;> intro hx <;> linarith
    rw [hset]
    exact htype
  · -- in the frame `e` the inverse twist is a power of the twist of the first handles
    have hfb₂ : ∀ p, ((f' : S ≃ₜ S) : C(S, S)) ((b ∘ rescale (5 / 12) (1 / 2)) p) =
        (b ∘ rescale (5 / 12) (1 / 2))
          (Surface.AnnulusTwist.twist ((1 : ℤ) : ℝ) p) := fun p => by
      rw [Int.cast_one]
      exact hfb₁ p
    obtain ⟨hfirst, hlast⟩ := htw 1 _ hfb₂ hfo₁ (f'.2.1.2 (c 1) hx₀)
    rw [mul_one, hkς] at hfirst
    have hinv : frameHom o hx₀ E γ hγ hE φ⁻¹ = q * handleTwist n m ^ (-K) * q⁻¹ := by
      rw [show φ⁻¹ = QuotientGroup.mk f' by rw [hf', QuotientGroup.mk_inv, hfφ]]
      refine Subtype.ext (MulEquiv.ext fun x => ?_)
      rw [frameHom_mk, Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply, MulAut.mul_apply]
      obtain ⟨w, hw⟩ := e.surjective (E.symm x)
      rw [show ((q⁻¹ : wordStabilizer (n + m)) : Aut (n + m)) x = w from
        (MulEquiv.symm_apply_eq _).2 (by
          rw [MulEquiv.trans_apply, hw, MulEquiv.apply_symm_apply]), ← hw]
      exact congrArg E (apply_frame_eq_handleTwist _ e _ hfirst hlast w)
    rw [map_inv, inv_eq_iff_eq_inv, handleTwist_eq_blockTwist] at hinv
    rw [hinv]
    group

/-- **A separating twist in a frame**: it is conjugate to the `k`-th power of the twist of the
first `h` handles, `h` the genus of the side of its curve away from the boundary. -/
theorem exists_handleTwist_of_separating (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (c : C(Circle, S)) (hc : c 1 = x₀) (hi : Injective c)
    (hr : range c = (𝓡∂ 2).boundary S) (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (γ : Path x₀ x₀) (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
    (hγc : fromPath (Path.Homotopic.Quotient.mk γ) =
      fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm)))
    (hE : E (fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g) :
    ∃ k : ℤ, ∀ (C : Set S) (φ : Surface.Mod o (∅ : Set S)),
      Surface.IsPositiveDehnTwist o ∅ C φ →
      (∃ x ∈ C, ¬ _root_.IsPreconnected (connectedComponent x \ C)) →
      ∃ (q : wordStabilizer g) (h : ℕ) (hh : 0 + h ≤ g) (u : S → ℝ), Continuous u ∧
        {x | u x = 1 / 2} = C ∧ (∀ x ∈ (𝓡∂ 2).boundary S, u x < 1 / 2) ∧
        Surface.IsOfType {x | 1 / 2 ≤ u x} h 1 0 ∧
        frameHom o hx₀ E γ hγ hE φ = q * blockTwist 0 h hh ^ k * q⁻¹ := by
  subst hc
  obtain ⟨Q, hQ, -, -⟩ := hS.exists_isHomologyIntersectionForm_of_boundaryWord o c hi hr rfl E
    ((congrArg E hγc).symm.trans hE)
  exact ⟨_, fun C φ hφ hC =>
    exists_handleTwist_of_intersection hS hg hx₀ c rfl hi hr E γ hγ hγc hE hQ rfl hφ hC⟩

end FiniteTypeFoundations.MoritaCore
