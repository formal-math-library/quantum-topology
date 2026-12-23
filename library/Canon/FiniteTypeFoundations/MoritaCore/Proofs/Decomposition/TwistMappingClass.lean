import Canon.FiniteTypeFoundations.MoritaCore.Proofs.Decomposition.TwistSideFrame
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.Decomposition.TwistSign
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.HandleTwist
import Canon.Lemmas.FiniteTypeFoundations.Regluing.SeparatingSide
import Canon.Lemmas.FiniteTypeFoundations.Torelli.SeparatingTwist
import Canon.Lemmas.Skein.BigonRotation
import Canon.Lemmas.Surface.TorusOrientation

/-!
# A separating twist is a handle twist

On a surface with one boundary circle let `φ` be the positive twist about a separating curve.  It
has a band and a height function which is small at the boundary; and a map that conjugates the
first handles of a frame by a power of their relator and fixes the others is that power of the
twist of these handles.

## Main results

* `FiniteTypeFoundations.exists_band_height_of_isPositiveDehnTwist`: the band and the height;
* `FiniteTypeFoundations.apply_frame_eq_handleTwist`: the twist in a frame.
-/

open Set Topology Function TopologicalSpace Surface FundamentalGroup CategoryTheory
  AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open BandTwist SeparatingFrame MoritaCore

/-- The profile of the annulus twist is symmetric about the middle height. -/
theorem profile_one_sub (t : ℝ) :
    AnnulusTwist.profile (1 - t) = 1 - AnnulusTwist.profile t := by
  have hd := Real.smoothTransition.pos_denom (3 * t - 1)
  simp only [AnnulusTwist.profile, Real.smoothTransition,
    show 3 * (1 - t) - 1 = 1 - (3 * t - 1) by ring, sub_sub_cancel]
  rw [eq_sub_iff_add_eq, add_comm (expNegInvGlue (1 - (3 * t - 1))), ← add_div, add_comm,
    div_self hd.ne']

/-- The half turn of the annulus: it reverses the circle and the height. -/
def annulusHalfTurn (p : Circle × Icc (0 : ℝ) 1) : Circle × Icc (0 : ℝ) 1 :=
  (p.1⁻¹, Skein.Bigon.flip p.2)

/-- The half turn is an involution. -/
theorem annulusHalfTurn_involutive : Involutive annulusHalfTurn := fun p =>
  Prod.ext (inv_inv p.1) (Skein.Bigon.flip_flip p.2)

/-- The half turn is smooth. -/
theorem contMDiff_annulusHalfTurn :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ annulusHalfTurn :=
  ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk
    (Skein.Bigon.contMDiff_flip.comp contMDiff_snd)

/-- The half turn keeps the orientation of the annulus. -/
theorem preserves_annulusHalfTurn :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) annulusHalfTurn := by
  intro p
  have h := Manifold.Orientation.PreservesAt.prodMap
    (Surface.reverses_circleOrientation_inv p.1) (Skein.Bigon.preservesAt_flip p.2)
    ((contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero)
    (Skein.Bigon.contMDiff_flip.mdifferentiableAt (by simp))
  rw [Manifold.Orientation.neg_prod_neg] at h
  exact h

/-- The half turn commutes with the twists by whole turns. -/
theorem twist_annulusHalfTurn (s : ℤ) (p : Circle × Icc (0 : ℝ) 1) :
    AnnulusTwist.twist s (annulusHalfTurn p) = annulusHalfTurn (AnnulusTwist.twist s p) := by
  rw [AnnulusTwist.twist_apply, AnnulusTwist.twist_apply]
  refine Prod.ext ?_ rfl
  change p.1⁻¹ * Circle.exp (2 * Real.pi * (s : ℝ) * AnnulusTwist.profile (1 - (p.2 : ℝ))) =
    (p.1 * Circle.exp (2 * Real.pi * (s : ℝ) * AnnulusTwist.profile p.2))⁻¹
  rw [profile_one_sub, mul_inv, mul_sub, mul_one, Circle.exp_sub,
    show 2 * Real.pi * (s : ℝ) = s * (2 * Real.pi) by ring, Circle.exp_int_mul_two_pi, one_div]

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- The band of a positive twist about a separating curve can be chosen with the curve as its
middle circle and with a height which is at most `0` on the boundary. -/
theorem exists_band_height_of_isPositiveDehnTwist (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : IsOfType S g 1 0) {c : Set S} {φ : Mod o (∅ : Set S)}
    (hφ : IsPositiveDehnTwist o ∅ c φ)
    (hc : ∃ x ∈ c, ¬ IsPreconnected (connectedComponent x \ c)) :
    ∃ (b : Circle × Icc (0 : ℝ) 1 → S) (h : S → ℝ) (f : diffeoGroup o (∅ : Set S)),
      IsHeight b h ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b ∧
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
      b '' {p | (p.2 : ℝ) = 1 / 2} = c ∧ (∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0) ∧
      (∀ p, (f : S ≃ₜ S) (b p) = b (AnnulusTwist.twist ((-1 : ℤ) : ℝ) p)) ∧
      (∀ x, x ∉ range b → (f : S ≃ₜ S) x = x) ∧
      (QuotientGroup.mk f : Mod o (∅ : Set S)) = φ := by
  obtain ⟨e, f₀, he, hsm, hpres, -, hec, hfe, hfo, hf₀⟩ := hφ
  have : PathConnectedSpace S := hS.pathConnectedSpace
  have : CompactSpace S := hS.compactSpace
  have : MetrizableSpace S := Manifold.metrizableSpace (𝓡∂ 2) S
  obtain ⟨x, -, hx⟩ := hc
  rw [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_sdiff, ← hec] at hx
  have hbij := AnnulusExtension.bijective_mfderiv_of_preserves hpres
  obtain ⟨h, hcont, hhe, hrange⟩ := exists_height_of_separating he hsm hbij hx
  have hfe' : ∀ p, ((f₀⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) (e p) =
      e (AnnulusTwist.twist ((-1 : ℤ) : ℝ) p) := fun p => by
    apply (f₀ : S ≃ₜ S).injective
    rw [hfe, InvMemClass.coe_inv, ← Homeomorph.mul_apply, mul_inv_cancel, Homeomorph.one_apply,
      ← Homeomorph.mul_apply, ← AnnulusTwist.twist_add]
    simp [AnnulusTwist.twist_zero]
  have hfo' : ∀ x, x ∉ range e → ((f₀⁻¹ : diffeoGroup o (∅ : Set S)) : S ≃ₜ S) x = x :=
    fun x hx => by
      apply (f₀ : S ≃ₜ S).injective
      rw [InvMemClass.coe_inv, ← Homeomorph.mul_apply, mul_inv_cancel, Homeomorph.one_apply,
        hfo x hx]
  have hfφ : (QuotientGroup.mk f₀⁻¹ : Mod o (∅ : Set S)) = φ := by
    rw [QuotientGroup.mk_inv, hf₀, inv_inv]
  -- the boundary avoids the open band
  have havoid : ∀ x ∈ (𝓡∂ 2).boundary S, h x ∉ Ioo (0 : ℝ) 1 := fun x hx hI => by
    obtain ⟨p, rfl⟩ := hrange x (Ioo_subset_Icc_self hI)
    rw [hhe] at hI
    have hp := AnnulusExtension.isInteriorPoint_annulus hI.1 hI.2
    obtain ⟨Φ, hΦ, hEq⟩ := AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint hsm hp
      (hbij p)
    exact ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx)
      ((IsLocalDiffeomorphAt.isInteriorPoint_iff (n := ∞) (by simp)
        (⟨Φ, hΦ, hEq⟩ : IsLocalDiffeomorphAt _ _ ∞ e p)).1 hp)
  by_cases hle : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0
  · exact ⟨e, h, f₀⁻¹, ⟨he, hcont, hhe, hrange⟩, hsm, hpres, hec, hle, hfe', hfo', hfφ⟩
  push Not at hle
  obtain ⟨a, ha, ha0⟩ := hle
  have hge : ∀ x ∈ (𝓡∂ 2).boundary S, 1 ≤ h x := fun x hx => by
    by_contra hlt
    have h0 : h x ≤ 0 := by
      by_contra h0
      exact havoid x hx ⟨not_le.1 h0, not_le.1 hlt⟩
    have h1 : 1 ≤ h a := by
      by_contra h1
      exact havoid a ha ⟨ha0, not_le.1 h1⟩
    obtain ⟨y, hy, hyh⟩ := ((Regluing.isPreconnected_boundary hS).image h
      hcont.continuousOn).Icc_subset (mem_image_of_mem h hx) (mem_image_of_mem h ha)
      (show (1 / 2 : ℝ) ∈ Icc (h x) (h a) from ⟨by linarith, by linarith⟩)
    exact havoid y hy (by rw [hyh]; norm_num)
  have hturn : Continuous annulusHalfTurn := contMDiff_annulusHalfTurn.continuous
  let T : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 :=
    ⟨annulusHalfTurn_involutive.toPerm _, hturn, hturn⟩
  have hrg : range (e ∘ annulusHalfTurn) = range e :=
    annulusHalfTurn_involutive.surjective.range_comp e
  have hmid : (e ∘ annulusHalfTurn) '' {p | (p.2 : ℝ) = 1 / 2} = c := by
    rw [image_comp, annulusHalfTurn_involutive.image_eq_preimage_symm, ← hec]
    refine congrArg (e '' ·) (Set.ext fun p => ?_)
    change 1 - (p.2 : ℝ) = 1 / 2 ↔ (p.2 : ℝ) = 1 / 2
    constructor <;> intro hp <;> linarith
  refine ⟨e ∘ annulusHalfTurn, fun x => 1 - h x, f₀⁻¹,
    ⟨he.comp T.isEmbedding, continuous_const.sub hcont, fun p => ?_, fun x hx => ?_⟩,
    hsm.comp contMDiff_annulusHalfTurn, fun p => ?_, hmid, fun x hx => by linarith [hge x hx],
    fun p => ?_, fun x hx => hfo' x (hrg ▸ hx), hfφ⟩
  · change 1 - h (e _) = _
    rw [hhe]
    exact sub_sub_cancel 1 _
  · rw [hrg]
    exact hrange x ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · exact Manifold.Orientation.PreservesAt.comp (hpres _) (preserves_annulusHalfTurn p)
      (hsm.mdifferentiableAt (by simp))
      (contMDiff_annulusHalfTurn.mdifferentiableAt (by simp))
  · rw [comp_apply, hfe', twist_annulusHalfTurn]
    rfl

/-- A map which conjugates the first handles of a frame by a power of their relator and fixes
the others is that power of the twist of these handles. -/
theorem apply_frame_eq_handleTwist {P : Type*} [Group P] {n m : ℕ} (F : P →* P)
    (e : FreeGroup (Fin (n + m) ⊕ Fin (n + m)) ≃* P) (k : ℤ)
    (hfirst : ∀ a, F (e (firstHandles n m a)) =
      e (firstHandles n m (surfaceRelator n ^ k * a * (surfaceRelator n ^ k)⁻¹)))
    (hlast : ∀ a, F (e (lastHandles n m a)) = e (lastHandles n m a))
    (w : FreeGroup (Fin (n + m) ⊕ Fin (n + m))) :
    F (e w) = e (((handleTwist n m ^ k : Surface.Johnson.wordStabilizer (n + m)) :
      MoritaCore.Aut (n + m)) w) := by
  have hH : ((handleTwist n m ^ k : Surface.Johnson.wordStabilizer (n + m)) :
      MoritaCore.Aut (n + m)) = addHandlesAut n m (MulAut.conj (surfaceRelator n ^ k)) := by
    rw [Subgroup.coe_zpow, map_zpow MulAut.conj, map_zpow]
    rfl
  rw [hH]
  refine DFunLike.congr_fun (f := F.comp e.toMonoidHom)
    (g := e.toMonoidHom.comp (addHandlesAut n m
      (MulAut.conj (surfaceRelator n ^ k))).toMonoidHom) (FreeGroup.ext_hom _ _ fun a => ?_) w
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, addHandlesAut_of]
  rcases a with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have h1 := hfirst (FreeGroup.of (Sum.inl i))
    simp only [addImages, Sum.elim_inl, Fin.addCases_left]
    exact h1
  · have h1 := hlast (FreeGroup.of (Sum.inl i))
    simpa [addImages] using h1
  · have h1 := hfirst (FreeGroup.of (Sum.inr i))
    simp only [addImages, Sum.elim_inr, Fin.addCases_left]
    exact h1
  · have h1 := hlast (FreeGroup.of (Sum.inr i))
    simpa [addImages] using h1

end FiniteTypeFoundations
