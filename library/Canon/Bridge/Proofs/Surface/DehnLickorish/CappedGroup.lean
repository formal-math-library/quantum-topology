/-
The group of homeomorphisms of the capped surface coming from a subgroup of classes.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Lemmas.Surface.PointPush.ContinuousPush
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CapRegion

/-!
# The capped group

For a subgroup of the mapping class group, the capped group consists of the homeomorphisms of the
capped surface which are isotopic, the two new points fixed, to the capped map of a member of the
subgroup that is the identity near the curve. It holds the twist along every band whose middle
strip avoids the new points and whose core comes from a curve with its twist in the subgroup.

## Main results

* `Canon.SimpleClosedCurve.CutAndCap.cappedGroup`;
* `Canon.SimpleClosedCurve.CutAndCap.twistHomeomorph_mem_cappedGroup`.
-/

noncomputable section

open Set Function Filter
open scoped Topology ContDiff Manifold unitInterval

namespace Canon.SimpleClosedCurve.CutAndCap

open Homeomorph (fixing IsotopicThrough)

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}
  (c : γ.CutAndCap) (H : Subgroup (MappingClassGroup S.orientation (∅ : Set S.carrier)))

/-- A capped map fixes the new points. -/
theorem capHom_mem_fixing (f : γ.germStabilizer) :
    (c.capHom f : c.surface.carrier ≃ₜ c.surface.carrier) ∈ fixing c.centres :=
  fun _ hz => capHom_apply_of_mem f hz

/-- The homeomorphisms isotopic, fixing the new points, to capped members of the subgroup. -/
def cappedGroup : Subgroup (c.surface.carrier ≃ₜ c.surface.carrier) where
  carrier := {u | ∃ f : γ.germStabilizer, MappingClassGroup.mk S.orientation ∅ f.1 ∈ H ∧
    IsotopicThrough (fixing c.centres) u (c.capHom f : c.surface.carrier ≃ₜ c.surface.carrier)}
  one_mem' := ⟨1, by simp, by simpa using IsotopicThrough.refl (one_mem _)⟩
  mul_mem' := fun ⟨f, hf, hu⟩ ⟨f', hf', hv⟩ =>
    ⟨f * f', by simpa using H.mul_mem hf hf', by simpa using hu.mul hv⟩
  inv_mem' := fun ⟨f, hf, hu⟩ =>
    ⟨f⁻¹, by simpa using H.inv_mem hf, by simpa using hu.inv⟩

variable {c H}

/-- The capped group fixes the new points. -/
theorem cappedGroup_le_fixing : c.cappedGroup H ≤ fixing c.centres :=
  fun _ ⟨_, _, hu⟩ => hu.mem_left

/-- A band missing the new points comes from a band off the curve. -/
theorem isAnnularBand_invFun_comp {e : ℝ × ℝ → c.surface.carrier} (he : IsAnnularBand (𝓡 2) e)
    (hoff : Set.range e ⊆ c.centresᶜ) : IsAnnularBand (𝓡 2) (c.invFun ∘ e) where
  contMDiff q :=
    (c.isLocalDiffeomorphAt_invFun (hoff ⟨q, rfl⟩)).contMDiffAt.comp q he.contMDiff.contMDiffAt
  periodic x s := congrArg c.invFun (he.periodic x s)
  injective_mod p q h :=
    he.injective_mod p q (c.rightInvOn.injOn (hoff ⟨p, rfl⟩) (hoff ⟨q, rfl⟩) h)
  bijective_mfderiv q := by
    have h := c.isLocalDiffeomorphAt_invFun (hoff ⟨q, rfl⟩)
    rw [mfderiv_comp q (h.mdifferentiableAt (by simp)) (he.contMDiff.mdifferentiableAt (by simp))]
    exact ((h.mfderivToContinuousLinearEquiv (by simp)).bijective).comp (he.bijective_mfderiv q)

/-- The twist along a band whose middle strip avoids the new points is in the capped group, if the
twists along the bands about the curve its core comes from are in the subgroup. -/
theorem twistHomeomorph_mem_cappedGroup {b : ℝ × ℝ → c.surface.carrier}
    (hb : IsAnnularBand (𝓡 2) b) (hoff : ∀ q : ℝ × ℝ, |q.2| ≤ 1 / 2 → b q ∉ c.centres)
    (hH : ∀ (e : ℝ × ℝ → S.carrier) (he : IsAnnularBand (𝓡 2) e),
      Set.range (fun x : ℝ => e (x, 0)) = Set.range (fun x : ℝ => c.invFun (b (x, 0))) →
        Band.twistClass S.orientation he 1 ∈ H) :
    Band.twistHomeomorph hb 1 ∈ c.cappedGroup H := by
  set sq : ℝ → ℝ := squeezeLine (1 / 2)
  set κ : ℝ → ℝ → ℝ := fun t s => (1 - Real.smoothTransition t) * s + Real.smoothTransition t * sq s
  have hsq : ContDiff ℝ ∞ sq := contDiff_squeezeLine _
  have hsq' : ∀ s, 0 < deriv sq s := fun s => by
    rw [show sq = fun s => (1 / 2) * (2 / Real.pi) * Real.arctan s from rfl,
      ((Real.hasDerivAt_arctan s).const_mul _).deriv]
    have := Real.pi_pos
    positivity
  have hκ : ∀ t, ContDiff ℝ ∞ (κ t) := fun t =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hsq)
  have hκ' : ∀ t s, 0 < deriv (κ t) s := fun t s => by
    have hd : HasDerivAt (κ t)
        ((1 - Real.smoothTransition t) * 1 + Real.smoothTransition t * deriv sq s) s :=
      ((hasDerivAt_id s).const_mul _).add
        (((hsq.differentiable (by simp) s).hasDerivAt).const_mul _)
    rw [hd.deriv]
    rcases (Real.smoothTransition.le_one t).eq_or_lt with h | h
    · simp [h, hsq']
    · have := mul_nonneg (Real.smoothTransition.nonneg t) (hsq' s).le
      linarith
  have hband : ∀ t, IsAnnularBand (𝓡 2) (b ∘ Prod.map id (κ t)) := fun t =>
    Band.isAnnularBand_comp_prod hb contDiff_id (fun _ => rfl) (fun x => by simp [deriv_id])
      (hκ t) (hκ' t)
  have hfam : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞
      fun p : ℝ × (ℝ × ℝ) => (b ∘ Prod.map id (κ p.1)) p.2 := by
    have hsmooth : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (p.2.1, κ p.1 p.2.2) := by
      have hs : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => Real.smoothTransition p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      exact (contDiff_fst.comp contDiff_snd).prodMk (((contDiff_const.sub hs).mul
        (contDiff_snd.comp contDiff_snd)).add (hs.mul (hsq.comp (contDiff_snd.comp contDiff_snd))))
    have h := hsmooth.contMDiff
    have h' := hb.contMDiff.comp h
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'
    exact h'
  -- all twists of the family fix the new points
  have hfix : ∀ (t : ℝ) (n : ℤ), Band.twistHomeomorph (hband t) n ∈ fixing c.centres := by
    intro t n z hz
    refine (Band.differential_twist_of_notMem (hband t) n (Band.isClosed_image_strip (hband t))
      ?_).1
    rintro ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
    refine hoff (u, κ t s) ?_ hz
    have h1 := (abs_squeezeLine_lt (show (0 : ℝ) < 1 / 2 by norm_num) s).le
    have h2 : |s| ≤ 1 / 2 := abs_le.2 hs
    show |(1 - Real.smoothTransition t) * s + Real.smoothTransition t * sq s| ≤ 1 / 2
    calc _ ≤ (1 - Real.smoothTransition t) * (1 / 2) + Real.smoothTransition t * (1 / 2) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
          · rw [abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one t))]
            exact mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (Real.smoothTransition.le_one t))
          · rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
            exact mul_le_mul_of_nonneg_left h1 (Real.smoothTransition.nonneg t)
      _ = 1 / 2 := by ring
  have hcont : Continuous fun p : ℝ × c.surface.carrier =>
      Band.twist (b ∘ Prod.map id (κ p.1)) 1 p.2 :=
    (Band.contMDiff_twist_family hfam hband 1).continuous
  have hiso : IsotopicThrough (fixing c.centres) (Band.twistHomeomorph (hband 0) 1)
      (Band.twistHomeomorph (hband 1) 1) :=
    Homeomorph.isotopicThrough_of_family
      (F := fun t : I => Band.twistHomeomorph (hband (t : ℝ)) 1)
      (hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      fun t => hfix t 1
  -- the narrow band comes from the surface
  have hone : ∀ q, (b ∘ Prod.map id (κ 1)) q ∉ c.centres := fun q => by
    refine hoff (q.1, κ 1 q.2) ?_
    show |(1 - Real.smoothTransition 1) * q.2 + Real.smoothTransition 1 * sq q.2| ≤ 1 / 2
    rw [Real.smoothTransition.one]
    simpa [sq] using (abs_squeezeLine_lt (show (0 : ℝ) < 1 / 2 by norm_num) q.2).le
  have he := isAnnularBand_invFun_comp (hband 1)
    (by rintro _ ⟨q, rfl⟩; exact hone q)
  have heoff : Set.range (c.invFun ∘ b ∘ Prod.map id (κ 1)) ⊆ γ.rangeᶜ := by
    rintro _ ⟨q, rfl⟩
    exact c.mapsTo_invFun (hone q)
  refine ⟨⟨_, twistDiffeo_mem_germStabilizer he heoff 1⟩, hH _ he ?_, ?_⟩
  · exact congrArg Set.range (funext fun x => congrArg c.invFun (congrArg b (Prod.ext rfl
      (by simp [κ, sq, squeezeLine_zero]))))
  have e0 : Band.twistHomeomorph (hband 0) 1 = Band.twistHomeomorph hb 1 := by
    refine Homeomorph.ext fun z => ?_
    show Band.twist (b ∘ Prod.map id (κ 0)) 1 z = Band.twist b 1 z
    rw [show b ∘ Prod.map id (κ 0) = b from funext fun q => congrArg b (Prod.ext rfl (by simp [κ]))]
  have e1 : Band.twistHomeomorph (hband 1) 1 = (c.capHom
      ⟨_, twistDiffeo_mem_germStabilizer he heoff 1⟩ : c.surface.carrier ≃ₜ c.surface.carrier) := by
    rw [capHom_twistDiffeo he heoff 1]
    refine Homeomorph.ext fun z => ?_
    show Band.twist (b ∘ Prod.map id (κ 1)) 1 z = Band.twist (c.toFun ∘ c.invFun ∘ b ∘ _) 1 z
    rw [show c.toFun ∘ c.invFun ∘ b ∘ Prod.map id (κ 1) = b ∘ Prod.map id (κ 1) from
      funext fun q => c.rightInvOn (hone q)]
  rwa [e0, e1] at hiso

end Canon.SimpleClosedCurve.CutAndCap
