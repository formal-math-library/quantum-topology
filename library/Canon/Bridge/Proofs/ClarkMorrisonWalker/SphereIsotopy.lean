import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Knot.LinkIsotopy
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.IsotopyComposition
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.IsotopyLaws

/-!
# Isotopies of links in the three-sphere with periods `2π` and one

A link of the three-sphere with components of period `2π`, read in `ℝ⁴` with period one, is a
`Canon.SphereLink`, and an isotopy of oriented links of the sphere is a `Canon.SphereIsotopy`.
Isotopic isotopies, rests and composites go to the same.

## Main definitions

* `Knot.Link.toSphereLink`, `Knot.Link.ofSphereLink`, `Knot.Link.Isotopy.toSphereIsotopy`.

## Main results

* `Knot.Link.toSphereLink_toSphere`, `Knot.Link.bijective_toSphereLink`;
* `Knot.Link.Isotopy.isIsotopic_toSphereIsotopy`, `Knot.Link.Isotopy.toSphereIsotopy_refl`,
  `Knot.Link.Isotopy.toSphereIsotopy_trans`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Real Metric

namespace Knot.Link

variable {n : ℕ}

private theorem factDim : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A link of the three-sphere read in `ℝ⁴` with components of period one. -/
def toSphereLink (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Canon.SphereLink where
  numComponents := n
  curve i t := (L i (2 * π * t) : EuclideanSpace ℝ (Fin 4))
  norm_curve i t := mem_sphere_zero_iff_norm.1 (L i _).2
  smooth i :=
    haveI := factDim
    (L.contDiff_coe_sphere i).comp (contDiff_const.mul contDiff_id)
  periodic i t := by
    simp only [mul_add, mul_one]
    exact congrArg Subtype.val (L.periodic i _)
  deriv_ne_zero i t := by
    have := factDim
    rw [deriv_curve_comp_const_mul (fun s => (L i s : EuclideanSpace ℝ (Fin 4)))]
    exact smul_ne_zero (by positivity) (Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      ((L.contMDiff i).mdifferentiableAt (by simp)) (L.mfderiv_ne_zero i _))
  eq_imp i j s t h := by
    obtain ⟨hij, k, hk⟩ := L.injective (Subtype.ext h : L i (2 * π * s) = _)
    refine ⟨hij, -k, mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) ?_⟩
    push_cast
    linarith

@[simp] theorem toSphereLink_curve (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (i : Fin n) (t : ℝ) : L.toSphereLink.curve i t = (L i (2 * π * t) : EuclideanSpace ℝ (Fin 4)) :=
  rfl

/-- A link of space goes to the same link of the sphere either way. -/
theorem toSphereLink_toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toSphere.toSphereLink = L.toPeriodOne.toSphereLink := by
  unfold toSphereLink Canon.Link.toSphereLink
  simp only [toSphereThree_eq_stereoInv]
  rfl

/-- A link of `ℝ⁴` in the unit sphere as a link of the sphere with components of period `2π`. -/
def ofSphereLink (M : Canon.SphereLink) :
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) M.numComponents :=
  haveI := factDim
  { toFun := fun i t => ⟨M.curve i ((2 * π)⁻¹ * t),
      mem_sphere_zero_iff_norm.2 (M.norm_curve i _)⟩
    contMDiff' := fun i => ContMDiff.codRestrict_sphere
      (contMDiff_iff_contDiff.2 ((M.smooth i).comp (contDiff_const.mul contDiff_id))) _
    periodic' := fun i t => Subtype.ext <| by
      show M.curve i ((2 * π)⁻¹ * (t + 2 * π)) = M.curve i ((2 * π)⁻¹ * t)
      rw [mul_add, inv_mul_cancel₀ (show 2 * π ≠ 0 by positivity)]
      exact M.periodic i _
    mfderiv_ne_zero' := fun i t => Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
      ((ContMDiff.codRestrict_sphere (n := 3) (contMDiff_iff_contDiff.2
        ((M.smooth i).comp (contDiff_const.mul contDiff_id))) _).mdifferentiableAt
          (by simp : (∞ : ℕ∞ω) ≠ 0))
      (by
        rw [deriv_curve_comp_const_mul (M.curve i)]
        exact smul_ne_zero (by positivity) (M.deriv_ne_zero i _))
    injective' := fun i j s t h => by
      obtain ⟨hij, k, hk⟩ := M.eq_imp _ _ _ _ (congrArg Subtype.val h)
      refine ⟨hij, -k, ?_⟩
      field_simp at hk
      push_cast
      linarith }

/-- The two kinds of links of the sphere correspond. -/
theorem bijective_toSphereLink : Function.Bijective
    fun Z : Σ n, Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n => Z.2.toSphereLink := by
  refine ⟨Function.LeftInverse.injective (g := fun M => ⟨_, ofSphereLink M⟩) fun Z => ?_,
    fun M => ⟨⟨_, ofSphereLink M⟩, ?_⟩⟩
  · obtain ⟨n, L⟩ := Z
    refine congrArg (Sigma.mk n) (Link.ext fun i t => Subtype.ext ?_)
    show (L i (2 * π * ((2 * π)⁻¹ * t)) : EuclideanSpace ℝ (Fin 4)) = L i t
    rw [mul_inv_cancel_left₀ (show 2 * π ≠ 0 by positivity)]
  · obtain ⟨m, c, h₀, h₁, h₂, h₃, h₄⟩ := M
    show toSphereLink _ = _
    unfold toSphereLink
    congr 1
    funext i t
    show c i ((2 * π)⁻¹ * (2 * π * t)) = c i t
    rw [inv_mul_cancel_left₀ (show 2 * π ≠ 0 by positivity)]

namespace Isotopy

variable {L L' L'' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- An isotopy of oriented links of the sphere read with period one. -/
def toSphereIsotopy (f : Isotopy L L') :
    Canon.SphereIsotopy L.toSphereLink L'.toSphereLink where
  curve i s := (f.toFun s).toSphereLink.curve i
  norm_curve i s := (f.toFun s).toSphereLink.norm_curve i
  smooth i :=
    haveI := factDim
    (IsSmoothFamily.contDiff_coe_sphere (F := f.toFun) f.contMDiff' i).comp
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  periodic i s := (f.toFun s).toSphereLink.periodic i
  deriv_ne_zero i s := (f.toFun s).toSphereLink.deriv_ne_zero i
  eq_imp i j s := (f.toFun s).toSphereLink.eq_imp i j
  start_eq i s hs := by
    obtain ⟨ε, hε, h⟩ := f.start'
    rw [h s (lt_of_le_of_lt hs hε)]
  component := f.endPerm
  reparam i :=
    { toFun := fun t => f.endParam i (2 * π * t) / (2 * π)
      smooth := ((f.endParam_spec i).1.comp (contDiff_const.mul contDiff_id)).div_const _
      deriv_pos := fun t => by
        rw [deriv_div_const, deriv_comp_mul_left, smul_eq_mul]
        have := (f.endParam_spec i).2.1 (2 * π * t)
        positivity
      map_add_one := fun t => by
        rw [mul_add, mul_one, (f.endParam_spec i).2.2.1, add_div,
          div_self (show 2 * π ≠ 0 by positivity)] }
  final_eq i s t hs := by
    obtain ⟨ε, hε, h⟩ := f.finish'
    rw [h s (by linarith)]
    show ((f.toFun 1 i (2 * π * t)) : EuclideanSpace ℝ (Fin 4)) =
      L' (f.endPerm i) (2 * π * (f.endParam i (2 * π * t) / (2 * π)))
    rw [(f.endParam_spec i).2.2.2, mul_div_cancel₀ _ (show 2 * π ≠ 0 by positivity)]

/-- In a smooth family of isotopies the numbering at the end does not vary. -/
theorem endPerm_eq {F : ℝ → Isotopy L L'}
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
      fun p : ℝ × ℝ × ℝ => (F p.1).toFun p.2.1 i p.2.2) (u v : ℝ) :
    (F u).endPerm = (F v).endPerm := by
  classical
  refine Equiv.ext fun i => ?_
  have hc : Continuous fun w : ℝ => (F w).toFun 1 i 0 :=
    (hF i).continuous.comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const) :
        Continuous fun w : ℝ => (w, (1 : ℝ), (0 : ℝ)))
  have hclosed : ∀ j, IsClosed (range (L' j)) := fun j =>
    ((L'.periodic j).compact_of_continuous (by positivity)
      (L'.contMDiff j).continuous).isClosed
  have hmem : ∀ w j, (F w).endPerm i = j ↔ (F w).toFun 1 i 0 ∈ range (L' j) := fun w j => by
    rw [((F w).endParam_spec i).2.2.2]
    exact ⟨fun h => h ▸ mem_range_self _, fun ⟨t, ht⟩ => (L'.injective ht).1.symm⟩
  have hloc : IsLocallyConstant fun w => (F w).endPerm i := by
    refine IsLocallyConstant.iff_isOpen_fiber.2 fun j => ?_
    have e : {w | (F w).endPerm i = j}ᶜ =
        ⋃ k : {k // k ≠ j}, (fun w => (F w).toFun 1 i 0) ⁻¹' range (L' k.1) := by
      ext w
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_preimage, ← hmem]
      exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨k, hk⟩ => hk.symm ▸ k.2⟩
    rw [show (fun w => (F w).endPerm i) ⁻¹' {j} = {w | (F w).endPerm i = j} from rfl,
      ← isClosed_compl_iff, e]
    exact isClosed_iUnion_of_finite fun k => (hclosed k.1).preimage hc
  exact hloc.apply_eq_of_preconnectedSpace u v

/-- Isotopic isotopies are isotopic with period one. -/
theorem isIsotopic_toSphereIsotopy {f g : Isotopy L L'} (h : f.IsIsotopic g) :
    f.toSphereIsotopy.IsIsotopic g.toSphereIsotopy := by
  obtain ⟨F, rfl, rfl, hF⟩ := h
  have := factDim
  refine ⟨fun u => (F u).toSphereIsotopy, rfl, rfl, fun u => endPerm_eq hF u 0, fun i => ?_⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun p : ℝ × ℝ × ℝ => ((F p.1).toFun p.2.1 i p.2.2 : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_coe_sphere.comp (hF i)
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) ∞
      fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, 2 * π * p.2.2) :=
    contDiff_fst.contMDiff.prodMk ((contDiff_fst.comp contDiff_snd).contMDiff.prodMk
      (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contMDiff)
  exact (h1.comp h2).contDiff

/-- The isotopy that does not move is the rest. -/
theorem toSphereIsotopy_refl : (Isotopy.refl L).toSphereIsotopy.IsIsotopic
    (Canon.SphereIsotopy.refl L.toSphereLink) :=
  Canon.SphereIsotopy.isIsotopic_iff.2
    (Canon.SphereIsotopy.IsIsotopicIn.of_curve_eq rfl fun _ _ _ => mem_univ _)

/-- A composite is the composite with period one. -/
theorem toSphereIsotopy_trans (f : Isotopy L L') (g : Isotopy L' L'') :
    (f.trans g).toSphereIsotopy.IsIsotopic (f.toSphereIsotopy.trans g.toSphereIsotopy) := by
  refine Canon.SphereIsotopy.isIsotopic_iff.2
    (Canon.SphereIsotopy.IsIsotopicIn.of_curve_eq ?_ fun _ _ _ => mem_univ _)
  funext i s t
  show (((f.trans g).toFun s) i (2 * π * t) : EuclideanSpace ℝ (Fin 4)) =
    if s ≤ 1 / 2 then ((f.toFun (2 * s)) i (2 * π * t) : EuclideanSpace ℝ (Fin 4))
    else g.toFun (2 * s - 1) (f.endPerm i) (2 * π * (f.endParam i (2 * π * t) / (2 * π)))
  rw [mul_div_cancel₀ _ (show 2 * π ≠ 0 by positivity)]
  by_cases hs : s ≤ 1 / 2
  · rw [if_pos hs, f.trans_apply_of_le g hs]
  · rw [if_neg hs, f.trans_apply_of_gt g (not_le.1 hs) i _ ((f.endParam_spec i).2.2.2 _)]

end Isotopy

end Knot.Link

end
