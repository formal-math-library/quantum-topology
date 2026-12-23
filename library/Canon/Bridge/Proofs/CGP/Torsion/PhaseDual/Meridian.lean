/-
The values on meridians of the classes of a surgery presentation, read in space.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Gluing
import Canon.CGP.QuadraticLinking
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianSense
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianUnique
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension
import Canon.Other.Proofs.Manifold.Surgery.SpincPhase

/-!
# Meridian values of a presentation

The values of a class on the curves once round the components of a surgery tube are its values on
the positive meridians of a reading of the tube in space.  For the class `u` that is half of `w`
their lifts `β` give lifts `2 β` of the values of `w`, and the linking matrix carries these into
the even integers.

## Main results

* `Knot.Tube.SpaceReading.isMeridianLift`: lifts on the tube are lifts on the reading.
* `CGP.IsQuadraticLinkingValue.coe_two_mul_eq_of_half_eq`: lifts of a half.
* `CGP.IsQuadraticLinkingValue.IsPresentation.coe_two_mul_eq_copy`: the values on a copy.
* `CGP.IsQuadraticLinkingValue.exists_sum_two_mul_eq`: the even integers.
-/

noncomputable section

universe u

open scoped Manifold ContDiff Real Topology
open Set Function Metric AlgebraicTopology

namespace Knot.Tube.SpaceReading

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **Lifts on a tube are lifts on a reading.**  Numbers which lift the values of a class on the
curves once round the components in the tube of a surgery lift its values on the positive
meridians of a reading of the tube in space. -/
theorem isMeridianLift (S : T.SpaceReading) {o : Manifold.Orientation (𝓡 3) M}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ)
    {c : Canon.singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {a : Fin n → ℂ}
    (ha : ∀ (j : Fin n) (μ : C(Circle, M)), (∀ z, μ z = φ (T j (0, (z : ℂ)))) →
      c (Canon.loopHomologyClass μ) = QuotientAddGroup.mk (a j)) :
    S.link.IsMeridianLift (φ ∘ S.toDiffeo.symm) c fun i => a (S.index.symm i) := by
  intro i γ₁ γ₁' hγ₁ hγ₁'
  obtain ⟨j, rfl⟩ := S.index.surjective i
  simp only [Equiv.symm_apply_apply]
  obtain ⟨-, hT, -, -, -, he, -⟩ := id hφ
  have hout : ∀ x, x ∉ S.link.toLink.image →
      S.toDiffeo.symm (Canon.toSphereThree x) ∈ L.complement := fun x hx =>
    (L.mem_complement _).2 fun k b e => hx <| by
      have hc : Canon.toSphereThree (S.link.curve (S.index k) ((2 * π)⁻¹ * b)) =
          Canon.toSphereThree x := by
        rw [Knot.toSphereThree_eq_stereoInv, ← S.hasTubeFramings.1.core, S.stereoInv_tube,
          compressDisc_zero, T.core, mul_inv_cancel_left₀ (by positivity), e,
          Diffeomorph.apply_symm_apply, Knot.toSphereThree_eq_stereoInv]
      exact mem_iUnion.2 ⟨S.index k, _, Canon.toSphereThree_injective hc⟩
  let J : C(↥(S.link.toLink.image)ᶜ, M) :=
    ⟨fun x => φ (S.toDiffeo.symm (Canon.toSphereThree x)),
      he.continuous.comp ((S.toDiffeo.symm.continuous.comp
        (Canon.continuous_toSphereThree.comp continuous_subtype_val)).subtype_mk
          fun x => hout x x.2)⟩
  -- the positive meridian in the tube of the reading
  obtain ⟨ε, hε, hdet⟩ := S.hasTubeFramings.1.exists_det_pos (S.index j)
  have hε1 : ε = 1 := (Canon.tubeSign_eq_of_det_pos
    ((S.hasTubeFramings.1.smooth _).differentiable (by simp) _) hε hdet).symm.trans
      (S.tubeSign_eq_one hT _)
  subst hε1
  obtain ⟨γ, hγ, hγe⟩ := S.hasTubeFramings.1.isMeridianLoop_tube (S.index j) one_ne_zero hdet
  have hsame : Canon.loopHomologyClass γ₁ = Canon.loopHomologyClass γ :=
    Canon.IsMeridianLoop.loopHomologyClass_eq (fun t t' e => (S.link.eq_imp _ _ t t' e).2)
      (fun t => by
        obtain ⟨χ, s, hχ, hs⟩ := S.hasTubeFramings.1.exists_isMeridianChart isClosed_empty
          (disjoint_empty _) (S.index j) t
        exact ⟨χ, s, by simpa using hχ, hs⟩) hγ₁ hγ
  have hJ : γ₁' = J.comp γ₁ := ContinuousMap.ext hγ₁'
  rw [hJ, ← Canon.singularHomologyMap_loopHomologyClass, hsame,
    Canon.singularHomologyMap_loopHomologyClass]
  -- the radius of the disc
  have hR : 0 < compressRadius 1 := (show (0 : ℝ) < 15 / 8 by norm_num).trans lt_compressRadius_one
  have hγJ : ∀ z : Circle, J (γ z) = φ (T j (0, (compressRadius 1 : ℂ) * (z : ℂ))) := fun z => by
    show φ (S.toDiffeo.symm (Canon.toSphereThree (γ z : EuclideanSpace ℝ (Fin 3)))) = _
    rw [hγe, one_mul, Complex.eta, Knot.toSphereThree_eq_stereoInv, S.stereoInv_tube,
      Diffeomorph.symm_apply_apply, mul_zero, show ((z : ℂ)) = ((1 : ℝ) : ℂ) * (z : ℂ) by simp,
      compressDisc_mul (Circle.norm_coe z) zero_le_one]
    simp
  have hmem : ∀ {r : ℝ}, 0 < r → ∀ z : Circle, T j (0, (r : ℂ) * (z : ℂ)) ∈ L.complement :=
    fun hr z => T.mem_complement j 0 (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') z.coe_ne_zero)
  have hpos : ∀ t : unitInterval, 0 < (1 - (t : ℝ)) * compressRadius 1 + (t : ℝ) := fun t => by
    rcases eq_or_lt_of_le t.2.1 with h | h
    · rw [← h]
      simpa using hR
    · nlinarith [t.2.2]
  let μ : C(Circle, M) := ⟨fun z => φ (T j (0, (z : ℂ))),
    he.continuous.comp (Continuous.subtype_mk ((T.contMDiff j).continuous.comp
      (continuous_const.prodMk continuous_subtype_val))
        fun z => by simpa using hmem one_pos z)⟩
  have hhom : (J.comp γ).Homotopic μ := ⟨{
    toFun := fun p => φ (T j (0,
      (((1 - (p.1 : ℝ)) * compressRadius 1 + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)))
    continuous_toFun := he.continuous.comp (Continuous.subtype_mk
      ((T.contMDiff j).continuous.comp (continuous_const.prodMk
        (show Continuous fun p : unitInterval × Circle =>
          (((1 - (p.1 : ℝ)) * compressRadius 1 + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ) by fun_prop)))
        fun p => hmem (hpos p.1) p.2)
    map_zero_left := fun z => by simp [hγJ]
    map_one_left := fun z => by
      show _ = φ (T j (0, (z : ℂ)))
      simp }⟩
  rw [Canon.loopHomologyClass_eq_of_homotopic hhom]
  exact (ha j μ fun _ => rfl).symm

end Knot.Tube.SpaceReading

namespace CGP.IsQuadraticLinkingValue

/-- Twice a lift of the half of an element lifts the element. -/
theorem coe_two_mul_eq_of_half_eq {z : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {b : ℂ}
    (h : half z = (b : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) :
    ((2 * b : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = z := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [half, QuotientAddGroup.map_mk, QuotientAddGroup.eq] at h
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  simp only [AddMonoidHom.coe_mulRight, zsmul_eq_mul, mul_one] at hm
  exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-m, by
    rw [zsmul_eq_mul]
    push_cast
    linear_combination -(2 : ℂ) * hm⟩)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {σ : SmoothEulerStructure (𝓡 3) M}
  {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {β : Fin n → ℂ} {c : Fin n → ℤ}

/-- **The values on a copy.**  Twice the coordinates of a presentation for a class `u` which is
half of `w` on loops lift the values, on the copy, of `w` on the meridians. -/
theorem IsPresentation.coe_two_mul_eq_copy (h : IsPresentation o σ u Tb φ β c)
    {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hu : ∀ (x : M) (γ : Path x x),
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) γ u =
        half (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w))
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    {cN : Canon.singularHomology 1 N →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hc : ∀ γ : C(Circle, N), cN (Canon.loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ)) w)
    (j : Fin n) (μ : C(Circle, N)) (hμ : ∀ z, μ z = e.symm (φ (Tb j (0, (z : ℂ))))) :
    cN (Canon.loopHomologyClass μ) = ((2 * β j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  refine (coe_two_mul_eq_of_half_eq ?_).symm
  rw [hc, ← hu]
  exact h.2.2 j _ fun z => (congrArg e (hμ z)).trans (e.apply_symm_apply _)

/-- **The even integers.**  The linking matrix of a surgery carries twice the lifts of the values of
a class on the meridians into the even integers. -/
theorem exists_sum_two_mul_eq
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ)
    (hβ : ∀ (i : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (Tb i (0, (z : ℂ)))) →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
        (FundamentalGroup.circleLoop μ) u = ((β i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)))
    (j : Fin n) : ∃ l : ℤ, ∑ i, (framedLinkingMatrix Tb j i : ℂ) * (2 * β i) = 2 * l := by
  have h1 := hφ.sum_linkingMatrix_zsmul_eq_zero u _ hβ j
  simp only [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one] at h1
  obtain ⟨m, hm⟩ := h1
  refine ⟨m, ?_⟩
  rw [hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end CGP.IsQuadraticLinkingValue
