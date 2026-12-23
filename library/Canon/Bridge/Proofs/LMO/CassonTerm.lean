/-
The LMO invariant of an integral homology sphere in degree one.
-/
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Bridge.Proofs.LMO.CassonFunctional
import Canon.Bridge.Proofs.LMO.Universal
import Canon.Lemmas.Casson.TrefoilSurgery
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.LMO.TrefoilClass
import Canon.Lemmas.LMO.UnknotSeries
import Canon.Lemmas.FurtherNotions.SmallTrivalentGraphs

/-!
# The LMO invariant of a homology sphere in degree one

Trivalent graphs with two vertices are multiples of the theta graph `θ`, so the Casson invariant is
an affine function of the coefficient of `θ` in the LMO invariant of a homology sphere. The
3-sphere and the surgery with framing `1` on the trefoil fix this function: the coefficient is half
of the Casson invariant.

## Main results

* `LMO.topPart_omega_one_eq_casson`: the term of degree one is `λ θ / 2`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace LMO

open Jacobi Canon.FiniteType

/-- A combination of trivalent graphs with two vertices is a multiple of the theta graph. -/
theorem exists_eq_smul_theta {R : Type*} [CommRing R] {x : Space R Empty}
    (hx : x ∈ Space.trivalentPart R Empty 2) : ∃ r : R, x = r • Diagram.theta.cls R := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    obtain ⟨c, hc⟩ := FurtherNotions.SmallGraphs.exists_cls_eq_zsmul_cls_theta R D
    exact ⟨c, by rw [← Diagram.cls_fin, hc, Int.cast_smul_eq_zsmul]⟩
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (add_smul _ _ _).symm⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r * a, smul_smul _ _ _⟩

/-- The Casson invariant is an affine function of the coefficient of the theta graph in `Ω_1`. -/
theorem exists_affine_casson {lam : Canon.OrientedHomologySphere → ℤ}
    (hlam : Canon.IsCassonInvariant lam) :
    ∃ a b : ℚ, ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) {k : ℕ}
      {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k},
      L.toLink.IsMorse → Kirby.IsSurgery L.toSphere M.carrier M.orientation →
      ∃ q : ℚ, omegaSeries.topPart ℂ 1 (omega 1 L) = (q : ℂ) • Diagram.theta.cls ℂ ∧
        6 * (lam (Canon.OrientedHomologySphere.ofBundled M hM) : ℚ) = a + q * b := by
  obtain ⟨f, hf⟩ := hlam.exists_eq_lmo
  refine ⟨f 1, f (Space.trivalentEquiv ℚ (Diagram.theta.cls ℚ)), fun M hM k L hL hS => ?_⟩
  obtain ⟨z, ⟨h0, F, hF, h⟩, hv⟩ := hf (Canon.OrientedHomologySphere.ofBundled M hM)
  obtain ⟨x, hx, hm⟩ := h 1 le_rfl
  obtain ⟨y, hy⟩ := (Space.trivalentEquiv ℚ).surjective (z 1)
  rw [h0, ← hy] at hv
  rw [component_eq_topPart (@isIotaValue_iotaClass_modifiedIntegral) 1 hL hS hF hx, ← hy,
    ← Space.trivalentEquiv_baseChange] at hm
  have hm := (Space.trivalentEquiv ℂ).injective hm
  have hy2 : Space.vertexProj ℚ Empty 2 y = y :=
    Space.baseChange_empty_injective (algebraMap ℚ ℂ) (by
      rw [Space.baseChange_vertexProj, hm]
      exact Space.vertexProj_of_mem ℂ 2 (omegaSeries.topPart_mem ℂ 1 (omega 1 L)))
  obtain ⟨q, rfl⟩ := exists_eq_smul_theta (hy2 ▸ Space.vertexProj_mem ℚ 2 y)
  refine ⟨q, ?_, ?_⟩
  · rw [← hm, map_smulₛₗ, Space.baseChange_cls, eq_ratCast]
  · rw [← hv, map_add, map_smul, map_smul, smul_eq_mul]

/-- **The LMO invariant of a homology sphere in degree one** is half of the Casson invariant times
the theta graph. -/
theorem topPart_omega_one_eq_casson (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    {lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ}
    (hlam : Casson.IsCassonInvariant lam) {k : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : L.toLink.IsMorse)
    (hS : Kirby.IsSurgery L.toSphere M.carrier M.orientation) :
    omegaSeries.topPart ℂ 1 (omega 1 L) =
      ((lam M.carrier M.orientation hM : ℂ) / 2) • Diagram.theta.cls ℂ := by
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_isCassonInvariant
  obtain ⟨a, b, h⟩ := exists_affine_casson hf
  obtain rfl := hlam.eq_toOurs hf
  have hθ := cls_theta_ne_zero ℂ
  have ha : a = 0 := by
    obtain ⟨q, hq, e⟩ := h ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.sphereOrientation 3⟩ Casson.isIntegralHomologySphere_sphere
      (isMorse_omega_unknot 1)
      (Kirby.isSurgery_greatCircle_one.of_isotopicB (greatCircle_isotopicB_unknot 1))
    have h0 : f (Canon.OrientedHomologySphere.ofBundled
        ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩
        Casson.isIntegralHomologySphere_sphere) = 0 :=
      hlam.2.1 _ Casson.isIntegralHomologySphere_sphere
    rw [omega_unknot_eq_one 1 (Or.inl rfl), ← map_one (Space.Truncated.mk ℂ 1),
      omegaSeries.topPart_mk, Space.vertexProj_of_mem_ne ℂ (by norm_num : (0 : ℕ) ≠ 2 * 1)
        (Space.one_mem_trivalentPart ℂ)] at hq
    have hq := (smul_eq_zero.1 hq.symm).resolve_right hθ
    rw [h0, Rat.cast_eq_zero.1 hq] at e
    simpa using e.symm
  have hb : b = 12 := by
    obtain ⟨N, hN, hNS, hN1⟩ := Casson.exists_trefoil_surgery
    obtain ⟨q, hq, e⟩ := h N hN Knot.isMorse_leftTrefoil hNS
    have hq := smul_left_injective ℂ hθ (hq.symm.trans topPart_omega_framedTrefoil)
    have hq : q = 1 / 2 := by exact_mod_cast (show (q : ℂ) = ((1 / 2 : ℚ) : ℂ) by simpa using hq)
    have h1 : f (Canon.OrientedHomologySphere.ofBundled N hN) = 1 := hN1 _ hlam
    rw [h1, hq, ha] at e
    push_cast at e
    linarith
  obtain ⟨q, hq, e⟩ := h M hM hL hS
  have e : 6 * (Casson.toOurs f M.carrier M.orientation hM : ℚ) = a + q * b := e
  rw [ha, hb] at e
  rw [hq]
  congr 1
  have e := congrArg (fun x : ℚ => (x : ℂ)) e
  push_cast at e
  linear_combination (-1 / 12 : ℂ) * e

end LMO

end
