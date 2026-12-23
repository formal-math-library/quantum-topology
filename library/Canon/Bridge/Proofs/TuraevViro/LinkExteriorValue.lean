/-
The SO(3) state sums of the exteriors of framed links in the 3-sphere.
-/
import Canon.Bridge.Proofs.TQFT.ExteriorNorm
import Canon.Bridge.Proofs.TuraevViro.LinkPairValue
import Canon.Bridge.Proofs.TuraevViro.SphereTubesValue
import Canon.Bridge.Proofs.TuraevViro.ToriDimension
import Canon.Bridge.Proofs.TuraevViro.TubesDouble

/-!
# The state sums of link exteriors as sums of squared coloured brackets

The double of the exterior of the tubes of a framed link is the square of its vector in the space
of the tori, and the vector has the values of the sphere on the coloured link as coordinates. So
for odd `r = 2 m + 1` the state sum of even colours of the exterior is `η²` times the sum of the
squared norms of the brackets of the link with colours below `m`.

## Main results

* `Canon.SpatialFramedLink.exists_tubes_so3TuraevViroSum_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open TubeExterior in
/-- **The state sum of a link exterior.**  A framed link in space has tubes in the sphere about
its components such that for odd `r ≥ 3` the state sum of even colours of every triangulation of
the space outside them is `η²` times the sum of the squared norms of the brackets of any diagram
of the link with the colours below `(r - 1) / 2`. -/
theorem SpatialFramedLink.exists_tubes_so3TuraevViroSum_eq (F : SpatialFramedLink)
    (hF : 0 < F.numComponents) :
    ∃ t : Fin F.numComponents → Circle × ℂ → orientedSphereThree.carrier,
      IsFramedLinkTubes orientedSphereThree.orientation t ∧
      (∀ j (u : ℝ), t j (Circle.exp (2 * Real.pi * u), 0) = toSphereThree (F.curve j u)) ∧
      ∀ r : ℕ, Odd r → 3 ≤ r → ∀ q a : ℂˣ,
        (q : ℂ) = Complex.exp (2 * Real.pi * Complex.I / r) →
        (a : ℂ) = Complex.exp (Real.pi * Complex.I / r) →
        ∀ D : LinkDiagram, D.RepresentsFramed F →
          ∀ G : GluedTriangulation ↥(⋃ j, t j '' (univ ×ˢ Metric.ball (0 : ℂ) 1))ᶜ,
            G.so3TuraevViroSum r q = LinkDiagram.so3Eta r a ^ 2 *
              ((∑ c : D.Component → Fin ((r - 1) / 2),
                ‖bracketEval a (D.coloredBracket fun i => (c i : ℤ))‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨t, ht, hcore, hval⟩ := F.exists_sphereTubes
  refine ⟨t, ht, hcore, fun r hodd hr q a hq ha D hD G => ?_⟩
  have : Nonempty (Fin F.numComponents) := ⟨⟨0, hF⟩⟩
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  have hp : 3 ≤ 2 * m + 1 := hr
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)) := by
    rw [ha, show (Real.pi : ℂ) * Complex.I / (2 * m + 1 : ℕ) =
      2 * Real.pi * Complex.I / (2 * (2 * m + 1) : ℕ) by push_cast; field_simp]
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  obtain ⟨huniq, -⟩ := exists_bhmv_tqft_proved (2 * m + 1) hp a hprim
  choose θ hθ using fun W => (huniq W).exists
  obtain ⟨l, hl, -, hdim⟩ := exists_finrank_bhmvSpace_tori_le hm hprim hθ F.numComponents
  have : ConnectedSpace orientedSphereThree.carrier :=
    Subtype.connectedSpace (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; norm_num) 0 zero_le_one)
  obtain ⟨Φ, hΦ, -⟩ := orientedSphereThree.exists_pairFunctional (a := a) hp hprim
  obtain ⟨C, e, hC, -⟩ := ht.exists_straightCores
  have hy : ∀ i u, ((FramedLink.emptyLink (collarModel 2)
      (tubesWeighted ht l hl).bordism.carrier).band i u).proj ∈
        (collarModel 2).interior (tubesWeighted ht l hl).bordism.carrier := fun i => i.elim0
  set y := (tubesWeighted ht l hl).withLink (FramedLink.emptyLink _ _) hy
  have hsum : θ (y.reverse.comp y) = _ := thetaValue_double_eq_sum l hl hm hprim hθ hdim ht
    (isClosedFunctional_of_isPairValue hθ hΦ) C e hC hy
  -- the double of the exterior
  obtain ⟨hconn, N, κ, hκ, hN⟩ := exists_tubesDouble ht
  have heq : (y.reverse.comp y.reverse.reverse).IsEquivalent (y.reverse.comp y) :=
    LinkedBordism.IsEquivalent.comp (.refl _) (LinkedBordism.reverse_reverse _)
  have hw : (y.reverse.comp y.reverse.reverse).weight = 0 :=
    heq.weight_eq.trans (weight_reverse_comp_self ht l hl)
  have : ConnectedSpace N.carrier := by
    have := hconn
    exact κ.symm.surjective.connectedSpace κ.symm.contMDiff.continuous
  have hsupp : (y.reverse.comp y.reverse.reverse).link.support =
      tangentMap (𝓡 3) (collarModel 2) κ '' (FramedLink.emptyLink (𝓡 3) N.carrier).support := by
    rw [LinkedBordism.support_comp, show (FramedLink.emptyLink (𝓡 3) N.carrier).support = ∅ from
      iUnion_eq_empty.2 fun i => Fin.elim0 i, image_empty]
    rw [show y.reverse.link.support = ∅ from iUnion_eq_empty.2 fun i => Fin.elim0 i,
      show y.reverse.reverse.link.support = ∅ from iUnion_eq_empty.2 fun i => Fin.elim0 i,
      image_empty, image_empty, union_empty]
    rfl
  obtain ⟨v, hv, hθv⟩ :=
    (LinkedBordism.isThetaValue_iff_of_diffeomorph (X := N) (φ := κ) hκ hsupp).1
      (hθ (y.reverse.comp y.reverse.reverse))
  rw [hw, zpow_zero, one_mul] at hθv
  have hball : (⋃ j, t j '' (univ ×ˢ Metric.ball (0 : ℂ) 1))ᶜ =
      (⋃ j, t j '' {p | ‖p.2‖ < 1})ᶜ := by
    simp_rw [show univ ×ˢ Metric.ball (0 : ℂ) 1 = {p : Circle × ℂ | ‖p.2‖ < 1} from
      Set.ext fun p => by simp]
  have hG : G.so3TuraevViroSum (2 * m + 1) q = v := by
    revert G
    rw [hball]
    exact hN _ hp ⟨m, rfl⟩ q a hq ha v (hv.isSO3RTInvariant ⟨m, rfl⟩)
  obtain ⟨κD, hκD⟩ := hval C e hC D hD (2 * m + 1) a hp hprim
  rw [hG, ← hθv, LinkedBordism.thetaValue_congr hp hprim hθ heq, hsum,
    show (2 * m + 1 - 1) / 2 = m by omega, LinkDiagram.so3Eta_of_eq_exp ha, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Finset.mul_sum]
  refine congrArg _ (Fintype.sum_equiv (κD.symm.arrowCongr (Equiv.refl (Fin m))) _ _ fun c => ?_)
  rw [hκD Φ hΦ fun i => ((c i : ℕ) : ℤ), norm_mul, mul_pow, LinkDiagram.so3Eta_of_eq_exp ha,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

end Canon

end
