/-
The Dehn twist of the cylinder over the circle with a given profile.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.Bordism.ProductLines
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Dehn twists with a given profile

Every profile gives a positive Dehn twist of the cylinder over the circle which is an
isomorphism of bordisms, so that its mapping cylinder has the class of the Dehn twist.

## Main results

* `BordismB.exists_twist_of_profile`: the isomorphism and its class.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open TwoBordism (Class)

/-- The rotation of `{u} × S¹` by the angle `2π g u` is smooth on `[0, 1] × S¹`. -/
theorem contMDiff_rotateLevels {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      fun p : Icc (0 : ℝ) 1 × Circle => (p.1, Circle.exp (2 * Real.pi * g p.1) * p.2) :=
  contMDiff_fst.prodMk ((contMDiff_circleExp.comp ((contDiff_const.mul hg).comp_contMDiff
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst))).mul contMDiff_snd)

/-- A smooth profile which is `0` near `0` and `1` near `1` gives an isomorphism of the cylinder
over the circle which turns the circle at height `u` by `2π g u`, and its class is the class of
the Dehn twist. -/
theorem exists_twist_of_profile {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (g0 : ∀ᶠ t in 𝓝 0, g t = 0)
    (g1 : ∀ᶠ t in 𝓝 1, g t = 1) :
    ∃ D : CollarDiffeo (cylinder circle) (cylinder circle),
      (∀ (u : Icc (0 : ℝ) 1) (w : Circle), D ((cylinderDiffeomorph circle).symm (u, w)) =
        (cylinderDiffeomorph circle).symm (u, Circle.exp (2 * Real.pi * g u) * w)) ∧
      (Class.ofDiffeo D).IsDehnTwist := by
  let e : (Icc (0 : ℝ) 1 × Circle) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), (𝓡∂ 1).prod (𝓡 1)⟯
      (Icc (0 : ℝ) 1 × Circle) :=
    { toFun := fun p => (p.1, Circle.exp (2 * Real.pi * g p.1) * p.2)
      invFun := fun p => (p.1, Circle.exp (2 * Real.pi * -g p.1) * p.2)
      left_inv := fun p => Prod.ext rfl (by
        simp only [← mul_assoc, ← Circle.exp_add, mul_neg, neg_add_cancel, Circle.exp_zero,
          one_mul])
      right_inv := fun p => Prod.ext rfl (by
        simp only [← mul_assoc, ← Circle.exp_add, mul_neg, add_neg_cancel, Circle.exp_zero,
          one_mul])
      contMDiff_toFun := contMDiff_rotateLevels hg
      contMDiff_invFun := contMDiff_rotateLevels hg.neg }
  let c := cylinderDiffeomorph circle
  let T : (cylinder circle).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ (cylinder circle).carrier :=
    c.trans (e.trans c.symm)
  have hval : ∀ (u : Icc (0 : ℝ) 1) (w : Circle),
      T (c.symm (u, w)) = c.symm (u, Circle.exp (2 * Real.pi * g u) * w) :=
    fun u w => congrArg (fun z => c.symm (e z)) (c.apply_symm_apply (u, w))
  have hfix : ∀ (u : Icc (0 : ℝ) 1) (w : Circle), Circle.exp (2 * Real.pi * g u) = 1 →
      T (c.symm (u, w)) = c.symm (u, w) := fun u w h => by rw [hval, h, one_mul]
  obtain ⟨δ₀, hδ₀, hd0⟩ := Metric.eventually_nhds_iff.1 g0
  obtain ⟨δ₁, hδ₁, hd1⟩ := Metric.eventually_nhds_iff.1 g1
  have hc := isProduct_cylinderChart circle
  have hprof : ∀ t : EuclideanHalfSpace 1, t.1 0 < min (min δ₀ δ₁) 1 →
      0 ≤ collarProfile (Manifold.halfLineCoord t) ∧
      collarProfile (Manifold.halfLineCoord t) ≤ 1 / 2 ∧
      collarProfile (Manifold.halfLineCoord t) < δ₀ ∧
      collarProfile (Manifold.halfLineCoord t) < δ₁ := fun t ht => by
    have h0 : 0 ≤ Manifold.halfLineCoord t := Manifold.halfLineCoord_nonneg t
    have ht' : Manifold.halfLineCoord t < min (min δ₀ δ₁) 1 := ht
    simp only [lt_min_iff] at ht'
    have hle : collarProfile (Manifold.halfLineCoord t) ≤ Manifold.halfLineCoord t := by
      unfold collarProfile
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine ⟨div_nonneg h0 (by linarith), ?_, by linarith, by linarith⟩
    unfold collarProfile
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hin : ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < min (min δ₀ δ₁) 1 →
      T ((cylinder circle).inCollar p) = (cylinder circle).inCollar p := fun ⟨t, x⟩ ht => by
    obtain ⟨k0, k1, k2, -⟩ := hprof t ht
    rw [hc.2.1 t x ⟨collarProfile (Manifold.halfLineCoord t), k0, by linarith⟩ rfl]
    exact hfix _ _ (by
      rw [hd0 (by simpa [Real.dist_eq, abs_of_nonneg k0] using k2), mul_zero, Circle.exp_zero])
  have hout : ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < min (min δ₀ δ₁) 1 →
      T ((cylinder circle).outCollar p) = (cylinder circle).outCollar p := fun ⟨t, x⟩ ht => by
    obtain ⟨k0, k1, -, k3⟩ := hprof t ht
    change T ((cylinder circle).outCollar (t, id x)) = (cylinder circle).outCollar (t, id x)
    rw [hc.2.2 t x ⟨1 - collarProfile (Manifold.halfLineCoord t), by linarith, by linarith⟩ rfl]
    exact hfix _ _ (by
      rw [hd1 (by simpa [Real.dist_eq, abs_of_nonneg k0] using k3), mul_one, Circle.exp_two_pi])
  have hε : (0 : ℝ) < min (min δ₀ δ₁) 1 := lt_min (lt_min hδ₀ hδ₁) one_pos
  have hpres : (cylinder circle).orientation.Preserves (cylinder circle).orientation T := by
    intro x
    have : PreconnectedSpace (cylinder circle).carrier :=
      inferInstanceAs (PreconnectedSpace (Icc (0 : ℝ) 1 × Circle))
    let x₀ : (cylinder circle).carrier :=
      (cylinder circle).inCollar (Manifold.halfLineMk 0, (1 : Circle))
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) isPreconnected_univ (fun y _ => T.isLocalDiffeomorph y) (mem_univ x₀) ?_
      (mem_univ x)
    refine (Manifold.Orientation.preservesAt_id _ x₀).congr_of_eventuallyEq ?_
    have hmem : (cylinder circle).inCollar ''
        {q : EuclideanHalfSpace 1 × circle.carrier | q.1.1 0 < min (min δ₀ δ₁) 1} ∈ 𝓝 x₀ :=
      ((cylinder circle).isLocalDiffeomorph_inCollar.isOpenMap _ (isOpen_lt
        ((Manifold.continuous_halfLineCoord).comp continuous_fst) continuous_const)).mem_nhds
          ⟨(Manifold.halfLineMk 0, (1 : Circle)),
            lt_of_le_of_lt (Manifold.halfLineCoord_mk_of_nonneg le_rfl).le hε, rfl⟩
    filter_upwards [hmem] with y hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact (hin q hq).symm
  let D : CollarDiffeo (cylinder circle) (cylinder circle) :=
    ⟨T, hpres, ⟨_, hε, hin⟩, ⟨_, hε, hout⟩⟩
  exact ⟨D, hval, T, ⟨T, hpres, ⟨_, hε, hin⟩, ⟨_, hε, hout⟩, fun _ => rfl, rfl⟩,
    fun (a : ℝ) (w : Circle) => Circle.exp a * w, id, c.symm, g, ⟨rfl, HEq.rfl⟩, hc, hg, g0, g1,
    hval⟩

end BordismB
