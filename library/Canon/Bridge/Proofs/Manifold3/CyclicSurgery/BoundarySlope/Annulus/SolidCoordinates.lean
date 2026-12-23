/-
A solid torus in coordinates in which a null curve is the meridian.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.TorusExtension
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.TorusLoop

/-!
# A solid torus with a prescribed null curve

A solid torus in a space has its boundary torus parametrised, the second factor by a circle no
power of which is null-homotopic in the space.  A curve of the torus that winds once along the
first factor and is null-homotopic in the space becomes the meridian: the parametrisation extends
over the solid torus after a shear that keeps the first coordinate.

## Main results

* `CyclicSurgery.exists_homeomorph_sheared`
-/

open Set Function Metric Topology SolidTorusExtension
open scoped unitInterval

noncomputable section

namespace CyclicSurgery

/-- **The meridian is where the null curve is.** -/
theorem exists_homeomorph_sheared {M : Type*} [TopologicalSpace M] [T2Space M] {Y : Set M}
    (φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ Y) (Φ : C(Circle × Circle, M)) (hΦ : Injective Φ)
    (hsub : range Φ ⊆ Y) (hr : ∀ p, (φ p : M) ∈ range Φ ↔ ‖(p.1 : ℂ)‖ = 1)
    (γ : C(Circle, Circle × Circle)) (hγ : Circle.degree (ContinuousMap.fst.comp γ) = 1)
    (hnull : (Φ.comp γ).Nullhomotopic)
    (hcore : ∀ d : ℤ, d ≠ 0 →
      ¬ (Φ.comp ⟨fun z => (1, z ^ d), by fun_prop⟩ : C(Circle, M)).Nullhomotopic) :
    ∃ (n : ℤ) (F : closedBall (0 : ℂ) 1 × Circle ≃ₜ Y),
      ∀ x y, (F (circleToDisc x, y) : M) = Φ (x, x ^ n * y) := by
  let Φ' : C(Circle × Circle, Y) :=
    ⟨fun x => ⟨Φ x, hsub (mem_range_self x)⟩, Φ.continuous.subtype_mk _⟩
  have hn : ∀ x, ‖((φ.symm (Φ' x)).1 : ℂ)‖ = 1 := fun x =>
    (hr _).1 (by rw [φ.apply_symm_apply]; exact mem_range_self x)
  let f₀ : Circle × Circle → Circle × Circle := fun x =>
    (⟨(φ.symm (Φ' x)).1, mem_sphere_zero_iff_norm.2 (hn x)⟩, (φ.symm (Φ' x)).2)
  have hf₀ : Continuous f₀ := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    exact continuous_subtype_val.comp (continuous_fst.comp (φ.symm.continuous.comp Φ'.continuous))
  have hκ : ∀ x, (φ (circleToDisc (f₀ x).1, (f₀ x).2) : M) = Φ x := fun x => by
    rw [show ((circleToDisc (f₀ x).1, (f₀ x).2) : closedBall (0 : ℂ) 1 × Circle) = φ.symm (Φ' x)
      from
      Prod.ext (Subtype.ext rfl) rfl, φ.apply_symm_apply]
    rfl
  have hfb : Bijective f₀ := by
    refine ⟨fun x y h => hΦ (by rw [← hκ x, ← hκ y, h]), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hr (circleToDisc y.1, y.2)).2 y.1.norm_coe
    refine ⟨x, ?_⟩
    have e : φ.symm (Φ' x) = (circleToDisc y.1, y.2) :=
      φ.symm_apply_eq.2 (Subtype.ext hx)
    simp only [f₀, e]
    exact Prod.ext (Subtype.ext rfl) rfl
  let f : Circle × Circle ≃ₜ Circle × Circle :=
    hf₀.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f₀ hfb)
  have hf : ∀ x, f x = f₀ x := fun _ => rfl
  set n : ℤ := Circle.degree (ContinuousMap.snd.comp γ) with hn_def
  let sh : Circle × Circle ≃ₜ Circle × Circle :=
    { toFun := fun x => (x.1, x.1 ^ n * x.2)
      invFun := fun x => (x.1, (x.1 ^ n)⁻¹ * x.2)
      left_inv := fun x => Prod.ext rfl (inv_mul_cancel_left _ _)
      right_inv := fun x => Prod.ext rfl (mul_inv_cancel_left _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let g := sh.trans f
  let δ : C(Circle, Circle × Circle) := ⟨fun z => (z, z ^ n), by fun_prop⟩
  have hδ : γ.Homotopic δ := by
    have h1 : (ContinuousMap.fst.comp γ).Homotopic (ContinuousMap.fst.comp δ) :=
      Circle.homotopic_of_degree_eq (hγ.trans Circle.degree_id.symm)
    have h2 : (ContinuousMap.snd.comp γ).Homotopic (ContinuousMap.snd.comp δ) :=
      Circle.homotopic_of_degree_eq (Circle.degree_zpow n).symm
    exact h1.prodMk h2
  let t : C(Circle, M) :=
    ⟨fun z => φ (⟨0, mem_closedBall_self zero_le_one⟩, z), by fun_prop⟩
  -- a curve of the torus is a power of the core in the solid torus
  have key : ∀ c : C(Circle, Circle × Circle), (Φ.comp c).Homotopic (t.comp
      ⟨fun z => z ^ Circle.degree (ContinuousMap.snd.comp
        ((f : C(Circle × Circle, Circle × Circle)).comp c)), by fun_prop⟩) := fun c => by
    let e : C(Circle, Circle × Circle) := (f : C(Circle × Circle, Circle × Circle)).comp c
    refine ContinuousMap.Homotopic.trans (g := t.comp (ContinuousMap.snd.comp e)) ?_
      ((ContinuousMap.Homotopic.refl t).comp
        (Circle.homotopic_of_degree_eq (Circle.degree_zpow _).symm))
    let disc : I × Circle → closedBall (0 : ℂ) 1 := fun p =>
      ⟨((1 - (p.1 : ℝ)) : ℝ) • ((e p.2).1 : ℂ), mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.2]), Circle.norm_coe, mul_one]
        linarith [p.1.2.1])⟩
    have hdisc : Continuous disc := Continuous.subtype_mk (by fun_prop) _
    exact ⟨{ toFun := fun p => φ (disc p, (e p.2).2)
             continuous_toFun := continuous_subtype_val.comp (φ.continuous.comp
               (hdisc.prodMk (continuous_snd.comp (e.continuous.comp continuous_snd))))
             map_zero_left := fun z => by
               show (φ (disc (0, z), (e z).2) : M) = Φ (c z)
               rw [← hκ (c z)]
               refine congrArg (fun a => (φ (a, (e z).2) : M)) (Subtype.ext ?_)
               simp [disc, e, hf, circleToDisc]
             map_one_left := fun z => by
               show (φ (disc (1, z), (e z).2) : M) = t ((e z).2)
               refine congrArg (fun a => (φ (a, (e z).2) : M)) (Subtype.ext ?_)
               simp [disc] }⟩
  have hdeg : Circle.degree (ContinuousMap.snd.comp
      ((g : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst)) = 0 := by
    have eg : (g : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst =
        (f : C(Circle × Circle, Circle × Circle)).comp δ := ContinuousMap.ext fun z => by
      show f (z, z ^ n * 1) = f (z, z ^ n)
      rw [mul_one]
    rw [eg]
    set d : ℤ := Circle.degree (ContinuousMap.snd.comp
      ((f : C(Circle × Circle, Circle × Circle)).comp δ)) with hd
    set w : ℤ := Circle.degree (ContinuousMap.snd.comp
      ((f : C(Circle × Circle, Circle × Circle)).comp Torus.loopSnd)) with hw
    obtain ⟨y, hy⟩ := hnull
    have hnd : (t.comp ⟨fun z => z ^ d, by fun_prop⟩).Nullhomotopic :=
      ⟨y, (key δ).symm.trans ((((ContinuousMap.Homotopic.refl Φ).comp hδ).symm).trans hy)⟩
    by_contra hd0
    refine hcore d hd0 ?_
    obtain ⟨y', hy'⟩ := hnd.comp_left ⟨fun z : Circle => z ^ w, continuous_zpow w⟩
    refine ⟨y', (key _).trans (Eq.subst (motive := fun l : C(Circle, M) =>
      l.Homotopic (ContinuousMap.const Circle y')) ?_ hy')⟩
    ext z
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [← zpow_mul]
    refine congrArg (fun m : ℤ => t (z ^ m)) ?_
    have e : ContinuousMap.snd.comp ((f : C(Circle × Circle, Circle × Circle)).comp
        ⟨fun z => (1, z ^ d), by fun_prop⟩) = (ContinuousMap.snd.comp
          ((f : C(Circle × Circle, Circle × Circle)).comp Torus.loopSnd)).comp
            ⟨fun z => z ^ d, continuous_zpow d⟩ := rfl
    rw [e, Circle.degree_comp, Circle.degree_zpow]
  obtain ⟨τ, hτ⟩ :=
    Manifold3.CompressibleTorus.exists_homeomorph_extension_of_degree_eq_zero g hdeg
  refine ⟨n, τ.trans φ, fun x y => ?_⟩
  rw [Homeomorph.trans_apply, hτ]
  exact hκ (x, x ^ n * y)

end CyclicSurgery
