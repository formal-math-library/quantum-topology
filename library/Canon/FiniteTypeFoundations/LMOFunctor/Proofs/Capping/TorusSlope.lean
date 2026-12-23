/-
Curves of degree `(1, 0)` on the boundary torus as slopes of Dehn fillings.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Power
import Canon.Other.Proofs.Lemmas.Manifold.Torus.SelfMap

/-!
# Longitudes up to homotopy

An injective curve on the torus homotopic to a longitude is the image of the longitude under the
end of an isotopy, so a Dehn filling along the longitude is, with the same inclusion of the
space that is filled, a Dehn filling along the curve.

## Main results

* `FiniteTypeFoundations.exists_isotopy_longitude_of_homotopic`.
* `FiniteTypeFoundations.surjective_of_injective_torus`.
* `Manifold3.IsDehnFillingGluing.exists_of_isotopy`.
-/

open Set Metric Topology Function
open scoped unitInterval

noncomputable section

namespace Manifold3

open SolidTorusExtension

/-- Gluing maps of a Dehn filling can be changed, keeping the inclusion of the space that is
filled, so that the slope curves become their reparametrisations moved by isotopies of the
tori. -/
theorem IsDehnFillingGluing.exists_of_isotopy {ι N M : Type*} [Finite ι] [TopologicalSpace N]
    [TopologicalSpace M] {T : ι → Set N} {c c' : ι → Circle → N} {j : N → M}
    {g : ι → closedBall (0 : ℂ) 1 × Circle → M} (hg : IsDehnFillingGluing j g T c)
    (ρ : ι → Circle ≃ₜ Circle) (H : ∀ i, I × T i → T i) (hH : ∀ i, Continuous (H i))
    (hbij : ∀ i t, Bijective fun x => H i (t, x)) (h0 : ∀ i x, H i (0, x) = x)
    (hc : ∀ i u, ∃ y : T i, (y : N) = c i (ρ i u) ∧ (H i (1, y) : N) = c' i u) :
    ∃ g', IsDehnFillingGluing j g' T c' := by
  choose ρ' hρn hρb using fun i => exists_homeomorph_disc_of_circle (ρ i)
  have hm' : ∀ i u, g i (((ρ' i).prodCongr (Homeomorph.refl Circle)) (solidTorusMeridian u)) =
      j (c i (ρ i u)) := fun i u => by
    rw [show ((ρ' i).prodCongr (Homeomorph.refl Circle)) (solidTorusMeridian u) =
      solidTorusMeridian (ρ i u) from Prod.ext (hρb i u) rfl]
    exact hg.2.2.2.2.2.2 i (ρ i u)
  have hr := hg.comp_homeomorph (fun i => (ρ' i).prodCongr (Homeomorph.refl Circle))
    (fun i x => hρn i x.1) hm'
  have hj := hr.1
  have hbd := hr.2.2.2.2.2.1
  choose a ha using fun i => exists_homeomorph_of_range_eq_image
    ((hr.2.1 i).isEmbedding.comp isEmbedding_torusToSolidTorus) hj.isEmbedding
    (by rw [range_comp, range_torusToSolidTorus]; exact hbd i)
  have he : ∀ i, ∃ e : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ x, ‖((e x).1 : ℂ)‖ = ‖(x.1 : ℂ)‖) ∧
      ∀ u v : Circle, e (circleToDisc u, v) =
        torusToSolidTorus ((a i).symm (H i (1, a i (u, v)))) := fun i =>
    exists_homeomorph_of_isotopy (fun p => (a i).symm (H i (p.1, a i p.2)))
      ((a i).symm.continuous.comp ((hH i).comp
        (continuous_fst.prodMk ((a i).continuous.comp continuous_snd))))
      (fun t => (a i).symm.bijective.comp ((hbij i t).comp (a i).bijective))
      (fun x => by simp [h0])
  choose e hen heb using he
  refine ⟨_, hr.comp_homeomorph e hen fun i u => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hc i u
  have h1 : a i (u, 1) = y :=
    Subtype.ext (hj.injective ((ha i (u, 1)).trans ((hm' i u).trans (by rw [hy]))))
  change (g i ∘ _) (e i (circleToDisc u, 1)) = j (c' i u)
  rw [heb i u 1]
  exact (ha i _).symm.trans (by rw [Homeomorph.apply_symm_apply, h1, hy'])

end Manifold3

namespace FiniteTypeFoundations

open Canon

/-- An injective continuous map of the torus to itself is onto. -/
theorem surjective_of_injective_torus {q : Torus → Torus} (hq : Continuous q) (hi : Injective q) :
    Surjective q := by
  let E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  let cs : ChartedSpace E Torus :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle
  have hchart : ∀ p : Torus, ∃ φ : OpenPartialHomeomorph Torus E, p ∈ φ.source := fun p =>
    ⟨cs.chartAt p, cs.mem_chart_source p⟩
  have ho : IsOpenMap q := Brouwer.isOpenMap_of_continuous_of_injective (E := E) (F := E) rfl
    continuous_id injective_id hchart hchart hq hi
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨(isCompact_range hq).isClosed, ho.isOpen_range⟩
    (range_nonempty q))

/-- The bijections of an isotopy at its times, as one continuous map. -/
theorem exists_family_of_areIsotopic {X : Type} [TopologicalSpace X] {k : X ≃ₜ X}
    (h : AreIsotopic (Homeomorph.refl X) k) :
    ∃ H : I × X → X, Continuous H ∧ (∀ t, Bijective fun x => H (t, x)) ∧ (∀ x, H (0, x) = x) ∧
      ∀ x, H (1, x) = k.symm x := by
  obtain ⟨F, hF, h0, h1⟩ := h
  have hF' : ∀ p, (F.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← F.apply_symm_apply p, hF]
  refine ⟨fun p => (F.symm p).2, continuous_snd.comp F.symm.continuous, fun t => ⟨?_, fun y => ?_⟩,
    fun x => congrArg Prod.snd (F.symm_apply_eq.2 (h0 x).symm),
    fun x => congrArg Prod.snd
      (F.symm_apply_eq.2 (show (1, x) = F (1, k.symm x) by rw [h1, k.apply_symm_apply]))⟩
  · intro x y e
    have e' : (F.symm (t, x)) = F.symm (t, y) := Prod.ext ((hF' (t, x)).trans (hF' (t, y)).symm) e
    exact congrArg Prod.snd (F.symm.injective e')
  · refine ⟨(F (t, y)).2, ?_⟩
    show (F.symm (t, (F (t, y)).2)).2 = y
    rw [show (t, (F (t, y)).2) = F (t, y) from Prod.ext (hF (t, y)).symm rfl, F.symm_apply_apply]

/-- **A curve homotopic to a longitude is moved to it.**  An injective curve on the torus
homotopic to `z ↦ (z e^{i α z}, e^{i β z})` is the image of a reparametrised longitude under the
end of an isotopy of the torus. -/
theorem exists_isotopy_longitude_of_homotopic {c l : C(Circle, Torus)} (hc : Injective c)
    (hcl : c.Homotopic l) (α β : C(Circle, ℝ)) (h₁ : ∀ z, (l z).1 = Circle.exp (α z) * z)
    (h₂ : ∀ z, (l z).2 = Circle.exp (β z)) :
    ∃ (s : Circle ≃ₜ Circle) (H : I × Torus → Torus), Continuous H ∧
      (∀ t, Bijective fun x => H (t, x)) ∧ (∀ x, H (0, x) = x) ∧
      ∀ u, H (1, (s u, 1)) = c u := by
  obtain ⟨θ₁, n, hn⟩ := exists_eq_exp_mul_zpow (ContinuousMap.fst.comp c)
  obtain ⟨θ₂, m, hm⟩ := exists_eq_exp_mul_zpow (ContinuousMap.snd.comp c)
  have hn1 : n = 1 := Circle.eq_of_homotopic_zpow (f := ⟨fun z => z ^ n, by fun_prop⟩)
    (g := ⟨fun z => z ^ (1 : ℤ), by fun_prop⟩) (fun _ => rfl) (fun _ => rfl)
    ((homotopic_zpow_of_eq_exp_mul hn).symm.trans
      (((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hcl).trans
        (homotopic_zpow_of_eq_exp_mul (θ := α) fun z => by simp [h₁])))
  have hm0 : m = 0 := Circle.eq_of_homotopic_zpow (f := ⟨fun z => z ^ m, by fun_prop⟩)
    (g := ⟨fun z => z ^ (0 : ℤ), by fun_prop⟩) (fun _ => rfl) (fun _ => rfl)
    ((homotopic_zpow_of_eq_exp_mul hm).symm.trans
      (((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hcl).trans
        (homotopic_zpow_of_eq_exp_mul (θ := β) fun z => by simp [h₂])))
  subst hn1 hm0
  obtain ⟨-, k, hk, hkc⟩ := areAmbientIsotopic_longitude c hc one_ne_zero
    (fun z => by simpa using hn z) (fun z => by simpa using hm z)
  have hmem : ∀ u, (k (c u)).2 = 1 := fun u => by
    obtain ⟨z, hz⟩ := hkc.subset ⟨c u, mem_range_self u, rfl⟩
    rw [← hz]
    simp [torusCurve]
  let s₀ : Circle → Circle := fun u => (k (c u)).1
  have hbij : Bijective s₀ := ⟨fun u v e => hc (k.injective (Prod.ext e
    ((hmem u).trans (hmem v).symm))), fun z => by
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hkc.ge ⟨z, rfl⟩
      exact ⟨u, (congrArg Prod.fst hu).trans (by simp [torusCurve])⟩⟩
  let s : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective s₀ hbij)
    (continuous_fst.comp (k.continuous.comp c.continuous))
  obtain ⟨H, hH, hb, h0, h1⟩ := exists_family_of_areIsotopic hk
  refine ⟨s, H, hH, hb, h0, fun u => (h1 _).trans ?_⟩
  rw [k.symm_apply_eq]
  exact Prod.ext rfl (hmem u).symm

end FiniteTypeFoundations

end
