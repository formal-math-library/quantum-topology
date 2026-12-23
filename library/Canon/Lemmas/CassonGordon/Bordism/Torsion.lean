/-
A character of finite order is killed by its order in bordism.
-/
import Canon.Lemmas.CassonGordon.Bordism.CircleMap
import Canon.Lemmas.CassonGordon.Bordism.CyclicCover
import Canon.Lemmas.CassonGordon.Bordism.SectionPair
import Canon.Lemmas.CassonGordon.Bordism.TargetNull
import Canon.Lemmas.CassonGordon.Bordism.Transfer
import Canon.Lemmas.CassonGordon.Bordism.ZeroCircles
import Canon.Lemmas.CassonGordon.Twisted.CycleFinite

/-!
# Characters with values in `ℤ/m × ℤ` in bordism

If closed oriented 3-manifolds bound, then for every cocycle with values in `ℤ/m × ℤ` of a closed
oriented 3-manifold `N` there are a space with a cocycle and a map of `N` to it which pulls that
cocycle back to one with the same values on cycles and whose bordism class is killed by `m`
(Casson and Gordon's finiteness of the bordism group of `ℤ/m × ℤ` in dimension three).

The space is the product of a quotient of `ℂ³ ∖ 0` and the circle, and the map comes from two
equivariant functions on the cyclic cover without a common zero.  Against `m` copies of `N` the
cover gives a class which avoids the zeros of the first function, hence factors through a torus.

## Main results

* `Knot.CassonGordon.exists_cocycleMap_nsmul_mk_eq_zero`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology
open scoped Manifold ContDiff
open Set Function BordismB

noncomputable section

namespace Knot.CassonGordon

/-- A value on a chain of a cochain with values in a product, by components. -/
theorem linearCombination_prod {A G H : Type} [AddCommGroup G] [AddCommGroup H] (φ : A → G × H)
    (c : A →₀ ℤ) : Finsupp.linearCombination ℤ φ c =
      (Finsupp.linearCombination ℤ (fun x => (φ x).1) c,
        Finsupp.linearCombination ℤ (fun x => (φ x).2) c) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Prod.ext Prod.fst_sum Prod.snd_sum

/-- **A character of finite order is killed by its order in bordism.** -/
theorem exists_cocycleMap_nsmul_mk_eq_zero (N : BordismB.ClosedOrientedManifold 3) {m : ℕ}
    (hm : 0 < m) (a : singularCochain N.carrier (ZMod m × ℤ) 1)
    (ha : a ∈ singularCocyclesB ℤ N.carrier (ZMod m × ℤ) 1)
    (hpt : ∀ L : ClosedOrientedManifold 3,
      SingularBordismGroup.mk (ContinuousMap.const L.carrier PUnit.unit.{1}) = 0) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (aY : singularCochain Y (ZMod m × ℤ) 1)
      (F : C(N.carrier, Y)),
      aY ∈ singularCocyclesB ℤ Y (ZMod m × ℤ) 1 ∧
      (∀ c, singularChainBoundary N.carrier 1 c = 0 →
        Finsupp.linearCombination ℤ aY (IsZeroSurgeryOfLift.chainImage F c) =
          Finsupp.linearCombination ℤ a c) ∧
      m • SingularBordismGroup.mk F = 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  have ha₁ := comp_mem_singularCocycles ha (AddMonoidHom.fst (ZMod m) ℤ)
  have ha₂ := comp_mem_singularCocycles ha (AddMonoidHom.snd (ZMod m) ℤ)
  -- the cover of the torsion part and two equivariant functions on it
  obtain ⟨E, actE, p, b, hp, hb, hbv, hpd, hpo, hsm⟩ := exists_cyclicCover N ha₁
  let χ : Multiplicative (ZMod m) →* Circle := (ZMod.toCircle (N := m)).toMonoidHom
  have hfree : ∀ (g : Multiplicative (ZMod m)) (e : E.carrier), g • e = e → g = 1 := fun g e h => by
    have := hp.isCancelSMul
    exact IsCancelSMul.right_cancel _ _ e (h.trans (one_smul _ e).symm)
  obtain ⟨s, ψ, hs, hψ, hseq, hψeq, hreg, hne⟩ := Manifold.exists_equivariant_pair χ hsm hfree
  let F₁ : C(E.carrier, TorsionSphere m) := ⟨fun e => ⟨![s e, ψ e, 0], fun h =>
      hne e (congrFun h 0) (congrFun h 1)⟩,
    Continuous.subtype_mk (continuous_pi fun i => by
      fin_cases i
      · exact hs.continuous
      · exact hψ.continuous
      · exact continuous_const) _⟩
  have hF₁ : ∀ (g : Multiplicative (ZMod m)) e, F₁ (g • e) = g • F₁ e := fun g e =>
    Subtype.ext (funext fun i => by
      fin_cases i
      · exact hseq g e
      · exact hψeq g e
      · exact (mul_zero _).symm)
  obtain ⟨f, hf⟩ := exists_comp_eq_torsionProj hp F₁ hF₁
  -- the cocycles of the factors and the map
  obtain ⟨aX, haX, hX⟩ := exists_coverCocycle (isQuotientCoveringMap_torsionProj m)
  obtain ⟨aS, haS, hS⟩ := exists_circleCocycle
  obtain ⟨ε, hε⟩ := hS N.carrier (EuclideanSpace ℝ (Fin 3)) (fun x => ⟨univ, convex_univ,
    (chartAt (EuclideanSpace ℝ (Fin 3)) x).transHomeomorph (Homeomorph.Set.univ _).symm,
    mem_chart_source _ x⟩) _ ha₂
  let π₁ : C(TorsionTarget m × Circle, TorsionTarget m) := ⟨Prod.fst, continuous_fst⟩
  let π₂ : C(TorsionTarget m × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
  let aY : singularCochain (TorsionTarget m × Circle) (ZMod m × ℤ) 1 := fun σ =>
    (aX (singularSimplexMap 1 π₁ σ), aS (singularSimplexMap 1 π₂ σ))
  refine ⟨TorsionTarget m × Circle, inferInstance, aY, f.prodMk ε, ?_, ?_, ?_⟩
  · refine mem_singularCocycles_iff.2 (funext fun τ => ?_)
    have h₁ := congrFun (mem_singularCocycles_iff.1
      (singularCocycleMap ℤ (ZMod m) 1 π₁ ⟨aX, haX⟩).2) τ
    have h₂ := congrFun (mem_singularCocycles_iff.1
      (singularCocycleMap ℤ ℤ 1 π₂ ⟨aS, haS⟩).2) τ
    rw [singularCoboundary_apply_eq_sum, Pi.zero_apply] at h₁ h₂ ⊢
    refine Prod.ext (Eq.trans ?_ h₁) (Eq.trans ?_ h₂) <;>
      simp only [Prod.fst_sum, Prod.snd_sum] <;> rfl
  · intro c hc
    have h₁ := hX E.carrier N.carrier p _ b hp hb hbv F₁ f hF₁ hf c hc
    have h₂ := hε c hc
    rw [IsZeroSurgeryOfLift.chainImage, Finsupp.linearCombination_mapDomain] at h₁ h₂ ⊢
    rw [linearCombination_prod, linearCombination_prod a]
    exact Prod.ext h₁ h₂
  -- the transfer
  let oV : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
    Manifold.Orientation.ofModel (𝓡 2) (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  obtain ⟨nc, τ, hτi, hτd, hτo, hτz⟩ := exists_circleTubes_image_zeros N E p hp hpd s ψ hs hψ
    (fun g e => by rw [hseq, hψeq, mul_div_mul_left _ _ (Circle.coe_ne_zero _)])
    (fun g e h => by rw [hψeq, h, mul_zero]) hreg hne oV
  obtain ⟨L, f₁, hf₁, havoid⟩ := exists_transfer_avoiding N E p hp hpd hpo oV τ hτi hτd hτo
  have h := congrArg (SingularBordismGroup.map (f.prodMk ε)) hf₁
  rw [map_sub, map_nsmul, SingularBordismGroup.map_mk, SingularBordismGroup.map_mk,
    SingularBordismGroup.map_mk, ContinuousMap.comp_id, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod,
    mk_eq_zero_of_lastCoord_eq_zero hpt ((f.prodMk ε).comp p) F₁ (fun _ => rfl) hf,
    sub_zero] at h
  rw [← h]
  refine mk_eq_zero_of_forall_firstCoord_ne_zero hpt _ fun l => ?_
  obtain ⟨e, he⟩ := hp.surjective (f₁ l)
  refine ⟨F₁ e, fun h0 => ?_, ?_⟩
  · obtain ⟨k, θ, hk⟩ := hτz e h0
    exact havoid l k θ (he.symm.trans hk)
  · show torsionProj m (F₁ e) = f (f₁ l)
    rw [← he, hf]

end Knot.CassonGordon
