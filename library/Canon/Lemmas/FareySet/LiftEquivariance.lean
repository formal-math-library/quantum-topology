/-
The automorphism of the deck group of a lift of a homeomorphism.
-/
import Canon.FareySet.IdealTriangulation
import Canon.Lemmas.FareySet.StabilizerTransport

/-!
# A lift of a homeomorphism and the deck group

A lift `Φ` to the universal cover of a homeomorphism of a surface is equivariant along an
automorphism of the deck group, and so is the permutation of the cusps that it induces.

## Main results

* `FareySet.IdealTriangulation.exists_mulEquiv_of_lift`.
-/

open Filter

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- A lift of a homeomorphism and the permutation of the cusps induced by it are equivariant
along one automorphism of the deck group. -/
theorem exists_mulEquiv_of_lift (T : IdealTriangulation G p cusp ι) {f : S ≃ₜ S} {Φ : E ≃ₜ E}
    (hΦ : ∀ a, p (Φ a) = f (p a)) {φ : C ≃ C} (hφ : ∀ c, map Φ (cusp c) = cusp (φ c)) :
    ∃ α : G ≃* G, (∀ (g : G) (a : E), Φ (g • a) = α g • Φ a) ∧
      ∀ (g : G) (c : C), φ (g • c) = α g • φ c := by
  have hp := T.isQuotientCoveringMap
  have := hp.toContinuousConstSMul
  have huniq : ∀ F F' : E → E, Continuous F → Continuous F' → (∀ x, p (F x) = p (F' x)) →
      ∀ x₀, F x₀ = F' x₀ → ∀ x, F x = F' x := fun F F' hF hF' hpF x₀ h0 x =>
    congrFun (hp.isCoveringMap.eq_of_comp_eq hF hF' (funext hpF) x₀ h0) x
  obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  have h₁ : ∀ g : G, ∃ g' : G, ∀ x : E, Φ (g • x) = g' • Φ x := by
    intro g
    have hpe : p (Φ (g • e₀)) = p (Φ e₀) := by rw [hΦ, hΦ, hp.map_smul]
    obtain ⟨g', hg'⟩ := hp.apply_eq_iff_mem_orbit.1 hpe
    refine ⟨g', huniq _ _ (Φ.continuous.comp (continuous_const_smul g))
      (Φ.continuous.const_smul g') (fun x => ?_) e₀ hg'.symm⟩
    rw [hp.map_smul, hΦ, hΦ, hp.map_smul]
  have h₂ : ∀ g' : G, ∃ g : G, ∀ x : E, Φ (g • x) = g' • Φ x := by
    intro g'
    have hpe : p (Φ.symm (g' • Φ e₀)) = p e₀ := f.injective (by
      rw [← hΦ, Φ.apply_symm_apply, hp.map_smul, hΦ])
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hpe
    refine ⟨g, huniq _ _ (Φ.continuous.comp (continuous_const_smul g))
      (Φ.continuous.const_smul g') (fun x => ?_) e₀ ?_⟩
    · rw [hp.map_smul, hΦ, hΦ, hp.map_smul]
    · change g • e₀ = _ at hg
      rw [hg, Φ.apply_symm_apply]
  obtain ⟨α, hα⟩ := exists_mulEquiv_of_normalizes (C := E) (Φ := Φ.toEquiv) (fun g hg => by
    obtain ⟨U, hU, hU'⟩ := hp.disjoint e₀
    exact hU' g ⟨e₀, ⟨e₀, mem_of_mem_nhds hU, hg e₀⟩, mem_of_mem_nhds hU⟩) h₁ h₂
  refine ⟨α, hα, fun g c => ?_⟩
  have h : cusp (φ (g • c)) = cusp (α g • φ c) := by
    rw [← hφ, ← T.map_smul_cusp, Filter.map_map, ← T.map_smul_cusp, ← hφ, Filter.map_map]
    exact congrArg (fun F => map F (cusp c)) (funext fun x => hα g x)
  by_contra hne
  have := T.cusp_neBot (φ (g • c))
  exact (T.cusp_neBot _).ne (disjoint_self.1 (h ▸ T.disjoint_cusp _ _ hne))

end IdealTriangulation

end FareySet
