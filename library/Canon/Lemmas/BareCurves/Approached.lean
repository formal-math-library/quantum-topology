/-
Isomorphic bare maps have the same branches.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.TameCurves

/-!
# Branches of isomorphic maps

The branches of a family of perturbations are continuous along nearly holomorphic maps.  Hence
isomorphic maps have the same branches, if nearly holomorphic maps approach them.

## Main definition

* `BareCurves.IsApproached σ J u`: nearly holomorphic maps approach the bare map `u`.

## Main result

* `BareCurves.Family.exists_perm_branch_eq`: isomorphic maps have the same branches.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Endomorphisms that are as close to each other as wished are equal. -/
private theorem eq_of_frequently_isWithin {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hσ : σ.IsTamed J) {x : X} {A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : ∃ᶠ ε in 𝓝[>] (0 : ℝ), IsWithin σ J ε x A B) : A = B := by
  refine ContinuousLinearMap.ext fun v => by_contra fun hv => ?_
  have h1 : Tendsto (fun ε : ℝ => ε ^ 2 * σ.toFun x ![v, J x v]) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun ε : ℝ => ε ^ 2 * σ.toFun x ![v, J x v] := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  exact (hσ x ((A - B) v) (sub_ne_zero.2 hv)).not_ge
    (ge_of_tendsto_of_frequently h1 (h.mono fun ε h => h v))

/-- Nearly holomorphic maps **approach** the bare map `u`, off finitely many points. -/
def IsApproached (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X) {L : Set X} (u : BareMap L) :
    Prop :=
  ∃ P, (nearly σ J u P).NeBot

section Approached

variable {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {L : Set X} {u v : BareMap L}
  {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier}

/-- A nearly holomorphic map approaches itself. -/
theorem _root_.SkeinCount.BareMap.IsNearlyHolomorphic.isApproached
    (hu : IsNearlyHolomorphic σ J u) : IsApproached σ J u :=
  ⟨∅, pure_neBot.mono (le_inf
    (BareMap.pure_le_exactApproach BorderedRiemannSurface.isBiholomorphism_refl rfl ∅)
      (le_principal_iff.2 (mem_pure.2 hu)))⟩

/-- Isomorphic maps are approached by the same maps. -/
theorem tendsto_nearly (he : BorderedRiemannSurface.IsBiholomorphism e)
    (h : v.toFun ∘ e = u.toFun) (P : Finset u.carrier) :
    Tendsto (fun q : Σ w : BareMap L, u.carrier → w.carrier =>
        (⟨q.1, fun p => q.2 (e.symm p)⟩ : Σ w : BareMap L, v.carrier → w.carrier))
      (nearly σ J u P) (nearly σ J v (P.map e.toEquiv.toEmbedding)) :=
  (BareMap.tendsto_exactApproach he h P).inf (tendsto_principal_principal.2 fun _ hq => hq)

/-- With a map the isomorphic maps are approached. -/
theorem IsApproached.of_isBiholomorphism (hu : IsApproached σ J u)
    (he : BorderedRiemannSurface.IsBiholomorphism e) (h : v.toFun ∘ e = u.toFun) :
    IsApproached σ J v :=
  let ⟨P, _⟩ := hu
  ⟨_, (tendsto_nearly he h P).neBot⟩

/-- **Isomorphic maps have the same branches**, if nearly holomorphic maps approach them. -/
theorem Family.exists_perm_branch_eq {T : Type} [TopologicalSpace T]
    {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {t : T}
    (Λ : Family σ J J₀ L) (hσ : (σ t).IsTamed (J t)) (hu : IsApproached (σ t) (J t) u)
    (he : BorderedRiemannSurface.IsBiholomorphism e) (h : v.toFun ∘ e = u.toFun) {K : Set X}
    (hK : IsCompact K) : ∃ π : Equiv.Perm (Fin Λ.number), ∀ k p, ∀ x ∈ K,
      Λ.branch t v (π k) (e p) x = Λ.branch t u k p x := by
  obtain ⟨P, hP⟩ := hu
  by_contra! hne
  -- the branches differ at points off `P`, too
  have h1 (π : Equiv.Perm (Fin Λ.number)) : ∃ k, ∃ p ∉ P, ∃ x ∈ K,
      Λ.branch t v (π k) (e p) x ≠ Λ.branch t u k p x := by
    obtain ⟨k, p, x, hx, hne⟩ := hne π
    by_contra! h1
    have hc (w : BareMap L) (l) : Continuous fun q => Λ.branch t w l q x :=
      (totalSpaceMk_isInducing (E →L[ℝ] E) (fun x : X =>
        TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x).continuous_iff.2
          ((Λ.contMDiff t w l).continuous.comp (by fun_prop : Continuous fun q => (q, x)))
    have : T2Space (TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :=
      inferInstanceAs (T2Space (E →L[ℝ] E))
    have := fun q => u.neBot_punctured q
    have h2 := (dense_univ.sdiff_finite P.finite_toSet).closure_eq
    exact hne ((isClosed_eq ((hc v (π k)).comp e.continuous) (hc u k)).closure_subset_iff.2
      (fun q hq => h1 k q hq.2 x hx) (h2.ge (mem_univ p)))
  choose k p hp x hx hne using h1
  have hO : IsOpen (range p)ᶜ := (finite_range p).isClosed.isOpen_compl
  have hPO : (P : Set u.carrier) ⊆ (range p)ᶜ := by
    rintro _ hq ⟨π, rfl⟩
    exact hp π hq
  have h2 : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, ∀ q ∉ (range p)ᶜ, ∀ x ∈ K,
      IsWithin (σ t) (J t) ε x (Λ.branch t v (π k) (e q) x) (Λ.branch t u k q x) := by
    refine Eventually.frequently (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    have h3 := (Λ.continuity t u P _ hO hPO K hK (ε / 2) (half_pos hε)).curry.self_of_nhds
    have h4 := (tendsto_nearly he h P).eventually (Λ.continuity t v _ (e.symm ⁻¹' (range p)ᶜ)
      (hO.preimage e.symm.continuous) (fun q hq => ?_) K hK (ε / 2)
        (half_pos hε)).curry.self_of_nhds
    · obtain ⟨q, ⟨π, hπ⟩, π', hπ'⟩ := (h3.and h4).exists
      refine ⟨π.trans π'.symm, fun k p hp x hx => ?_⟩
      have h5 := hπ' (π'.symm (π k)) (e p) (by simpa using hp) x hx
      rw [← mul_div_cancel₀ ε two_ne_zero]
      refine isWithin_two_mul hσ ?_ (hπ k p hp x hx)
      simpa using h5
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hq
      have := hPO hp
      simpa using this
  obtain ⟨π, hπ⟩ := frequently_exists.1 h2
  exact hne π (eq_of_frequently_isWithin hσ
    (hπ.mono fun ε h => h _ _ (by simp) _ (hx π)))

end Approached

end BareCurves
