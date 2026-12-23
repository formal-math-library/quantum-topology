/-
Weakly reducible splittings of simply connected manifolds are reducible.
-/
import Canon.Bridge.Proofs.Waldhausen.Induction
import Canon.Bridge.Proofs.Waldhausen.SphereScars

/-!
# Weakly reducible splittings

A weakly reducible free splitting of a closed simply connected three-manifold is reducible: a
minimal pair of systems either gives a reducing band, or a doubly cut surface that injects above;
if it injects below too then all its loops are null, and spheres with scars of both sides give a
reducing band; otherwise the layer below resolves and reduces.

Without simple connectedness the argument gives the dichotomy of Casson and Gordon: the splitting
is reducible, or the doubly cut surface injects into the manifold and has an essential loop.

## Main results

* `WaldhausenSphere.isReducible_or_exists_injectsIn`
* `WaldhausenSphere.isReducible_of_isWeaklyReducible`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- **A weakly reducible free splitting is reducible, or some regular level injects** into the
manifold and has an essential loop. -/
theorem isReducible_or_exists_injectsIn (o : Manifold.Orientation (𝓡 3) N)
    (hh : IsFreeSplitting h) (hw : IsWeaklyReducible h) :
    IsReducible h ∨ ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g ∧
      (∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ) g x ≠ 0) ∧ InjectsIn g univ ∧
      ∃ γ : C(Circle, {x // g x = 0}), ¬γ.Nullhomotopic := by
  set f₀ : N → ℝ := fun _ => -1
  have hl : IsLayer f₀ h fun _ => 1 :=
    ⟨contMDiff_const, hh.contMDiff, contMDiff_const, fun x hx => by norm_num [f₀] at hx, hh.regular,
      fun x hx => by norm_num at hx, fun x hx => by norm_num [f₀] at hx, fun _ _ => one_pos⟩
  have hf₀ : ∀ A : Set N, InjectsIn f₀ A := fun A F γ _ _ _ => by
    have h1 : f₀ (γ 1).1 = 0 := (γ 1).2
    norm_num [f₀] at h1
  have hdone : ReducesIn f₀ h → IsReducible h := fun ⟨a, ha, haA, haB⟩ =>
    ⟨a, ha, haA.mono fun x hx => hx.2, haB⟩
  obtain ⟨P₀, hP₀⟩ := SystemPair.exists_isMinimal
    (SystemPair.nonempty_of_hasPair hl (hasPair_const_iff.2 hw))
  obtain ⟨P, hP, hPd⟩ := SystemPair.exists_thin hP₀
  obtain ⟨g₁, hg₁⟩ := P.left.exists_isCut hh.contMDiff hh.regular
  obtain ⟨C, rfl⟩ := P.exists_pairCut hh.contMDiff hh.regular hPd hg₁
  obtain ⟨e, he, hen, hec⟩ := P.exists_essential_rimBand hh.contMDiff hh.regular
  rcases C.reducesIn_or_essential hl e he hen hec with hred | ⟨e₁, he₁, he₁n, -⟩
  · exact .inl (hdone hred)
  obtain ⟨a₁, ha₁, ha₁n⟩ := exists_band_of_free o.toOther C.isCut_left.contMDiff
    C.isCut_left.regular
    (P.left.isFreeGroup_of_isCut hh.contMDiff hh.regular hh.isFreeGroup_nonneg C.isCut_left)
    ⟨e₁.loop, he₁⟩
  obtain ⟨hf, hg⟩ := C.injectsIn_body_cut o hl hP (hf₀ _) a₁ ha₁
    (ha₁n.mono fun x hx => ⟨by norm_num [f₀], hx⟩) e₁ he₁ he₁n
  have habove := C.injectsIn_nonneg hl hf hg (hf₀ _)
  by_cases hbelow : InjectsIn C.g {x | C.g x ≤ 0}
  swap
  · exact .inl (hdone (C.reducesIn_of_resolves o hl hP hh.isFreeGroup_nonpos
      (fun f₁ h₁ _ => resolves o f₁ h₁) habove hbelow))
  have hin : InjectsIn C.g univ := injectsIn_of_halves C.isCut_left'.contMDiff C.isCut_left'.regular
    (fun x _ => by simp) (hbelow.mono inter_subset_right) (habove.mono inter_subset_right)
  by_cases hnull : ∀ γ : C(Circle, {x // C.g x = 0}), γ.Nullhomotopic
  swap
  · push Not at hnull
    exact .inr ⟨C.g, C.isCut_left'.contMDiff, C.isCut_left'.regular, hin, hnull⟩
  exact .inl (isReducible_of_loops_null hh.contMDiff hh.regular hh.isConnected_zeros.isPreconnected
    P.left P.right (fun _ => rfl) hPd P.left_lt (DiscSystem.weight_empty_neg (h := h) ▸ P.right_lt)
    C.isCut_left'.contMDiff C.isCut_left'.regular C.zeros_eq hnull)

/-- **Weakly reducible free splittings are reducible** in a simply connected manifold. -/
theorem isReducible_of_isWeaklyReducible [SimplyConnectedSpace N]
    (o : Manifold.Orientation (𝓡 3) N) (hh : IsFreeSplitting h) (hw : IsWeaklyReducible h) :
    IsReducible h := by
  rcases isReducible_or_exists_injectsIn o hh hw with hr | ⟨g, -, -, hin, γ, hγ⟩
  · exact hr
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  let γ' : C(Circle, {x // x ∈ (univ : Set N)}) :=
    ⟨fun u => ⟨(γ u).1, trivial⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have hn : γ'.Nullhomotopic := by
    have : SimplyConnectedSpace {x // x ∈ (univ : Set N)} :=
      (Homeomorph.Set.univ N).toHomotopyEquiv.simplyConnectedSpace
    exact nullhomotopic_of_simplyConnectedSpace γ'
  obtain ⟨F, hF, hFA, hFγ⟩ := (nullhomotopic_iff_exists_disc (Z := univ) γ').1 hn
  exact absurd (hin F γ hF hFA fun u => (hFγ u).symm) hγ

end WaldhausenSphere
