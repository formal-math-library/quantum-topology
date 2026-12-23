/-
Lemmas only: the branches that curves near a solution of a path nearly solve.
-/
import Canon.Lemmas.BareCurves.CriticalPoints
import Canon.Lemmas.BareCurves.MapTopology
import Canon.Lemmas.BareCurves.MeanSolutions
import Canon.Lemmas.BareCurves.Sheets.SeparateCurves
import Canon.Lemmas.BareCurves.SolvedBranches
import Canon.Lemmas.BareCurves.Value.Weight

/-!
# Branches that are nearly solved

Near a solution of a path of perturbations the branches that it solves are given almost complex
structures of the target.  Curves near the solution may solve a branch in the mean, up to a small
error.  Then the solution solves this branch, in the order near it.

## Main result

* `BareCurves.exists_forall_exists_eq_of_isMeanWithin`: the branches that are nearly solved.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Sections of a bundle along a map that agree at points near `n₀` agree at `n₀`. -/
private theorem eq_of_frequently_eq {B F N : Type*} [TopologicalSpace B] [TopologicalSpace F]
    [T2Space F] [TopologicalSpace N] {V : B → Type*} [TopologicalSpace (Bundle.TotalSpace F V)]
    [∀ b, TopologicalSpace (V b)] [FiberBundle F V] {f : N → B} {Y Z : ∀ n, V (f n)} {n₀ : N}
    (hY : ContinuousAt (fun n => Bundle.TotalSpace.mk' F (f n) (Y n)) n₀)
    (hZ : ContinuousAt (fun n => Bundle.TotalSpace.mk' F (f n) (Z n)) n₀)
    (h : ∃ᶠ n in 𝓝 n₀, Y n = Z n) : Y n₀ = Z n₀ := by
  have h1 := tendsto_nhds_unique_of_frequently_eq
    ((FiberBundle.continuousAt_totalSpace F _).1 hY).2.tendsto
    ((FiberBundle.continuousAt_totalSpace F _).1 hZ).2.tendsto
    (h.mono fun n hn => by simp only [hn])
  let t := trivializationAt F V (f n₀)
  have h2 (v : V (f n₀)) : Bundle.TotalSpace.mk' F (f n₀) v ∈ t.source :=
    FiberBundle.mem_trivializationAt_proj_source (x := Bundle.TotalSpace.mk' F (f n₀) v)
  exact eq_of_heq (Bundle.TotalSpace.mk.inj (t.injOn (h2 (Y n₀)) (h2 (Z n₀))
    (Prod.ext ((t.coe_fst (h2 (Y n₀))).trans (t.coe_fst (h2 (Z n₀))).symm) h1))).2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {i : M → X}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ} {w : X → V}
  (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
  (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
  (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
  (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀)

omit [FiniteDimensional ℝ E] in
/-- Maps tend to `v`, their branches `k` tend to the branch `m` of `v` and are equal to `J'` along
the maps.  If `v` is holomorphic for `J'`, it solves the branch `m`. -/
private theorem isHolomorphic_branch_of_eq {J₀ : ℝ → EndoField E X} {L : Set X}
    (Γ : Family σ J J₀ L) {t₀ : ℝ} (hJ : IsAlmostComplexStructure (J t₀))
    (hσ : (σ t₀).IsTamed (J t₀)) {v : BareMap L} {P : Finset v.carrier}
    {l : Filter (ℝ × Σ v' : BareMap L, v.carrier → v'.carrier)} [l.NeBot]
    (hl : l ≤ 𝓝 t₀ ×ˢ v.exactApproach P) {J' : ℝ → EndoField E X} (hJ' : IsSmoothFamily J' t₀)
    (hv : v.IsHolomorphic fun _ => J' t₀) {k m : Fin Γ.number}
    (hlK : ∀ᶠ q in l, ∀ p, q.2.1.toFun p ∈ K)
    (h : ∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0,
      ∀ᶠ q : ℝ × Σ v' : BareMap L, v.carrier → v'.carrier in l, ∀ p ∉ O, ∀ x ∈ K,
        IsWithin (σ t₀) (J t₀) ε x (Γ.branch q.1 q.2.1 k (q.2.2 p) x) (Γ.branch t₀ v m p x))
    (h' : ∀ᶠ q : ℝ × Σ v' : BareMap L, v.carrier → v'.carrier in l,
      ∀ p, Γ.branch q.1 q.2.1 k p (q.2.1.toFun p) = J' q.1 (q.2.1.toFun p)) :
    v.IsHolomorphic (Γ.branch t₀ v m) := by
  have h1 (p) (hp : p ∉ P) : J' t₀ (v.toFun p) = Γ.branch t₀ v m p (v.toFun p) := by
    refine eq_of_forall_frequently_isWithin (A := J') (B := fun _ => Γ.branch t₀ v m p)
      (q₀ := (t₀, v.toFun p)) hJ hσ ?_ ?_ fun δ hδ => ?_
    · obtain ⟨O, hO, -, hJO⟩ := hJ'
      exact hJO.contMDiffAt (prod_mem_nhds hO univ_mem)
    · exact ((Γ.contMDiff t₀ v m).comp (contMDiff_const.prodMk contMDiff_id)).comp contMDiff_snd _
    · have h2 : Tendsto (fun q : ℝ × Σ v' : BareMap L, v.carrier → v'.carrier =>
          (q.1, q.2.1.toFun (q.2.2 p))) l (𝓝 (t₀, v.toFun p)) :=
        (tendsto_fst.mono_left hl).prodMk_nhds
          (((tendsto_apply_approach v hp).comp tendsto_snd).mono_left hl)
      refine h2.frequently (Eventually.frequently ?_)
      filter_upwards [h', hlK, h {p}ᶜ isClosed_singleton.isOpen_compl
        (fun q hq hqp => hp (hqp ▸ hq)) δ hδ] with q hq hqK hqδ
      rw [← hq]
      exact hqδ p (by simp) _ (hqK _)
  refine (isHolomorphic_congr fun p => ?_).2 hv
  have := v.neBot_punctured
  refine (eq_of_frequently_eq (N := v.carrier) (F := E →L[ℝ] E) (f := v.toFun)
    (V := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (Y := fun p => Γ.branch t₀ v m p (v.toFun p)) (Z := fun p => J' t₀ (v.toFun p)) (n₀ := p)
    ((Γ.contMDiff t₀ v m).continuous.comp (continuous_id.prodMk v.continuous_toFun)).continuousAt
    (hJ'.isAlmostComplexStructure.contMDiff.continuous.comp v.continuous_toFun).continuousAt ?_)
  exact (mem_closure_iff_frequently.1 (dense_univ.sdiff_finset P p)).mono fun q hq =>
    (h1 q hq.2).symm

include hw hJ hσ hσ' hi hc hK hε₀ hA

/-- **Branches that are nearly solved** near the solution `u₀` of the path `Γ` are those that `u₀`
solves.  Near `u₀` these are almost complex structures `J'` of the target, in the order `π`. -/
theorem exists_forall_exists_eq_of_isMeanWithin : ∃ ε > 0, ∀ {J₀ : ℝ → EndoField E X}
    (Γ : Family σ J J₀ (range i)),
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
    ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ u₀ ∈ Γ.solutions 𝒜 n t₀, ∀ J' : Fin Γ.number → ℝ → EndoField E X,
    (∀ k, u₀.IsHolomorphic (Γ.branch t₀ u₀ k) →
      IsSmoothFamily (J' k) t₀ ∧ u₀.IsHolomorphic fun _ => J' k t₀) →
    ∀ (Z : Set (ℝ × BareMap (range i))) (π : ℝ × BareMap (range i) → Equiv.Perm (Fin Γ.number)),
    IsOpen[mapTopology σ J (range i)] Z → (t₀, u₀) ∈ Z →
    (∀ q ∈ Z, ∀ k, u₀.IsHolomorphic (Γ.branch t₀ u₀ k) →
      ∀ p, Γ.branch q.1 q.2 (π q k) p (q.2.toFun p) = J' k q.1 (q.2.toFun p)) →
    ∃ r > 0, ∃ Z' ⊆ Z, IsOpen[mapTopology σ J (range i)] Z' ∧ (t₀, u₀) ∈ Z' ∧
      ∀ x ∈ Z', Nonempty x.2.carrier → ∀ k B, IsNearCurve σ J 𝒜 n ε x.1 x.2 B →
        IsMeanWithin (σ x.1) (J x.1) r x.2 B (Γ.branch x.1 x.2 k) →
          ∃ k', u₀.IsHolomorphic (Γ.branch t₀ u₀ k') ∧ π x k' = k := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_exists_mem_solutions.{1} hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_isNearlyHolomorphic_of_isNearCurve hJ hσ hσ' hK hε₀ hA
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {J₀} Γ hΓ t₀ ht₀ u₀ hu₀ J' hJ' Z π hZ hZ₀ hπ => ?_⟩
  have hε := (lt_min hε₁ hε₂).le
  -- solutions are nearly holomorphic and have isolated critical points
  have hnear {t} (ht : t ∈ Icc (0 : ℝ) 1) {u} (hu : u ∈ Γ.solutions 𝒜 n t) :
      IsNearlyHolomorphic (σ t) (J t) u := by
    obtain ⟨⟨k, hk⟩, hn, hu⟩ := hu
    exact (h₂ t u (Γ.branch t u k) ⟨ht, Γ.comp_self t u k, fun p => isWithin_mono (hσ t) hε
      (min_le_right _ _) (hΓ t ht u k p _), hk, hn, hu⟩).1
  have hcrit {t u} (hu : u ∈ Γ.solutions 𝒜 n t) (p) (hp : p ∈ (𝓡∂ 2).interior u.carrier) :
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) u.toFun q) := by
    obtain ⟨⟨k, hk⟩, -⟩ := hu
    exact eventually_injective_curveDeriv_of_isHolomorphic
      (fun p a => DFunLike.congr_fun (Γ.comp_self t u k p _) a)
      ((Γ.contMDiff t u k).comp (contMDiff_id.prodMk hk.1)) hk hp
  let := mapTopology σ J (range i)
  -- otherwise there are curves that tend to `u₀` and solve other branches
  by_contra! h
  let S : Set ((ℝ × BareMap (range i)) × ℝ) := {y | y.1 ∈ Z ∧ Nonempty y.1.2.carrier ∧ ∃ k B,
    IsNearCurve σ J 𝒜 n (min ε₁ ε₂) y.1.1 y.1.2 B ∧
    IsMeanWithin (σ y.1.1) (J y.1.1) y.2 y.1.2 B (Γ.branch y.1.1 y.1.2 k) ∧
    ∀ k', u₀.IsHolomorphic (Γ.branch t₀ u₀ k') → π y.1 k' ≠ k}
  have hS : (comap (Subtype.val : S → _) (𝓝 (t₀, u₀) ×ˢ 𝓝[>] (0 : ℝ))).NeBot := by
    refine comap_neBot_iff_frequently.2 (frequently_iff.2 fun {U} hU => ?_)
    obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_prod_iff.1 hU
    obtain ⟨r, hr, hr'⟩ := Filter.nonempty_of_mem (inter_mem hU₂ self_mem_nhdsWithin)
    obtain ⟨x, hx, hne, k, B, hB⟩ := h r hr' (Z ∩ interior U₁) inter_subset_left
      (hZ.inter isOpen_interior) ⟨hZ₀, mem_interior_iff_mem_nhds.2 hU₁⟩
    exact ⟨(x, r), hU ⟨interior_subset hx.2, hr⟩, ⟨(x, r), hx.1, hne, k, B, hB⟩, rfl⟩
  let l : Ultrafilter S := .of (comap Subtype.val (𝓝 (t₀, u₀) ×ˢ 𝓝[>] (0 : ℝ)))
  have hl : Tendsto (Subtype.val : S → _) l (𝓝 (t₀, u₀) ×ˢ 𝓝[>] (0 : ℝ)) :=
    tendsto_comap.mono_left (Ultrafilter.of_le _)
  choose k B hB hBk hk using fun m : S => m.2.2.2
  have (m : S) : Nonempty m.1.1.2.carrier := m.2.2.1
  obtain ⟨t₁, ht₁, v, hv, P, ψ, hψ, -, hvk⟩ := h₁ Γ (fun t ht u k p x => isWithin_mono (hσ t) hε
    (min_le_left _ _) (hΓ t ht u k p x)) l (fun m => m.1.1.1) (fun m => m.1.1.2) B k
    (fun m => m.1.2) ((tendsto_snd.comp hl).mono_right nhdsWithin_le_nhds)
    (fun m => (hB m).mono hσ hε (min_le_left _ _)) hBk
  -- their limit is `u₀`
  have hl₁ : Tendsto (fun m : S => m.1.1) l (𝓝 (t₀, u₀)) := tendsto_fst.comp hl
  have hfst : Continuous (Prod.fst : ℝ × BareMap (range i) → ℝ) :=
    ⟨fun U hU q hq P => tendsto_fst.eventually (hU.mem_nhds hq)⟩
  obtain rfl : t₁ = t₀ := tendsto_nhds_unique (tendsto_fst.comp hψ)
    ((hfst.tendsto (t₀, u₀)).comp hl₁)
  have hvu : v.IsIsomorphic u₀ := by
    by_contra huv
    obtain ⟨G, hG, hne⟩ := Sheets.exists_tendsto_ne hw hJ hσ hσ' hi hc (hnear ht₀ hv)
      (hnear ht₀ hu₀) (hcrit hv) (hcrit hu₀) huv
    exact hne (tendsto_nhds_unique ((hG t₁ v P).comp hψ)
      (((isMapContinuous_iff.1 hG).tendsto (t₁, u₀)).comp hl₁))
  obtain ⟨e, he, hev⟩ := hvu
  -- the order of the branches near `v`
  let F (m : S) : ℝ × Σ v' : BareMap (range i), v.carrier → v'.carrier := (m.1.1.1, ⟨m.1.1.2, ψ m⟩)
  obtain ⟨π', hπ'⟩ := Γ.exists_perm_forall_eventually_isWithin (hσ t₁) (l.map F) hψ hK
  obtain ⟨ρ, hρ⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall fun m : S => ⟨π m.1.1, rfl⟩ : ∀ᶠ m in (l : Filter S), ∃ ρ, π m.1.1 = ρ)
  obtain ⟨k₁, hk₁⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall fun m : S => ⟨k m, rfl⟩ : ∀ᶠ m in (l : Filter S), ∃ k₁, k m = k₁)
  -- the branches that `v` solves
  have h3 {k'} (hk' : u₀.IsHolomorphic (Γ.branch t₁ u₀ k')) :
      v.IsHolomorphic (Γ.branch t₁ v (π'.symm (ρ k'))) := by
    obtain ⟨hJk, huk⟩ := hJ' k' hk'
    refine isHolomorphic_branch_of_eq Γ (hJ t₁).isAlmostComplexStructure (hσ t₁) (K := K)
      (l := l.map F) (hψ.trans (Filter.prod_mono le_rfl inf_le_left))
      hJk (huk.comp he hev fun _ => hJk.isAlmostComplexStructure.comp_self) (k := ρ k')
      (eventually_map.2 (.of_forall fun m => (h₂ _ _ _ ((hB m).mono hσ hε (min_le_right _ _))).2))
      (fun O hO hPO δ hδ => (hπ' O hO hPO δ hδ).mono fun q hq p hp x hx => ?_) ?_
    · simpa using hq (π'.symm (ρ k')) p hp x hx
    · refine eventually_map.2 (hρ.mono fun m hm p => ?_)
      have := hπ m.1.1 m.2.1 k' hk' p
      rwa [hm] at this
  have h4 : v.IsHolomorphic (Γ.branch t₁ v (π'.symm k₁)) := by
    refine hvk _ fun O hO hPO δ hδ => ?_
    filter_upwards [hπ' O hO hPO δ hδ, hk₁] with m hm hmk p hp x hx
    simpa [hmk] using hm (π'.symm k₁) p hp x hx
  classical
  obtain ⟨τ, hτ⟩ := exists_perm_of_isBiholomorphism Γ (hσ t₁) (hnear ht₁ hv) he hev
  let A : Finset (Fin Γ.number) := {k | u₀.IsHolomorphic (Γ.branch t₁ u₀ k)}
  let B : Finset (Fin Γ.number) := {k | v.IsHolomorphic (Γ.branch t₁ v k)}
  have hAB : B.card ≤ A.card := Finset.card_le_card_of_surjOn τ fun k hk =>
    ⟨τ.symm k, by simpa [A, ← hτ, B] using hk, by simp⟩
  obtain ⟨k', hk', hkk⟩ := Finset.surjOn_of_injOn_of_card_le (s := A) (t := B)
    (fun k => π'.symm (ρ k)) (fun k hk => by simpa [B] using h3 (by simpa [A] using hk))
      (π'.symm.injective.comp ρ.injective).injOn hAB (show π'.symm k₁ ∈ B by simpa [B] using h4)
  obtain ⟨m, hm, hmk⟩ := (hρ.and hk₁).exists
  exact hk m k' (by simpa [A] using hk') (by rw [hm, hmk]; exact π'.symm.injective hkk)

end BareCurves
