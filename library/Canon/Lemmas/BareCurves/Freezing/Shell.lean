/-
Functions of maps that are one near given curves and zero near others.
-/
import Canon.Lemmas.BareCurves.LevelSeparation
import Canon.Lemmas.BareCurves.MapTopology

/-!
# Separation of compact sets of curves

Compact sets of curves, no member of one isomorphic to a member of the other, are separated by a
function that is continuous along nearly holomorphic maps.  So isolated solutions of a path of
perturbations are separated from all other solutions.

## Main results

* `BareCurves.exists_isMapContinuous_zero_one`: **Urysohn's lemma** for compact sets of curves.
* `BareCurves.exists_forall_shell`: isolated solutions and the other ones.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

section Path

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- **Urysohn's lemma for compact sets of curves** `A` and `B`, at varying times.  If no member of
`A` is isomorphic to a member of `B`, a function that is continuous along nearly holomorphic maps
is one near `A` and zero near `B`. -/
theorem exists_isMapContinuous_zero_one (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {A B : Set (ℝ × BareMap (range i))}
    (hA : ∀ g : Ultrafilter (ℝ × BareMap (range i)), A ∈ g →
      ∃ x ∈ A, ↑g ≤ nearbyAt σ J x.1 x.2)
    (hB : ∀ g : Ultrafilter (ℝ × BareMap (range i)), B ∈ g →
      ∃ x ∈ B, ↑g ≤ nearbyAt σ J x.1 x.2)
    (h₁ : ∀ x ∈ A ∪ B, IsNearlyHolomorphic (σ x.1) (J x.1) x.2)
    (h₂ : ∀ x ∈ A ∪ B, ∀ p ∈ (𝓡∂ 2).interior x.2.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) x.2.toFun q))
    (hAB : ∀ t u v, (t, u) ∈ A → (t, v) ∈ B → ¬u.IsIsomorphic v) :
    ∃ q : ℝ → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) q ∧
      (∀ t u, q t u ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, ∀ᶠ y in @nhds _ (mapTopology σ J (range i)) x, q y.1 y.2 = 1) ∧
        ∀ x ∈ B, ∀ᶠ y in @nhds _ (mapTopology σ J (range i)) x, q y.1 y.2 = 0 := by
  classical
  -- limits are unique up to isomorphism
  have huniq {t s : ℝ} {u v : BareMap (range i)} (hu : (t, u) ∈ A ∪ B) (hv : (s, v) ∈ A ∪ B)
      {g : Filter (ℝ × BareMap (range i))} [g.NeBot] (hgu : g ≤ nearbyAt σ J t u)
      (hgv : g ≤ nearbyAt σ J s v) : t = s ∧ u.IsIsomorphic v := by
    have h0 (t) (u : BareMap (range i)) : Tendsto Prod.fst (nearbyAt σ J t u) (𝓝 t) :=
      tendsto_iSup.2 fun P => tendsto_map'_iff.2 tendsto_fst
    obtain rfl : t = s := tendsto_nhds_unique ((h0 t u).mono_left hgu) ((h0 s v).mono_left hgv)
    refine ⟨rfl, by_contra fun huv => ?_⟩
    obtain ⟨G, hG, hne⟩ := Sheets.exists_tendsto_ne hw hJ hσ hσ' hi hc (h₁ (t, u) hu)
      (h₁ (t, v) hv) (h₂ (t, u) hu) (h₂ (t, v) hv) huv
    have h3 (u : BareMap (range i)) :
        Tendsto (fun x => G x.1 x.2) (nearbyAt σ J t u) (𝓝 (G t u)) :=
      tendsto_iSup.2 fun P => tendsto_map'_iff.2 (hG t u P)
    exact hne (tendsto_nhds_unique ((h3 u).mono_left hgu) ((h3 v).mono_left hgv))
  have hrefl (u : BareMap (range i)) : u.IsIsomorphic u :=
    ⟨.refl _ _ _, BorderedRiemannSurface.isBiholomorphism_refl, rfl⟩
  have hdisj {x} (hx : x ∈ B) : x ∉ A := fun hx' => hAB x.1 x.2 x.2 hx' hx (hrefl _)
  let f (x : ℝ × BareMap (range i)) : ℝ := if x ∈ A then 1 else 0
  have hf (x) (hx : x ∈ A ∪ B) : Tendsto f (nearbyAt σ J x.1 x.2 ⊓ 𝓟 (A ∪ B)) (𝓝 (f x)) := by
    refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
    have hgx := hg.trans inf_le_left
    obtain hgA | hgB := Ultrafilter.union_mem_iff.1 (le_principal_iff.1 (hg.trans inf_le_right))
    · obtain ⟨y, hy, hgy⟩ := hA g hgA
      have hxA : x ∈ A := by
        refine hx.resolve_right fun hxB => ?_
        obtain ⟨h3, h4⟩ := huniq (.inl hy) hx hgy hgx
        exact hAB x.1 y.2 x.2 (by rwa [← h3]) hxB h4
      refine tendsto_const_nhds.congr' (mem_of_superset hgA fun z hz => ?_)
      exact (if_pos hxA).trans (if_pos hz).symm
    · obtain ⟨y, hy, hgy⟩ := hB g hgB
      have hxA : x ∉ A := fun hxA => by
        obtain ⟨h3, h4⟩ := huniq hx (.inr hy) hgx hgy
        exact hAB x.1 x.2 y.2 hxA (by rwa [h3]) h4
      refine tendsto_const_nhds.congr' (mem_of_superset hgB fun z hz => ?_)
      exact (if_neg hxA).trans (if_neg (hdisj hz)).symm
  obtain ⟨G, hG, hGf, -⟩ := exists_tendsto_eq hw hJ hσ hσ' hi hc (fun g hg =>
    (Ultrafilter.union_mem_iff.1 hg).elim
      (fun h => (hA g h).imp fun x hx => ⟨.inl hx.1, hx.2⟩)
      fun h => (hB g h).imp fun x hx => ⟨.inr hx.1, hx.2⟩) h₁ h₂ hf zero_le_one fun x _ => by
        simp only [f]
        split_ifs <;> simp
  let := mapTopology σ J (range i)
  have hG' : Continuous G := (isMapContinuous_iff (f := fun t u => G (t, u))).1 hG
  refine ⟨fun t v => max 0 (min 1 (3 * G (t, v) - 1)), fun t u P => tendsto_const_nhds.max
    (tendsto_const_nhds.min (((hG t u P).const_mul 3).sub_const 1)),
    fun t u => ⟨le_max_left _ _, by simp⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have h4 : G x = 1 := (hGf x (.inl hx)).trans (if_pos hx)
    filter_upwards [hG'.continuousAt.eventually (lt_mem_nhds
      (show 2 / 3 < G x by rw [h4]; norm_num))] with y hy
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have h4 : G x = 0 := (hGf x (.inr hx)).trans (if_neg (hdisj hx))
    filter_upwards [hG'.continuousAt.eventually (gt_mem_nhds
      (show G x < 1 / 3 by rw [h4]; norm_num))] with y hy
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

end Path

section Static

variable {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

omit [FiniteDimensional ℝ E] in
/-- The maps near isomorphic maps are the same. -/
theorem nearbyAt_le_of_isIsomorphic {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
    {L : Set X} {t : ℝ} {u v : BareMap L} (h : u.IsIsomorphic v) :
    nearbyAt σ J t u ≤ nearbyAt σ J t v := by
  obtain ⟨e, he, h⟩ := h
  refine iSup_le fun P => le_iSup_of_le (P.map e.toEquiv.toEmbedding) ?_
  have h1 : Tendsto (fun q : Σ w : BareMap L, u.carrier → w.carrier =>
      (⟨q.1, fun p => q.2 (e.symm p)⟩ : Σ w : BareMap L, v.carrier → w.carrier))
      (nearly (σ t) (J t) u P) (nearly (σ t) (J t) v (P.map e.toEquiv.toEmbedding)) :=
    tendsto_inf.2 ⟨(BareMap.tendsto_exactApproach he h P).mono_left inf_le_left,
      tendsto_principal.2 (mem_inf_of_right fun q hq => hq)⟩
  exact tendsto_map.comp (tendsto_id.prodMap h1)

variable {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ}
  {K : Set X} {a ε₀ : ℝ}

/-- **The shell.**  Along a small path of perturbations the maps `u j` are solutions, isolated at
all times.  A function that is continuous along nearly holomorphic maps is one near them and zero
near all other solutions. -/
theorem exists_forall_shell (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hK : IsCompact K) (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ m, n ≤ m → ∀ Λ : Family (T := ℝ) (fun _ => σ) (fun _ => J) (fun _ => J) (range i),
      Λ.IsSmall ε → ∀ {r : ℕ} (u : Fin r → BareMap (range i)),
      (∀ j, ∃ t ∈ Icc (0 : ℝ) 1, u j ∈ Λ.solutions 𝒜 m t) →
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ P, ∀ᶠ q in 𝓝 t ×ˢ nearly σ J (u j) P,
        q.2.1 ∈ Λ.solutions 𝒜 m q.1 → (u j).IsIsomorphic q.2.1) →
      ∃ q : Unit → BareMap (range i) → ℝ,
        IsMapContinuous (fun _ => σ) (fun _ => J) (range i) q ∧ (∀ v, q () v ∈ Icc (0 : ℝ) 1) ∧
        (∀ j, ∀ᶠ x in @nhds _ (mapTopology (fun _ => σ) (fun _ => J) (range i)) ((), u j),
          q () x.2 = 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ Λ.solutions 𝒜 m t, (∀ j, ¬(u j).IsIsomorphic v) →
          ∀ᶠ x in @nhds _ (mapTopology (fun _ => σ) (fun _ => J) (range i)) ((), v),
            q () x.2 = 0 := by
  have hJ' (t : ℝ) : IsSmoothFamily (fun _ => J) t :=
    ⟨univ, univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩
  have hσ' := isContinuousFamily_of_isTamed hσ
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_isCompactPath hw hJ' (fun _ => hσ) hσ' (fun _ => hi) hc hK
    hε₀ fun _ _ => hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_near_le (L := range i) hJ' (fun _ => hσ) hσ' hK hε₀
    fun _ _ => hA
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_isNearlyHolomorphic_of_isWithin hJ hσ (range i) hK
  obtain ⟨ε, hε, hε0, hε1, hε2, hε3⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ :=
    ⟨min (min ε₀ ε₁) (min ε₂ ε₃), by positivity, by simp⟩
  refine ⟨ε, hε, fun m hm Λ hΛ r u hu hu' => ?_⟩
  have hsmall {r : ℝ} (h : ε ≤ r) (t u k p x) : IsWithin σ J r x (Λ.branch t u k p x) (J x) :=
    isWithin_mono hσ hε.le h (hΛ t u k p x)
  let R : Set (BareMap (range i)) := {v | ∃ t ∈ Icc (0 : ℝ) 1, v ∈ Λ.solutions 𝒜 m t}
  have hconf {v} (hv : v ∈ R) (p) : v.toFun p ∈ K := by
    obtain ⟨t, -, ⟨k, hk⟩, hn, hv⟩ := hv
    exact (hA v _ (fun p => hsmall hε0 t v k p _) hk (hm.trans hn) hv).1 p
  have hnear {v} (hv : v ∈ R) : IsNearlyHolomorphic σ J v := by
    have ⟨t, _, ⟨k, hk⟩, _⟩ := hv
    exact h₃ v _ (fun p => hsmall hε3 t v k p _) hk (hconf hv)
  have hcrit {v} (hv : v ∈ R) (p) (hp : p ∈ (𝓡∂ 2).interior v.carrier) :
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) v.toFun q) := by
    obtain ⟨t, -, ⟨k, hk⟩, -⟩ := hv
    exact eventually_injective_curveDeriv_of_isHolomorphic
      (fun p a => DFunLike.congr_fun (Λ.comp_self t v k p _) a)
      ((Λ.contMDiff t v k).comp (contMDiff_id.prodMk hk.1)) hk hp
  have hpure (j) : pure (u j) ≤ nearby σ J (u j) := by
    have h : (pure ⟨u j, id⟩ : Filter (Σ v : BareMap (range i), (u j).carrier → v.carrier)) ≤
        nearly σ J (u j) ∅ := le_inf (BareMap.pure_le_exactApproach
          BorderedRiemannSurface.isBiholomorphism_refl rfl ∅)
      (le_principal_iff.2 (mem_pure.2 (hnear (hu j))))
    exact (map_mono h).trans (le_iSup (fun P => (nearly σ J (u j) P).map Sigma.fst) ∅)
  -- the other solutions are compact
  let B : Set (BareMap (range i)) := {v ∈ R | ∀ j, ¬(u j).IsIsomorphic v}
  have hB (g : Ultrafilter (BareMap (range i))) (hg : B ∈ g) : ∃ v ∈ B, ↑g ≤ nearby σ J v := by
    choose! τ hτ hτ' using fun (v : BareMap (range i)) (hv : v ∈ R) => hv
    have hgR : R ∈ g := mem_of_superset hg fun v hv => hv.1
    obtain ⟨t, ht, hgt⟩ := isCompact_Icc.ultrafilter_le_nhds (g.map τ)
      (le_principal_iff.2 (Ultrafilter.mem_map.2 (mem_of_superset hgR hτ)))
    have hgτ : Tendsto τ g (𝓝[Icc 0 1] t) :=
      tendsto_nhdsWithin_iff.2 ⟨hgt, mem_of_superset hgR hτ⟩
    obtain ⟨v, hv, hgv⟩ := h₁ (fun _ => J) Λ (fun t _ => hsmall hε1 t) t ht
      (g.map fun v => (τ v, v)) (tendsto_map'_iff.2 hgτ)
      (eventually_map.2 (mem_of_superset hgR fun v hv => ⟨(hτ' v hv).1,
        hm.trans (hτ' v hv).2.1, (hτ' v hv).2.2⟩))
    have hgv' : Tendsto (fun v => (τ v, v)) g (nearbyAt (fun _ => σ) (fun _ => J) t v) :=
      hgv.trans (h₂ (fun _ => J) Λ (fun t _ => hsmall hε2 t) t ht v)
    have hgv'' : ↑g ≤ nearby σ J v := (tendsto_snd_nearbyAt t v).comp hgv'
    obtain ⟨v', hv', hvR⟩ := g.nonempty_of_mem (inter_mem
      (hgv'' (eventually_eulerCharacteristic_le hw hJ hσ hi hc hK v)) hgR)
    refine ⟨v, ⟨⟨t, ht, hv.1, (hτ' v' hvR).2.1.trans (hv' (hconf hvR)), hv.2.2⟩, fun j hj => ?_⟩,
      hgv''⟩
    have h4 : ∀ᶠ q in nearbyAt (fun _ => σ) (fun _ => J) t (u j),
        q.2 ∈ Λ.solutions 𝒜 m q.1 → (u j).IsIsomorphic q.2 :=
      mem_iSup.2 fun P => mem_map.2 (hu' j t ht P)
    obtain ⟨v₁, hv₁, hvB⟩ := g.nonempty_of_mem (inter_mem
      (hgv' (nearbyAt_le_of_isIsomorphic hj.symm h4)) hg)
    exact hvB.2 j (hv₁ (hτ' v₁ hvB.1))
  have hA' (g : Ultrafilter (BareMap (range i))) (hg : range u ∈ g) :
      ∃ v ∈ range u, ↑g ≤ nearby σ J v := by
    obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := g.eq_pure_of_finite_mem (finite_range u) hg
    exact ⟨u j, mem_range_self j, hpure j⟩
  have hAB {x : ℝ × BareMap (range i)} (hx : x ∈ ({0} ×ˢ range u ∪ {0} ×ˢ B : Set _)) :
      x.2 ∈ R := by
    obtain ⟨-, j, hj⟩ | ⟨-, hx, -⟩ := hx
    · exact hj ▸ hu j
    · exact hx
  obtain ⟨q, hq, hq', h4, h5⟩ := exists_isMapContinuous_zero_one hw hJ' (fun _ => hσ) hσ'
    (fun _ => hi) hc (exists_le_nearbyAt hA') (exists_le_nearbyAt hB) (fun x hx => hnear (hAB hx))
    (fun x hx => hcrit (hAB hx)) (by
      rintro t _ v ⟨-, j, rfl⟩ ⟨-, hv⟩
      exact hv.2 j)
  let := mapTopology (T := Unit) (fun _ => σ) (fun _ => J) (range i)
  let := mapTopology (T := ℝ) (fun _ => σ) (fun _ => J) (range i)
  have hF : Continuous fun x : Unit × BareMap (range i) => ((0 : ℝ), x.2) :=
    ⟨fun U hU x hx P => (tendsto_const_nhds.prodMk tendsto_snd).eventually (hU _ hx P)⟩
  exact ⟨fun _ => q 0, fun _ u P => (hq 0 u P).comp (tendsto_const_nhds.prodMk tendsto_snd),
    hq' 0, fun j => (hF.tendsto ((), u j)).eventually (h4 _ ⟨rfl, mem_range_self j⟩),
    fun t ht v hv huv => (hF.tendsto ((), v)).eventually (h5 _ ⟨rfl, ⟨t, ht, hv⟩, huv⟩)⟩

end Static

end BareCurves
