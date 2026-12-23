/-
Lemmas only: the branches that a solution near a given one solves.
-/
import Canon.Lemmas.BareCurves.CompactSolutions
import Canon.Lemmas.BareCurves.Index

/-!
# The branches solved by nearby solutions

Near a solution `u` of a family of perturbations the branches that `u` solves are given almost
complex structures of the target.  All solutions near `u` solve these branches only, since a branch
that they solve tends to a branch that `u` solves.

## Main results

* `BareCurves.Family.exists_perm_forall_eventually_isWithin`: the branches tend to those of the
  limit, in one order.
* `BareCurves.exists_forall_isHolomorphic_branch`: limits of solutions are solutions.
* `BareCurves.exists_forall_symm_of_tendsto`, `BareCurves.exists_forall_symm`: the branches solved
  by solutions near a given one.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Along an ultrafilter of maps that tend to `u` off `P` the branches tend, up to a permutation, to
those of `u`. -/
theorem Family.exists_perm_forall_eventually_isWithin {T : Type} [TopologicalSpace T]
    {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {L : Set X}
    (Γ : Family σ J J₀ L) {t : T} (ht : (σ t).IsTamed (J t)) {u : BareMap L} {P : Finset u.carrier}
    (l : Ultrafilter (T × Σ v : BareMap L, u.carrier → v.carrier))
    (hl : ↑l ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u P) {K : Set X} (hK : IsCompact K) :
    ∃ π : Equiv.Perm (Fin Γ.number), ∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0,
      ∀ᶠ q : T × Σ v : BareMap L, u.carrier → v.carrier in l, ∀ k, ∀ p ∉ O, ∀ x ∈ K,
        IsWithin (σ t) (J t) ε x (Γ.branch q.1 q.2.1 (π k) (q.2.2 p) x) (Γ.branch t u k p x) := by
  by_contra! h
  choose O hO hP ε hε h using h
  obtain ⟨ε', hε', hεε⟩ : ∃ ε' > 0, ∀ π, ε' ≤ ε π := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ π, r ≤ ε π := eventually_all.2 fun π =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hε π))
    obtain ⟨r, hr, hr'⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, hr', hr⟩
  have h1 := hl (Γ.continuity t u P (⋂ π, O π) (isOpen_iInter_of_finite hO)
    (subset_iInter hP) K hK ε' hε')
  obtain ⟨q, ⟨π, hπ⟩, hq⟩ := (Eventually.and h1 (eventually_all.2 h)).exists
  obtain ⟨k, p, hp, x, hx, hpx⟩ := hq π
  exact hpx (isWithin_mono ht hε'.le (hεε _) (hπ k p (fun h => hp (mem_iInter.1 h _)) x hx))

/-- Off `P` the maps that tend to `u` converge. -/
theorem tendsto_apply_approach {X : Type} [TopologicalSpace X] {L : Set X} (u : BareMap L)
    {P : Finset u.carrier} {p : u.carrier} (hp : p ∉ P) :
    Tendsto (fun q : Σ v : BareMap L, u.carrier → v.carrier => q.1.toFun (q.2 p))
      (u.exactApproach P) (𝓝 (u.toFun p)) := by
  refine tendsto_nhds.2 fun N hN hpN => ?_
  have hW : IsOpen ({p}ᶜ : Set u.carrier) := isClosed_singleton.isOpen_compl
  refine mem_of_superset (mem_iInf_of_mem {p}ᶜ (mem_iInf_of_mem ⟨hW, fun q hq hqp => hp (hqp ▸ hq)⟩
    (mem_iInf_of_mem ({p}ᶜ ×ˢ univ ∪ univ ×ˢ N) (mem_iInf_of_mem
      ⟨(hW.prod isOpen_univ).union (isOpen_univ.prod hN), fun q => ?_⟩ (mem_principal_self _)))))
      fun q hq => ?_
  · exact (hq.2.1 p (by simp)).elim (fun h => absurd rfl h.1) fun h => h.2
  · rcases eq_or_ne q p with rfl | hq
    · exact .inr ⟨mem_univ _, hpN⟩
    · exact .inl ⟨hq, mem_univ _⟩

/-- Members of the sets `S s` that tend to `u` are near `u`. -/
theorem tendsto_near {X : Type} [TopologicalSpace X] {L : Set X} {S : ℝ → Set (BareMap L)} {t : ℝ}
    {u : BareMap L} {P : Finset u.carrier}
    {l : Filter (ℝ × Σ v : BareMap L, u.carrier → v.carrier)}
    (hl : l ≤ 𝓝[Icc 0 1] t ×ˢ u.exactApproach P) (hS : ∀ᶠ q in l, q.2.1 ∈ S q.1) :
    Tendsto (fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier => (q.1, q.2.1)) l (near S t u) :=
  tendsto_inf.2 ⟨(tendsto_map.mono_left hl).mono_right (le_iSup (fun P =>
    (𝓝[Icc 0 1] t ×ˢ u.exactApproach P).map fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier =>
      (q.1, q.2.1)) P), tendsto_principal.2 hS⟩

/-- Smooth families of endomorphisms that are as close as wished near a point are equal there. -/
theorem eq_of_forall_frequently_isWithin {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) {A B : P → EndoField E X} {q₀ : P × X}
    (hA : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) q₀)
    (hB : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (B q.1 q.2)) q₀)
    (h : ∀ ε > 0, ∃ᶠ q in 𝓝 q₀, IsWithin σ J ε q.2 (A q.1 q.2) (B q.1 q.2)) :
    A q₀.1 q₀.2 = B q₀.1 q₀.2 := by
  refine ContinuousLinearMap.ext fun v => by_contra fun hv => ?_
  have h0 := hσ _ _ (sub_ne_zero.2 hv)
  have hV : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) q.2
        (FiberBundle.extend E v q.2)) q₀ :=
    (FiberBundle.contMDiffAt_extend (k := ∞) 𝓘(ℝ, E) E v).comp q₀ contMDiffAt_snd
  have hJs : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J q.2)) q₀ := (hJ.contMDiff.comp contMDiff_snd) q₀
  have h1 := hA.clm_bundle_apply hV
  have h2 := hB.clm_bundle_apply hV
  have h3 := hJs.clm_bundle_apply h1
  have h4 := hJs.clm_bundle_apply h2
  have hF := (((continuousAt_apply (σ := σ) h1.continuousAt h3.continuousAt).sub
    (continuousAt_apply (σ := σ) h1.continuousAt h4.continuousAt)).sub
    (continuousAt_apply (σ := σ) h2.continuousAt h3.continuousAt)).add
    (continuousAt_apply (σ := σ) h2.continuousAt h4.continuousAt)
  have hG := continuousAt_apply (σ := σ) hV.continuousAt (hJs.clm_bundle_apply hV).continuousAt
  have h5 (ε : ℝ) (hε : 0 < ε) := le_of_tendsto_of_tendsto_of_frequently hF.tendsto
    (hG.const_mul (ε ^ 2)).tendsto ((h ε hε).mono fun q h =>
      (apply_two_sub (E := E) (σ.toFun q.2) (J q.2) _ _).symm.trans_le
        (h (FiberBundle.extend E v q.2)))
  simp only [Pi.add_apply, Pi.sub_apply, FiberBundle.extend_apply_self] at h5
  have h6 : Tendsto (fun ε : ℝ => ε ^ 2 * σ.toFun q₀.2 ![v, J q₀.2 v]) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun ε : ℝ => ε ^ 2 * σ.toFun q₀.2 ![v, J q₀.2 v] := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  exact h0.not_ge (ge_of_tendsto h6 (eventually_mem_nhdsWithin.mono fun ε hε =>
    (apply_two_sub (E := E) (σ.toFun q₀.2) (J q₀.2) _ _).trans_le (h5 ε hε)))

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} {K : Set X}

/-- **Limits of solutions**: solutions of the branch `j` that tend to `u` are nearly holomorphic,
and `u` solves each branch to which the branches `j` tend. -/
theorem exists_forall_isHolomorphic_branch (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
    (hK : IsCompact K) {t₀ : ℝ} (hJ : IsSmoothFamily J t₀) :
    ∃ ε > 0, ∃ N, IsOpen N ∧ t₀ ∈ N ∧ ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      ∀ t ∈ N, ∀ (u : BareMap (range i)) (P : Finset u.carrier), (∀ p, u.toFun p ∈ K) →
        ∀ (l : Ultrafilter (ℝ × Σ v : BareMap (range i), u.carrier → v.carrier)) (j : Fin Γ.number),
          ↑l ≤ 𝓝 t ×ˢ u.exactApproach P →
          (∀ᶠ q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier in l,
            (∀ p x, IsWithin (σ q.1) (J q.1) ε x (Γ.branch q.1 q.2.1 j p x) (J q.1 x)) ∧
              (∀ p, q.2.1.toFun p ∈ K) ∧ q.2.1.IsHolomorphic (Γ.branch q.1 q.2.1 j)) →
          ↑l ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u P ∧ ∀ m, (∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0,
            ∀ᶠ q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier in l, ∀ p ∉ O, ∀ x ∈ K,
              IsWithin (σ t) (J t) ε x (Γ.branch q.1 q.2.1 j (q.2.2 p) x) (Γ.branch t u m p x)) →
            u.IsHolomorphic (Γ.branch t u m) := by
  have hJ₀ := hJ.isAlmostComplexStructure
  obtain ⟨r, hr, hlim⟩ := isHolomorphic_of_tendsto.{1} hJ₀ (hσ t₀) (hi t₀) hK
  obtain ⟨ε, hε, N, hN, ht₀, hNK⟩ := hσ'.exists_nearby hJ hσ hK hr
  refine ⟨ε, hε, N, hN, ht₀, fun J₀ Γ t ht u P hu l j hl hlj => ?_⟩
  let G : Set (ℝ × Σ v : BareMap (range i), u.carrier → v.carrier) :=
    {q | q.1 ∈ N ∧
      (∀ p x, IsWithin (σ q.1) (J q.1) ε x (Γ.branch q.1 q.2.1 j p x) (J q.1 x)) ∧
        (∀ p, q.2.1.toFun p ∈ K) ∧ q.2.1.IsHolomorphic (Γ.branch q.1 q.2.1 j)}
  have hG : G ∈ l := Eventually.and (hl (tendsto_fst.eventually (hN.mem_nhds ht))) hlj
  have hn {q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier} (hq : q ∈ G)
      (p : q.2.1.carrier) := (hNK q.1 hq.1 _ (hq.2.2.1 p)).1
    (Γ.branch q.1 q.2.1 j p (q.2.1.toFun p)) (hq.2.1 p _)
  refine ⟨?_, fun m hm => ?_⟩
  · refine tendsto_id'.1 (Tendsto.prodMk (tendsto_fst.mono_left hl) (tendsto_inf.2
      ⟨tendsto_snd.mono_left hl, tendsto_principal.2 (mem_of_superset hG ?_)⟩))
    refine fun (q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier) hq =>
      isNearlyHolomorphic_of_isHolomorphic hq.2.2.2 (fun _ => Γ.comp_self _ _ _ _ _) fun p b => ?_
    obtain ⟨h, h'⟩ := (hn hq p).2.2 t ht
    have h1 := h b
    rw [sub_apply] at h1
    exact ⟨by linarith, h' b⟩
  · have hG' : range (Subtype.val : G → _) ∈ l := by rwa [Subtype.range_coe]
    let l' : Ultrafilter G := l.comap Subtype.val_injective hG'
    have hll : Tendsto (Subtype.val : G → _) l' l := tendsto_comap
    refine hlim (α := G) l' (fun q => q.1.2.1) (fun q => Γ.branch q.1.1 q.1.2.1 j)
      (fun q => Γ.comp_self _ _ _) (fun q p => (hn q.2 p).1) (fun q => q.2.2.2.2) u P
        (fun q => q.1.2.2) ?_ hu _ (Γ.comp_self _ _ _) (Γ.contMDiff _ _ _) fun O hO hPO δ hδ => ?_
    · exact (tendsto_snd.mono_left hl).comp hll
    · have h1 := hll.eventually (hm O hO hPO (δ / 2) (half_pos hδ))
      filter_upwards [h1] with q hq p hp
      have h := (hNK t ht _ (q.2.2.2.1 (q.1.2.2 p))).2 _ _ _ (hq p hp _ (q.2.2.2.1 (q.1.2.2 p)))
      rwa [mul_div_cancel₀ _ two_ne_zero] at h

variable {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ}
  {a ε₀ : ℝ}

/-- The result near one time. -/
private theorem exists_forall_symm_near (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
    (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀)
    (hJJ : ∀ t, IsAlmostComplexStructure (J t)) {t₀ : ℝ} (hJ : IsSmoothFamily J t₀) :
    ∃ ε > 0, ∃ N ∈ 𝓝 t₀, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ N, ∀ u ∈ Γ.solutions 𝒜 n t, ∀ (Q : Type) [NormedAddCommGroup Q]
        [NormedSpace ℝ Q] (J' : Fin Γ.number → Q → EndoField E X) (b : ℝ × BareMap (range i) → Q),
        Tendsto b (near (Γ.solutions 𝒜 n) t u) (𝓝 (b (t, u))) →
        (∀ k, u.IsHolomorphic (Γ.branch t u k) → IsSmoothFamily (J' k) (b (t, u)) ∧
          (σ t).IsTamed (J' k (b (t, u))) ∧ u.IsHolomorphic fun _ => J' k (b (t, u))) →
        ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, ∀ π : Equiv.Perm (Fin Γ.number),
          (∀ k, u.IsHolomorphic (Γ.branch t u k) →
            ∀ p, Γ.branch q.1 q.2 (π k) p (q.2.toFun p) = J' k (b q) (q.2.toFun p)) →
          ∀ j, q.2.IsHolomorphic (Γ.branch q.1 q.2 j) →
            u.IsHolomorphic (Γ.branch t u (π.symm j)) := by
  obtain ⟨ε, hε, N, hN, ht₀, hNΓ⟩ := exists_forall_isHolomorphic_branch hσ hσ' hi hK hJ
  refine ⟨min ε ε₀, lt_min hε hε₀, N, hN.mem_nhds ht₀,
    fun J₀ Γ hΓ t ⟨ht, htN⟩ u hu Q _ _ J' b hb hJ' => ?_⟩
  have hconf {s} (hs : s ∈ Icc (0 : ℝ) 1) {v} (hv : v ∈ Γ.solutions 𝒜 n s) :
      ∀ p, v.toFun p ∈ K := by
    obtain ⟨⟨k, hk⟩, hv⟩ := hv
    exact (hA s hs v (Γ.branch s v k) (fun p => isWithin_mono (hσ _) (lt_min hε hε₀).le
      (min_le_right _ _) (hΓ _ hs _ _ _ _)) hk hv.1 hv.2).1
  refine eventually_inf_principal.2 (mem_iSup.2 fun P => mem_map.2 ?_)
  by_contra h
  have hne := neBot_iff.2 (mt mem_iff_inf_principal_compl.2 h)
  obtain ⟨l, hl⟩ := @Ultrafilter.exists_le _ _ hne
  have h1 : ∀ᶠ q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier in l,
      ∃ (π : Equiv.Perm (Fin Γ.number)) (j : Fin Γ.number),
        ¬ u.IsHolomorphic (Γ.branch t u (π.symm j)) ∧ q.2.1 ∈ Γ.solutions 𝒜 n q.1 ∧
        (∀ k, u.IsHolomorphic (Γ.branch t u k) →
          ∀ p, Γ.branch q.1 q.2.1 (π k) p (q.2.1.toFun p) =
            J' k (b (q.1, q.2.1)) (q.2.1.toFun p)) ∧
        q.2.1.IsHolomorphic (Γ.branch q.1 q.2.1 j) := by
    filter_upwards [le_principal_iff.1 (hl.trans inf_le_right)] with q hq
    by_contra h'
    exact hq fun h1 π h2 j h3 => by_contra fun h4 => h' ⟨π, j, h4, h1, h2, h3⟩
  obtain ⟨π, h1⟩ := Ultrafilter.eventually_exists_iff.1 h1
  obtain ⟨j, h1⟩ := Ultrafilter.eventually_exists_iff.1 h1
  have hj := (eventually_const.1 (h1.mono fun q hq => hq.1))
  replace hl := hl.trans inf_le_left
  have hl' : ↑l ≤ 𝓝 t ×ˢ u.exactApproach P := hl.trans (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
  have hln : Tendsto (fun q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier => (q.1, q.2.1)) l
      (near (Γ.solutions 𝒜 n) t u) := tendsto_near hl (h1.mono fun q hq => hq.2.1)
  have hlt : ∀ᶠ q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier in l,
      q.1 ∈ Icc (0 : ℝ) 1 := hl (tendsto_fst.eventually self_mem_nhdsWithin)
  obtain ⟨h2, h3⟩ := hNΓ J₀ Γ t htN u P (hconf ht hu) l j hl' (by
    filter_upwards [h1, hlt] with q hq hq'
    exact ⟨fun p x => isWithin_mono (hσ _) (lt_min hε hε₀).le (min_le_left _ _)
      (hΓ _ hq' _ _ _ _), hconf hq' hq.2.1, hq.2.2.2⟩)
  obtain ⟨π', hπ'⟩ := Γ.exists_perm_forall_eventually_isWithin (hσ t) l h2 hK
  -- the branches that `u` solves
  have h4 {k} (hk : u.IsHolomorphic (Γ.branch t u k)) :
      u.IsHolomorphic (Γ.branch t u (π'.symm (π k))) := by
    obtain ⟨hJk, hσk, huk⟩ := hJ' k hk
    have h5 (p) (hp : p ∉ P) :
        J' k (b (t, u)) (u.toFun p) = Γ.branch t u (π'.symm (π k)) p (u.toFun p) := by
      refine eq_of_forall_frequently_isWithin (A := J' k)
        (B := fun _ => Γ.branch t u (π'.symm (π k)) p) (q₀ := (b (t, u), u.toFun p)) (hJJ t) (hσ t)
          ?_ ?_ fun δ hδ => ?_
      · obtain ⟨O, hO, -, hJO⟩ := hJk
        exact hJO.contMDiffAt (prod_mem_nhds hO univ_mem)
      · exact ((Γ.contMDiff t u (π'.symm (π k))).comp
          (contMDiff_const.prodMk contMDiff_id)).comp contMDiff_snd _
      · have h6 : Tendsto (fun q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier =>
            (b (q.1, q.2.1), q.2.1.toFun (q.2.2 p))) l (𝓝 (b (t, u), u.toFun p)) :=
          (hb.comp hln).prodMk_nhds (((tendsto_apply_approach u hp).comp tendsto_snd).mono_left hl')
        refine h6.frequently (Eventually.frequently ?_)
        filter_upwards [h1, hlt, hπ' {p}ᶜ isClosed_singleton.isOpen_compl
          (fun q hq hqp => hp (hqp ▸ hq)) δ hδ] with q hq hq' hq''
        have h7 := hq'' (π'.symm (π k)) p (by simp) _ (hconf hq' hq.2.1 (q.2.2 p))
        rwa [π'.apply_symm_apply, hq.2.2.1 k hk] at h7
    have hF : IsClosed {p | IsWithin (σ t) (J' k (b (t, u))) 0 (u.toFun p)
        (Γ.branch t u (π'.symm (π k)) p (u.toFun p)) (J' k (b (t, u)) (u.toFun p))} :=
      (isClosed_setOf_isWithin hJk.isAlmostComplexStructure (Γ.contMDiff t u (π'.symm (π k)))
        0).preimage (continuous_id.prodMk u.continuous_toFun)
    have := u.neBot_punctured
    refine (isHolomorphic_congr fun p => ?_).2 huk
    have h6 := hF.closure_subset_iff.2 (fun p hp v => ?_) (dense_univ.sdiff_finset P p)
    · exact ContinuousLinearMap.ext fun v => sub_eq_zero.1 (by_contra fun hv =>
        (hσk _ _ hv).not_ge ((h6 v).trans_eq (by rw [sq, zero_mul, zero_mul])))
    · have h7 : (Γ.branch t u (π'.symm (π k)) p (u.toFun p) - J' k (b (t, u)) (u.toFun p)) v =
          0 := by rw [h5 p hp.2, sub_self, zero_apply]
      rw [h7, sq, zero_mul, zero_mul]
      exact ((σ t).toFun _).map_coord_zero 0 rfl |>.le
  have h5 : u.IsHolomorphic (Γ.branch t u (π'.symm j)) := by
    refine h3 _ fun O hO hPO δ hδ => (hπ' O hO hPO δ hδ).mono fun q hq p hp x hx => ?_
    simpa using hq (π'.symm j) p hp x hx
  classical
  let A : Finset (Fin Γ.number) := {k | u.IsHolomorphic (Γ.branch t u k)}
  obtain ⟨k, hk, hkj⟩ := Finset.surjOn_of_injOn_of_card_le (s := A) (t := A)
    (fun k => π'.symm (π k)) (fun k hk => by simpa [A] using h4 (by simpa [A] using hk))
      (π'.symm.injective.comp π.injective).injOn le_rfl (show π'.symm j ∈ A by simpa [A] using h5)
  obtain rfl : π k = j := π'.symm.injective hkj
  exact hj (by simpa [A] using hk)

/-- **The branches solved near a solution**, if the branches that it solves belong to families of
almost complex structures with parameters `b`. -/
theorem exists_forall_symm_of_tendsto (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 n t, ∀ (Q : Type) [NormedAddCommGroup Q]
        [NormedSpace ℝ Q] (J' : Fin Γ.number → Q → EndoField E X) (b : ℝ × BareMap (range i) → Q),
        Tendsto b (near (Γ.solutions 𝒜 n) t u) (𝓝 (b (t, u))) →
        (∀ k, u.IsHolomorphic (Γ.branch t u k) → IsSmoothFamily (J' k) (b (t, u)) ∧
          (σ t).IsTamed (J' k (b (t, u))) ∧ u.IsHolomorphic fun _ => J' k (b (t, u))) →
        ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, ∀ π : Equiv.Perm (Fin Γ.number),
          (∀ k, u.IsHolomorphic (Γ.branch t u k) →
            ∀ p, Γ.branch q.1 q.2 (π k) p (q.2.toFun p) = J' k (b q) (q.2.toFun p)) →
          ∀ j, q.2.IsHolomorphic (Γ.branch q.1 q.2 j) →
            u.IsHolomorphic (Γ.branch t u (π.symm j)) := by
  have h (t₀) := exists_forall_symm_near hσ hσ' hi hK hε₀ hA
    (fun t => (hJ t).isAlmostComplexStructure) (hJ t₀)
  choose ε hε N hN h using h
  obtain ⟨s, -, hs⟩ := isCompact_Icc.elim_nhds_subcover N (s := Icc (0 : ℝ) 1) fun t _ => hN t
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ s, r ≤ ε t := (s.eventually_all).2 fun t _ =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hε t))
  obtain ⟨r, hr, hr'⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨r, hr', fun J₀ Γ hΓ t ht => ?_⟩
  obtain ⟨t₀, ht₀, htt⟩ := mem_iUnion₂.1 (hs ht)
  exact h t₀ J₀ Γ (fun t ht u k p x => isWithin_mono (hσ _) (le_of_lt hr') (hr t₀ ht₀)
    (hΓ t ht u k p x)) t ⟨ht, htt⟩

/-- **The branches solved near a solution.** -/
theorem exists_forall_symm (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
    (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 n t, ∀ J' : Fin Γ.number → ℝ → EndoField E X,
        (∀ k, u.IsHolomorphic (Γ.branch t u k) →
          IsSmoothFamily (J' k) t ∧ (σ t).IsTamed (J' k t) ∧ u.IsHolomorphic fun _ => J' k t) →
        ∀ᶠ q in near (Γ.solutions 𝒜 n) t u, ∀ π : Equiv.Perm (Fin Γ.number),
          (∀ k, u.IsHolomorphic (Γ.branch t u k) →
            ∀ p, Γ.branch q.1 q.2 (π k) p (q.2.toFun p) = J' k q.1 (q.2.toFun p)) →
          ∀ j, q.2.IsHolomorphic (Γ.branch q.1 q.2 j) →
            u.IsHolomorphic (Γ.branch t u (π.symm j)) := by
  obtain ⟨ε, hε, h⟩ := exists_forall_symm_of_tendsto hJ hσ hσ' hi hK hε₀ hA
  refine ⟨ε, hε, fun J₀ Γ hΓ t ht u hu J' => h J₀ Γ hΓ t ht u hu ℝ J' Prod.fst
    (Tendsto.mono_left ?_ (inf_le_left : near (Γ.solutions 𝒜 n) t u ≤ _))⟩
  exact tendsto_iSup.2 fun P => tendsto_map'_iff.2 (tendsto_fst.mono_right nhdsWithin_le_nhds)

end BareCurves
