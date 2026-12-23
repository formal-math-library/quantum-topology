/-
Perturbations are continuous along all nearly holomorphic maps that tend to a given one.
-/
import Canon.Lemmas.BareCurves.Domains.ExactChange
import Canon.Lemmas.BareCurves.NaturalOperations
import Canon.Lemmas.BareCurves.NearbyTimes

/-!
# Perturbations along maps whose domains change

The branches of a family of perturbations are continuous along the maps that exactly tend to a given
one.  So they are continuous along all nearly holomorphic maps that tend to it.

## Main result

* `BareCurves.Family.eventually_approach`: the branches of the maps that tend to a given one.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Smooth families of endomorphisms are uniformly continuous on compact sets. -/
theorem exists_isOpen_forall_isWithin {F H S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace S] [ChartedSpace H S]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) {A : S → EndoField E X}
    (hA : ContMDiff (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : S × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Set (S × S), IsOpen N ∧ (∀ p, (p, p) ∈ N) ∧
      ∀ q ∈ N, ∀ x ∈ K, IsWithin σ J ε x (A q.1 x) (A q.2 x) := by
  have h (p : S) : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, IsWithin σ J (ε / 2) x (A q x) (A p x) := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    let F (q : S) : EndoField E X := fun x => J x + (A q x - A p x)
    have hF : F p = J := funext fun x => by simp [F]
    have h1 := contMDiffAt_of_conj (I := I) (q := (p, x))
      (A := ![fun _ => J, A, fun _ => A p]) (Φ := fun B => B 0 + (B 1 - B 2))
      (fun T B => by ext v; simp) (fun
        | 0 => (hJ.contMDiff x).comp (p, x) contMDiffAt_snd
        | 1 => hA (p, x)
        | 2 => (hA (p, x)).comp (f := fun q : S × X => (p, q.2)) (p, x)
            (contMDiffAt_const.prodMk contMDiffAt_snd)) (by fun_prop)
    filter_upwards [eventually_isWithin_of_continuousAt (J := F) h1.continuousAt (hF ▸ hσ)
      (half_pos hε)] with q hq v
    have h2 := hq v
    rw [hF, show F q.1 q.2 - J q.2 = A q.1 q.2 - A p q.2 from add_sub_cancel_left _ _] at h2
    exact h2
  choose V hV hVo hpV using fun p => eventually_nhds_iff.1 (h p)
  refine ⟨⋃ p, V p ×ˢ V p, isOpen_iUnion fun p => (hVo p).prod (hVo p),
    fun p => mem_iUnion.2 ⟨p, hpV p, hpV p⟩, fun q hq x hx => ?_⟩
  obtain ⟨p, hp⟩ := mem_iUnion.1 hq
  have h1 := isWithin_two_mul hσ (isWithin_symm (hV p q.1 hp.1 x hx))
    (isWithin_symm (hV p q.2 hp.2 x hx))
  rwa [mul_div_cancel₀ _ two_ne_zero] at h1

variable {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {L : Set X} (Λ : Family σ J J₀ L) {t : T}

/-- The branches tend to those of `u` off small neighbourhoods of some more points, which avoid a
given finite set. -/
private theorem Family.exists_eventually_approach (hJ : IsAlmostComplexStructure (J t))
    (hσ : (σ t).IsTamed (J t)) (u : BareMap L) (P A : Finset u.carrier) :
    ∃ Q : Finset u.carrier, P ⊆ Q ∧ (∀ p ∈ A, p ∈ Q → p ∈ P) ∧ ∀ W, IsOpen W → ↑Q ⊆ W →
      ∀ K, IsCompact K → ∀ ε > 0,
        ∀ᶠ q in 𝓝 t ×ˢ (u.approach P ⊓ 𝓟 {q | IsNearlyHolomorphic (σ t) (J t) q.1}),
          ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, ∀ p ∉ W, ∀ x ∈ K,
            IsWithin (σ t) (J t) ε x (Λ.branch q.1 q.2.1 (π k) (q.2.2 p) x)
              (Λ.branch t u k p x) := by
  obtain ⟨Q, hPQ, hAQ, h⟩ := u.exists_eventually_isExactOff P A
  refine ⟨Q, hPQ, hAQ, fun W hW hQW K hK ε hε => ?_⟩
  obtain ⟨W₀, hW₀, hQW₀, hW₀W⟩ := normal_exists_closure_subset Q.finite_toSet.isClosed hW hQW
  obtain ⟨⟨S, W₁, U⟩, ⟨hS, ⟨hW₁, hQW₁⟩, hU, huU⟩, h1⟩ := ((𝓝 t).basis_sets.prod
    ((hasBasis_approach u Q).inf_principal _)).eventually_iff.1
      (Λ.continuity t u Q W₀ hW₀ hQW₀ K hK (ε / 2) (half_pos hε))
  choose N hN hNd hNK using fun k =>
    exists_isOpen_forall_isWithin hJ hσ (Λ.contMDiff t u k) hK (half_pos hε)
  have h2 := h (W₁ ∩ W₀) (hW₁.inter hW₀) (subset_inter hQW₁ hQW₀) U hU huU
    ((⋂ k, N k) ∩ (univ ×ˢ W ∪ (closure W₀)ᶜ ×ˢ univ))
    ((isOpen_iInter_of_finite hN).inter
      ((isOpen_univ.prod hW).union (isClosed_closure.isOpen_compl.prod isOpen_univ)))
    fun p => ⟨mem_iInter.2 fun k => hNd k p, by
      by_cases hp : p ∈ W
      exacts [Or.inl ⟨trivial, hp⟩, Or.inr ⟨fun h => hp (hW₀W h), trivial⟩]⟩
  filter_upwards [prod_mem_prod hS (inter_mem_inf h2 (mem_principal_self _))] with q hq
  obtain ⟨hqS, ⟨ψ, hψ, hψq⟩, hq'⟩ := hq
  obtain ⟨π, hπ⟩ := @h1 (q.1, ⟨q.2.1, ψ⟩) ⟨hqS, hψ.mono inter_subset_left, hq'⟩
  refine ⟨π, fun k p hp x hx => ?_⟩
  obtain ⟨p', hp', hpp⟩ := hψq p fun h => hp (hW₀W (subset_closure h.2))
  have h3 : IsWithin (σ t) (J t) (ε / 2) x (Λ.branch q.1 q.2.1 (π k) (ψ p') x)
      (Λ.branch t u k p' x) :=
    hπ k p' (fun h => (hp'.2.resolve_left fun h => hp h.2).1 (subset_closure h)) x hx
  rw [hpp] at h3
  have h4 := isWithin_two_mul hσ (isWithin_symm h3) (hNK k (p', p) (mem_iInter.1 hp'.1 k) x hx)
  rwa [mul_div_cancel₀ _ two_ne_zero] at h4

/-- **The branches of the nearly holomorphic maps that tend to `u`** tend to those of `u`, up to
order and uniformly off each neighbourhood of `P`. -/
theorem Family.eventually_approach (hJ : IsAlmostComplexStructure (J t))
    (hσ : (σ t).IsTamed (J t)) (u : BareMap L) (P : Finset u.carrier) {O : Set u.carrier}
    (hO : IsOpen O) (hPO : ↑P ⊆ O) {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 t ×ˢ (u.approach P ⊓ 𝓟 {q | IsNearlyHolomorphic (σ t) (J t) q.1}),
      ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, ∀ p ∉ O, ∀ x ∈ K,
        IsWithin (σ t) (J t) ε x (Λ.branch q.1 q.2.1 (π k) (q.2.2 p) x)
          (Λ.branch t u k p x) := by
  classical
  obtain ⟨Q₁, -, -, h₁⟩ := Λ.exists_eventually_approach hJ hσ u P ∅
  obtain ⟨Q₂, -, hQ, h₂⟩ := Λ.exists_eventually_approach hJ hσ u P Q₁
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ > 0, 2 * (2 * (2 * δ)) = ε := ⟨ε / 8, by positivity, by ring⟩
  choose N hN hNd hNK using fun k =>
    exists_isOpen_forall_isWithin hJ hσ (Λ.contMDiff t u k) hK hδ
  have h3 (c : u.carrier) : ∃ F ∈ 𝓝 c, IsClosed F ∧ (c ∈ Q₁ → c ∉ P → Disjoint F Q₂) ∧
      (∀ k, F ×ˢ F ⊆ N k) ∧ ∃ z ∈ F, z ∉ Q₁ := by
    have h4 : ∃ V ∈ 𝓝 c, V ×ˢ V ⊆ ⋂ k, N k := by
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 ((isOpen_iInter_of_finite hN).mem_nhds
        (mem_iInter.2 fun k => hNd k c))
      exact ⟨A ∩ B, inter_mem hA hB, (prod_mono inter_subset_left inter_subset_right).trans hAB⟩
    obtain ⟨V, hV, hVN⟩ := h4
    have h5 : (Q₂ \ {c} : Set u.carrier)ᶜ ∈ 𝓝 c :=
      (Q₂.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨F, hF, hFc, hFV⟩ := exists_mem_nhds_isClosed_subset (inter_mem hV h5)
    have := u.neBot_punctured c
    obtain ⟨z, hz, hzQ⟩ := (infinite_of_mem_nhds c hF).exists_notMem_finset Q₁
    refine ⟨F, hF, hFc, fun hc hcP => disjoint_left.2 fun p hp hpQ => (hFV hp).2 ⟨hpQ, ?_⟩,
      fun k => ((prod_mono (fun p hp => (hFV hp).1) fun p hp => (hFV hp).1).trans hVN).trans
        (iInter_subset _ k), z, hz, hzQ⟩
    rintro rfl
    exact hcP (hQ _ hc hpQ)
  choose F hF hFc hFQ hFN z hzF hzQ using h3
  have hD : ((Q₁ \ P : Finset u.carrier) : Set u.carrier).Finite := Finset.finite_toSet _
  filter_upwards [h₁ ((O ∪ ⋃ c ∈ Q₁ \ P, interior (F c)) \ z '' ↑(Q₁ \ P))
    ((hO.union (isOpen_biUnion fun _ _ => isOpen_interior)).sdiff (hD.image z).isClosed)
    (fun c hc => ⟨by
      by_cases hcP : c ∈ P
      · exact .inl (hPO hcP)
      · exact .inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hc, hcP⟩))
          (mem_interior_iff_mem_nhds.2 (hF c))), fun ⟨c', _, h⟩ => hzQ c' (h ▸ hc)⟩) K hK δ hδ,
    h₂ (⋃ c ∈ Q₁ \ P, F c)ᶜ (hD.isClosed_biUnion fun c _ => hFc c).isOpen_compl
      (fun c hc h => by
        obtain ⟨c', hc', h⟩ := mem_iUnion₂.1 h
        have := Finset.mem_sdiff.1 hc'
        exact disjoint_left.1 (hFQ c' this.1 this.2) h hc) K hK δ hδ] with q ⟨π₁, h₁⟩ ⟨π₂, h₂⟩
  refine ⟨π₁, fun k p hp x hx => ?_⟩
  by_cases hp' : p ∈ ⋃ c ∈ Q₁ \ P, interior (F c)
  · obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.1 hp'
    have h3 {p : u.carrier} (hp : p ∈ F c) := h₂ (π₂.symm (π₁ k)) p
      (fun h => h (mem_biUnion (Finset.mem_coe.2 hc) hp)) x hx
    have h4 := h₁ k (z c) (fun h => h.2 ⟨c, hc, rfl⟩) x hx
    have h5 := h3 (interior_subset hpc)
    have h6 := h3 (hzF c)
    rw [Equiv.apply_symm_apply] at h5 h6
    have h7 := hNK (π₂.symm (π₁ k)) (p, z c) (hFN c _ ⟨interior_subset hpc, hzF c⟩) x hx
    have h8 := hNK k (z c, p) (hFN c _ ⟨hzF c, interior_subset hpc⟩) x hx
    exact isWithin_two_mul hσ (isWithin_symm (isWithin_two_mul hσ (isWithin_symm
      (isWithin_two_mul hσ (isWithin_symm h5) h7)) (isWithin_two_mul hσ h6 h4)))
      (isWithin_mono hσ hδ.le (by linarith) h8)
  · exact isWithin_mono hσ hδ.le (by linarith) (h₁ k p (fun h => h.1.elim hp hp') x hx)

end BareCurves

end
