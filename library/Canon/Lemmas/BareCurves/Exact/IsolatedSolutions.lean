/-
Isolated solutions of an exact family of perturbations are finitely many.
-/
import Canon.Lemmas.BareCurves.Exact.HeldClean
import Canon.Lemmas.BareCurves.Exact.Partition
import Canon.Lemmas.BareCurves.Exact.SolvedBranches
import Canon.Lemmas.BareCurves.Exact.Windows
import Canon.Lemmas.BareCurves.PathSums

/-!
# Isolated solutions are finitely many

The solutions of an exact family of perturbations are compact, and near a clean solution all are
clean.  So the solutions that are not clean are finitely many, if they are isolated.

## Main results

* `BareCurves.Family.IsExact.eventually_isClean`: near a clean solution all are clean.
* `BareCurves.Family.IsExact.exists_list`: isolated solutions are finitely many.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Isolated maps** of a compact set are finitely many, up to isomorphism. -/
theorem exists_list_of_isIsomorphic {T X : Type} [TopologicalSpace X] {L : Set X}
    {S : Set (T × BareMap L)} (hS : ∀ g : Ultrafilter (T × BareMap L), S ∈ g →
      ∃ x ∈ S, ∃ᶠ y in (g : Filter (T × BareMap L)), y.1 = x.1 ∧ x.2.IsIsomorphic y.2) :
    ∃ (r : ℕ) (t : Fin r → T) (u : Fin r → BareMap L), (∀ j, (t j, u j) ∈ S) ∧
      (∀ j j', t j = t j' → (u j).IsIsomorphic (u j') → j = j') ∧
      ∀ s v, (s, v) ∈ S → ∃ j, s = t j ∧ (u j).IsIsomorphic v := by
  let f (x : T × BareMap L) : T × Quotient (isomorphism L) := (x.1, Quotient.mk _ x.2)
  have hfin : (f '' S).Finite := by
    by_contra hfin
    obtain ⟨g, hgS, hg⟩ := exists_ultrafilter_of_infinite hfin
    obtain ⟨x, -, hx⟩ := hS g hgS
    obtain ⟨y, ⟨hy, hxy⟩, hy'⟩ := (hx.and_eventually (hg (f x))).exists
    exact hy' (Prod.ext hy (Quotient.sound (s := isomorphism L) hxy).symm)
  have := hfin.to_subtype
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (f '' S)
  choose x hx hxe using fun j => (e.symm j).2
  refine ⟨r, fun j => (x j).1, fun j => (x j).2, hx, fun j j' h h' => ?_, fun s v hv => ?_⟩
  · refine e.symm.injective (Subtype.ext ?_)
    rw [← hxe, ← hxe]
    exact Prod.ext h (Quotient.sound (s := isomorphism L) h')
  · have h := hxe (e ⟨_, mem_image_of_mem f hv⟩)
    rw [e.symm_apply_apply] at h
    exact ⟨_, (Prod.ext_iff.1 h).1.symm, Quotient.exact (s := isomorphism L) (Prod.ext_iff.1 h).2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {Λ : Family σ J J₀ (range i)} {ρ : T → BareMap (range i) → ℝ} {O : Set X} {N : ℕ}
  {R : Fin N → EndoField E X} {W : Fin N → Set X} {D : Labels σ J (range i) Λ.number (Fin N → ℝ)}

variable [T2Space X] [SecondCountableTopology X] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {ε ε₁ : ℝ}

/-- **Near a clean solution** of an exact family all solutions are clean. -/
theorem Family.IsExact.eventually_isClean (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m A ε₁) (hε₀ : 0 ≤ ε) (hε : 4 * ε < ε₁) (hε1 : ε < 1)
    (hρ : IsMapContinuous σ J (range i) ρ) (he : Λ.IsExact 𝒜 m A O ρ R W D) {t : T} (ht : t ∈ A)
    {u : BareMap (range i)} (hu : u ∈ Λ.solutions 𝒜 m t) (hρu : 0 < ρ t u) (huc : IsClean E u)
    {k : Fin Λ.number} (hk : u.IsHolomorphic (Λ.branch t u k))
    (hΛ : ∀ p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x) ∧
      IsWithin (σ t) (J t) ε x (∑ j, D.label t u k p j • R j x) 0) (P : Finset u.carrier) :
    ∀ᶠ x in D.near t u k P, eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier →
      x.1.2.1.IsHolomorphic (Λ.branch x.1.1 x.1.2.1 x.2) → IsClean E x.1.2.1 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  have hb := he.branch_eq t u hρu k
  have hb' : Λ.branch t u k = fun p => movedField R (J₀ t) (D.label t u k p) := funext hb
  obtain ⟨-, α, -, -, hα, -, hαR, hαW⟩ := he.isWindowed.exists_smaller h.isClosed_range
  obtain ⟨G, hG, huG, hGD⟩ := he.exists_isMapOpen t ht u hu hρu
  have h1 := h.eventually_isClean_of_isHeldCurve he.isWindowed.isTemplate hα hαR huc (hb' ▸ hk)
    (fun j p hp => hGD (t, u) huG k j p (hαW j _ hp)) hε₀ hε1 (fun p x => (hΛ p x).2)
    (fun p => hb p ▸ hlim.isJoined hε₀ hε.le (h.isSmoothFamily t).isAlmostComplexStructure
      (h.isTamed t) (J' := Λ.branch t u k)
      { mem := ht
        comp_self := Λ.comp_self t u k
        isWithin := fun p => (hΛ p _).1
        isHolomorphic := hk
        le_eulerCharacteristic := hu.2.1
        exists_hasClass := hu.2.2 } p) P
  obtain ⟨s, h2, hs⟩ := (h1.curry.and self_mem_nhdsWithin).exists
  have h3 : Tendsto Prod.fst (D.near t u k P) (𝓝 t ×ˢ nearly (σ t) (J t) u P) :=
    tendsto_fst.mono_left inf_le_left
  filter_upwards [h2, h3.eventually (hG _ huG P), h3.eventually ((hρ t u P).eventually
    (lt_mem_nhds hρu))] with x hx hxG hxρ hχ hxk
  refine hx hχ (D.label x.1.1 x.1.2.1 x.2) ⟨fun p => by simpa using hs.le, fun j p hp => ?_, ?_⟩
  · exact hGD _ (hxG hχ) x.2 j p (hαW j _ hp)
  · rwa [show Λ.branch x.1.1 x.1.2.1 x.2 = fun p => movedField R (J₀ x.1.1) (D.label _ _ _ p) from
      funext fun p => he.branch_eq _ _ hxρ _ p] at hxk

/-- **Isolated solutions are finitely many**, up to isomorphism: those that are not clean, if the
others near them are clean. -/
theorem Family.IsExact.exists_list (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m A ε₁) (hε₀ : 0 ≤ ε) (hε : 4 * ε < ε₁) (hε1 : ε < 1)
    (hρ : IsMapContinuous σ J (range i) ρ) (he : Λ.IsExact 𝒜 m A O ρ R W D)
    (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x) ∧
      IsWithin (σ t) (J t) ε x (∑ j, D.label t u k p j • R j x) 0) {c : ℝ} (hc : 0 < c)
    (hiso : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c ≤ ρ t u → ¬ IsClean E u →
      ∀ k, u.IsHolomorphic (Λ.branch t u k) → ∀ P, ∀ᶠ x in D.near t u k P,
        eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier →
          x.1.2.1.IsHolomorphic (Λ.branch x.1.1 x.1.2.1 x.2) →
            IsClean E x.1.2.1 ∨ x.1.1 = t ∧ u.IsIsomorphic x.1.2.1) :
    ∃ (r : ℕ) (t : Fin r → T) (u : Fin r → BareMap (range i)),
      (∀ j, t j ∈ A ∧ u j ∈ Λ.solutions 𝒜 m (t j) ∧ c ≤ ρ (t j) (u j) ∧ ¬ IsClean E (u j)) ∧
      (∀ j j', t j = t j' → (u j).IsIsomorphic (u j') → j = j') ∧
      ∀ s ∈ A, ∀ v ∈ Λ.solutions 𝒜 m s, c ≤ ρ s v → ¬ IsClean E v →
        ∃ j, s = t j ∧ (u j).IsIsomorphic v := by
  let S : Set (T × BareMap (range i)) := {x | x.1 ∈ A ∧ x.2 ∈ Λ.solutions 𝒜 m x.1 ∧ c ≤ ρ x.1 x.2 ∧
    ¬ IsClean E x.2}
  suffices hS : ∀ g : Ultrafilter (T × BareMap (range i)), S ∈ g → ∃ x ∈ S,
      ∃ᶠ y in (g : Filter (T × BareMap (range i))), y.1 = x.1 ∧ x.2.IsIsomorphic y.2 by
    obtain ⟨r, t, u, h1, h2, h3⟩ := exists_list_of_isIsomorphic hS
    exact ⟨r, t, u, h1, h2, fun s hs v hv hρv hvc => h3 s v ⟨hs, hv, hρv, hvc⟩⟩
  intro g hg
  have : Nonempty (Fin Λ.number) := ⟨⟨0, Λ.number_pos⟩⟩
  choose! k hk using fun (q : T × BareMap (range i)) (hq : q.2 ∈ Λ.solutions 𝒜 m q.1) => hq.1
  have hcur {t : T} (ht : t ∈ A) {u : BareMap (range i)} (hu : u ∈ Λ.solutions 𝒜 m t)
      {k : Fin Λ.number} (hk : u.IsHolomorphic (Λ.branch t u k)) :
      IsCurveWithin σ J 𝒜 m A ε₁ t u (Λ.branch t u k) :=
    Λ.isCurveWithin_of_mem_solutions h hε₀ (by linarith) (fun t ht u k p x => (hΛ t ht u k p x).1)
      ht hu hk
  obtain ⟨t, ht, u, hu, P, l, rfl, hl⟩ := hlim.exists_mem_solutions h Λ g Prod.fst Prod.snd
    (fun q => Λ.branch q.1 q.2 (k q)) k
    (mem_of_superset hg fun q hq => hcur hq.1 hq.2.1 (hk q hq.2.1))
    fun δ _ => .of_forall fun q p x => isWithin_self (h.isTamed _) δ x _
  have hg' : ∀ᶠ q in (l : Filter (Σ q : T × BareMap (range i), u.carrier → q.2.carrier)), q.1 ∈ S :=
    hg
  have hρu : c ≤ ρ t u := ge_of_tendsto ((hρ t u P).comp hl) (hg'.mono fun q hq => hq.2.2.1)
  obtain ⟨k₀, hk₀⟩ := D.exists_tendsto_near l hl fun q => k q.1
  have hχ := he.eulerCharacteristic_eq t ht u hu (hc.trans_le hρu)
  obtain ⟨k₁, hk₁⟩ := hu.1
  -- the map `u` solves its branch `k₀`
  have huk : u.IsHolomorphic (Λ.branch t u k₀) := by
    obtain ⟨q, hq, hq'⟩ := (hg'.and (hk₀.eventually (he.toIsGivenBy.eventually_isHolomorphic hρ
      (h.isLagrangianEmbedding t) (h.isSmoothFamily' t) (h.isTamed' t) (hc.trans_le hρu)
      (fun p v hv => hlim.apply_pos (h.isTamed t) (hcur ht hu hk₁) p (isWithin_mono (h.isTamed t)
        hε₀ (by linarith) (hΛ t ht u k₀ p _).1) hv) P))).exists
    exact hq' (hk _ hq.2.1)
  have hl' {p : T × BareMap (range i) → Prop} (hp : ∀ᶠ x in D.near t u k₀ P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier →
        x.1.2.1.IsHolomorphic (Λ.branch x.1.1 x.1.2.1 x.2) → p (x.1.1, x.1.2.1)) :
      ∀ᶠ q in (l : Filter (Σ q : T × BareMap (range i), u.carrier → q.2.carrier)), p q.1 := by
    filter_upwards [hg', hk₀.eventually hp] with q hq hq'
    exact hq' (hχ.trans_le hq.2.1.2.1) (hk _ hq.2.1)
  have huc : ¬ IsClean E u := fun huc => by
    obtain ⟨q, hq, hq'⟩ := (hg'.and (hl' (p := fun x => IsClean E x.2) (he.eventually_isClean h hlim
      hε₀ hε hε1 hρ ht hu (hc.trans_le hρu) huc huk (hΛ t ht u k₀) P))).exists
    exact hq.2.2.2 hq'
  refine ⟨(t, u), ⟨ht, hu, hρu, huc⟩, Filter.Eventually.frequently (eventually_map.2 ?_)⟩
  filter_upwards [hg', hl' (p := fun x => IsClean E x.2 ∨ x.1 = t ∧ u.IsIsomorphic x.2)
    (hiso t ht u hu hρu huc k₀ huk P)] with q hq hq' using hq'.resolve_left hq.2.2.2

end BareCurves
