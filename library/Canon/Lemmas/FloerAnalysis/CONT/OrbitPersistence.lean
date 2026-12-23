/-
The number of orbits of solutions is locally constant at a regular parameter.
-/
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Bases

/-!
# Persistence of finitely many orbits

Let `M p` be sets of solutions in a space `Ω` of maps, for parameters `p` tending to a regular
one along a filter `l`, and `M₀` the limiting set of solutions; `π` sends a solution to its orbit
under translations.  If there are finitely many limiting orbits, each of them persists uniquely
near a representative, and every sequence of solutions has, after translation, a subsequence
converging to a limiting solution, then for parameters near the limit the orbits are in bijection
with the limiting ones.  A label of solutions, such as the class of a disc, is kept.

This is the statement that a Floer complex does not change under a small perturbation of a
regular almost complex structure, once compactness and the implicit function theorem are known.

## Main results

* `FloerAnalysis.OrbitPersistence.eventually_bijOn`: the bijection.
* `FloerAnalysis.OrbitPersistence.eventually_ncard_eq`: the numbers of orbits with a given label
  agree.
-/

open Filter Set
open scoped Topology

namespace FloerAnalysis.OrbitPersistence

variable {P Ω Q C : Type*} [TopologicalSpace Ω] [FirstCountableTopology Ω] {l : Filter P}
  [l.IsCountablyGenerated] {M : P → Set Ω} {M₀ : Set Ω} {π : Ω → Q} {lab : Ω → C}

/-- Two limiting solutions in different orbits have neighbourhoods that near parameters never
join by an orbit, when limits of solutions in common orbits lie in a common orbit. -/
theorem eventually_separated
    (hlim : ∀ (p : ℕ → P) (w w' : ℕ → Ω), Tendsto p atTop l →
      (∀ n, w n ∈ M (p n) ∧ w' n ∈ M (p n) ∧ π (w n) = π (w' n)) → ∀ u ∈ M₀, ∀ u' ∈ M₀,
        Tendsto w atTop (𝓝 u) → Tendsto w' atTop (𝓝 u') → π u = π u')
    {u u' : Ω} (hu : u ∈ M₀) (hu' : u' ∈ M₀) (hne : π u ≠ π u') :
    ∃ U ∈ 𝓝 u, ∃ U' ∈ 𝓝 u', ∀ᶠ p in l, ∀ v ∈ M p ∩ U, ∀ v' ∈ M p ∩ U', π v ≠ π v' := by
  obtain ⟨B, hB⟩ := (𝓝 u).exists_antitone_basis
  obtain ⟨B', hB'⟩ := (𝓝 u').exists_antitone_basis
  obtain ⟨L, hL⟩ := l.exists_antitone_basis
  by_contra hcon
  push Not at hcon
  have hpick : ∀ n, ∃ p ∈ L n, ∃ v ∈ M p ∩ B n, ∃ v' ∈ M p ∩ B' n, π v = π v' := by
    intro n
    obtain ⟨p, h, hp⟩ := ((hcon (B n) (hB.mem n) (B' n) (hB'.mem n)).and_eventually
      (hL.mem n : ∀ᶠ p in l, p ∈ L n)).exists
    exact ⟨p, hp, h⟩
  choose p hp v hv v' hv' heq using hpick
  exact hne (hlim p v v' (hL.tendsto hp) (fun n => ⟨(hv n).1, (hv' n).1, heq n⟩) u hu u' hu'
    (hB.tendsto fun n => (hv n).2) (hB'.tendsto fun n => (hv' n).2))

/-- Near the limiting parameter the orbits are in bijection with the limiting orbits, and the
bijection keeps the labels. -/
theorem eventually_bijOn (hfin : (π '' M₀).Finite)
    (hexists : ∀ u ∈ M₀, ∀ U ∈ 𝓝 u, ∀ᶠ p in l, (M p ∩ U).Nonempty)
    (hunique : ∀ u ∈ M₀, ∃ U ∈ 𝓝 u, ∀ᶠ p in l, ∀ v ∈ M p ∩ U, ∀ v' ∈ M p ∩ U, π v = π v')
    (hcompact : ∀ (p : ℕ → P) (v : ℕ → Ω), Tendsto p atTop l → (∀ n, v n ∈ M (p n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u ∈ M₀, ∃ w : ℕ → Ω,
        (∀ n, w n ∈ M (p (φ n)) ∧ π (w n) = π (v (φ n))) ∧ Tendsto w atTop (𝓝 u))
    (hmove : ∀ u ∈ M₀, ∀ u' ∈ M₀, π u = π u' → ∀ (p : ℕ → P) (w : ℕ → Ω), Tendsto p atTop l →
      (∀ n, w n ∈ M (p n)) → Tendsto w atTop (𝓝 u) →
        ∃ w' : ℕ → Ω, (∀ n, w' n ∈ M (p n) ∧ π (w' n) = π (w n)) ∧ Tendsto w' atTop (𝓝 u'))
    (hlim : ∀ (p : ℕ → P) (w w' : ℕ → Ω), Tendsto p atTop l →
      (∀ n, w n ∈ M (p n) ∧ w' n ∈ M (p n) ∧ π (w n) = π (w' n)) → ∀ u ∈ M₀, ∀ u' ∈ M₀,
        Tendsto w atTop (𝓝 u) → Tendsto w' atTop (𝓝 u') → π u = π u')
    (hlab : ∀ u ∈ M₀, ∀ᶠ v in 𝓝 u, lab v = lab u) :
    ∀ᶠ p in l, ∃ e : Q → Q, Set.BijOn e (π '' M₀) (π '' M p) ∧
      ∀ o ∈ π '' M₀, ∃ u ∈ M₀, π u = o ∧ ∃ v ∈ M p, π v = e o ∧ lab v = lab u := by
  classical
  have := hfin.to_subtype
  choose r hr hπr using fun o : π '' M₀ => o.2
  choose U₁ hU₁ hU₁e using fun o => hunique (r o) (hr o)
  have hsep : ∀ o o' : π '' M₀, ∃ U ∈ 𝓝 (r o), ∃ U' ∈ 𝓝 (r o'), o ≠ o' →
      ∀ᶠ p in l, ∀ v ∈ M p ∩ U, ∀ v' ∈ M p ∩ U', π v ≠ π v' := by
    intro o o'
    by_cases h : o = o'
    · exact ⟨univ, univ_mem, univ, univ_mem, fun hne => absurd h hne⟩
    · obtain ⟨U, hU, U', hU', he⟩ := eventually_separated hlim (hr o) (hr o')
        (by rw [hπr, hπr]; exact fun he => h (Subtype.ext he))
      exact ⟨U, hU, U', hU', fun _ => he⟩
  choose A hA A' hA' hAA using hsep
  let U : π '' M₀ → Set Ω := fun o =>
    U₁ o ∩ {v | lab v = lab (r o)} ∩ ((⋂ o', A o o') ∩ ⋂ o', A' o' o)
  have hU : ∀ o, U o ∈ 𝓝 (r o) := fun o =>
    inter_mem (inter_mem (hU₁ o) (hlab _ (hr o)))
      (inter_mem (iInter_mem.2 fun o' => hA o o') (iInter_mem.2 fun o' => hA' o' o))
  have hcover : ∀ᶠ p in l, ∀ v ∈ M p, ∃ o, ∃ v' ∈ M p ∩ U o, π v' = π v := by
    obtain ⟨L, hL⟩ := l.exists_antitone_basis
    by_contra hcon
    rw [not_eventually] at hcon
    push Not at hcon
    have hpick : ∀ n, ∃ p ∈ L n, ∃ v ∈ M p, ∀ o, ∀ v' ∈ M p ∩ U o, π v' ≠ π v := by
      intro n
      obtain ⟨p, h, hp⟩ := (hcon.and_eventually (hL.mem n : ∀ᶠ p in l, p ∈ L n)).exists
      exact ⟨p, hp, h⟩
    choose p hp v hv hvn using hpick
    obtain ⟨φ, hφ, u, hu, w, hw, hwt⟩ := hcompact p v (hL.tendsto hp) hv
    have hpφ := (hL.tendsto hp).comp hφ.tendsto_atTop
    obtain ⟨w', hw', hw't⟩ := hmove u hu (r ⟨π u, u, hu, rfl⟩) (hr _) (hπr ⟨π u, u, hu, rfl⟩).symm
      (p ∘ φ) w hpφ (fun n => (hw n).1) hwt
    obtain ⟨n, hn⟩ := (hw't.eventually (hU ⟨π u, u, hu, rfl⟩)).exists
    exact hvn (φ n) _ (w' n) ⟨(hw' n).1, hn⟩ ((hw' n).2.trans (hw n).2)
  have hev : ∀ᶠ p in l, ∀ o, (M p ∩ U o).Nonempty ∧
      (∀ v ∈ M p ∩ U₁ o, ∀ v' ∈ M p ∩ U₁ o, π v = π v') ∧
      ∀ o', o ≠ o' → ∀ v ∈ M p ∩ A o o', ∀ v' ∈ M p ∩ A' o o', π v ≠ π v' :=
    eventually_all.2 fun o => (hexists _ (hr o) _ (hU o)).and <| (hU₁e o).and <|
      eventually_all.2 fun o' => by
        by_cases h : o = o'
        · exact Eventually.of_forall fun p hne => absurd h hne
        · exact (hAA o o' h).mono fun p hp _ => hp
  filter_upwards [hcover, hev] with p hc h
  choose v hv using fun o => (h o).1
  refine ⟨fun o => if ho : o ∈ π '' M₀ then π (v ⟨o, ho⟩) else o, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro o ho
    simp only [ho, dif_pos]
    exact ⟨_, (hv _).1, rfl⟩
  · intro o ho o' ho' he
    simp only [ho, ho', dif_pos] at he
    by_contra hne
    have hne' : (⟨o, ho⟩ : π '' M₀) ≠ ⟨o', ho'⟩ := fun e => hne (congrArg Subtype.val e)
    exact (h ⟨o, ho⟩).2.2 _ hne' _ ⟨(hv _).1, mem_iInter.1 (hv _).2.2.1 _⟩ _
      ⟨(hv _).1, mem_iInter.1 (hv _).2.2.2 _⟩ he
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨o, x', hx', hxx'⟩ := hc x hx
    refine ⟨o.1, o.2, ?_⟩
    simp only [o.2, dif_pos]
    rw [← hxx']
    exact (h o).2.1 _ ⟨(hv o).1, (hv o).2.1.1⟩ _ ⟨hx'.1, hx'.2.1.1⟩
  · intro o ho
    refine ⟨r ⟨o, ho⟩, hr _, hπr _, v ⟨o, ho⟩, (hv _).1, ?_, (hv _).2.1.2⟩
    simp only [ho, dif_pos]

/-- Near the limiting parameter the orbits with a given label are as many as the limiting ones,
for every label at once. -/
theorem eventually_ncard_eq (hfin : (π '' M₀).Finite)
    (hexists : ∀ u ∈ M₀, ∀ U ∈ 𝓝 u, ∀ᶠ p in l, (M p ∩ U).Nonempty)
    (hunique : ∀ u ∈ M₀, ∃ U ∈ 𝓝 u, ∀ᶠ p in l, ∀ v ∈ M p ∩ U, ∀ v' ∈ M p ∩ U, π v = π v')
    (hcompact : ∀ (p : ℕ → P) (v : ℕ → Ω), Tendsto p atTop l → (∀ n, v n ∈ M (p n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u ∈ M₀, ∃ w : ℕ → Ω,
        (∀ n, w n ∈ M (p (φ n)) ∧ π (w n) = π (v (φ n))) ∧ Tendsto w atTop (𝓝 u))
    (hmove : ∀ u ∈ M₀, ∀ u' ∈ M₀, π u = π u' → ∀ (p : ℕ → P) (w : ℕ → Ω), Tendsto p atTop l →
      (∀ n, w n ∈ M (p n)) → Tendsto w atTop (𝓝 u) →
        ∃ w' : ℕ → Ω, (∀ n, w' n ∈ M (p n) ∧ π (w' n) = π (w n)) ∧ Tendsto w' atTop (𝓝 u'))
    (hlim : ∀ (p : ℕ → P) (w w' : ℕ → Ω), Tendsto p atTop l →
      (∀ n, w n ∈ M (p n) ∧ w' n ∈ M (p n) ∧ π (w n) = π (w' n)) → ∀ u ∈ M₀, ∀ u' ∈ M₀,
        Tendsto w atTop (𝓝 u) → Tendsto w' atTop (𝓝 u') → π u = π u')
    (hlab : ∀ u ∈ M₀, ∀ᶠ v in 𝓝 u, lab v = lab u)
    (hlabπ : ∀ p, ∀ v ∈ M p, ∀ v' ∈ M p, π v = π v' → lab v = lab v')
    (hlab₀ : ∀ v ∈ M₀, ∀ v' ∈ M₀, π v = π v' → lab v = lab v') :
    ∀ᶠ p in l, ∀ c, (π '' (M p ∩ lab ⁻¹' {c})).ncard = (π '' (M₀ ∩ lab ⁻¹' {c})).ncard := by
  filter_upwards [eventually_bijOn hfin hexists hunique hcompact hmove hlim hlab]
    with p ⟨e, he, hel⟩ c
  have himage : e '' (π '' (M₀ ∩ lab ⁻¹' {c})) = π '' (M p ∩ lab ⁻¹' {c}) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, ⟨hx, hxc⟩, rfl⟩, rfl⟩
      obtain ⟨u, hu, hux, v, hv, hve, hvu⟩ := hel _ ⟨x, hx, rfl⟩
      exact ⟨v, ⟨hv, (hvu.trans (hlab₀ u hu x hx hux)).trans hxc⟩, hve⟩
    · rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩
      obtain ⟨o, ho, hoe⟩ := he.surjOn ⟨x, hx, rfl⟩
      obtain ⟨u, hu, huo, v, hv, hve, hvu⟩ := hel o ho
      exact ⟨o, ⟨u, ⟨hu, (hvu.symm.trans (hlabπ p v hv x hx (hve.trans hoe))).trans hxc⟩,
        huo⟩, hoe⟩
  rw [← himage, Set.InjOn.ncard_image (he.injOn.mono (image_mono inter_subset_left))]

end FloerAnalysis.OrbitPersistence
