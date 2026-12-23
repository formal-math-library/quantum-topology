/-
The sum over the solutions of a generic path of perturbations is the same at both ends.
-/
import Canon.Lemmas.BareCurves.CleanSolutions
import Canon.Lemmas.BareCurves.CleanSum
import Canon.Lemmas.BareCurves.CompactMaps
import Canon.Lemmas.BareCurves.CurveCount.Solutions
import Canon.Lemmas.BareCurves.PathLevel.Basic
import Canon.Lemmas.BareCurves.PathSums
import Canon.Lemmas.BareCurves.Value.EmptyCurve
import Canon.Lemmas.BareCurves.Value.Weight

/-!
# Sums along generic paths

A generic path of small perturbations joins two regular ones.  Most of its solutions belong to
compact sets with an index; the others are regular or crossings, and the sum over the solutions near
them does not change.  So the sums at both ends are equal.

## Main result

* `BareCurves.exists_forall_sum_eq_sum`: **the sums at both ends are equal**.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

theorem IsIndexOn.mono {X : Type} [TopologicalSpace X] {L : Set X} {S : ℝ → Set (BareMap L)}
    {K : Set (ℝ × BareMap L)} {W W' : ℝ → BareMap L → ℚ → Prop}
    {I : (ℝ × BareMap L → ℚ) → ℝ → ℚ} (h : IsIndexOn S K W I) (hW : ∀ t u c, W' t u c → W t u c) :
    IsIndexOn S K W' I :=
  ⟨h.add, fun t ht f hf R hR hR' m u w hu hw =>
    h.eq_sum t ht f hf R hR hR' m u w hu fun k => hW _ _ _ (hw k), h.eventually_eq⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- Near a solution, at the same time, the nearly holomorphic solutions are near. -/
theorem eventually_nearbyAt_of_near {L : Set X} {S : ℝ → Set (BareMap L)} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {u : BareMap L} {p : ℝ × BareMap L → Prop}
    (h : ∀ᶠ q in near S t u, p q) :
    ∀ᶠ q in nearbyAt σ J t u, q.1 = t → q.2 ∈ S t → p q := by
  refine mem_iSup.2 fun P => mem_map.2 ?_
  obtain ⟨s, hs, V, hV, hsV⟩ := mem_prod_iff.1 (mem_map.1 (mem_iSup.1
    (eventually_inf_principal.1 h) P))
  filter_upwards [prod_mem_prod univ_mem (mem_inf_of_left hV)]
  rintro ⟨_, q⟩ ⟨-, hq⟩ rfl hq'
  exact hsV (a := (_, q)) ⟨mem_of_mem_nhdsWithin ht hs, hq⟩ hq'

/-- Near an empty solution the branches are almost complex structures of the target. -/
theorem Family.isFrozenNear_of_isEmpty {J₀ : ℝ → EndoField E X} {L : Set X} (Γ : Family σ J J₀ L)
    {t : ℝ} (hJ₀ : IsSmoothFamily J₀ t) (u : BareMap L) [IsEmpty u.carrier] :
    Γ.IsFrozenNear t u fun _ => J₀ := by
  refine ⟨fun _ _ => ?_, {q | IsEmpty q.2.carrier}, ‹_›, fun q hq P => ?_, fun q hq =>
    ⟨1, fun k _ p => (hq.false p).elim⟩⟩
  · obtain ⟨O, hO, hO', -⟩ := hJ₀
    exact mem_of_superset hO hO'
  · have h1 : {q' : Σ v : BareMap L, q.2.carrier → v.carrier | IsEmpty q'.1.carrier} ∈
        q.2.exactApproach P := by
      refine mem_of_superset (mem_iInf_of_mem univ (mem_iInf_of_mem ⟨isOpen_univ, subset_univ _⟩
        (mem_iInf_of_mem univ (mem_iInf_of_mem ⟨isOpen_univ, fun _ => mem_univ _⟩
          (mem_principal_self _))))) fun q' hq' => ⟨fun y => ?_⟩
      by_cases hy : y ∈ q'.2 '' univᶜ
      · simp at hy
      · obtain ⟨p, -⟩ := hq'.2.2 y hy
        exact hq.false p
    exact tendsto_snd.eventually (mem_inf_of_left h1)

/-- Crossings are not clean. -/
theorem IsCrossing.not_isClean {J₀ : ℝ → EndoField E X} {Γ : Family σ J J₀ (range i)} {t : ℝ}
    {u : BareMap (range i)} (h : IsCrossing closes Γ t u) {k : Fin Γ.number}
    (hk : u.IsHolomorphic (Γ.branch t u k)) : ¬ IsClean E u := by
  obtain ⟨J', -, -, -, h⟩ := h
  obtain ⟨-, -, -, w, -, ⟨⟨-, p, -, q, -, hpq, h, -⟩, -⟩ | ⟨⟨-, p, hp, h, -⟩, -⟩⟩ := h k hk
  · exact fun hu => hpq (hu.2.1 ((h p q).2 (.inr rfl)))
  · exact fun hu => hu.2.2.2 p hp ((h p hp).2 rfl)

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] {V' : Type}
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {w : X → V'} {K : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}

/-- **The sums at both ends of a generic path are equal.** -/
theorem exists_forall_sum_eq_sum (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V') ∞ w)
    (hcl : IsSpinTest closes) (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {Ω : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : ∀ t, IsRealVolumeForm (J t) i (Ω t)) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)) (O : Set X),
      (∀ t, IsSmoothFamily J₀ t) → (∀ t, (σ t).IsTamed (J₀ t)) → (∀ t m, J₀ t (i m) = J t (i m)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p, (σ t).IsTamed (Γ.branch t u k p)) →
      IsGenericTo closes O 𝒜 n Γ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 n t, ¬ IsClean E u → IsFlat J₀ i K t) →
      ∀ T : ℝ × BareMap (range i) → ℚ, IsCurveValue J i o T →
      (∀ q, eulerCharacteristic q.2.carrier < n → T q = 0) →
      ∀ {m m' : ℕ} {u : Fin m → BareMap (range i)} {v : Fin m' → BareMap (range i)} {c : Fin m → ℚ}
        {c' : Fin m' → ℚ}, IsListFor (Γ.solutions 𝒜 n 0) u → IsListFor (Γ.solutions 𝒜 n 1) v →
        (∀ k, HasWeight closes Γ 0 (u k) (c k)) → (∀ k, HasWeight closes Γ 1 (v k) (c' k)) →
          ∑ k, c k * T (0, u k) = ∑ k, c' k * T (1, v k) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_isCompactPath hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_solutions hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_forall_eventually_isClean hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₄, hε₄, h₄⟩ := exists_forall_eventually_eq (o := o) hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨ε₅, hε₅, h₅⟩ := exists_forall_near_le (L := range i) hJ hσ hσ' hK hε₀ hA
  obtain ⟨ε₆, hε₆, h₆⟩ := exists_forall_exists_isIndexOn hw hcl hJ hσ hσ' hi hc hΩ hK hε₀ hA
  obtain ⟨ε₇, hε₇, h₇⟩ := exists_forall_hasSumNear hcl hJ hσ hσ' hi hc hΩ hK hε₀ hA
  obtain ⟨ε₈, hε₈, h₈⟩ :=
    exists_forall_hasSumNear_of_isClean hcl hJ hσ hσ' hi hc hΩ hK hε₀ hA
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4, hε5, hε6, hε7, hε8⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧
      ε ≤ ε₄ ∧ ε ≤ ε₅ ∧ ε ≤ ε₆ ∧ ε ≤ ε₇ ∧ ε ≤ ε₈ :=
    ⟨min ε₁ (min ε₂ (min ε₃ (min ε₄ (min ε₅ (min ε₆ (min ε₇ ε₈)))))), by positivity, by simp⟩
  refine ⟨ε, hε, fun J₀ Γ O hJ₀ hσ₀ hJJ hΓ hΓσ hgen hflat T hT hT' m m' u v c c' hu hv hcu hcv =>
    ?_⟩
  have hsmall {r : ℝ} (h : ε ≤ r) (t) (ht : t ∈ Icc (0 : ℝ) 1) (u k p x) :
      IsWithin (σ t) (J t) r x (Γ.branch t u k p x) (J t x) :=
    isWithin_mono (hσ t) hε.le h (hΓ t ht u k p x)
  set S := Γ.solutions 𝒜 n with hS
  let W (t : ℝ) (u : BareMap (range i)) (c : ℚ) : Prop := IsClean E u ∧ HasWeight closes Γ t u c
  let χ (q : ℝ × BareMap (range i)) : ℤ := eulerCharacteristic q.2.carrier
  have hcomp := h₁ J₀ Γ (hsmall hε1)
  have hle := h₅ J₀ Γ (hsmall hε5)
  obtain ⟨hlim, hsol⟩ := h₂ J₀ Γ (hsmall hε2) n le_rfl
  choose ρ N R V D hρ hR hD hreg using fun m : ℤ =>
    hgen.exists_isGivenBy (max m n) (le_max_right m n)
  let G : Set (ℝ × BareMap (range i)) :=
    {q | IsClean E q.2 ∧ Nonempty q.2.carrier ∧ 0 < ρ (χ q) q.1 q.2}
  have hmodel {t} (ht : t ∈ Icc (0 : ℝ) 1) {u} (hu : u ∈ S t) (hcu : IsClean E u) :
      HasModel Γ t u := by
    obtain ⟨-, h⟩ | ⟨-, h⟩ := hgen.isGenericPath.isClean_or_isCrossing t ht u hu
    · exact h
    · obtain ⟨⟨k, hk⟩, -⟩ := hu
      exact absurd hcu (h.not_isClean hk)
  have hclean {t} (ht : t ∈ Icc (0 : ℝ) 1) {u} (hu : u ∈ S t) (hcu : IsClean E u) :
      ∀ᶠ q in near S t u, IsClean E q.2 ∧ Nonempty (u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier) :=
    h₃ J₀ Γ (hsmall hε3) t ht u hu hcu (hmodel ht hu hcu)
  have hχ {t} (ht : t ∈ Icc (0 : ℝ) 1) {u} (hu : u ∈ S t) (hcu : IsClean E u) :
      ∀ᶠ q in near S t u, χ q = χ (t, u) := by
    filter_upwards [hclean ht hu hcu] with q ⟨_, ⟨e⟩⟩
    exact (eulerCharacteristic_eq_of_homeomorph e.toHomeomorph).symm
  have hedge {t} {u} (hu : u ∈ S t) : IsEdgeHolomorphic (J t) u.toFun :=
    isEdgeHolomorphic_of_mem_solutions (by rintro _ ⟨m, rfl⟩; exact hJJ t m) hu
  have hends {t} (ht : t ∈ ({0, 1} : Set ℝ)) {u} (hu : u ∈ S t) : IsClean E u := by
    obtain ⟨h, -⟩ | ⟨h, -⟩ := hgen.isGenericPath.isClean_or_isCrossing t
      (by rcases ht with rfl | rfl <;> simp) u hu
    · exact h
    · rcases ht with rfl | rfl <;> simp at h
  -- the other solutions
  have hbad {t} (ht : t ∈ Icc (0 : ℝ) 1) {u} (hu : u ∈ S t) (huG : (t, u) ∉ G) :
      (∀ᶠ q in near S t u, q.1 = t → q.2.IsIsomorphic u) ∧ ∃ x, HasSumNear S W T t u x ∧
        (t ∈ ({0, 1} : Set ℝ) → ∃ c, W t u c ∧ c * T (t, u) = x) := by
    by_cases hcu : IsClean E u
    · obtain ⟨J', s, hJ', hs⟩ : ∃ (J' : Fin Γ.number → ℝ → EndoField E X) (s : Fin Γ.number → ℤˣ),
          Γ.IsFrozenNear t u J' ∧ ∀ k, u.IsHolomorphic (Γ.branch t u k) →
            IsSmoothFamily (J' k) t ∧ (σ t).IsTamed (J' k t) ∧ (∀ r m, J' k r (i m) = J r (i m)) ∧
              HasSignFor (J' k t) i closes u.toFun (s k) := by
        by_cases hne : Nonempty u.carrier
        · have hn : max (χ (t, u)) n = χ (t, u) := max_eq_left hu.2.1
          obtain ⟨-, J', hfr, hJ', hs⟩ := (hreg (χ (t, u)) t ht u ⟨hu.1, hn.le, hu.2.2⟩ hn.symm
            hcu).resolve_left fun h => huG ⟨hcu, hne, h⟩
          have hs' (k) : ∃ s, u.IsHolomorphic (Γ.branch t u k) →
              HasSignFor (J' k t) i closes u.toFun s := by
            by_cases hk : u.IsHolomorphic (Γ.branch t u k)
            · exact (hs k hk).2.2.imp fun s hs _ => hs
            · exact ⟨1, fun h => absurd h hk⟩
          choose s hs' using hs'
          exact ⟨J', s, hfr, fun k hk => ⟨(hs k hk).1, (hs k hk).2.1, fun r m =>
            (hJ' k r m).trans (hJJ r m), hs' k hk⟩⟩
        · have := not_nonempty_iff.1 hne
          exact ⟨fun _ => J₀, fun _ => 1, Γ.isFrozenNear_of_isEmpty (hJ₀ t) u, fun k hk =>
            ⟨hJ₀ t, hσ₀ t, hJJ, hasSignFor_one_of_isEmpty hcl (hi t) (hσ₀ t) u⟩⟩
      obtain ⟨⟨c, hc, hsum⟩, hiso⟩ :=
        h₈ J₀ Γ (hsmall hε8) t ht u hu hcu J' hJ' s hs T hT hT'
      refine ⟨hiso, _, hsum.mono ?_, fun _ => ⟨c, ⟨hcu, hc⟩, rfl⟩⟩
      filter_upwards [hclean ht hu hcu] with q hq _ c hc using ⟨hq.1, hc⟩
    · obtain ⟨h, -⟩ | ⟨ht', h⟩ := hgen.isGenericPath.isClean_or_isCrossing t ht u hu
      · exact absurd h hcu
      have h1 : ∀ᶠ s in 𝓝[≠] t, ∀ v ∈ S s, IsClean E v := by
        have h2 := (hgen.isGenericPath.finite.sdiff (t := {t})).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 (mem_singleton t)
        filter_upwards [mem_nhdsWithin_of_mem_nhds h2,
          mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht'.1 ht'.2), self_mem_nhdsWithin]
          with s hs hs' hst v hv
        by_contra hcv
        exact hs ⟨⟨Ioo_subset_Icc_self hs', v, hv, hcv⟩, hst⟩
      obtain ⟨⟨x, hx⟩, hiso⟩ := h₇ J₀ Γ hJJ (hsmall hε7) t ht' (hflat t ht u hu hcu) h1 u hu h T
        hT hT'
      refine ⟨hiso, x, hx.mono ?_, fun h => ?_⟩
      · filter_upwards [(tendsto_fst_near t u).eventually (nhdsWithin_le_nhds
          (eventually_nhdsWithin_iff.1 h1)), mem_inf_of_right (mem_principal_self _)]
          with q hq hqS hqt c hc using ⟨hq hqt _ hqS, hc⟩
      · rcases h with rfl | rfl <;> simp at ht'
  refine hcomp.sum_eq_sum (G := G) (W := W) ?_ ?_ ?_ ?_ (fun t ht u hu h => (hbad ht hu h).1)
    (fun t ht u hu h => (hbad ht hu h).2) hu hv (fun k => ⟨hends (by simp) (hu.1 k), hcu k⟩)
    fun k => ⟨hends (by simp) (hv.1 k), hcv k⟩
  · -- continuous functions separate the solutions
    intro t ht g r hg hgt
    obtain ⟨h, hh, hhg, -⟩ := exists_tendsto_eq hw hJ hσ hσ' hi hc
      (R := {x | x.1 = t ∧ x.2 ∈ S t}) (fun l hl => by
        obtain ⟨t', ht', u, hu, hlu⟩ :=
          hlim l (mem_of_superset hl fun x hx => ⟨hx.1 ▸ ht, hx.1 ▸ hx.2⟩)
        obtain rfl : t' = t := tendsto_nhds_unique
          ((tendsto_fst.mono_left (nearbyAt_le t' u)).mono_left hlu)
          (tendsto_const_nhds.congr' (mem_of_superset hl fun x hx => hx.1.symm))
        exact ⟨(t', u), ⟨rfl, hu⟩, hlu⟩)
      (fun x hx => hx.1 ▸ (hsol t ht _ hx.2).1) (fun x hx => (hsol t ht _ hx.2).2.2)
      (f := fun x => g x.2) (fun x hx => by
        obtain ⟨_, u⟩ := x
        obtain ⟨rfl, hu⟩ := hx
        refine tendsto_const_nhds.congr' (eventually_inf_principal.2 ?_)
        filter_upwards [eventually_nearbyAt_of_near ht (hgt u hu)] with q hq hq'
        exact (hq hq'.1 hq'.2 hq'.1).symm)
      (abs_nonneg r) fun x hx => (hg x.2).trans (le_abs_self r)
    exact ⟨h, fun s hs u hu => (tendsto_iSup.2 fun P => tendsto_map'_iff.2 (hh s u P)).mono_left
      (hle s hs u), fun u hu => hhg (t, u) ⟨rfl, hu⟩⟩
  · -- solutions near good ones are good
    intro t ht u hu ⟨hcu, hne, hρu⟩
    have h1 : {q : ℝ × BareMap (range i) | 0 < ρ (χ (t, u)) q.1 q.2} ∈ nearbyAt σ J t u :=
      mem_iSup.2 fun P => mem_map.2 ((hρ (χ (t, u)) t u P).eventually (lt_mem_nhds hρu))
    filter_upwards [h₄ J₀ Γ hJJ (hsmall hε4) t ht u hu hcu (hmodel ht hu hcu) T hT,
      hle t ht u h1, hclean ht hu hcu, hχ ht hu hcu] with q h3 h4 ⟨h5, ⟨e⟩⟩ h6
    refine ⟨⟨h5, hne.map e, ?_⟩, h3⟩
    rw [h6]
    exact h4
  · -- compact sets of good solutions have an index
    intro Q hQ hQc
    refine hQc.exists_isIndexOn (χ := χ) (fun q hq => hχ (hQ hq).2.1 (hQ hq).2.2 (hQ hq).1.1)
      fun x hx => ?_
    have h1 (q) (hq : q ∈ Q ∩ χ ⁻¹' {x}) : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ S q.1 ∧ IsClean E q.2 ∧
        Nonempty q.2.carrier ∧ 0 < ρ x q.1 q.2 := by
      obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hQ hq.1
      refine ⟨h4, h5, h1, h2, ?_⟩
      rwa [← (show χ q = x from hq.2)]
    obtain ⟨I, hI⟩ := h₆ J₀ Γ hJ₀ hσ₀ hJJ (hsmall hε6) hΓσ (hρ x) (hR x) (hD x) _ hx h1
    exact ⟨I, hI.mono fun t u c hc => hc.2⟩
  · -- isomorphic solutions have the same weight and value
    intro s hs u hu v hv huv c c' ⟨hcu, hc⟩ ⟨hcv, hc'⟩
    rw [hT.eq_of_isIsomorphic hcu (hedge hu) (hedge hv) huv,
      hc.unique (hc'.of_isIsomorphic (hσ s) (hsol s hs u hu).1 huv) hcl (hi s)
        (hJ₀ s).isAlmostComplexStructure (hσ₀ s) hcu.2.2.1]

end BareCurves
