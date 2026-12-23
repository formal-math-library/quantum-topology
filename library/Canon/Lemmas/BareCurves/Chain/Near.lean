/-
Lemmas only: the solutions near a regular one, when the perturbation is moved.
-/
import Canon.Lemmas.BareCurves.Chain.Move
import Canon.Lemmas.BareCurves.NearlyHolomorphic
import Canon.Lemmas.BareCurves.Path.StandardPath

/-!
# Solutions near a regular one

On an open set of maps round a regular solution `u` of a perturbation the branches that `u` solves
are almost complex structures of the target.  If the perturbation is moved by templates with small
coefficients, then the solutions near `u` are curves for the moved structures.  So they are regular,
and they are the members of the family of moved curves.

## Main result

* `BareCurves.exists_forall_near_move`: the solutions near a regular one.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Near

variable {X : Type} [TopologicalSpace X] {L : Set X} {S : ℝ → Set (BareMap L)} {t : ℝ}
  {u : BareMap L} {V : Type*} [TopologicalSpace V] {c : ℝ → V}

/-- Properties of the maps near `u` and of coefficients near those of `u`. -/
private theorem eventually_near (hc : Continuous c) {c₀ : V} (hc₀ : c t = c₀)
    {R : V × (Σ v : BareMap L, u.carrier → v.carrier) → Prop}
    (h : ∀ P, ∀ᶠ q in 𝓝 c₀ ×ˢ u.exactApproach P, R q) :
    ∀ᶠ q in near S t u, ∃ ψ, R (c q.1, ⟨q.2, ψ⟩) := by
  refine Eventually.filter_mono inf_le_left (mem_iSup.2 fun P => mem_map.2 ?_)
  have h1 : Tendsto (fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier => (c q.1, q.2))
      (𝓝[Icc 0 1] t ×ˢ u.exactApproach P) (𝓝 c₀ ×ˢ u.exactApproach P) :=
    ((hc₀ ▸ (hc.tendsto t).mono_left nhdsWithin_le_nhds).comp tendsto_fst).prodMk tendsto_snd
  exact (h1.eventually (h P)).mono fun q hq => ⟨q.2.2, hq⟩

/-- The coefficients of the maps near `u`. -/
private theorem tendsto_near_comp (hc : Continuous c) {c₀ : V} (hc₀ : c t = c₀) :
    Tendsto (fun q => c q.1) (near S t u) (𝓝 c₀) := fun _ hN =>
  (eventually_near hc hc₀ fun _ => tendsto_fst.eventually hN).mono fun _ ⟨_, hq⟩ => hq

end Near

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- Solutions near `u` lie in the open sets round `u`. -/
private theorem eventually_near_mem {L : Set X} {S : ℝ → Set (BareMap L)} {u : BareMap L} {t : ℝ}
    {O : Set (Unit × BareMap L)} (h : near S t u ≤ nearbyAt (fun _ => σ) (fun _ => J) t u)
    (hO : ∀ P, ∀ᶠ q in 𝓝 () ×ˢ nearly σ J u P, (q.1, q.2.1) ∈ O) :
    ∀ᶠ q in near S t u, ((), q.2) ∈ O :=
  h (mem_iSup.2 fun P => mem_map.2 ((tendsto_const_nhds.prodMk tendsto_snd : Tendsto
    (fun q : ℝ × Σ v : BareMap L, u.carrier → v.carrier => ((), q.2)) (𝓝 t ×ˢ nearly σ J u P)
      (𝓝 () ×ˢ nearly σ J u P)).eventually (hO P)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] in
/-- The moved structure at a point is given by the structure there. -/
private theorem movedField_congr {J₁ J₂ : EndoField E X} {x : X} (h : J₁ x = J₂ x) {N : ℕ}
    (R : Fin N → EndoField E X) (c : Fin N → ℝ) : movedField R J₁ c x = movedField R J₂ c x :=
  congrArg (fun A => conjugateStructure (E := E) A _) h

/-- A solution near `u` of the moved perturbation is regular. -/
private theorem isRegularNear_move (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    {Λ : StaticFamily σ J (range i)} {u v : BareMap (range i)}
    {J' : Fin Λ.number → Unit → EndoField E X} (s : Fin Λ.number → ℤˣ)
    {O : Set (Unit × BareMap (range i))} (hvO : ((), v) ∈ O)
    (hO : ∀ q ∈ O, ∀ P, ∀ᶠ q' in 𝓝 q.1 ×ˢ nearly σ J q.2 P, (q'.1, q'.2.1) ∈ O)
    (hOJ : ∀ q ∈ O, ∃ π : Equiv.Perm (Fin Λ.number), ∀ k, u.IsHolomorphic (Λ.branch () u k) →
      ∀ p, ∀ x ∈ connectedComponent (q.2.toFun p), Λ.branch q.1 q.2 (π k) p x = J' k q.1 x)
    (hJK : ∃ K, IsClosed K ∧ Disjoint K (range i) ∧ ∀ k, ∀ x ∉ K, J' k () x = J x)
    {N : ℕ} {R : Fin N → EndoField E X} (hR : IsTemplate (range i) R) {c : Fin N → ℝ}
    (hc : ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E))
    (hJ' : ∀ k, u.IsHolomorphic (Λ.branch () u k) →
      IsAlmostComplexStructure (movedField R (J' k ()) c)) (π : Equiv.Perm (Fin Λ.number))
    (hπ : ∀ k, v.IsHolomorphic (fun p => movedField R (Λ.branch () v k p) c) →
      u.IsHolomorphic (Λ.branch () u (π.symm k)) ∧ σ.IsTamed (movedField R (J' (π.symm k) ()) c) ∧
        HasSignFor (movedField R (J' (π.symm k) ()) c) i closes v.toFun (s (π.symm k))) :
    IsRegularNear closes (Family.move (T := Unit) (c := fun _ => c) hJ hσ Λ hR continuous_const
      fun _ => hc) v := by
  obtain ⟨K, hK, hKi, hJK⟩ := hJK
  obtain ⟨C, hC, hCi, hRC⟩ := hR.exists_support
  refine ⟨fun l _ => movedField R (J' (π.symm l) ()) c, fun l => s (π.symm l),
    ⟨fun l hl => .of_forall fun _ => hJ' _ (hπ l hl).1, O, hvO, hO, fun q hq => ?_⟩,
    ⟨K ∪ C, hK.union hC.isClosed, hKi.union_left hCi, fun l x hx => ?_⟩, fun l hl => (hπ l hl).2⟩
  · obtain ⟨π', hπ'⟩ := hOJ q hq
    exact ⟨π.symm.trans π', fun l hl p x hx => movedField_congr (hπ' _ (hπ l hl).1 p x hx) R c⟩
  · rw [mem_union, not_or] at hx
    exact (movedField_eq fun j => .inr (hRC j x hx.2)).trans (hJK _ x hx.1)

variable (closes) in
/-- **Solutions near a regular one**, when the perturbation is moved, are regular moved curves. -/
theorem exists_forall_near_move (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) {K : Set X} (hK : IsCompact K)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ Λ : StaticFamily σ J (range i), ∀ u ∈ Λ.solutions 𝒜 n (),
      ∀ (J' : Fin Λ.number → Unit → EndoField E X) (s : Fin Λ.number → ℤˣ),
      Λ.IsFrozenNear () u J' →
      (∃ K, IsClosed K ∧ Disjoint K (range i) ∧ ∀ k, ∀ x ∉ K, J' k () x = J x) →
      (∀ k, u.IsHolomorphic (Λ.branch () u k) →
        σ.IsTamed (J' k ()) ∧ u.IsHolomorphic fun _ => J' k ()) →
      ∀ (N : ℕ) (R : Fin N → EndoField E X) (hR : IsTemplate (range i) R)
        (w : Fin Λ.number → (Fin N → ℝ) → u.carrier → X),
        (∀ k, u.IsHolomorphic (Λ.branch () u k) → ∀ P,
          ∀ᶠ q in 𝓝 (0 : Fin N → ℝ) ×ˢ u.exactApproach P,
          q.2.1.IsHolomorphic (fun _ => movedField R (J' k ()) q.1) → IsClean E q.2.1 ∧
            σ.IsTamed (movedField R (J' k ()) q.1) ∧
            HasSignFor (movedField R (J' k ()) q.1) i closes q.2.1.toFun (s k) ∧
            ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.1.carrier, q.2.1.toFun ∘ e = w k q.1) →
        ∀ (c : ℝ → Fin N → ℝ) (hc : Continuous c), c 0 = 0 →
          ∀ hu : ∀ t x, IsUnit (1 + ∑ j, c t j • structureAt (R j) x : E →L[ℝ] E),
          (∀ t u k p x, IsWithin σ J ε x (movedField R (Λ.branch () u k p) (c t) x) (J x)) →
          ∀ᶠ q in near ((Family.move hJ hσ Λ hR hc hu).solutions 𝒜 n) 0 u, IsClean E q.2 ∧
            IsRegularNear closes (Family.move (T := Unit) (c := fun _ => c q.1) hJ hσ Λ hR
              continuous_const fun _ => hu q.1) q.2 ∧
            ∃ k, u.IsHolomorphic (Λ.branch () u k) ∧
              ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w k (c q.1) := by
  have hJt := isSmoothFamily_const (P := ℝ) hJ
  have hσt : IsContinuousFamily (fun _ : ℝ => σ) fun _ => J := fun t K _ ε hε =>
    .of_forall fun s x _ v w => by
      rw [sub_self, abs_zero]
      exact mul_nonneg hε.le (add_nonneg (apply_nonneg_of_isTamed σ hσ x v)
        (apply_nonneg_of_isTamed σ hσ x w))
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_near_le (L := range i) hJt (fun _ => hσ) hσt hK hε₀
    fun _ _ => hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_symm_of_tendsto hJt (fun _ => hσ) hσt (fun _ => hi) hK hε₀
    fun _ _ => hA
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun Λ u hu J' s ⟨hJ', O, huO, hO, hOJ⟩ hJK hJσ N R hR w hw c
    hc hc0 hU hcΛ => ?_⟩
  obtain ⟨C, hC, -, hRC⟩ := hR.exists_support
  have h3 := h₂ (fun _ => J) (Family.move hJ hσ Λ hR hc hU) (fun t _ u k p x => isWithin_mono hσ
    (lt_min hε₁ hε₂).le (min_le_right _ _) (hcΛ t u k p x)) 0 (by simp) u
  have h4 := h₁ (fun _ => J) (Family.move hJ hσ Λ hR hc hU) (fun t _ u k p x => isWithin_mono hσ
    (lt_min hε₁ hε₂).le (min_le_left _ _) (hcΛ t u k p x)) 0 (by simp) u
  clear h₁ h₂
  have hΓ0 k : (Family.move hJ hσ Λ hR hc hU).branch 0 u k = Λ.branch () u k := funext fun p => by
    show movedField R (Λ.branch () u k p) (c 0) = _
    rw [hc0, movedField_zero]
  have hu' : u ∈ (Family.move hJ hσ Λ hR hc hU).solutions 𝒜 n 0 := by
    obtain ⟨⟨k, hk⟩, hu⟩ := hu
    exact ⟨⟨k, (hΓ0 k).symm ▸ hk⟩, hu⟩
  have hJ₁ k (hk : u.IsHolomorphic (Λ.branch () u k)) :
      IsSmoothFamily (fun q : ℝ × (Fin N → ℝ) => movedField R (J' k ()) q.2) (0, 0) :=
    isSmoothFamily_conjugateStructure (isSmoothFamily_const (hJ' k hk).self_of_nhds 0)
      hR.isSmoothEndoAt hC hRC
  have hct : Tendsto (fun q : ℝ × BareMap (range i) => ((0 : ℝ), c q.1))
      (near ((Family.move hJ hσ Λ hR hc hU).solutions 𝒜 n) 0 u) (𝓝 (0, 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_near_comp hc hc0)
  have h5 := h3 hu' (ℝ × (Fin N → ℝ)) (fun k q => movedField R (J' k ()) q.2) (fun q => (0, c q.1))
    (by simpa only [hc0] using hct) fun k hk => by
      rw [hΓ0] at hk
      simp only [hc0, movedField_zero]
      exact ⟨hJ₁ k hk, hJσ k hk⟩
  have h6 : ∀ᶠ q in near ((Family.move hJ hσ Λ hR hc hU).solutions 𝒜 n) 0 u, ∀ k,
      u.IsHolomorphic (Λ.branch () u k) →
        IsAlmostComplexStructure (movedField R (J' k ()) (c q.1)) := eventually_all.2 fun k =>
    eventually_all.2 fun hk => by
      obtain ⟨U, hU, hJU, -⟩ := hJ₁ k hk
      exact (hct.eventually hU).mono fun q hq => hJU (0, c q.1) hq
  have h7 : ∀ᶠ q in near ((Family.move hJ hσ Λ hR hc hU).solutions 𝒜 n) 0 u,
      q.2 ∈ (Family.move hJ hσ Λ hR hc hU).solutions 𝒜 n q.1 := le_principal_iff.1 inf_le_right
  filter_upwards [h5, eventually_near_mem h4 (hO _ huO), eventually_all.2 fun k =>
    eventually_all.2 fun hk => eventually_near hc hc0 (hw k hk), h6, h7] with q h1 h2 h3 h4 h5
  obtain ⟨π, hπ⟩ := hOJ ((), q.2) h2
  have h6 k (hk : u.IsHolomorphic (Λ.branch () u k)) p :=
    movedField_congr (hπ k hk p _ mem_connectedComponent) R (c q.1)
  have h7 l (hl : q.2.IsHolomorphic fun p => movedField R (Λ.branch () q.2 l p) (c q.1)) :
      u.IsHolomorphic (Λ.branch () u (π.symm l)) ∧
        q.2.IsHolomorphic fun _ => movedField R (J' (π.symm l) ()) (c q.1) := by
    have e1 := h1 π (fun k hk => h6 k (hΓ0 k ▸ hk)) l hl
    have e2 : u.IsHolomorphic (Λ.branch () u (π.symm l)) := by rwa [hΓ0] at e1
    refine ⟨e2, (isHolomorphic_congr fun p => ?_).1 hl⟩
    have e3 := h6 _ e2 p
    rwa [π.apply_symm_apply] at e3
  obtain ⟨⟨l, hl⟩, -⟩ := h5
  obtain ⟨hk, hol⟩ := h7 l hl
  obtain ⟨_, hq⟩ := h3 _ hk
  obtain ⟨hclean, -, -, e, he⟩ := hq hol
  refine ⟨hclean, isRegularNear_move hJ hσ s h2 hO hOJ hJK hR (hU q.1) h4 π fun k hk => ?_, _, hk,
    e, he⟩
  obtain ⟨hk, hol⟩ := h7 k hk
  obtain ⟨_, hq⟩ := h3 _ hk
  exact ⟨hk, (hq hol).2.1, (hq hol).2.2.1⟩

end BareCurves
