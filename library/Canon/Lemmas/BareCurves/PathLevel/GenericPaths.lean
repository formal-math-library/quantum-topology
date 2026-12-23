/-
Paths between two regular perturbations can be generic.
-/
import Canon.Lemmas.BareCurves.PathLevel.Basic
import Canon.Lemmas.BareCurves.PathLevel.LastStage

/-!
# Generic paths

## Main results

* `BareCurves.IsStage.isGenericTo`: paths at the last stage are generic.
* `BareCurves.exists_forall_exists_isGenericTo`: two regular perturbations are the ends of a generic
  path.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

section Fixed

variable {J₀ : ℝ → EndoField E X} {Γ : Family σ J J₀ (range i)} {O : Set X} {t : ℝ}
  {u : BareMap (range i)} {Q : ℝ × BareMap (range i) → Fin Γ.number → Prop}

/-- Near a fixed solution the branches are almost complex structures of the target. -/
theorem IsFixed.exists_isFrozenNear (h : IsFixed closes O Γ Q t u) (hσ' : IsContinuousFamily σ J)
    (hJ : IsSmoothFamily J t) (hJ₀ : IsSmoothFamily J₀ t) (hσ₀ : ∀ t, (σ t).IsTamed (J₀ t)) :
    ∃ J' : Fin Γ.number → ℝ → EndoField E X, Γ.IsFrozenNear t u J' ∧
      (∃ C, IsClosed C ∧ Disjoint C (range i) ∧ ∀ k s, ∀ x ∉ C, J' k s x = J₀ s x) ∧
      ∀ k, u.IsHolomorphic (Γ.branch t u k) → IsSmoothFamily (J' k) t ∧
        (∀ᶠ s in 𝓝 t, (σ s).IsTamed (J' k s)) ∧ (∃ ε, HasSignFor (J' k t) i closes u.toFun ε) ∧
        (IsClean E u ∨ PassesNode (J' k) t u) := by
  obtain ⟨-, N, R, c, hR, hc, ⟨G, hG, huG, hGq⟩, hk⟩ := h
  have h1 (k) (hk' : u.IsHolomorphic (Γ.branch t u k)) :
      IsSmoothFamily (fun s => movedField R (J₀ s) (c k s)) t :=
    hR.isTemplate.isSmoothFamily_movedPath hJ₀ (hc k) (hk k hk').1
  obtain ⟨C, hC, hCi, hRC⟩ := hR.isTemplate.exists_support
  refine ⟨fun k s => movedField R (J₀ s) (c k s), ⟨fun k hk' => ?_, G, huG, hG, fun q hq =>
    (hGq q hq).imp fun π hπ k hk' => (hπ k hk').2⟩, ⟨C, hC.isClosed, hCi, fun k s x hx =>
      movedField_eq fun j => .inr (hRC j x hx)⟩, fun k hk' => ⟨h1 k hk', ?_, (hk k hk').2.2⟩⟩
  · obtain ⟨O', hO', hO'', -⟩ := h1 k hk'
    exact mem_of_superset hO' hO''
  · exact (continuous_id.prodMk (hc k).continuous).continuousAt.eventually
      (hR.isTemplate.eventually_isTamed_fst hσ' hJ.isAlmostComplexStructure hJ₀ hσ₀ (hk k hk').1
        (hk k hk').2.1)

/-- Fixed solutions without nodes are regular. -/
theorem IsFixed.isRegularAt (h : IsFixed closes O Γ Q t u) (hσ' : IsContinuousFamily σ J)
    (hJ : IsSmoothFamily J t) (hJ₀ : IsSmoothFamily J₀ t) (hσ₀ : ∀ t, (σ t).IsTamed (J₀ t))
    (hu : IsClean E u) : IsRegularAt closes Γ t u := by
  obtain ⟨J', h1, ⟨C, -, hC, hCJ⟩, h2⟩ := h.exists_isFrozenNear hσ' hJ hJ₀ hσ₀
  exact ⟨hu, J', h1, fun k s m => hCJ k s _ fun h => disjoint_left.1 hC h (mem_range_self m),
    fun k hk => ⟨(h2 k hk).1, (h2 k hk).2.1.self_of_nhds, (h2 k hk).2.2.1⟩⟩

/-- Fixed solutions with a node are crossings. -/
theorem IsFixed.isCrossing (h : IsFixed closes O Γ Q t u) (hσ' : IsContinuousFamily σ J)
    (hJ : IsSmoothFamily J t) (hJ₀ : IsSmoothFamily J₀ t) (hσ₀ : ∀ t, (σ t).IsTamed (J₀ t))
    (hu : ¬ IsClean E u) : IsCrossing closes Γ t u := by
  obtain ⟨J', h1, h2, h3⟩ := h.exists_isFrozenNear hσ' hJ hJ₀ hσ₀
  exact ⟨J', h1, h2, h.1, fun k hk => ⟨(h3 k hk).1, (h3 k hk).2.1, (h3 k hk).2.2.1,
    (h3 k hk).2.2.2.resolve_left hu⟩⟩

end Fixed

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}

/-- **Paths at the last stage** are generic. -/
theorem IsStage.isGenericTo {J₀ : ℝ → EndoField E X} (h : IsTamedFamily w σ J J₀ i)
    {Γ : Family σ J J₀ (range i)} {O : Set X} {N : ℕ} {R : Fin N → EndoField E X}
    {D : Labels σ J (range i) Γ.number (Fin N → ℝ)} (hs : IsStage closes O 𝒜 n K Γ R D n)
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p, (σ t).IsTamed (Γ.branch t u k p)) :
    IsGenericTo closes O 𝒜 n Γ := by
  have hJ := h.isSmoothFamily
  have hJ₀ := h.isSmoothFamily'
  refine ⟨⟨fun t ht u hu => ?_, hs.finite⟩, fun m hm => ?_⟩
  · by_cases hu' : IsClean E u
    · obtain ⟨ρ, N', R', W, D', hρ, hg, hD', h1⟩ := hs.exists_isGivenBy _ hu.2.1
      exact .inl ⟨hu', (h1 t ht u hu rfl hu').elim (hg.hasModel (hJ t) (hJ₀ t) (h.isTamed t)
        (hΓ t ht u) hρ hD') (IsFixed.hasModel (hJ₀ t))⟩
    · have h1 (h : t ∈ ({0, 1} : Set ℝ)) : False := hu' (hs.isClean t h u hu).1
      exact .inr ⟨⟨ht.1.lt_of_ne fun h => h1 (.inl h.symm), ht.2.lt_of_ne fun h => h1 (.inr h)⟩,
        (hs.isFixed t ht u hu hu').2.isCrossing h.isContinuousFamily (hJ t) (hJ₀ t) h.isTamed' hu'⟩
  · obtain ⟨ρ, N', R', W, D', hρ, hg, hD', h1⟩ := hs.exists_isGivenBy m hm
    exact ⟨ρ, N', R', W, D', hρ, hg, hD', fun t ht u hu hu1 hu2 => (h1 t ht u
      ⟨hu.1, hm.trans hu.2.1, hu.2.2⟩ hu1 hu2).imp_right fun h2 =>
        h2.isRegularAt h.isContinuousFamily (hJ t) (hJ₀ t) h.isTamed' hu2⟩

variable [SecondCountableTopology X] [FiniteDimensional ℝ V] {K' : Set X}

/-- **Two regular perturbations** are the ends of a generic path. -/
theorem exists_forall_exists_isGenericTo (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hcl : IsSpinTest closes) (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {Ω : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : ∀ t, IsRealVolumeForm (J t) i (Ω t)) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀)
    (hend : ∀ t₀ ∈ ({0, 1} : Set ℝ), ∀ᶠ t in 𝓝 t₀, σ t = σ t₀ ∧ J t = J t₀)
    {d : M → EuclideanSpace ℝ (Fin 3)} (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ d)
    (hK' : IsCompact K') {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Λ₀ : StaticFamily (σ 0) (J 0) (range i)) (Λ₁ : StaticFamily (σ 1) (J 1) (range i)),
      Λ₀.IsSmall δ → Λ₁.IsSmall δ → IsRegularFor closes 𝒜 n Λ₀ → IsRegularFor closes 𝒜 n Λ₁ →
      (∃ C ⊆ K', IsCompact C ∧ Disjoint C (range i) ∧
        ∀ u k p, ∀ x ∉ C, Λ₀.branch () u k p x = J 0 x) →
      (∃ C ⊆ K', IsCompact C ∧ Disjoint C (range i) ∧
        ∀ u k p, ∀ x ∉ C, Λ₁.branch () u k p x = J 1 x) →
      ∃ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)) (O : Set X),
        (∀ t, IsSmoothFamily J₀ t) ∧ (∀ t, (σ t).IsTamed (J₀ t)) ∧
        (∀ t m, J₀ t (i m) = J t (i m)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p, (σ t).IsTamed (Γ.branch t u k p) ∧
          ∀ x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) ∧
        IsGenericTo closes O 𝒜 n Γ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 n t, ¬ IsClean E u → IsFlat J₀ i K t) ∧
        Γ.solutions 𝒜 n 0 = Λ₀.solutions 𝒜 n () ∧ Γ.solutions 𝒜 n 1 = Λ₁.solutions 𝒜 n () ∧
        (∀ u w, HasWeight closes Λ₀ () u w → HasWeight closes Γ 0 u w) ∧
        ∀ u w, HasWeight closes Λ₁ () u w → HasWeight closes Γ 1 u w := by
  have h : IsTamedFamily w σ J J i := ⟨by simp, hw, hJ, hσ, hσ', hi, hc, fun t => ⟨_, hΩ t⟩, hJ,
    hσ, fun _ _ => rfl⟩
  obtain ⟨δ, hδ, h₁⟩ := h.exists_forall_isStage_hasWeight hcl hK hε₀ hA hend hd hK' hε
  refine ⟨δ, hδ, fun Λ₀ Λ₁ hΛ₀ hΛ₁ hreg₀ hreg₁ hC₀ hC₁ => ?_⟩
  obtain ⟨J₀, Γ, O, N, R, D, h₀, hΓσ, hΓ, hs, h2⟩ := h₁ Λ₀ Λ₁ hΛ₀ hΛ₁ hreg₀ hreg₁ hC₀ hC₁
  exact ⟨J₀, Γ, O, h₀.isSmoothFamily', h₀.isTamed', h₀.apply_eq, fun t ht u k p => ⟨hΓσ t ht u k p,
    hΓ.isWithin_branch t ht u k p⟩, hs.isGenericTo h₀ hΓσ, fun t ht u hu hu' =>
      (hs.isFixed t ht u hu hu').1, h2⟩

end BareCurves
