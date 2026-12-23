/-
One level of a perturbation without parameters becomes exact.
-/
import Canon.Lemmas.BareCurves.Exact.ExactFamily
import Canon.Lemmas.BareCurves.LevelSeparation
import Canon.Lemmas.BareCurves.PathLevel.KeptBranches
import Canon.Lemmas.BareCurves.Static.Regular

/-!
# One level becomes exact

A small perturbation becomes regular in steps: first for the curves with the largest Euler
characteristic, then for those below.  If the solutions with Euler characteristics greater than `m`
are regular, the perturbation may be replaced, near those with Euler characteristic `m`, by an exact
one.

## Main definition

* `BareCurves.Labels.along`: labels whose parameter is a function of the map.

## Main result

* `BareCurves.exists_forall_isExactLevel`
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Along

variable {L : Set X} {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X} {σ' : T' → SymplecticForm 𝓘(ℝ, E) X}
  {J' : T' → EndoField E X} {N : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The parameter** of labels as a function `f` of another parameter and the map. -/
def Labels.along (D : Labels σ' J' L N F) {f : T → BareMap L → T'} (hf : IsMapContinuous σ J L f)
    (hσ : ∀ t u, σ' (f t u) = σ t) (hJ : ∀ t u, J' (f t u) = J t) : Labels σ J L N F where
  label t u := D.label (f t u) u
  contMDiff t u := D.contMDiff (f t u) u
  continuity t u P O hO hP ε hε := by
    have h := D.continuity (f t u) u P O hO hP ε hε
    simp only [hσ, hJ] at h
    exact ((hf t u P).prodMk tendsto_snd).eventually h

end Along

/-- Templates vanish off the set `O` of their supports. -/
theorem IsWindowed.eq_zero {L O : Set X} {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
    (h : IsWindowed L O R W) {x : X} (hx : x ∉ O) (j : Fin N) : R j x = 0 := by
  obtain ⟨C, -, hCO, hC⟩ := h.exists_support j
  exact hC x fun h => hx (hCO h).2

section Constant

variable {L : Set X} {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **One time of an exact path** is an exact perturbation without parameters. -/
theorem Family.IsExact.along_const
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {m : ℤ} {O : Set X}
    {Γ : Family (T := ℝ) (fun _ => σ) (fun _ => J) (fun _ => J) L} {A : Set ℝ}
    {ρ : ℝ → BareMap L → ℝ} {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
    {D : Labels (fun _ : ℝ => σ) (fun _ => J) L Γ.number (Fin N → ℝ)}
    (h : Γ.IsExact 𝒜 m A O ρ R W D) {t : ℝ} (ht : t ∈ A)
    (hc : IsMapContinuous (fun _ : Unit => σ) (fun _ => J) L fun _ _ => t)
    {ρ' : Unit → BareMap L → ℝ} (hρ : ∀ u, 0 < ρ' () u → 0 < ρ t u) :
    (Γ.along hc (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl).IsExact 𝒜 m univ O ρ' R W
      (D.along hc (fun _ _ => rfl) fun _ _ => rfl) where
  isWindowed := h.isWindowed
  exists_isUnit := h.exists_isUnit.imp fun r hr => ⟨hr.1, fun _ u => hr.2 t u⟩
  branch_eq _ u hu := h.branch_eq t u (hρ u hu)
  eulerCharacteristic_eq _ _ u hu hu' := h.eulerCharacteristic_eq t ht u hu (hρ u hu')
  exists_isMapOpen _ _ u hu hu' := by
    obtain ⟨G, hG, hG', h1⟩ := h.exists_isMapOpen t ht u hu (hρ u hu')
    refine ⟨{q | (t, q.2) ∈ G}, fun q hq P => ?_, hG', fun q hq => h1 _ hq⟩
    exact (tendsto_const_nhds.prodMk tendsto_snd).eventually (hG (t, q.2) hq P)

end Constant

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ} {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **One level becomes exact.**  If the solutions of the small perturbation `Λ` with Euler
characteristics greater than `m` are regular, a perturbation near it is exact near its other
solutions, and keeps the regular ones. -/
theorem exists_forall_isExactLevel (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hK : IsCompact K) (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 n K a ε₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall δ' → ∀ O C : Set X, IsOpen O →
      Disjoint O (range i) → IsClosed C → C ⊆ O →
      (∀ t u k p, ∀ x ∉ C, Λ.branch t u k p x = J x) → ∀ m ≥ n,
      (∀ u ∈ Λ.solutions 𝒜 (m + 1) (), IsClean E u ∧ IsRegularNear closes Λ u) →
      ∃ (Λ' : StaticFamily σ J (range i)) (ρ : Unit → BareMap (range i) → ℝ) (N : ℕ)
        (R : Fin N → EndoField E X) (W : Fin N → Set X)
        (D : Labels (fun _ : Unit => σ) (fun _ => J) (range i) Λ'.number (Fin N → ℝ)),
        Λ'.IsSmall δ ∧ (∀ u k p x, IsWithin σ J δ x (∑ j, D.label () u k p j • R j x) 0) ∧
        (∀ t u k p, ∀ x ∉ O, Λ'.branch t u k p x = J x) ∧
        IsMapContinuous (fun _ => σ) (fun _ => J) (range i) ρ ∧ Λ'.IsExact 𝒜 m univ O ρ R W D ∧
        ∀ u ∈ Λ'.solutions 𝒜 m (),
          0 < ρ () u ∨ ρ () u < 0 ∧ IsClean E u ∧ IsRegularNear closes Λ' u := by
  have hJs (t : ℝ) : IsSmoothFamily (fun _ => J) t :=
    ⟨univ, univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩
  have hσ' := isContinuousFamily_of_isTamed hσ
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_isNearlyHolomorphic_of_isNearCurve (L := range i) hJs
    (fun _ => hσ) hσ' hK hε₀ fun _ _ => hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_separated (closes := closes) hw hJ hσ hi hc hK hε₀ hA
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_forall_of_isMeanWithin hw hJs (fun _ => hσ) hσ' (fun _ => hi) hc hK
    hε₀ fun _ _ => hA
  obtain ⟨δ₁, hδ₁, hδδ, hδ1, hδ3⟩ : ∃ δ₁ > 0, δ₁ ≤ δ ∧ δ₁ ≤ ε₁ ∧ δ₁ ≤ ε₃ :=
    ⟨min δ (min ε₁ ε₃), by positivity, by simp⟩
  obtain ⟨δ', hδ', h₄⟩ := exists_forall_isExact hw hJs (fun _ => hσ) hσ' (fun _ => hi) hc hK hε₀
    (fun _ _ => hA) hδ₁
  refine ⟨min (min δ' ε₁) (min ε₂ ε₃), by positivity,
    fun Λ hΛ O C hO hOi hC hCO hΛC m hm hreg => ?_⟩
  have hsmall {r : ℝ} (h : min (min δ' ε₁) (min ε₂ ε₃) ≤ r) : Λ.IsSmall r := fun t u k p x =>
    isWithin_mono hσ (by positivity) h (hΛ t u k p x)
  obtain ⟨f, hf01, hf, hf0, hf1⟩ := h₂ m hm Λ (hsmall (by simp)) fun u hu =>
    ⟨(hreg u hu).1, (hreg u hu).2.exists_hasWeight hu.1⟩
  have htend (t : ℝ) (u : BareMap (range i)) (P : Finset u.carrier) :
      Tendsto (fun q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier => q.2.1)
        (𝓝 t ×ˢ nearly σ J u P) (nearby σ J u) :=
    (tendsto_map.comp tendsto_snd).mono_right (le_iSup (fun P => (nearly σ J u P).map Sigma.fst) P)
  -- the perturbation as a path
  let Γ := constantFamily Λ
  let D₀ : Labels (fun _ : ℝ => σ) (fun _ => J) (range i) Γ.number (Fin 0 → ℝ) :=
    ⟨fun _ _ _ _ => 0, fun _ _ _ => contMDiff_const, fun t u P O hO hP ε hε =>
      .of_forall fun q => ⟨1, fun k p hp => (norm_of_subsingleton _).trans_le hε.le⟩⟩
  let τ (t : ℝ) : ℝ := max 0 (min 1 (2 - |4 * t - 2|))
  have hτ : Continuous τ := by fun_prop
  have hτ1 : τ (1 / 2) = 1 := by norm_num [τ]
  obtain ⟨η, hη, h₅⟩ := h₃ Γ (fun t _ u k p x => hsmall (by simp) () u k p x)
    (fun _ u => f u = 0 ∨ f u = 1) fun t ht u hu P => by
      have hu : u ∈ Λ.solutions 𝒜 n () := hu
      by_cases h : m + 1 ≤ eulerCharacteristic u.carrier
      · exact ((htend t u P).eventually (hf0 u ⟨hu.1, h, hu.2.2⟩)).mono fun q hq _ => .inl hq
      · exact ((htend t u P).eventually (hf1 u hu (by linarith))).mono fun q hq _ => .inr hq
  have hfc : IsMapContinuous (fun _ : ℝ => σ) (fun _ => J) (range i) fun _ => f := fun t u P =>
    (hf u P).comp tendsto_snd
  have hτ01 (t) : τ t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hτ0 (t) (ht : t ∉ Icc (0 : ℝ) 1) : τ t = 0 := by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rw [sub_nonpos, le_abs]
    exact ht.elim (fun ht => .inr (by linarith)) fun ht => .inl (by linarith)
  have hself {u : BareMap (range i)} (hu : u ∈ Λ.solutions 𝒜 n ()) {p : BareMap (range i) → Prop}
      (h : ∀ᶠ v in nearby σ J u, p v) : p u := by
    obtain ⟨⟨k, hk⟩, hu⟩ := hu
    have h6 := h₁ 0 u _ ⟨by simp, Λ.comp_self () u k, fun p => hsmall (by simp) () u k p _, hk,
      hu.1, hu.2⟩
    exact eventually_pure.1 (((htend 0 u ∅).eventually h).filter_mono
      (prod_pure_pure.ge.trans (prod_mono (pure_le_nhds 0) (pure_le_nearly h6.1 ∅))))
  obtain ⟨Γ', hnum, N, R, W, D, ρ, hρ, hex, hpos, hpos', hkeep, -, hoff, hΓδ, hmean⟩ :=
    h₄ Γ (fun _ : Fin 0 => J) D₀ ⟨⟨fun j => j.elim0, ∅, isCompact_empty, by simp, fun j => j.elim0⟩,
      fun t u P O hO hP K hK ε hε => (Γ.continuity t u P O hO hP K hK ε hε).mono fun q ⟨π, hπ⟩ =>
        ⟨π, fun k p hp => ⟨(norm_of_subsingleton _).trans_le hε.le, hπ k p hp⟩⟩, hJs, fun _ _ _ =>
          isWithin_self hσ _ _ _, fun t _ u k p x => hsmall (by simp) () u k p x,
            fun t _ u k p x => by simpa using isWithin_self hσ _ _ _⟩ (fun _ _ _ _ _ => rfl)
      ⟨0, by simp [D₀]⟩ O C (fun _ => univ) ⟨⟨fun j => j.elim0, ∅, isCompact_empty, by simp,
        fun j => j.elim0⟩, fun j => j.elim0, fun j => j.elim0⟩ hO hOi hC hCO (fun t u k p x hx =>
          Family.correctionAt_eq_zero ((hΛC () u k p x hx).trans
            (congrFun (movedField_zero _ J).symm x))) m hm (fun t u => τ t * f u)
      (fun t u P => ((hτ.tendsto t).comp tendsto_fst).mul (hfc t u P)) (fun t u =>
        ⟨mul_nonneg (hτ01 t).1 (hf01 u).1, mul_le_one₀ (hτ01 t).2 (hf01 u).1 (hf01 u).2⟩)
      (fun t ht u => mul_eq_zero_of_left (hτ0 t ht) _) (fun t _ u hu => mul_eq_zero_of_right _
        (hself ⟨hu.1, by linarith [hu.2.1], hu.2.2⟩ (hf0 u hu))) η hη
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hconst : IsMapContinuous (fun _ : Unit => σ) (fun _ => J) (range i) fun _ _ => (1 / 2 : ℝ) :=
    fun _ _ _ => tendsto_const_nhds
  refine ⟨Γ'.along hconst (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl,
    fun _ u => min (ρ (1 / 2) u) (f u - 1 / 2), N, R, W,
    D.along hconst (fun _ _ => rfl) fun _ _ => rfl,
    fun _ u k p x => isWithin_mono hσ hδ₁.le hδδ (hΓδ _ ht u k p x).1,
    fun u k p x => isWithin_mono hσ hδ₁.le hδδ (hΓδ _ ht u k p x).2,
    fun _ u k p x hx => hoff x (fun j => hex.isWindowed.eq_zero hx j) _ u k p
      (hΛC () u _ p x fun h => hx (hCO h)),
    fun _ u P => ?_, hex.along_const ht hconst fun u hu => (lt_min_iff.1 hu).1, fun u hu => ?_⟩
  · exact ((hρ (1 / 2) u P).comp (tendsto_const_nhds.prodMk tendsto_snd)).min
      (((hf u P).comp tendsto_snd).sub_const _)
  obtain ⟨⟨k, hk⟩, hχ, hcl⟩ := hu
  have hk : u.IsHolomorphic (Γ'.branch (1 / 2) u k) := hk
  have hu : IsNearCurve (fun _ => σ) (fun _ => J) 𝒜 n δ₁ (1 / 2) u (Γ'.branch (1 / 2) u k) :=
    ⟨ht, Γ'.comp_self _ u k, fun p => (hΓδ _ ht u k p _).1, hk, hm.le.trans hχ, hcl⟩
  have h6 := h₁ _ u _ (hu.mono (fun _ => hσ) hδ₁.le hδ1)
  obtain h7 | h7 := h₅ _ u _ (Fin.cast hnum k) (hu.mono (fun _ => hσ) hδ₁.le hδ3)
    (hmean _ ht u h6.1 h6.2 k)
  · have hkeep' {v : BareMap (range i)} (hv : f v < 1 / 4) (k) :
        Γ'.branch (1 / 2) v k = Λ.branch () v (Fin.cast hnum k) :=
      hkeep _ v (by rw [hτ1, one_mul]; exact hv.le) k
    have h8 : f u < 1 / 4 := by rw [h7]; norm_num
    have huΛ : u ∈ Λ.solutions 𝒜 n () := ⟨⟨Fin.cast hnum k, hkeep' h8 k ▸ hk⟩, hm.le.trans hχ, hcl⟩
    have h9 : m + 1 ≤ eulerCharacteristic u.carrier := by
      by_contra h9
      have h10 : f u = 1 := hself huΛ (hf1 u huΛ (by linarith))
      linarith
    obtain ⟨h10, h11⟩ := hreg u ⟨huΛ.1, h9, hcl⟩
    refine .inr ⟨min_lt_iff.2 (.inr (by linarith)), h10, h11.of_branch_eq
      ((finCongr hnum).trans (Equiv.prodUnique _ (Fin 1)).symm) (G := {q | f q.2 < 1 / 4}) ?_ h8
      fun q hq k => hkeep' hq k⟩
    let := mapTopology (fun _ : Unit => σ) (fun _ => J) (range i)
    have h12 : IsMapContinuous (fun _ : Unit => σ) (fun _ => J) (range i) fun _ => f :=
      fun _ u P => (hf u P).comp tendsto_snd
    exact isOpen_lt (isMapContinuous_iff.1 h12) continuous_const
  · refine .inl (lt_min (hpos' _ ht u ⟨⟨k, hk⟩, hχ, hcl⟩ ?_) (by linarith))
    rw [hτ1, h7]
    norm_num

end BareCurves
