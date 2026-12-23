/-
Paths between two regular perturbations that are generic.
-/
import Canon.Lemmas.BareCurves.Exact.Limits
import Canon.Lemmas.BareCurves.FlatPath
import Canon.Lemmas.BareCurves.PathEnds
import Canon.Lemmas.BareCurves.PathLevel.Descent
import Canon.Lemmas.BareCurves.PathLevel.FirstStage

/-!
# The last stage of a path

## Main results

* `BareCurves.HasEnd.exists_isWithin`: near its end a path is near the given perturbation.
* `BareCurves.IsTamedFamily.exists_forall_isStage_hasWeight`: two regular perturbations are the ends
  of a path at the last stage.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- Near its end a path is near the given perturbation. -/
theorem HasEnd.exists_isWithin {J₀ : ℝ → EndoField E X} {L : Set X} {Γ : Family σ J J₀ L}
    {t₀ d δ η : ℝ} {Λ : StaticFamily (σ t₀) (J t₀) L} (h : HasEnd Γ t₀ Λ d)
    (hJ : IsAlmostComplexStructure (J t₀)) (hσ : (σ t₀).IsTamed (J t₀)) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 20) (hΛ : Λ.IsSmall δ) (hη : 0 ≤ η) {t : ℝ} (ht : |t - t₀| ≤ d)
    (hJ₀ : ∀ x, IsWithin (σ t) (J t) η x (J₀ t x) (J t x)) (u : BareMap L) (k : Fin Γ.number) :
    ∃ k', ∀ p x, IsWithin (σ t) (J t) (2 * η) x (Γ.branch t u k p x) (Λ.branch () u k' p x) := by
  obtain ⟨c, -, h⟩ := h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h t ht
  rw [h1, h2] at hJ₀ ⊢
  refine ⟨c k, fun p x => ?_⟩
  rw [h3]
  exact isWithin_carriedField_one hJ hσ hδ hδ' (hΛ () u _ p x) (Λ.comp_self () u _ p x) hη (hJ₀ x)

variable [T2Space X] [SecondCountableTopology X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K K' : Set X}
  {a ε₀ : ℝ}

/-- **Two regular perturbations** are the ends of a path at the last stage. -/
theorem IsTamedFamily.exists_forall_isStage_hasWeight (h : IsTamedFamily w σ J J i)
    (hcl : IsSpinTest closes) (hK : IsCompact K) (hε₀ : 0 < ε₀)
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
      ∃ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)) (O : Set X) (N : ℕ)
        (R : Fin N → EndoField E X) (D : Labels σ J (range i) Γ.number (Fin N → ℝ)),
        IsTamedFamily w σ J J₀ i ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p, (σ t).IsTamed (Γ.branch t u k p)) ∧ Γ.IsNear R D ε ∧
        IsStage closes O 𝒜 n K Γ R D n ∧ Γ.solutions 𝒜 n 0 = Λ₀.solutions 𝒜 n () ∧
        Γ.solutions 𝒜 n 1 = Λ₁.solutions 𝒜 n () ∧
        (∀ u w, HasWeight closes Λ₀ () u w → HasWeight closes Γ 0 u w) ∧
        ∀ u w, HasWeight closes Λ₁ () u w → HasWeight closes Γ 1 u w := by
  have hJ := h.isSmoothFamily
  have hJa (t) := (hJ t).isAlmostComplexStructure
  have hσ := h.isTamed
  have := ChartedSpace.locallyCompactSpace E X
  obtain ⟨K₁, hK₁, hKK₁⟩ := exists_compact_superset (hK.union hK')
  rw [union_subset_iff] at hKK₁
  obtain ⟨S, hS, hSi, ε₁, hε₁, hroom⟩ := h.exists_forall_isRoom (n := n) hK hε₀ hA hK₁ hKK₁.1
  obtain ⟨ε₂, hε₂, hlim⟩ := exists_forall_hasCurveLimits h.isSmoothEmbedding hJ hσ
    h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hK hε₀ hA
  obtain ⟨J', hJ', hJη, hJσ, hJL⟩ := exists_flatPath hJ hσ h.isContinuousFamily
    h.isLagrangianEmbedding h.isClosed_range hK hd
  obtain ⟨ε₃, hε₃, hnode⟩ := exists_forall_injOn_boundary (closes := closes) (n := n)
    h.isSmoothEmbedding hJ hσ h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hK hε₀
    hA (fun δ hδ t => ((hJ' δ hδ).1 t).isAlmostComplexStructure) hJη hJL
  obtain ⟨ε', hε', hε'0, hε'1, hε'2, hε'3⟩ : ∃ ε' > 0, ε' ≤ ε₀ ∧ ε' ≤ ε₁ ∧ ε' ≤ ε₂ ∧ ε' ≤ ε₃ :=
    ⟨min ε₀ (min ε₁ (min ε₂ ε₃)), by positivity, by simp, by simp, by simp, by simp⟩
  have hA' (t) (ht : t ∈ Icc (0 : ℝ) 1) : IsConfined (σ t) (J t) 𝒜 n K a ε' := fun u J' hu =>
    hA t ht u J' fun p => isWithin_mono (hσ t) hε'.le hε'0 (hu p)
  have hlim' (m) (hm : m ≥ n) := (hlim m hm).mono hσ hε'.le hε'2
  obtain ⟨m₁, hm₁⟩ := (hlim' n le_rfl).exists_forall_lt
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.exists_forall_isStage_of_le (closes := closes) hcl hK hε' hA' hlim'
    (lt_min hε hε') (le_max_left n m₁)
  obtain ⟨δ₂, hδ₂, h₂⟩ := h.exists_forall_exists_isStage (closes := closes) hK hε' hA'
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδ4, hδ5⟩ : ∃ δ > 0, 4 * δ ≤ δ₁ ∧ 4 * δ ≤ δ₂ ∧ δ ≤ ε₃ ∧
      4 * δ ≤ ε' ∧ δ ≤ 1 / 20 := by
    refine ⟨min (min δ₁ δ₂ / 4) (min ε₃ (min (ε' / 4) (1 / 20))), by positivity, ?_, ?_, by simp,
      ?_, by simp⟩
    · linarith [min_le_left (min δ₁ δ₂ / 4) (min ε₃ (min (ε' / 4) (1 / 20))), min_le_left δ₁ δ₂]
    · linarith [min_le_left (min δ₁ δ₂ / 4) (min ε₃ (min (ε' / 4) (1 / 20))), min_le_right δ₁ δ₂]
    · have : min (min δ₁ δ₂ / 4) (min ε₃ (min (ε' / 4) (1 / 20))) ≤ ε' / 4 := by simp
      linarith
  refine ⟨δ, hδ, fun Λ₀ Λ₁ hΛ₀ hΛ₁ hreg₀ hreg₁ ⟨C₀, hC₀K, hC₀, hC₀i, hΛC₀⟩
    ⟨C₁, hC₁K, hC₁, hC₁i, hΛC₁⟩ => ?_⟩
  -- the part of the space that may change
  obtain ⟨C', hC', hCC', hC'K⟩ := exists_compact_between (hC₀.union hC₁)
    (isOpen_interior.inter h.isClosed_range.isOpen_compl : IsOpen (interior K₁ ∩ (range i)ᶜ))
    (subset_inter ((union_subset hC₀K hC₁K).trans hKK₁.2)
      (disjoint_union_left.2 ⟨hC₀i, hC₁i⟩).subset_compl_right)
  obtain ⟨hC'K, hC'i⟩ := subset_inter_iff.1 hC'K
  have hSi' : Disjoint (C' ∪ S) (range i) :=
    disjoint_union_left.2 ⟨disjoint_left.2 fun x hx => hC'i hx, hSi⟩
  let O := interior C' ∪ interior K₁ ∩ interior S
  have hOS : O ⊆ C' ∪ S :=
    union_subset_union interior_subset (inter_subset_right.trans interior_subset)
  have hO : IsRoom σ J (range i) 𝒜 n O ε' := (hroom O (isOpen_interior.union
    (isOpen_interior.inter isOpen_interior)) (hSi'.mono_left hOS) subset_union_right
      (union_subset (interior_subset.trans (hC'K.trans interior_subset))
        (inter_subset_left.trans interior_subset))).mono hσ hε'.le hε'1
  -- the ends
  obtain ⟨r₀, hr₀, hn₀⟩ := hnode 0 (by simp) Λ₀ (fun t u k p x => isWithin_mono (hσ 0) hδ.le hδ3
    (hΛ₀ t u k p x)) hreg₀ (C' ∪ S) (hC'.isClosed.union hS) hSi'
  obtain ⟨r₁, hr₁, hn₁⟩ := hnode 1 (by simp) Λ₁ (fun t u k p x => isWithin_mono (hσ 1) hδ.le hδ3
    (hΛ₁ t u k p x)) hreg₁ (C' ∪ S) (hC'.isClosed.union hS) hSi'
  obtain ⟨r, hr, hr0, hr1⟩ : ∃ r > 0, 2 * r ≤ r₀ ∧ 2 * r ≤ r₁ :=
    ⟨min r₀ r₁ / 2, by positivity, by linarith [min_le_left r₀ r₁], by
      linarith [min_le_right r₀ r₁]⟩
  obtain ⟨ρ₀, hρ₀, hσ₀⟩ := Metric.eventually_nhds_iff.1 (hend 0 (by simp))
  obtain ⟨ρ₁, hρ₁, hσ₁⟩ := Metric.eventually_nhds_iff.1 (hend 1 (by simp))
  obtain ⟨τ, ⟨⟨hn₀, hn₁⟩, hη, hσ'⟩, hτ0, hτ1⟩ := (((hn₀.and hn₁).and
    ((hJη (min δ (r / 2)) (by positivity)).and hJσ)).and (Ioo_mem_nhdsGT
      (by positivity : (0 : ℝ) < min (1 / 4) (min (ρ₀ / 2) (ρ₁ / 2))))).exists
  simp only [lt_min_iff] at hτ1
  obtain ⟨hJ₀, hJ₀i, hJ₀', hflat⟩ := hJ' τ ⟨hτ0, by linarith [hτ1.1]⟩
  have h₀ : IsTamedFamily w σ J (J' τ) i :=
    { h with isSmoothFamily' := hJ₀, isTamed' := hσ', apply_eq := hJ₀i }
  obtain ⟨Γ, hΓ₀, hΓ₁, hΓδ, hΓC⟩ := exists_hasEnd hJa hσ hJ₀ hτ0 hτ1.1 (fun t₀ ht₀ t ht => by
      rcases ht₀ with rfl | rfl
      · exact hσ₀ (ht.trans_lt (by linarith [hτ1.2.1]))
      · exact hσ₁ (ht.trans_lt (by linarith [hτ1.2.2]))) hδ.le hδ5 (fun t _ x =>
    isWithin_mono (hσ t) (by positivity) (min_le_left _ _) (hη t x)) Λ₀ hΛ₀ Λ₁ hΛ₁
  replace hΓC (t u k p x) (hx : x ∉ C₀ ∪ C₁) : Γ.branch t u k p x = J' τ t x := by
    rw [mem_union, not_or] at hx
    exact hΓC x (fun u k p => hΛC₀ u k p x hx.1) (fun u k p => hΛC₁ u k p x hx.2) t u k p
  -- the first stage
  obtain ⟨N, R, D, hΓD, hs⟩ := h₂ (J' τ) h₀ (fun t₀ ht₀ => hJ₀' t₀ (by
      rcases ht₀ with rfl | rfl <;> simp)) Γ O (C₀ ∪ C₁) hO (hC₀.union hC₁)
    (hCC'.trans subset_union_left) hΓC (4 * δ) (by positivity) hδ2 (fun t _ x =>
      isWithin_mono (hσ t) (by positivity) ((min_le_left _ _).trans (by linarith)) (hη t x)) hΓδ
    (fun t₀ ht₀ => by
      rcases ht₀ with rfl | rfl
      · exact ⟨Λ₀, τ, hτ0, fun t u k p x => isWithin_mono (hσ 0) hδ.le (by linarith)
          (hΛ₀ t u k p x), hreg₀, hΓ₀, fun u k p x hx => hΛC₀ u k p x fun h => hx (.inl h)⟩
      · exact ⟨Λ₁, τ, hτ0, fun t u k p x => isWithin_mono (hσ 1) hδ.le (by linarith)
          (hΛ₁ t u k p x), hreg₁, hΓ₁, fun u k p x hx => hΛC₁ u k p x fun h => hx (.inr h)⟩)
    (max n m₁) fun t ht => eq_empty_of_forall_notMem fun u ⟨⟨k, hk⟩, hn, hcl⟩ =>
      (hm₁ t u (Γ.branch t u k) ⟨ht, Γ.comp_self t u k, fun p => isWithin_mono (hσ t)
        (by positivity) hδ4 (hΓδ t ht u k p _), hk, (le_max_left _ _).trans hn, hcl⟩).not_ge
          ((le_max_right _ _).trans hn)
  -- the path is quiet near the ends
  let A : Set ℝ := Icc 0 τ ∪ Icc (1 - τ) 1
  have hA1 : A ⊆ Icc 0 1 := union_subset (Icc_subset_Icc_right (by linarith [hτ1.1]))
    (Icc_subset_Icc_left (by linarith [hτ1.1]))
  have hquiet : IsQuiet 𝒜 n A K O ε' r Γ := by
    rintro Γ' ⟨c, hc, hm, -⟩ hΓ'O hΓ'ε t ht u hu
    have hside {t₀ : ℝ} {Λ : StaticFamily (σ t₀) (J t₀) (range i)} (hΛ : Λ.IsSmall δ)
        (hΓΛ : HasEnd Γ t₀ Λ τ) {r' : ℝ} (hr' : 2 * r ≤ r') (t : ℝ) (ht : t ∈ A)
        (htt : |t - t₀| ≤ τ) : (∀ u k p, ∀ x ∉ C' ∪ S, Γ'.branch t u k p x = J' τ t x) ∧
          ∀ u, IsNearlyHolomorphic (σ t) (J t) u → (∀ p, u.toFun p ∈ K) → ∀ k, ∃ k',
            IsMeanWithin (σ t) (J t) r' u (Γ'.branch t u k) (Λ.branch () u k') := by
      refine ⟨fun u k p x hx => hΓ'O t u k p x fun h => hx (hOS h), fun u hu huK k => ?_⟩
      obtain ⟨k', hk'⟩ := hΓΛ.exists_isWithin (hJa t₀) (hσ t₀) hδ.le hδ5 hΛ (by positivity) htt
        (hη t) u (c k)
      refine ⟨k', ((hm t ht u hu huK k).symm.two_mul (hσ t) ((IsMeanWithin.of_isWithin fun p =>
        hk' p _).mono (by positivity) ?_)).mono (by positivity) hr'⟩
      linarith [min_le_right δ (r / 2)]
    have hΓ'3 (t) (ht : t ∈ Icc (0 : ℝ) 1) (u k p x) :
        IsWithin (σ t) (J t) ε₃ x (Γ'.branch t u k p x) (J t x) :=
      isWithin_mono (hσ t) hε'.le hε'3 (hΓ'ε t ht u k p x)
    rcases id ht with ht' | ht'
    · refine hn₀ Γ' (fun t ht htt => hside hΛ₀ hΓ₀ hr0 t (.inl ⟨ht.1, ?_⟩) htt) hΓ'3 t (hA1 ht)
        (abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩) u hu
      linarith [(abs_le.1 htt).2]
    · refine hn₁ Γ' (fun t ht htt => hside hΛ₁ hΓ₁ hr1 t (.inr ⟨?_, ht.2⟩) htt) hΓ'3 t (hA1 ht)
        (abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩) u hu
      linarith [(abs_le.1 htt).1]
  -- the last stage
  obtain ⟨Γ', N', R', D', hΓ', hs', c, hc, -, hb⟩ := h₁ O hO A (isClosed_Icc.union isClosed_Icc) hA1
    (by
      rintro _ (rfl | rfl)
      exacts [.inl ⟨le_rfl, hτ0.le⟩, .inr ⟨by linarith, le_rfl⟩]) (J' τ) h₀ (fun t ht htA => hflat t
        ⟨not_lt.1 fun h => htA (.inl ⟨ht.1, h.le⟩), not_lt.1 fun h => htA (.inr ⟨h.le, ht.2⟩)⟩) Γ R
    D (hΓD.mono hσ (by positivity) hδ1) hs r hr hquiet
  have hend' {t₀ : ℝ} (ht₀ : t₀ ∈ ({0, 1} : Set ℝ)) {Λ : StaticFamily (σ t₀) (J t₀) (range i)}
      (hΛ : Λ.IsSmall δ) (hΓΛ : HasEnd Γ t₀ Λ τ) {C : Set X} (hC : IsCompact C) (hCO : C ⊆ O)
      (hΛC : ∀ u k p, ∀ x ∉ C, Λ.branch () u k p x = J t₀ x) :
      Γ'.solutions 𝒜 n t₀ = Λ.solutions 𝒜 n () ∧
        ∀ u w, HasWeight closes Λ () u w → HasWeight closes Γ' t₀ u w := by
    have hJt₀ := hJ₀' t₀ (by rcases ht₀ with rfl | rfl <;> simp)
    obtain ⟨c', hc', hb', -⟩ := hΓΛ.exists_branch_eq (hJa t₀) (hσ t₀) hJt₀ hτ0.le hδ.le hδ5 hΛ
    exact ⟨(Family.solutions_eq hc (hb t₀ ht₀).self_of_nhds 𝒜 n).trans
      (Family.solutions_eq hc' hb' 𝒜 n), fun u w hw => (hΓΛ.exists_isWindowed (hJa t₀) (hσ t₀) hJt₀
        hJ₀ hτ0 hδ.le hδ5 hΛ hO.disjoint hC hCO hΛC hw).1.copies hc (hb t₀ ht₀)⟩
  obtain ⟨hsol₀, hw₀⟩ := hend' (by simp) hΛ₀ hΓ₀ hC₀
    (subset_union_left.trans (hCC'.trans subset_union_left)) hΛC₀
  obtain ⟨hsol₁, hw₁⟩ := hend' (by simp) hΛ₁ hΓ₁ hC₁
    (subset_union_right.trans (hCC'.trans subset_union_left)) hΛC₁
  obtain ⟨C, -, hCO, hC⟩ := hs'.exists_support
  exact ⟨J' τ, Γ', O, N', R', D', h₀, hO.isTamed_branch hσ' (hΓ'.mono hσ (by positivity)
    (min_le_right _ _)).isWithin_branch fun t u k p x hx => hC t u k p x fun h => hx (hCO h),
    hΓ'.mono hσ (by positivity) (min_le_left _ _), hs', hsol₀, hsol₁, hw₀, hw₁⟩

end BareCurves
