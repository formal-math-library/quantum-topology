/-
Transverse solutions with a node are frozen in a path of perturbations.
-/
import Canon.Lemmas.BareCurves.ChartMaps
import Canon.Lemmas.BareCurves.Exact.Limits
import Canon.Lemmas.BareCurves.Exact.LimitsMono
import Canon.Lemmas.BareCurves.Exact.NearLevel
import Canon.Lemmas.BareCurves.Exact.NewLabels
import Canon.Lemmas.BareCurves.Exact.SolvedBranches
import Canon.Lemmas.BareCurves.Freezing.Weights
import Canon.Lemmas.BareCurves.PathLevel.Cutoff
import Canon.Lemmas.BareCurves.PathLevel.FixedIsomorphic
import Canon.Lemmas.BareCurves.PathLevel.Homotopy
import Canon.Lemmas.BareCurves.PathLevel.NodeList

/-!
# Frozen solutions

A path of perturbations is exact, and its solutions are clean or transverse with a node.  Then it
changes near the solutions with a node, so that there its branches are paths of almost complex
structures of the target, for which these solutions are crossings.

## Main result

* `BareCurves.IsTamedFamily.exists_forall_isFrozenCrossing`: the new path.
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A function `b` with `b 0 = a` stays where it is while its value is joined with `a`. -/
private theorem smul_add_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {a : V} {b : ℝ → V}
    (h : b 0 = a) (x : ℝ) :
    (1 - max 0 (min 1 (2 * x))) • a + max 0 (min 1 (2 * x)) • b (max 0 (min 1 (2 * x - 1))) =
      b (max 0 (min 1 (2 * x - 1))) := by
  obtain hx | hx := le_total (2 * x) 1
  · rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 hx)), h, ← add_smul, sub_add_cancel,
      one_smul]
  · rw [min_eq_left hx, max_eq_right zero_le_one, sub_self, zero_smul, zero_add, one_smul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}

omit [FiniteDimensional ℝ E] in
/-- A curve at a crossing is injective off finitely many points. -/
theorem IsCrossingFor.exists_finite {J' : ℝ → EndoField E X} {t : ℝ} {u : BareMap (range i)}
    (h : IsCrossingFor closes J' i t u) :
    ∃ S : Set u.carrier, S.Finite ∧ ∀ p ∉ S, ∀ q, u.toFun q = u.toFun p → q = p := by
  obtain ⟨w, -, ⟨⟨-, p, -, q, -, -, h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩⟩ := h.exists_isMotion
  · refine ⟨{p, q}, toFinite _, fun x hx y hxy => ((h y x).1 hxy).resolve_right fun h => hx ?_⟩
    obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := Sym2.eq_iff.1 h
    exacts [.inr rfl, .inl rfl]
  · exact ⟨∅, finite_empty, fun p _ q hq => h hq⟩

omit [FiniteDimensional ℝ E] in
/-- Branches with the same labels are frozen together. -/
theorem IsNodeFreezing.congr {O : Set X} {ε : ℝ} {n N : ℕ}
    {D : Labels σ J (range i) n (Fin N → ℝ)} {R : Fin N → EndoField E X} {t : ℝ}
    {u : BareMap (range i)} {k k' : Fin n} {ν : ℕ} {T : Fin ν → EndoField E X}
    {κ : ℝ → ℝ → BareMap (range i) → Fin ν → ℝ} {c : ℝ → Fin ν → ℝ}
    (h : IsNodeFreezing closes J₀ O ε D R t u k T κ c) (hk : D.label t u k = D.label t u k') :
    IsNodeFreezing closes J₀ O ε D R t u k' T κ c where
  __ := h
  eventually := by simpa only [Labels.near, hk] using h.eventually

/-- **Near a solution with a node** the solutions are clean, or isomorphic to it, for all labels of
the homotopy. -/
private theorem eventually_isClean_or_isIsomorphic (h : IsTamedFamily w σ J J₀ i) {O : Set X}
    {ε : ℝ} {Γ : Family σ J J₀ (range i)} {ρ : ℝ → BareMap (range i) → ℝ} {N : ℕ}
    {R : Fin N → EndoField E X} {W : Fin N → Set X}
    {D : Labels σ J (range i) Γ.number (Fin N → ℝ)} (hρ : IsMapContinuous σ J (range i) ρ)
    (hΓ : Γ.IsGivenBy O ρ R W D) {t : ℝ} {u : BareMap (range i)} (hu : 0 < ρ t u)
    (hpos : ∀ k p, ∀ v ≠ 0, 0 < (σ t).toFun (u.toFun p) ![v, Γ.branch t u k p (u.toFun p) v])
    {ι : Type} [Fintype ι] {ν : ι → ℕ} {T : ∀ b, Fin (ν b) → EndoField E X}
    {κ : ∀ b, ℝ → ℝ → BareMap (range i) → Fin (ν b) → ℝ} {c : ∀ b, ℝ → Fin (ν b) → ℝ}
    {f : ℝ → BareMap (range i) → Fin Γ.number → ι → ℝ} {N' : ℕ} {R' : Fin N' → EndoField E X}
    {𝒟 : Labels (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i) Γ.number (Fin N' → ℝ)}
    (h𝒟 : ∀ x s v k p y, ∑ j, 𝒟.label (x, s) v k p j • structureAt (R' j) y =
      (1 - max 0 (min 1 (2 * x)) * ∑ b, f s v k b) • ∑ j, D.label s v k p j • structureAt (R j) y +
        ∑ b, (max 0 (min 1 (2 * x)) * f s v k b) •
          ∑ j, κ b (max 0 (min 1 (2 * x - 1))) s v j • structureAt (T b j) y)
    (hf : ∀ k, ¬ u.IsHolomorphic (Γ.branch t u k) → ∀ P, ∀ᶠ y in D.near t u k P, ∀ b,
      f y.1.1 y.1.2.1 y.2 b = 0)
    (hf' : ∀ k, u.IsHolomorphic (Γ.branch t u k) → ∃ b,
      IsNodeFreezing closes J₀ O ε D R t u k (T b) (κ b) (c b) ∧ ∀ P, ∀ᶠ y in D.near t u k P,
        f y.1.1 y.1.2.1 y.2 b = 1 ∧ ∀ b' ≠ b, f y.1.1 y.1.2.1 y.2 b' = 0)
    (x : ℝ) (P : Finset u.carrier) :
    ∀ᶠ q in 𝓝 x ×ˢ (𝓝 t ×ˢ nearly (σ t) (J t) u P),
      eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.2.1.carrier →
      (∃ k, q.2.2.1.IsHolomorphic fun p =>
        movedField R' (J₀ q.2.1) (𝒟.label (q.1, q.2.1) q.2.2.1 k p)) →
      IsClean E q.2.2.1 ∨ q.2.1 = t ∧ u.IsIsomorphic q.2.2.1 := by
  let θ (x : ℝ) := max 0 (min 1 (2 * x - 1))
  have hθ (x) : θ x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hθc : Continuous θ := by fun_prop
  have h1 (k) : ∀ᶠ q in 𝓝 x ×ˢ D.near t u k P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.2.1.carrier →
      q.2.1.2.1.IsHolomorphic (fun p =>
        movedField R' (J₀ q.2.1.1) (𝒟.label (q.1, q.2.1.1) q.2.1.2.1 q.2.2 p)) →
      IsClean E q.2.1.2.1 ∨ q.2.1.1 = t ∧ u.IsIsomorphic q.2.1.2.1 := by
    by_cases hk : u.IsHolomorphic (Γ.branch t u k)
    · obtain ⟨b, hb, hfb⟩ := hf' k hk
      filter_upwards [((hθc.tendsto x).prodMap tendsto_id).eventually
        (hb.eventually (θ x) (hθ x) P), tendsto_snd.eventually (hfb P)] with q h1 h2 hχ hv
      obtain ⟨h3, h4⟩ := h1 (hθ q.1) hχ
      refine h4 ((isHolomorphic_congr fun p => ?_).1 hv)
      refine congrArg (conjugateStructure (E := E) _) ((h𝒟 _ _ _ _ _ _).trans ?_)
      rw [Finset.sum_eq_single b (fun b' _ h => h2.2 b' h) (by simp), Finset.sum_eq_single b
        (fun b' _ h => by rw [h2.2 b' h, mul_zero, zero_smul]) (by simp), h2.1, mul_one]
      exact smul_add_smul_eq (b := fun y => ∑ j, κ b y q.2.1.1 q.2.1.2.1 j •
        structureAt (T b j) (q.2.1.2.1.toFun p)) (h3 p) q.1
    · have h1 : ∀ᶠ y in D.near t u k P, 0 < ρ y.1.1 y.1.2.1 :=
        (tendsto_fst.mono_left inf_le_left).eventually ((hρ t u P).eventually (lt_mem_nhds hu))
      filter_upwards [tendsto_snd.eventually (hf k hk P), tendsto_snd.eventually h1,
        tendsto_snd.eventually (hΓ.eventually_isHolomorphic hρ (h.isLagrangianEmbedding t)
          (h.isSmoothFamily' t) (h.isTamed' t) hu (hpos k) P)] with q h1 h2 h3 hχ hv
      refine absurd (h3 ((isHolomorphic_congr fun p => ?_).1 hv)) hk
      rw [hΓ.branch_eq _ _ h2]
      refine congrArg (conjugateStructure (E := E) _) ((h𝒟 _ _ _ _ _ _).trans ?_)
      simp [h1]
  filter_upwards [D.eventually_forall h1] with q hq hχ ⟨k, hk⟩
  exact hq k hχ hk

variable [FiniteDimensional ℝ V]

/-- **Weights of frozen branches.**  Near a branch of a map `u j` that can be frozen one weight is
one, and it belongs to structures that freeze this branch.  Near the other branches of these maps
all weights are zero. -/
private theorem exists_frozenWeights (h : IsTamedFamily w σ J J i) {O : Set X} {ε : ℝ} {n N : ℕ}
    {D : Labels σ J (range i) n (Fin N → ℝ)} {R : Fin N → EndoField E X} {r : ℕ} {t : Fin r → ℝ}
    {u : Fin r → BareMap (range i)} (ht : ∀ j, t j ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ j, IsNearlyHolomorphic (σ (t j)) (J (t j)) (u j))
    (hu' : ∀ j p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (u j).toFun p))
    (hne : ∀ j j', t j = t j' → (u j).IsIsomorphic (u j') → j = j') {S : Fin r → Fin n → Prop}
    (hS : ∀ j, ∃ k, S j k)
    (hSD : ∀ j k k', D.label (t j) (u j) k = D.label (t j) (u j) k' → S j k → S j k')
    (hF : ∀ j k, S j k → ∃ (ν : ℕ) (T : Fin ν → EndoField E X)
      (κ : ℝ → ℝ → BareMap (range i) → Fin ν → ℝ) (c : ℝ → Fin ν → ℝ),
      IsNodeFreezing closes J₀ O ε D R (t j) (u j) k T κ c) :
    ∃ (ι : Type) (_ : Fintype ι) (ν : ι → ℕ) (T : ∀ b, Fin (ν b) → EndoField E X)
      (κ : ∀ b, ℝ → ℝ → BareMap (range i) → Fin (ν b) → ℝ) (c : ∀ b, ℝ → Fin (ν b) → ℝ)
      (f : ℝ → BareMap (range i) → Fin n → ι → ℝ)
      (G : Fin r → Fin n → ℝ → BareMap (range i) → Fin n → Prop),
      (∀ b, ∃ j k, IsNodeFreezing closes J₀ O ε D R (t j) (u j) k (T b) (κ b) (c b)) ∧
      D.IsContinuous f ∧ (∀ s v l b, 0 ≤ f s v l b) ∧ (∀ s v l, ∑ b, f s v l b ≤ 1) ∧
      (∀ s ∉ Icc (0 : ℝ) 1, ∀ v l b, f s v l b = 0) ∧ (∀ j k, G j k (t j) (u j) k) ∧
      (∀ j k s v l, G j k s v l → ∀ P, ∀ᶠ y in D.near s v l P, G j k y.1.1 y.1.2.1 y.2) ∧
      (∀ j k, ¬ S j k → ∀ s v l, G j k s v l → ∀ b, f s v l b = 0) ∧
      ∀ j k, S j k → ∃ b, IsNodeFreezing closes J₀ O ε D R (t j) (u j) k (T b) (κ b) (c b) ∧
        ∀ s v l, G j k s v l → f s v l b = 1 ∧ ∀ b' ≠ b, f s v l b' = 0 := by
  classical
  obtain ⟨ι, _, x, f, G, hfc, hf, hf1, hft, hG, hG', hGu⟩ := D.exists_weights_path
    h.isSmoothEmbedding h.isSmoothFamily h.isTamed h.isContinuousFamily h.isLagrangianEmbedding
    h.isClosed_range hu hu' (fun j => by
      obtain ⟨k, hk⟩ := hS j
      obtain ⟨_, _, _, _, H⟩ := hF j k hk
      exact H.isCrossingFor.exists_finite) hne (U := fun _ => Icc 0 1)
    fun j => Icc_mem_nhds (ht j).1 (ht j).2
  choose β hβ k' hk' hk using hGu
  choose ν T κ c hN using fun b : {b // S (x b).1 (x b).2} => hF _ _ b.2
  have hN' (b) (y) (hy : x b.1 = y) :
      IsNodeFreezing closes J₀ O ε D R (t y.1) (u y.1) y.2 (T b) (κ b) (c b) := hy ▸ hN b
  have hSβ (j k) : S (x (β j k)).1 (x (β j k)).2 ↔ S j k := by
    rw [hk']
    exact ⟨hSD j _ _ (hk j k), hSD j _ _ (hk j k).symm⟩
  refine ⟨_, inferInstance, ν, T, κ, c, fun s v l b => f s v l b, fun j k s v l => G s v l (β j k),
    fun b => ⟨_, _, hN b⟩, fun s v l P => tendsto_pi_nhds.2 fun b =>
      tendsto_pi_nhds.1 (hfc s v l P) b, fun s v l b => (hf s v l b).1, fun s v l => ?_,
    fun s hs v l b => by_contra fun h => hs (hft s v l b h), hβ, fun j k s v l => hG' s v l _,
    fun j k hjk s v l h b => (hG s v l _ h).2 b fun h => hjk ((hSβ j k).1 (h ▸ b.2)),
    fun j k hjk => ⟨⟨β j k, (hSβ j k).2 hjk⟩, (hN' _ (j, k' j k) (hk' j k)).congr (hk j k),
      fun s v l h => ⟨(hG s v l _ h).1, fun b hb => (hG s v l _ h).2 b fun h =>
        hb (Subtype.ext h)⟩⟩⟩
  have h1 : 0 ≤ ∑ b : {b // ¬ S (x b).1 (x b).2}, f s v l b :=
    Finset.sum_nonneg fun b _ => (hf s v l b).1
  linarith [hf1 s v l, Fintype.sum_subtype_add_sum_subtype (fun b => S (x b).1 (x b).2) (f s v l)]

variable [T2Space X] [SecondCountableTopology X] {K : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}

/-- **Transverse solutions with a node can be frozen**: a path of perturbations changes where `f` is
positive, so that near its solutions with a node the branches are paths of almost complex structures
of the target.  There are finitely many times with such solutions. -/
theorem IsTamedFamily.exists_forall_isFrozenCrossing (h : IsTamedFamily w σ J J i)
    (hcl : IsSpinTest closes) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ O, IsRoom σ J (range i) 𝒜 n O ε₀ → ∀ J₀ : ℝ → EndoField E X,
      IsTamedFamily w σ J J₀ i →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsWithin (σ t) (J t) δ x (J₀ t x) (J t x)) →
      ∀ (Γ : Family σ J J₀ (range i)),
      ∀ m ≥ n, ∀ (ρ : ℝ → BareMap (range i) → ℝ) (N : ℕ) (R : Fin N → EndoField E X)
        (W : Fin N → Set X) (D : Labels σ J (range i) Γ.number (Fin N → ℝ)),
      IsMapContinuous σ J (range i) ρ → Γ.IsExact 𝒜 m (Icc 0 1) O ρ R W D →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) δ x (Γ.branch t u k p x) (J t x) ∧
        IsWithin (σ t) (J t) δ x (∑ j, D.label t u k p j • R j x) 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, 1 ≤ ρ t u → IsClean E u ∨
        (t ∈ Ioo (0 : ℝ) 1 ∧ 1 < ρ t u ∧ IsFlat J₀ i K t) ∧
          (∀ k < 6, defects (E := E) i u.toFun k = ∅) ∧ (nodes i u.toFun).Nonempty ∧
          IsTransverseWith Γ R D O t u {v | (nodes i v.toFun).Nonempty} (IsMovingNode i u.toFun)) →
      ∀ f : ℝ → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) f →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, 1 ≤ ρ t u → ¬ IsClean E u → 0 < f t u) →
      ∃ (Γ' : Family σ J J₀ (range i)) (hN : Γ'.number = Γ.number) (N' : ℕ)
        (R' : Fin N' → EndoField E X) (W' : Fin N' → Set X)
        (D' : Labels σ J (range i) Γ'.number (Fin N' → ℝ)),
        (∀ t u, f t u ≤ 0 → ∀ k, Γ'.branch t u k = Γ.branch t u (Fin.cast hN k)) ∧
        (∀ t u k p, ∀ x ∉ O, Γ'.branch t u k p x = Γ.branch t u (Fin.cast hN k) p x) ∧
        Γ'.IsExact 𝒜 m (Icc 0 1) O ρ R' W' D' ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ'.branch t u k p x) (J t x) ∧
          IsWithin (σ t) (J t) ε x (∑ j, D'.label t u k p j • R' j x) 0) ∧
        {t ∈ Icc (0 : ℝ) 1 | ∃ u ∈ Γ'.solutions 𝒜 m t, 1 ≤ ρ t u ∧ ¬ IsClean E u}.Finite ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ'.solutions 𝒜 m t, 1 ≤ ρ t u → IsClean E u ∨
          t ∈ Ioo (0 : ℝ) 1 ∧ 1 < ρ t u ∧ IsFlat J₀ i K t ∧
            IsFixed closes O Γ' (fun _ _ => True) t u := by
  obtain ⟨ε₁, hε₁, hlim⟩ := exists_forall_hasCurveLimits h.isSmoothEmbedding h.isSmoothFamily
    h.isTamed h.isContinuousFamily h.isLagrangianEmbedding h.isClosed_range hK hε₀ hA
  obtain ⟨r, hr, hr0, hr1⟩ : ∃ r > 0, r ≤ ε₀ ∧ r ≤ ε₁ :=
    ⟨min ε₀ ε₁, lt_min hε₀ hε₁, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨η, hη, hη', hηr, hηε⟩ : ∃ η > 0, η ≤ 1 / 2000 ∧ 20 * η < r ∧ 20 * η ≤ ε :=
    ⟨min (1 / 2000) (min (r / 21) (ε / 20)), by positivity, min_le_left _ _, by
      linarith [(min_le_right (1 / 2000) (min (r / 21) (ε / 20))).trans (min_le_left _ _)], by
      linarith [(min_le_right (1 / 2000) (min (r / 21) (ε / 20))).trans (min_le_right _ _)]⟩
  refine ⟨η / 9, by positivity, fun O hO J₀ h₀ hJ₀ Γ m hm ρ N R W D hρ he hΓ hsol f hf hf0 => ?_⟩
  replace hO := hO.mono h.isTamed hr.le hr0
  replace hlim (m) (hm : n ≤ m) : HasCurveLimits σ J 𝒜 m (Icc 0 1) r :=
    (hlim m hm).mono h.isTamed hr.le hr1
  have hmono {t : ℝ} {x : X} {A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {s : ℝ}
      (hs : η / 9 ≤ s) (hAB : IsWithin (σ t) (J t) (η / 9) x A B) : IsWithin (σ t) (J t) s x A B :=
    isWithin_mono (h.isTamed t) (by positivity) hs hAB
  -- the solutions with a node
  have hF (t) (ht : t ∈ Icc (0 : ℝ) 1) (u) (hu : u ∈ Γ.solutions 𝒜 m t) (hρu : 1 ≤ ρ t u)
      (hcu : ¬ IsClean E u) (k) (hk : u.IsHolomorphic (Γ.branch t u k)) :
      ∃ (ν : ℕ) (T : Fin ν → EndoField E X) (κ : ℝ → ℝ → BareMap (range i) → Fin ν → ℝ)
        (c : ℝ → Fin ν → ℝ), IsNodeFreezing closes J₀ O η D R t u k T κ c := by
    obtain ⟨-, hdef, hnode, hT⟩ := (hsol t ht u hu hρu).resolve_left hcu
    exact h₀.exists_isNodeFreezing hcl (hlim n le_rfl) hO (by positivity) (by linarith) hη' hηr ht
      (hJ₀ t ht) ⟨hu.1, hm.le.trans hu.2.1, hu.2.2⟩ (hΓ t ht u) (hdef 1 (by norm_num)) hnode hT hk
  obtain ⟨d, t, u, hu, hne, hall⟩ := he.exists_nodeList h₀ (hlim m hm) (by positivity)
    (by linarith) (by linarith) hρ hΓ hF
  have hu' (j) := (hsol _ (hu j).1 _ (hu j).2.1 (hu j).2.2.1).resolve_left (hu j).2.2.2
  have hρ0 (j) : 0 < ρ (t j) (u j) := one_pos.trans_le (hu j).2.2.1
  have hcurve (j) : ∃ k, IsCurveWithin σ J 𝒜 m (Icc 0 1) r (t j) (u j)
      (Γ.branch (t j) (u j) k) := by
    obtain ⟨⟨k, hk⟩, hm, hcl⟩ := (hu j).2.1
    exact ⟨k, (hu j).1, Γ.comp_self _ _ k, fun p => hmono (by linarith) (hΓ _ (hu j).1 _ k p _).1,
      hk, hm, hcl⟩
  have hun (j) : IsNearlyHolomorphic (σ (t j)) (J (t j)) (u j) :=
    (hlim m hm).isNearlyHolomorphic _ _ _ (hcurve j).choose_spec
  have himm (j p) : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (u j).toFun p) := by
    obtain ⟨k, hk⟩ := hcurve j
    refine (injective_curveDeriv_or_eq_zero fun b =>
      hk.isHolomorphic.curveDeriv_turn (hk.comp_self p _) b).resolve_right fun hp => ?_
    exact ((hu' j).2.1 1 (by norm_num)).le (⟨p, rfl, hp⟩ : {p} ∈ defects (E := E) i (u j).toFun 1)
  -- weights of the branches, and the homotopy of the labels
  obtain ⟨ι, _, ν, T, κ, c, q, G, hTκ, hqc, hq0, hq1, hqt, hGu, hG, hGq, hGT⟩ :=
    exists_frozenWeights h (fun j => (hu' j).1.1) hun himm hne
    (S := fun j k => (u j).IsHolomorphic (Γ.branch (t j) (u j) k))
    (fun j => (hu j).2.1.1) (fun j k k' hk => by
      rw [show Γ.branch (t j) (u j) k = Γ.branch (t j) (u j) k' from funext fun p => by
        rw [he.branch_eq _ _ (hρ0 j), he.branch_eq _ _ (hρ0 j), hk]]
      exact id) fun j => hF _ (hu j).1 _ (hu j).2.1 (hu j).2.2.1 (hu j).2.2.2
  choose jb kb hTκ using hTκ
  obtain ⟨N', R', W', 𝒟, hR', hsum, hloc, hA, ⟨r', hr', hunit⟩, hsmall⟩ := h₀.exists_homotopy
    he.isWindowed D he.exists_isUnit hη.le (by linarith)
    (fun t ht u k p x => hmono (by linarith) (hΓ t ht u k p x).2) (fun b => (hTκ b).isWindowed)
    (fun b => (hTκ b).isMapContinuous) (fun b => (hTκ b).isWithin) (fun b => (hTκ b).exists_bound)
    hqc hq0 hq1 hqt
  have hJ₀c (s) := (h₀.isSmoothFamily' s).isAlmostComplexStructure
  have hJ' {s} (hs : s ∈ Icc (0 : ℝ) 1) {y}
      {C : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y}
      (hC : IsWithin (σ s) (J s) η y C 0) :
      IsWithin (σ s) (J s) (20 * η) y (conjugateStructure (E := E) (J₀ s y) C) (J s y) :=
    (isWithin_conjugateStructure_conjugateStructure (h.isSmoothFamily s).isAlmostComplexStructure
      (h.isTamed s) ((hJ₀c s).comp_self y) hη.le hη' (hmono (by linarith) (hJ₀ s hs y)) hC hC
        (isWithin_self (h.isTamed s) η y C)).1
  have hr20 {s} {y : X} {A B : TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y}
      (hAB : IsWithin (σ s) (J s) (20 * η) y A B) : IsWithin (σ s) (J s) r y A B :=
    isWithin_mono (h.isTamed s) (by positivity) hηr.le hAB
  -- a cut-off function near the solutions with a node
  let Q (q : ℝ × BareMap (range i)) : Prop := ∀ k j p, q.2.toFun p ∈ W j →
    ∀ᶠ p' in 𝓝 p, D.label q.1 q.2 k p' j = D.label q.1 q.2 k p j
  let good (q : ℝ × BareMap (range i)) : Prop := eulerCharacteristic q.2.carrier = m ∧
    (∀ᶠ q' in nearLevel σ J q.1 q.2, Q q') ∧
      (IsClean E q.2 ∨ ∃ j, q.1 = t j ∧ (u j).IsIsomorphic q.2)
  obtain ⟨g₀, hg₀, hg₀01, hg₀1, hg₀p⟩ := h₀.exists_cutoff (hlim m hm) hR'.isTemplate 𝒟
    (fun x u k p => (hunit x u k p _ (by simpa using hr'.le)).2)
    (fun x hx s hs v k p y => hr20 (hJ' hs (hsmall x s hs v k p y))) hun himm (p := good)
    fun j x₀ hx₀ P => by
      have h2 : ∀ᶠ q in nearLevel σ J (t j) (u j), ∀ᶠ q' in nearLevel σ J q.1 q.2, Q q' := by
        let := levelTopology σ J (range i)
        exact eventually_eventually_nhds.2
          (eventually_nearLevel_iff.2 (he.exists_isMapOpen _ (hu j).1 _ (hu j).2.1 (hρ0 j)))
      obtain ⟨k₀, hk₀⟩ := hcurve j
      have h3 := eventually_isClean_or_isIsomorphic h₀ hρ he.toIsGivenBy (hρ0 j) (fun k p v hv =>
        (hlim m hm).apply_pos (h.isTamed _) hk₀ p
          (hmono (by linarith) (hΓ _ (hu j).1 (u j) k p _).1) hv) hsum
        (fun k hk P => (hG j k _ _ _ (hGu j k) P).mono fun y hy => hGq j k hk _ _ _ hy)
        (fun k hk => (hGT j k hk).imp fun b hb => ⟨hb.1, fun P =>
          (hG j k _ _ _ (hGu j k) P).mono fun y hy => hb.2 _ _ _ hy⟩) x₀ P
      filter_upwards [tendsto_snd.eventually ((hlim m hm).eulerCharacteristic_le _ (hu j).1 _ P),
        tendsto_snd.eventually (eventually_of_nearLevel h2 P), h3]
        with q h1 h2 h3 hx hs hmq hcl ⟨k, hk⟩
      have hle := h1 _ ⟨hs, fun p y => conjugateStructure_mul_self (E := E)
        ((hunit (q.1, q.2.1) q.2.2.1 k p _ (by simpa using hr'.le)).2 y) ((hJ₀c _).comp_self y),
        fun p => hr20 (hJ' hs (hsmall _ _ hs _ k p _)), hk, hmq, hcl⟩
      rw [he.eulerCharacteristic_eq _ (hu j).1 _ (hu j).2.1 (hρ0 j)] at h2 h3 hle
      exact ⟨le_antisymm hle hmq, h2 hmq, (h3 hmq ⟨k, hk⟩).imp_right fun h => ⟨j, h⟩⟩
  obtain ⟨c₀, hc₀, hc₀'⟩ : ∃ c₀ > 0, ∀ j, c₀ < min (ρ (t j) (u j) - 1) (f (t j) (u j)) := by
    have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ j, c < min (ρ (t j) (u j) - 1) (f (t j) (u j)) :=
      eventually_all.2 fun j => nhdsWithin_le_nhds (gt_mem_nhds (lt_min (sub_pos.2 (hu' j).1.2.1)
        (hf0 _ (hu j).1 _ (hu j).2.1 (hu j).2.2.1 (hu j).2.2.2)))
    obtain ⟨c, h1, h2⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨c, h2, h1⟩
  let g (s : ℝ) (v : BareMap (range i)) : ℝ :=
    g₀ s v * max 0 (min 1 (min (ρ s v - 1) (f s v) / c₀))
  have hg : IsMapContinuous σ J (range i) g := fun s v P => (hg₀ s v P).mul (tendsto_const_nhds.max
    (tendsto_const_nhds.min ((((hρ s v P).sub_const 1).min (hf s v P)).div_const c₀)))
  have hg01 (s v) : g s v ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (hg₀01 s v).1 (le_max_left _ _),
    mul_le_one₀ (hg₀01 s v).2 (le_max_left _ _) (by simp)⟩
  have hg0 {s v} (h1 : ρ s v ≤ 1 ∨ f s v ≤ 0) : g s v = 0 := by
    have h2 : min (ρ s v - 1) (f s v) ≤ 0 := by
      obtain h1 | h1 := h1
      exacts [(min_le_left _ _).trans (sub_nonpos.2 h1), (min_le_right _ _).trans h1]
    exact mul_eq_zero_of_right _ (max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg h2 hc₀.le)))
  have hg1 (j) : ∀ᶠ q in @nhds _ (mapTopology σ J (range i)) (t j, u j), g q.1 q.2 = 1 := by
    let := mapTopology σ J (range i)
    have h1 : Continuous fun q : ℝ × BareMap (range i) => min (ρ q.1 q.2 - 1) (f q.1 q.2) :=
      ((isMapContinuous_iff.1 hρ).sub continuous_const).min (isMapContinuous_iff.1 hf)
    filter_upwards [hg₀1 j, h1.continuousAt.eventually (lt_mem_nhds (hc₀' j))] with q h2 h3
    simp only [g]
    rw [h2, one_mul, min_eq_left ((one_le_div hc₀).2 (le_of_lt h3)), max_eq_right zero_le_one]
  -- the new family
  obtain ⟨D', hD'⟩ := 𝒟.exists_section hg
  have hD0 {s v} (h : g s v = 0) (k p) :
      movedField R' (J₀ s) (D'.label s v k p) = movedField R (J₀ s) (D.label s v k p) :=
    funext fun y => congrArg (conjugateStructure (E := E) _) (by rw [hD', h, hsum]; simp)
  have hunit' (s v k p c) (hc : ‖c - D'.label s v k p‖ ≤ r') :
      ‖c‖ ≤ r'⁻¹ ∧ ∀ y, IsUnit (1 + ∑ j, c j • structureAt (R' j) y : E →L[ℝ] E) :=
    hunit (g s v, s) v k p c (by rwa [hD'] at hc)
  have hsmall' (s) (hs : s ∈ Icc (0 : ℝ) 1) (v k p y) :
      IsWithin (σ s) (J s) η y (∑ j, D'.label s v k p j • R' j y) 0 := by
    rw [hD']
    exact hsmall (g s v) s hs v k p y
  let Γ' : Family σ J J₀ (range i) := Γ.withLabels D' hR'.isTemplate h.isTamed
    (fun t => (h.isSmoothFamily t).isAlmostComplexStructure) hJ₀c
    (fun t K hK ε hε => (h₀.isSmoothFamily' t).eventually_forall_isWithin
      (h.isSmoothFamily t).isAlmostComplexStructure (h.isTamed t) hK hε)
    (fun s v k p => (hunit' s v k p _ (by simpa using hr'.le)).2) hρ
    fun s v h0 h1 k p => by rw [hD0 (hg0 (.inl h1.le)), he.branch_eq s v h0]
  have he' : Γ'.IsGivenBy O ρ R' W' D' := ⟨hR', ⟨r', hr', hunit'⟩, fun s v h0 k p => if_pos h0⟩
  have hbr {s v} (h : g s v = 0) : Γ'.branch s v = Γ.branch s v := by
    funext k p
    by_cases h0 : 0 < ρ s v
    · exact (he'.branch_eq s v h0 k p).trans ((hD0 h k p).trans (he.branch_eq s v h0 k p).symm)
    · exact if_neg h0
  have hΓ' (s) (hs : s ∈ Icc (0 : ℝ) 1) (v k p y) :
      IsWithin (σ s) (J s) (20 * η) y (Γ'.branch s v k p y) (J s y) := by
    by_cases h0 : g s v = 0
    · rw [hbr h0]
      exact hmono (by linarith) (hΓ s hs v k p y).1
    · rw [he'.branch_eq s v (one_pos.trans (not_le.1 fun h1 => h0 (hg0 (.inl h1))))]
      exact hJ' hs (hsmall' s hs v k p y)
  have key (s) (hs : s ∈ Icc (0 : ℝ) 1) (v) (hv : v ∈ Γ'.solutions 𝒜 m s) (h0 : 0 < ρ s v) :
      eulerCharacteristic v.carrier = m ∧ (∀ᶠ q in nearLevel σ J s v, Q q) ∧
        (1 ≤ ρ s v → IsClean E v ∨ ∃ j, s = t j ∧ (u j).IsIsomorphic v) := by
    obtain ⟨⟨k, hk⟩, hv⟩ := hv
    by_cases hgv : g s v = 0
    · have hv' : v ∈ Γ.solutions 𝒜 m s := ⟨⟨k, by rwa [hbr hgv] at hk⟩, hv⟩
      exact ⟨he.eulerCharacteristic_eq s hs v hv' h0,
        eventually_nearLevel_iff.2 (he.exists_isMapOpen s hs v hv' h0),
        fun h1 => or_iff_not_imp_left.2 fun h2 => hall s hs v hv' h1 h2⟩
    · obtain ⟨h1, h2, h3⟩ := hg₀p (g s v) (hg01 s v) s hs v hv.1 hv.2 k ((isHolomorphic_congr
        fun p => by rw [he'.branch_eq s v h0, ← hD' s v k p]).1 hk) (left_ne_zero_of_mul hgv)
      exact ⟨h1, h2, fun _ => h3⟩
  have hoff {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
      (hR : IsWindowed (range i) O R W) (s c) {y} (hy : y ∉ O) :
      movedField R (J₀ s) c y = J₀ s y := movedField_eq fun j => .inr (by
    obtain ⟨C, -, hC, hRC⟩ := hR.exists_support j
    exact hRC y fun h => hy (hC h).2)
  -- the solutions with a node are fixed
  choose A hA using hA
  have hfix (j) : IsFixed closes O Γ' (fun _ _ => True) (t j) (u j) := by
    let := mapTopology σ J (range i)
    obtain ⟨k₀, hk₀⟩ := (hu j).2.1.1
    have : Nonempty ι := ⟨(hGT j k₀ hk₀).choose⟩
    choose! β hβ hGβ using hGT j
    have hc (b s) : movedField R' (J₀ s) (A b (c b s)) = movedField (T b) (J₀ s) (c b s) :=
      funext fun y => congrArg (conjugateStructure (E := E) _) (hA b (c b s) y)
    have hS (k : Fin Γ.number) (hk : (u j).IsHolomorphic (Γ'.branch (t j) (u j) k)) :
        (u j).IsHolomorphic (Γ.branch (t j) (u j) k) := by
      by_contra h1
      refine h1 ((isHolomorphic_congr fun p => ?_).1 hk)
      refine (congrFun (he'.branch_eq _ _ (hρ0 j) k p) _).trans (Eq.trans ?_
        (congrFun (he.branch_eq _ _ (hρ0 j) k p) _).symm)
      refine congrArg (conjugateStructure (E := E) _) ?_
      show ∑ l, D'.label (t j) (u j) k p l • _ = _
      rw [hD', hsum]
      simp [hGq j k h1 _ _ _ (hGu j k)]
    have h1 : ∀ᶠ q in 𝓝 (t j, u j), ∃ π : Equiv.Perm (Fin Γ.number), ∀ k, G j k q.1 q.2 (π k) := by
      refine IsOpen.mem_nhds (fun q ⟨π, hπ⟩ P => ?_) ⟨1, hGu j⟩
      filter_upwards [Labels.eventually_exists_perm (D := D)
        (R := fun l x => G j (π.symm l) x.1.1 x.1.2.1 x.2) fun l =>
          hG j _ _ _ _ (by simpa using hπ (π.symm l)) P] with q' ⟨π', hπ'⟩
      exact ⟨π.trans π', fun k => by simpa using hπ' (π k)⟩
    have h2 : ∀ᶠ q in 𝓝 (t j, u j), 0 < ρ q.1 q.2 :=
      (isMapContinuous_iff.1 hρ).continuousAt.eventually (lt_mem_nhds (hρ0 j))
    have h3 : ∀ᶠ q in 𝓝 (t j, u j), ∀ k, (u j).IsHolomorphic (Γ.branch (t j) (u j) k) →
        κ (β k) 1 q.1 q.2 = c (β k) q.1 := eventually_all.2 fun k =>
      eventually_imp_distrib_left.2 fun hk => (hβ k hk).one_eq
    obtain ⟨U, hU, hUo, hjU⟩ := eventually_nhds_iff.1 (((hg1 j).and h2).and (h3.and h1))
    refine ⟨himm j, N', R', fun k s => A (β k) (c (β k) s), ⟨hR'.isTemplate, fun _ => isOpen_univ,
      fun l => ?_⟩, fun k => (A _).contDiff.comp (hTκ _).contDiff, ⟨U, hUo, hjU, fun q hq => ?_⟩,
      fun k hk => ?_⟩
    · obtain ⟨C, hC, hCW, hRC⟩ := hR'.exists_support l
      exact ⟨C, hC, fun x hx => ⟨trivial, (hCW hx).2⟩, hRC⟩
    · obtain ⟨⟨h4, h5⟩, h6, π, hπ⟩ := hU q hq
      refine ⟨π, fun k hk => ⟨trivial, fun p x _ => ?_⟩⟩
      have h7 := hGβ k (hS k hk) _ _ _ (hπ k)
      rw [he'.branch_eq _ _ h5]
      refine Eq.trans ?_ (congrFun (hc (β k) q.1).symm x)
      refine congrArg (conjugateStructure (E := E) _) ?_
      show ∑ l, D'.label q.1 q.2 (π k) p l • _ = _
      rw [hD', hsum, h4, Finset.sum_eq_single (β k) (fun b _ h => h7.2 b h) (by simp),
        Finset.sum_eq_single (β k) (fun b _ h => by rw [h7.2 b h, mul_zero, zero_smul])
          (by simp), h7.1, ← h6 k (hS k hk)]
      norm_num
    · have hcr := (hβ k (hS k hk)).isCrossingFor
      simp only [hc]
      have hJc := hcr.isSmoothFamily.isAlmostComplexStructure
      refine ⟨hJc, ⟨hJc, fun x v hv => ?_⟩, hcr.exists_hasSignFor, .inr hcr.exists_isMotion⟩
      by_cases hx : x ∈ O
      · refine hO.apply_pos _ (hu j).1 x hx _ (hr20 (hJ' (hu j).1 ?_)) v hv
        rw [← (hU _ hjU).2.1 k (hS k hk)]
        exact (hTκ _).isWithin 1 (by simp) _ _ x
      · rw [hoff (hTκ _).isWindowed _ _ hx]
        exact h₀.isTamed' _ x v hv
  refine ⟨Γ', rfl, N', R', W', D', fun s v h1 k => congrFun (hbr (hg0 (.inr h1))) k,
    fun s v k p y hy => ?_, { he' with
      eulerCharacteristic_eq := fun s hs v hv h0 => (key s hs v hv h0).1
      exists_isMapOpen := fun s hs v hv h0 => ?_ }, fun s hs v k p y =>
      ⟨isWithin_mono (h.isTamed s) (by positivity) hηε (hΓ' s hs v k p y),
        isWithin_mono (h.isTamed s) hη.le (by linarith) (hsmall' s hs v k p y)⟩,
    (finite_range t).subset fun s ⟨hs, v, hv, h1, h2⟩ => ?_, fun s hs v hv h1 => ?_⟩
  · by_cases h0 : 0 < ρ s v
    · rw [he'.branch_eq s v h0, he.branch_eq s v h0, hoff hR' _ _ hy, hoff he.isWindowed _ _ hy]
    · exact congrArg (fun A : EndoField E X => A y) (if_neg h0)
  · obtain ⟨G, hG, hvG, hGQ⟩ := eventually_nearLevel_iff.1 (key s hs v hv h0).2.1
    exact ⟨G, hG, hvG, fun q hq k j p hp => (hloc (g q.1 q.2) q.1 q.2 (hGQ q hq) k j p hp).mono
      fun p' h => (congrFun (hD' q.1 q.2 k p') j).trans
        (h.trans (congrFun (hD' q.1 q.2 k p) j).symm)⟩
  · obtain ⟨j, rfl, -⟩ := ((key s hs v hv (one_pos.trans_le h1)).2.2 h1).resolve_left h2
    exact mem_range_self j
  · refine ((key s hs v hv (one_pos.trans_le h1)).2.2 h1).imp_right ?_
    rintro ⟨j, rfl, huv⟩
    obtain ⟨⟨k, hk⟩, hv⟩ := hv
    have hv' : IsNearlyHolomorphic (σ (t j)) (J (t j)) v := (hlim m hm).isNearlyHolomorphic _ _ _
      ⟨hs, Γ'.comp_self _ v k, fun p => hr20 (hΓ' _ hs v k p _), hk, hv.1, hv.2⟩
    refine ⟨(hu' j).1.1, ?_, (hu' j).1.2.2, (hfix j).of_isIsomorphic (h.isTamed _) hv' huv⟩
    let := mapTopology σ J (range i)
    exact mem_of_isIsomorphic (isOpen_Ioi.preimage (isMapContinuous_iff.1 hρ)) (hu' j).1.2.1 huv hv'

end BareCurves
