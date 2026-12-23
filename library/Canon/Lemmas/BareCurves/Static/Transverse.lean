/-
One level of a perturbation without parameters becomes transverse.
-/
import Canon.Lemmas.BareCurves.Exact.GeneralPosition
import Canon.Lemmas.BareCurves.Exact.Limits
import Canon.Lemmas.BareCurves.Exact.LimitsMono
import Canon.Lemmas.BareCurves.Exact.Stay
import Canon.Lemmas.BareCurves.Exact.TransverseWith
import Canon.Lemmas.BareCurves.Static.Level

/-!
# One level becomes transverse

If the solutions with Euler characteristics greater than `m` of a small perturbation without
parameters are regular, a perturbation near it keeps them, and its solutions with Euler
characteristic `m` are clean and transverse.

## Main result

* `BareCurves.exists_forall_isTransverseLevel`
-/

open AlgebraicTopology Filter Function Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Setting

variable {T : Type} [NormedAddCommGroup T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {L : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {m : ℤ} {A : Set T} {ε ε' : ℝ}

/-- A family is exact on smaller sets of maps, too. -/
theorem Family.IsExact.of_pos {Λ : Family σ J J₀ L} {O : Set X} {ρ ρ' : T → BareMap L → ℝ} {N : ℕ}
    {R : Fin N → EndoField E X} {W : Fin N → Set X} {D : Labels σ J L Λ.number (Fin N → ℝ)}
    (h : Λ.IsExact 𝒜 m A O ρ R W D) (hρ : ∀ t u, 0 < ρ' t u → 0 < ρ t u) :
    Λ.IsExact 𝒜 m A O ρ' R W D where
  isWindowed := h.isWindowed
  exists_isUnit := h.exists_isUnit
  branch_eq t u hu := h.branch_eq t u (hρ t u hu)
  eulerCharacteristic_eq t ht u hu hu' := h.eulerCharacteristic_eq t ht u hu (hρ t u hu')
  exists_isMapOpen t ht u hu hu' := h.exists_isMapOpen t ht u hu (hρ t u hu')

end Setting

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ} {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

omit [T2Space X] [SecondCountableTopology X] [FiniteDimensional ℝ V] in
/-- One almost complex structure as a family without parameters. -/
theorem isTamedFamily_const (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : IsRealVolumeForm J i Ω) :
    IsTamedFamily (T := Unit) w (fun _ => σ) (fun _ => J) (fun _ => J) i :=
  have h (t : Unit) : IsSmoothFamily (fun _ => J) t :=
    ⟨univ, univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩
  ⟨(finrank_zero_of_subsingleton (R := ℝ) (M := Unit)).le.trans zero_le_one, hw, h, fun _ => hσ,
    fun t K _ ε hε => .of_forall fun s x _ v w => by
      rw [sub_self, abs_zero]
      exact mul_nonneg hε.le (add_nonneg (apply_nonneg_of_isTamed σ hσ x v)
        (apply_nonneg_of_isTamed σ hσ x w)), fun _ => hi, hc, fun _ => ⟨Ω, hΩ⟩, h, fun _ => hσ,
    fun _ _ => rfl⟩

/-- **One level becomes transverse.**  If the solutions of the small perturbation `Λ` with Euler
characteristics greater than `m` are regular, a perturbation near it keeps them, and its other
solutions are clean and transverse. -/
theorem exists_forall_isTransverseLevel (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : IsRealVolumeForm J i Ω) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : IsConfined σ J 𝒜 n K a ε₀) {O : Set X} (hO : IsOpen O) (hOi : Disjoint O (range i))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hOu : ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      IsCurveWithin (fun _ : Unit => σ) (fun _ => J) 𝒜 n univ ε₁ () u J' → ∀ p,
        ∃ q ∈ connectedComponent p, u.toFun q ∈ O) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall δ' → ∀ C ⊆ O, IsClosed C →
      (∀ t u k p, ∀ x ∉ C, Λ.branch t u k p x = J x) → ∀ m ≥ n,
      (∀ u ∈ Λ.solutions 𝒜 (m + 1) (), IsClean E u ∧ IsRegularNear closes Λ u) →
      ∃ (Λ' : StaticFamily σ J (range i)) (ρ : Unit → BareMap (range i) → ℝ) (N : ℕ)
        (R : Fin N → EndoField E X) (W : Fin N → Set X)
        (D : Labels (fun _ : Unit => σ) (fun _ => J) (range i) Λ'.number (Fin N → ℝ)),
        Λ'.IsSmall δ ∧
        (∀ t u k p, ∀ x ∉ O, Λ'.branch t u k p x = J x) ∧
        IsMapContinuous (fun _ => σ) (fun _ => J) (range i) ρ ∧ Λ'.IsExact 𝒜 m univ O ρ R W D ∧
        ∀ u ∈ Λ'.solutions 𝒜 m (), IsClean E u ∧
          (2 < ρ () u ∧ IsTransverseAt Λ' D O () u univ (fun _ => False) ∨
            ρ () u < 0 ∧ IsRegularNear closes Λ' u) := by
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_hasCurveLimits_static hw hJ hσ hi hc hK hε₀ hA
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r > 0, r ≤ ε₁ ∧ r ≤ ε₂ := ⟨min ε₁ ε₂, by positivity, by simp⟩
  obtain ⟨δ₁, hδ₁, hδδ, hδr, hδ4⟩ : ∃ δ₁ > 0, 2 * δ₁ ≤ δ ∧ 4 * δ₁ < r ∧ δ₁ ≤ 1 / 4 :=
    ⟨min (min (δ / 2) (r / 5)) (1 / 4), by positivity, by
      linarith [min_le_left (min (δ / 2) (r / 5)) (1 / 4), min_le_left (δ / 2) (r / 5)], by
      linarith [min_le_left (min (δ / 2) (r / 5)) (1 / 4), min_le_right (δ / 2) (r / 5)],
      min_le_right _ _⟩
  obtain ⟨δ', hδ', h₄⟩ := exists_forall_isExactLevel (closes := closes) hw hJ hσ hi hc hK hε₀ hA hδ₁
  refine ⟨δ', hδ', fun Λ hΛ C hCO hC hΛC m hm hreg => ?_⟩
  obtain ⟨Λ₁, ρ, N, R, W, D, hΛ₁, hD, hΛO, hρ, hex, hsol⟩ :=
    h₄ Λ hΛ O C hO hOi hC hCO hΛC m hm hreg
  have hT := isTamedFamily_const hw hJ hσ hi hc hΩ
  have hlim : HasCurveLimits (fun _ : Unit => σ) (fun _ => J) 𝒜 m univ r :=
    (h₂ m hm).mono (fun _ => hσ) hr.le hr2
  obtain ⟨η, hη, h₅⟩ := hlim.exists_forall_mem hT (Λ := Λ₁)
    (𝒢 := fun r => {q | r < ρ q.1 q.2 ∨ ρ q.1 q.2 < 0}) fun t _ u hu P => by
      have h6 := (hρ t u P).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
      rcases hsol u hu with h7 | ⟨h7, -⟩
      · exact ((tendsto_fst.mono_right nhdsWithin_le_nhds).eventually_lt h6 h7).mono
          fun _ hx _ _ => .inl hx
      · exact (h6.eventually_lt_const h7).mono fun _ hx _ _ => .inr hx
  have hgood {u : BareMap (range i)} {J' : u.carrier → EndoField E X} {k : Fin Λ₁.number}
      (hu : IsCurveWithin (fun _ : Unit => σ) (fun _ => J) 𝒜 m univ r () u J')
      (h : ∀ p x, IsWithin σ J η x (J' p x) (Λ₁.branch () u k p x)) :
      3 < 3 / η * ρ () u ∨ ρ () u < 0 := (h₅ () u J' k hu h).imp_left fun h => by
    rwa [div_mul_eq_mul_div, lt_div_iff₀ hη, mul_lt_mul_iff_right₀ three_pos]
  -- the change
  have hpos (c : ℝ) : 0 < 3 / η * c ↔ 0 < c := mul_pos_iff_of_pos_left (by positivity)
  have hex₁ := hex.of_pos (ρ' := fun t u => 3 / η * ρ t u) fun t u h => (hpos _).1 h
  obtain ⟨Λ₂, N', R', W', D', ⟨m', e, he⟩, hex₂, hsol₂⟩ :=
    Family.IsExact.exists_isTransverseWith hT hlim isCompact_univ
    (finrank_zero_of_subsingleton.trans_le zero_le_one) hδ₁.le hδr hδ4
    (fun _ _ => hΛ₁ ()) (fun t u P => (hρ t u P).const_mul _) hO hOi
    (fun _ u J' hu p => hOu u J' { hu.mono (fun _ => hσ) hr.le hr1 with
      le_eulerCharacteristic := hm.le.trans hu.le_eulerCharacteristic } p) hex₁ (fun _ _ => hD)
    (c := 2) one_lt_two (fun _ _ u ⟨⟨k, hk⟩, hχ, hcl⟩ hu => by
      exfalso
      rcases hgood ⟨trivial, Λ₁.comp_self () u k, fun p => isWithin_mono hσ hδ₁.le (by linarith)
        (hΛ₁ () u k p _), hk, hχ, hcl⟩ (fun p x => isWithin_self hσ _ _ _) with h | h
      · linarith [hu.2]
      · linarith [hu.1, (hpos (ρ () u)).1 (by linarith [hu.1])]) (lt_min hη hδ₁)
  have hΛ₂ {δ : ℝ} (hδ : 2 * δ₁ ≤ δ) : Λ₂.IsSmall δ := fun t u k p x =>
    isWithin_mono hσ (by positivity) hδ (isWithin_two_mul hσ (isWithin_mono hσ (by positivity)
      (min_le_right _ _) (isWithin_symm ((he t u k p x).2 trivial).1)) (hΛ₁ t u _ p x))
  refine ⟨Λ₂, fun t u => 3 / η * ρ t u, N', R', W', D', hΛ₂ hδδ, fun t u k p x hx =>
    ((he t u k p x).1 (.inr hx)).trans (hΛO t u _ p x hx), fun t u P => (hρ t u P).const_mul _,
    hex₂, fun u ⟨⟨k, hk⟩, hχ, hcl⟩ => ?_⟩
  rcases hgood ⟨trivial, Λ₂.comp_self () u k, fun p => hΛ₂ (by linarith) () u k p _, hk, hχ, hcl⟩
    (fun p x => isWithin_mono hσ (by positivity) (min_le_left _ _) ((he () u k p x).2 trivial).1)
    with h | h
  · rcases hsol₂ () trivial u ⟨⟨k, hk⟩, hχ, hcl⟩ (by linarith) with ⟨h6, h7⟩ | ⟨h6, -⟩
    · exact ⟨h6, .inl ⟨by linarith,
        (h7 finrank_zero_of_subsingleton (by linarith)).isTransverseAt hT
          (fun t u P => (hρ t u P).const_mul _) hex₂.toIsGivenBy (by linarith)⟩⟩
    · rw [finrank_zero_of_subsingleton] at h6
      exact absurd h6 zero_ne_one
  · have hneg {v : BareMap (range i)} (hv : ρ () v < 0) : 3 / η * ρ () v < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hv
    have hkeep {v : BareMap (range i)} (hv : ρ () v < 0) (k) :
        Λ₂.branch () v k = Λ₁.branch () v (e k).1 :=
      funext₂ fun p x => (he () v k p x).1 (.inl ((hneg hv).le.trans zero_le_one))
    obtain h6 | ⟨-, h6, h7⟩ := hsol u ⟨⟨(e k).1, hkeep h k ▸ hk⟩, hχ, hcl⟩
    · exact absurd h6 h.not_gt
    · let := mapTopology (fun _ : Unit => σ) (fun _ => J) (range i)
      exact ⟨h6, .inr ⟨hneg h, h7.of_branch_eq e
        (isOpen_lt (isMapContinuous_iff.1 hρ) continuous_const) h fun q hq k => hkeep hq k⟩⟩

end BareCurves
