/-
One level of a perturbation without parameters becomes regular.
-/
import Canon.Lemmas.BareCurves.CompactMaps
import Canon.Lemmas.BareCurves.Freezing.Shell
import Canon.Lemmas.BareCurves.PathSums
import Canon.Lemmas.BareCurves.Static.FreezingPath
import Canon.Lemmas.BareCurves.Static.Transverse
import Canon.Lemmas.BareCurves.WallSum

/-!
# One level becomes regular

If the solutions with Euler characteristics greater than `m` of a small perturbation without
parameters are regular, so are all solutions with Euler characteristics at least `m` of a
perturbation near it.

## Main results

* `BareCurves.exists_isListFor_of_isIsomorphic`: isolated solutions are finitely many.
* `BareCurves.exists_forall_isRegularLevel`: one level becomes regular.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Isolated maps** of a compact set are finitely many, up to isomorphism. -/
theorem exists_isListFor_of_isIsomorphic {X : Type} [TopologicalSpace X] {L : Set X}
    {S : Set (BareMap L)} {f : BareMap L → Filter (BareMap L)}
    (hS : ∀ l : Ultrafilter (BareMap L), S ∈ l → ∃ u ∈ S, ↑l ≤ f u)
    (h : ∀ u ∈ S, ∀ᶠ v in f u, v ∈ S → u.IsIsomorphic v) :
    ∃ (m : ℕ) (u : Fin m → BareMap L), IsListFor S u := by
  refine exists_isListFor (by_contra fun hfin => ?_)
  obtain ⟨l, hlS, hl⟩ := exists_ultrafilter_of_infinite hfin
  obtain ⟨u, hu, hlu⟩ := hS l hlS
  obtain ⟨v, hv, hvS, hv'⟩ := l.nonempty_of_mem
    (inter_mem (hlu (h u hu)) (inter_mem hlS (hl (Quotient.mk _ u))))
  exact hv' (Quotient.sound (hv hvS).symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [T2Space X]
  [SecondCountableTopology X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ} {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **One level becomes regular.**  If the solutions of the small perturbation `Λ` with Euler
characteristics greater than `m` are regular, so are all solutions of a perturbation near it. -/
theorem exists_forall_isRegularLevel (hcl : IsSpinTest closes)
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm J i Ω)
    (hK : IsCompact K) (hε₀ : 0 < ε₀) (hA : IsConfined σ J 𝒜 n K a ε₀) {O : Set X}
    (hO : IsOpen O) (hOi : Disjoint O (range i)) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (hOu : ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      IsCurveWithin (fun _ : Unit => σ) (fun _ => J) 𝒜 n univ ε₁ () u J' → ∀ p,
        ∃ q ∈ connectedComponent p, u.toFun q ∈ O) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall δ' → ∀ C ⊆ O, IsClosed C →
      (∀ t u k p, ∀ x ∉ C, Λ.branch t u k p x = J x) → ∀ m ≥ n,
      (∀ u ∈ Λ.solutions 𝒜 (m + 1) (), IsClean E u ∧ IsRegularNear closes Λ u) →
      ∃ Λ' : StaticFamily σ J (range i), Λ'.IsSmall δ ∧
        (∀ t u k p, ∀ x ∉ O, Λ'.branch t u k p x = J x) ∧
        ∀ u ∈ Λ'.solutions 𝒜 m (), IsClean E u ∧ IsRegularNear closes Λ' u := by
  have hJ' (t : ℝ) : IsSmoothFamily (fun _ => J) t :=
    ⟨univ, univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩
  have hσ' := isContinuousFamily_of_isTamed hσ
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_shell hw hJ hσ hi hc hK hε₀ hA
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_forall_solutions hw hJ' (fun _ => hσ) hσ' (fun _ => hi) hc hK hε₀
    fun _ _ => hA
  obtain ⟨ε₄, hε₄, h₄⟩ := exists_forall_pos_of_isWithin hJ hσ hK
  obtain ⟨δ₀, hδ₀, hδ4, hδδ, hδ2, hδ3⟩ : ∃ δ₀ > 0, δ₀ ≤ 1 / 4 ∧ 2 * δ₀ ≤ δ ∧ 2 * δ₀ ≤ ε₂ ∧
      2 * δ₀ ≤ ε₃ := by
    obtain ⟨r, hr, h1, h2, h3, h4⟩ : ∃ r > 0, r ≤ 1 / 4 ∧ r ≤ δ / 2 ∧ r ≤ ε₂ / 2 ∧ r ≤ ε₃ / 2 :=
      ⟨min (min (1 / 4) (δ / 2)) (min (ε₂ / 2) (ε₃ / 2)), by positivity, by simp⟩
    exact ⟨r, hr, h1, by linarith, by linarith, by linarith⟩
  obtain ⟨δ₅, hδ₅, h₅⟩ := exists_forall_isFreezing hcl hw hJ hσ hi hc hΩ hO hK hδ₀
  obtain ⟨δ₆, hδ₆, hδ60, hδ61, hδ64, hδ65⟩ : ∃ δ₆ > 0, δ₆ ≤ δ₀ ∧ δ₆ ≤ ε₁ ∧ δ₆ ≤ ε₄ ∧ δ₆ ≤ δ₅ :=
    ⟨min (min δ₀ ε₁) (min ε₄ δ₅), by positivity, by simp⟩
  obtain ⟨δ', hδ', h₆⟩ := exists_forall_isTransverseLevel (closes := closes) hw hJ hσ hi hc hΩ hK
    hε₀ hA hO hOi hε₁ hOu hδ₆
  refine ⟨δ', hδ', fun Λ hΛ C hCO hC hΛC m hm hreg => ?_⟩
  obtain ⟨Λ₁, ρ, N, R, W, D, hΛ₁, hΛO, hρ, hex, hsol⟩ := h₆ Λ hΛ C hCO hC hΛC m hm hreg
  have hsmall {r : ℝ} (h : δ₆ ≤ r) : Λ₁.IsSmall r := fun t u k p x =>
    isWithin_mono hσ hδ₆.le h (hΛ₁ t u k p x)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨hcpt, hprop⟩ := h₃ (fun _ => J) (constantFamily Λ₁) (fun _ _ => hsmall (by linarith) ())
    m hm
  -- the transverse solutions
  let S : Set (BareMap (range i)) := {u ∈ Λ₁.solutions 𝒜 m () | 0 < ρ () u}
  have hS {u} (hu : u ∈ S) : 2 < ρ () u ∧ IsTransverseAt Λ₁ D O () u univ fun _ => False :=
    (hsol u hu.1).2.resolve_right fun h => h.1.not_gt hu.2
  have hSn {u} (hu : u ∈ S) := hprop 0 h0 u hu.1
  have hF {u} (hu : u ∈ S) (k) (hk : u.IsHolomorphic (Λ₁.branch () u k)) :
      ∃ F s, IsFreezing closes O δ₀ Λ₁ D u k F s :=
    h₅ Λ₁ (hsmall hδ65) D u (hsol u hu.1).1 (hSn hu).1 (hSn hu).2.1 (hOu u _ ⟨trivial,
      Λ₁.comp_self () u k, fun p => hsmall hδ61 () u k p _, hk, hm.le.trans hu.1.2.1, hu.1.2.2⟩)
      (hS hu).2 k hk
  have hpos {u} (hu : u ∈ S) (k p) := h₄ _ ((hSn hu).2.1 p) _ (hsmall hδ64 () u k p _)
  have hiso (u) (hu : u ∈ S) : ∀ᶠ v in nearby σ J u, v ∈ S → u.IsIsomorphic v := by
    have h7 (k) : ∃ F s, u.IsHolomorphic (Λ₁.branch () u k) →
        IsFreezing closes O δ₀ Λ₁ D u k F s := by
      by_cases hk : u.IsHolomorphic (Λ₁.branch () u k)
      · exact (hF hu k hk).imp fun F => Exists.imp fun s h _ => h
      · exact ⟨fun _ _ => J, 1, fun h => absurd h hk⟩
    choose F s hF using h7
    refine mem_iSup.2 fun P => mem_map.2 ?_
    have h8 := eventually_isIsomorphic_of_isFreezing hF (fun k hk P =>
      hex.toIsGivenBy.eventually_not_isHolomorphic hρ hJ hσ hi hu.2 (hpos hu) hk P)
      (B := fun _ v l => Λ₁.branch () v l) (θ := fun _ => 0) (t := 0) continuousAt_const (P := P)
      fun k => ?_
    · filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually h8] with v hv hvS
      exact hv ((hex.eulerCharacteristic_eq () trivial u hu.1 hu.2).trans_le hvS.1.2.1) hvS.1.1
    · by_cases hk : u.IsHolomorphic (Λ₁.branch () u k)
      · filter_upwards [tendsto_snd.eventually ((hF k hk).branch_eq P)] with x hx hχ
        exact ⟨fun _ => hx hχ, fun h => absurd hk h⟩
      · exact .of_forall fun x _ => ⟨fun h => absurd h hk, fun _ _ => rfl⟩
  obtain ⟨r, u, hu⟩ := exists_isListFor_of_isIsomorphic (fun l hl => by
    obtain ⟨t, -, u, hu, hlu⟩ := hcpt (l.map fun v => ((0 : ℝ), v))
      (eventually_map.2 (mem_of_superset hl fun v hv => ⟨h0, hv.1⟩))
    have h7 : ↑l ≤ nearby σ J u := (tendsto_snd_nearbyAt t u).comp hlu
    have h8 : Tendsto (ρ ()) (nearby σ J u) (𝓝 (ρ () u)) := tendsto_iSup.2 fun P =>
      tendsto_map'_iff.2 ((hρ () u P).comp (tendsto_const_nhds.prodMk tendsto_id))
    exact ⟨u, ⟨hu, two_pos.trans_le (ge_of_tendsto (h8.mono_left h7)
      (mem_of_superset hl fun v hv => (hS hv).1.le))⟩, h7⟩) hiso
  have hne (j j') (h : (u j).IsIsomorphic (u j')) : j = j' :=
    (hu.2 (u j) (hu.1 j)).unique ((isomorphism _).refl _) h
  obtain ⟨Γ, hΓ, hΓO, ⟨e, he⟩, hΓu, hΓr⟩ := exists_freezingPath (closes := closes) hw hJ hσ hi hc
    hδ₀.le hδ4 (hsmall hδ60) hΛO hρ hex.toIsGivenBy (fun j => (hsol _ (hu.1 j).1).1)
    (fun j => (hSn (hu.1 j)).1) hne (fun j => (hS (hu.1 j)).1)
    (fun j => hpos (hu.1 j)) fun j => hF (hu.1 j)
  have hsol₀ {v} : v ∈ Γ.solutions 𝒜 m 0 ↔ v ∈ Λ₁.solutions 𝒜 m () := by
    refine and_congr_left fun _ => ⟨fun ⟨k, hk⟩ => ⟨(e k).1, he v k ▸ hk⟩, fun ⟨k, hk⟩ =>
      ⟨e.symm (k, 0), ?_⟩⟩
    rwa [he, e.apply_symm_apply]
  obtain ⟨q, hq, hq01, hqu, hqv⟩ := h₂ m hm Γ (fun t v k p x => isWithin_mono hσ (by positivity) hδ2
    (hΓ t v k p x)) u (fun j => ⟨0, h0, hsol₀.2 (hu.1 j).1⟩) fun j t _ P =>
      (hΓu j t P).mono fun x hx hx' => hx ((hex.eulerCharacteristic_eq () trivial _ (hu.1 j).1
        (hu.1 j).2).trans_le hx'.2.1) hx'.1
  refine ⟨Γ.along hq (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl, fun t v k p x =>
    isWithin_mono hσ (by positivity) hδδ (hΓ _ v k p x), fun t v k p x hx => hΓO _ v k p x hx,
    fun v hv => ?_⟩
  have hv' : v ∈ Γ.solutions 𝒜 m (q () v) := hv
  let := mapTopology (fun _ : Unit => σ) (fun _ => J) (range i)
  by_cases h : ∃ j, v.IsIsomorphic (u j)
  · obtain ⟨j, hj⟩ := h
    obtain ⟨G, hG, hGo, hjG⟩ := eventually_nhds_iff.1 (hqu j)
    obtain ⟨e', -, he'⟩ := id hj
    refine ⟨(hsol _ (hu.1 j).1).1.comp_diffeomorph he', IsRegularNear.of_isIsomorphic
      ((hΓr j).of_branch_eq (Equiv.prodUnique _ (Fin 1)).symm hGo hjG fun x hx k => ?_) hσ ?_ hj⟩
    · exact congrArg (Γ.branch · x.2 k) (hG x hx)
    · exact ((h₃ (fun _ => J) Γ (fun t _ v k p x => isWithin_mono hσ (by positivity) hδ3
        (hΓ t v k p x)) m hm).2 _ (hq01 v) v hv').1
  · have h7 := hqv _ (hq01 v) v hv' fun j hj => h ⟨j, hj.symm⟩
    obtain ⟨G, hG, hGo, hvG⟩ := eventually_nhds_iff.1 h7
    have hv₁ : v ∈ Λ₁.solutions 𝒜 m () := hsol₀.1 (hG _ hvG ▸ hv')
    obtain ⟨h8, h9 | ⟨-, h9⟩⟩ := hsol v hv₁
    · exact absurd (hu.2 v ⟨hv₁, by linarith [h9.1]⟩).exists h
    · exact ⟨h8, h9.of_branch_eq e hGo hvG fun x hx k =>
        (congrArg (Γ.branch · x.2 k) (hG x hx)).trans (he x.2 k)⟩

end BareCurves
