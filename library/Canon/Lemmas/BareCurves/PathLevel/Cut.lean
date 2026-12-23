/-
Functions of maps that are one near the solutions of one level of a path.
-/
import Canon.Lemmas.BareCurves.CompactMaps
import Canon.Lemmas.BareCurves.Freezing.Shell
import Canon.Lemmas.BareCurves.NodeSum

/-!
# One level of a path

A path of perturbations is changed near the solutions with Euler characteristic `m` only.  Near the
solutions with larger Euler characteristic and near the ends of the path a continuous function of
maps is zero, near the others it is one.

## Main result

* `BareCurves.exists_forall_cut`: **the function**.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X}

/-- Members of the path `S` that are near `u` in the topology of maps. -/
theorem le_near {L : Set X} {S : ℝ → Set (BareMap L)} {t : ℝ} {u : BareMap L}
    {g : Filter (ℝ × BareMap L)} (hg : g ≤ nearbyAt σ J t u)
    (h : ∀ᶠ x in g, x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ S x.1) : g ≤ near S t u := by
  refine le_inf ?_ (le_principal_iff.2 (h.mono fun x hx => hx.2))
  have h1 : g ≤ around t u ⊓ 𝓟 {x | x.1 ∈ Icc (0 : ℝ) 1} := by
    rw [nearbyAt_eq] at hg
    exact le_inf (hg.trans inf_le_left) (le_principal_iff.2 (h.mono fun x hx => hx.1))
  rw [around, ← iSup_inf_principal] at h1
  refine h1.trans (iSup_mono fun P => ?_)
  rw [← map_inf_principal_preimage]
  refine map_mono (le_of_eq ?_)
  rw [nhdsWithin, ← inf_top_eq (u.exactApproach P), ← prod_inf_prod, inf_top_eq, prod_top,
    comap_principal]
  rfl

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

/-- **One level of a path.**  Let the solutions at the ends lie in the set `Z`, which is open in the
solutions, and near each solution with Euler characteristic greater than `m` outside of `Z` let
there be no others.  Then a continuous function of maps is zero near these and near the ends, and
one near the solutions with Euler characteristic `m` outside of `Z`. -/
theorem exists_forall_cut (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ m, n ≤ m → ∀ Z : Set (ℝ × BareMap (range i)),
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, (t, u) ∈ Z →
          ∀ᶠ q in near (Γ.solutions 𝒜 m) t u, q ∈ Z) →
        (∀ t ∈ ({0, 1} : Set ℝ), ∀ u ∈ Γ.solutions 𝒜 m t, (t, u) ∈ Z) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 (m + 1) t, (t, u) ∈ Z ∨
          ∀ᶠ q in near (Γ.solutions 𝒜 m) t u, m < eulerCharacteristic q.2.carrier) →
        ∃ f : ℝ → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) f ∧
          (∀ t u, f t u ∈ Icc (0 : ℝ) 1) ∧ (∀ t ∉ Icc (0 : ℝ) 1, ∀ u, f t u = 0) ∧
          (∀ t ∈ ({0, 1} : Set ℝ), ∀ᶠ s in 𝓝 t, ∀ u, f s u = 0) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 (m + 1) t,
            ∀ᶠ q in @nhds _ (mapTopology σ J (range i)) (t, u), f q.1 q.2 = 0) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, eulerCharacteristic u.carrier = m →
            (t, u) ∈ Z ∨ ∀ᶠ q in @nhds _ (mapTopology σ J (range i)) (t, u), f q.1 q.2 = 1 := by
  obtain ⟨ε, hε, h⟩ := exists_forall_solutions hw hJ hσ hσ' hi hc hK hε₀ hA
  refine ⟨ε, hε, fun J₀ Γ hΓ m hm Z hZ hends hnear => ?_⟩
  let S (m : ℤ) : Set (ℝ × BareMap (range i)) :=
    {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Γ.solutions 𝒜 m x.1}
  have hS {m : ℤ} (hm : n ≤ m) (g : Ultrafilter (ℝ × BareMap (range i))) (hg : S m ∈ g) :
      ∃ x ∈ S m, ↑g ≤ nearbyAt σ J x.1 x.2 := by
    obtain ⟨t, ht, u, hu, hgu⟩ := (h J₀ Γ hΓ m hm).1 g hg
    exact ⟨(t, u), ⟨ht, hu⟩, hgu⟩
  have hm' : n ≤ m + 1 := hm.trans (lt_add_one m).le
  let B : Set (ℝ × BareMap (range i)) := {x | x ∈ S m \ Z ∧ eulerCharacteristic x.2.carrier = m}
  have hB (g : Ultrafilter (ℝ × BareMap (range i))) (hg : B ∈ g) :
      ∃ x ∈ B, ↑g ≤ nearbyAt σ J x.1 x.2 := by
    obtain ⟨x, hx, hgx⟩ := hS hm g (mem_of_superset hg fun x hx => hx.1.1)
    have hnot {p : ℝ × BareMap (range i) → Prop}
        (hp : ∀ᶠ q in near (Γ.solutions 𝒜 m) x.1 x.2, p q) : ∃ q ∈ B, p q := by
      obtain ⟨q, hq, hq'⟩ := g.nonempty_of_mem (inter_mem (le_near hgx
        (mem_of_superset hg fun x hx => hx.1.1) hp) hg)
      exact ⟨q, hq', hq⟩
    have hxZ : x ∉ Z := fun h1 =>
      let ⟨_, h2, h3⟩ := hnot (hZ x.1 hx.1 x.2 hx.2 h1)
      h2.1.2 h3
    refine ⟨x, ⟨⟨hx, hxZ⟩, by_contra fun hne => ?_⟩, hgx⟩
    obtain ⟨q, h1, h2⟩ := hnot ((hnear x.1 hx.1 x.2 ⟨hx.2.1, (Ne.symm hne).lt_of_le hx.2.2.1,
      hx.2.2.2⟩).resolve_left hxZ)
    exact h2.ne' h1.2
  obtain ⟨q, hq, hq01, hqB, hqS⟩ := exists_isMapContinuous_zero_one hw hJ hσ hσ' hi hc hB (hS hm')
    (fun x hx => hx.elim (fun hx => ((h J₀ Γ hΓ m hm).2 x.1 hx.1.1.1 x.2 hx.1.1.2).1)
      fun hx => ((h J₀ Γ hΓ _ hm').2 x.1 hx.1 x.2 hx.2).1)
    (fun x hx => hx.elim (fun hx => ((h J₀ Γ hΓ m hm).2 x.1 hx.1.1.1 x.2 hx.1.1.2).2.2)
      fun hx => ((h J₀ Γ hΓ _ hm').2 x.1 hx.1 x.2 hx.2).2.2)
    fun t u v hu hv ⟨e, _⟩ => (hv.2.2.1.trans_eq
      ((eulerCharacteristic_eq_of_homeomorph e.toHomeomorph).symm.trans hu.2)).not_gt (lt_add_one m)
  -- a function of the time
  let := mapTopology σ J (range i)
  have hfst : Continuous (Prod.fst : ℝ × BareMap (range i) → ℝ) :=
    (isMapContinuous_iff (f := fun t _ => t)).1 fun _ _ _ => tendsto_fst
  have hT : IsCompact (Prod.fst '' B) := (isCompact_of_forall_ultrafilter hB).image hfst
  obtain ⟨T₁, hT₁, hBT, hT₁'⟩ := exists_compact_between hT (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) (by
    rintro _ ⟨x, ⟨⟨hx, hxZ⟩, -⟩, rfl⟩
    have h1 (h2 : x.1 ∈ ({0, 1} : Set ℝ)) : False := hxZ (hends x.1 h2 x.2 hx.2)
    exact ⟨hx.1.1.lt_of_ne fun h2 => h1 (.inl h2.symm), hx.1.2.lt_of_ne fun h2 => h1 (.inr h2)⟩)
  obtain ⟨T₂, hT₂, hTT, hT₂'⟩ := exists_compact_between hT₁ isOpen_Ioo hT₁'
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hT₁.isClosed (disjoint_compl_left_iff.2 hTT)
  have hτ' {t : ℝ} (ht : t ∉ T₂) : τ t = 0 := hτ0 fun h1 => ht (interior_subset h1)
  refine ⟨fun t u => τ t * q t u, fun t u P => ((τ.continuous.tendsto t).comp tendsto_fst).mul
    (hq t u P), fun t u => ⟨mul_nonneg (hτ t).1 (hq01 t u).1, mul_le_one₀ (hτ t).2 (hq01 t u).1
      (hq01 t u).2⟩, fun t ht u => ?_, fun t ht => ?_, fun t ht u hu => ?_, fun t ht u hu hum => ?_⟩
  · exact mul_eq_zero_of_left (hτ' fun h1 => ht (Ioo_subset_Icc_self (hT₂' h1))) _
  · have h1 : t ∉ T₂ := fun h1 => by
      rcases ht with rfl | rfl
      exacts [(hT₂' h1).1.false, (hT₂' h1).2.false]
    filter_upwards [hT₂.isClosed.isOpen_compl.mem_nhds h1] with s hs u
    exact mul_eq_zero_of_left (hτ' hs) _
  · filter_upwards [hqS (t, u) ⟨ht, hu⟩] with x hx
    rw [hx, mul_zero]
  · refine or_iff_not_imp_left.2 fun htu => ?_
    have h1 : (t, u) ∈ B := ⟨⟨⟨ht, hu⟩, htu⟩, hum⟩
    filter_upwards [hqB (t, u) h1, (hfst.tendsto (t, u)).eventually
      (mem_interior_iff_mem_nhds.1 (hBT ⟨_, h1, rfl⟩))] with x hx hx'
    rw [hx, mul_one]
    exact hτ1 hx'

end BareCurves
