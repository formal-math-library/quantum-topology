/-
The index of the solutions of a path of perturbations that is given by labels.
-/
import Canon.Lemmas.BareCurves.CurveCount.Continuity
import Canon.Lemmas.BareCurves.CurveCount.Index
import Canon.Lemmas.BareCurves.CurveCount.Parameters
import Canon.Lemmas.BareCurves.CurveCount.Values
import Canon.Lemmas.BareCurves.CurveManifold.Existence
import Canon.Lemmas.BareCurves.CurveManifold.RegularNumber
import Canon.Lemmas.BareCurves.EnoughTemplates
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.NearbyClass
import Canon.Lemmas.BareCurves.PathLevel.MixedChange

/-!
# The index of solutions

The branches of a perturbation are moved by templates; the coefficients are labels that depend on
the map.  So the solutions are the curves of a manifold at which the coefficients agree with a
label.  The number of these zeros, with their signs, is an index: it is defined for each compact set
of clean solutions, and does not change with the time.

## Main result

* `BareCurves.exists_forall_exists_isIndexOn`: **the index** on compact sets of clean solutions.
-/

open AlgebraicTopology Filter Function Manifold Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- The curves of nearby points of the manifold are nearby maps. -/
theorem IsCurveManifold.eventually_of_approach {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J' : P → EndoField E X} {O : Set P} {𝓜 : Type} [TopologicalSpace 𝓜]
    {κ : 𝓜 → OpenPartialHomeomorph 𝓜 P} {c : 𝓜 → P} {v : 𝓜 → BareMap (range i)}
    (h : IsCurveManifold i closes J' O κ c v) {t : ℝ} {x : 𝓜}
    {p : (ℝ × P) × BareMap (range i) → Prop}
    (hp : ∀ A, ∀ᶠ q in 𝓝 (t, c x) ×ˢ (v x).exactApproach A, p (q.1, q.2.1)) :
    ∀ᶠ q in 𝓝 (t, x), p ((q.1, c q.2), v q.2) := by
  obtain ⟨A, hA⟩ := h.exists_tendsto x
  have h1 : Tendsto (fun q : ℝ × 𝓜 => ((q.1, c q.2), v q.2)) (𝓝 (t, x))
      (𝓝 (t, c x) ×ˢ ((v x).exactApproach A).map Sigma.fst) :=
    Tendsto.prodMk (continuousAt_fst.prodMk_nhds (ContinuousAt.comp (x := (t, x))
      (h.isOrientedAtlas.continuousAt (h.smoothAt x)) continuousAt_snd))
      (hA.comp continuousAt_snd)
  refine h1.eventually (p := p) ?_
  rw [prod_map_right]
  exact eventually_map.2 (hp A)

variable [FiniteDimensional ℝ E] [T2Space X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V} {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ}

/-- **The index of the solutions that are given by labels.** -/
theorem exists_forall_exists_isIndexOn (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hcl : IsSpinTest closes) (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) {Ω : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : ∀ t, IsRealVolumeForm (J t) i (Ω t)) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t, IsSmoothFamily J₀ t) → (∀ t, (σ t).IsTamed (J₀ t)) → (∀ t m, J₀ t (i m) = J t (i m)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p, (σ t).IsTamed (Γ.branch t u k p)) →
      ∀ {O : Set X} {ρ : ℝ → BareMap (range i) → ℝ}, IsMapContinuous σ J (range i) ρ →
      ∀ {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
        {D : Labels σ J (range i) Γ.number (Fin N → ℝ)}, Γ.IsGivenBy O ρ R W D →
        (∀ t u, 0 < ρ t u → ∀ k p q, D.label t u k p = D.label t u k q) →
      ∀ Q : Set (ℝ × BareMap (range i)), IsCompactIn (Γ.solutions 𝒜 n) Q →
        (∀ q ∈ Q, q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Γ.solutions 𝒜 n q.1 ∧ IsClean E q.2 ∧
          Nonempty q.2.carrier ∧ 0 < ρ q.1 q.2) →
        ∃ I, IsIndexOn (Γ.solutions 𝒜 n) Q (HasWeight closes Γ) I := by
  let := hw.isEmbedding.comapMetricSpace
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_near_le (L := range i) hJ hσ hσ' hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_eventually_isNearlyHolomorphic (L := range i) hJ hσ hσ' hK
  obtain ⟨ε, hε, hε0, hε1, hε2⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ :=
    ⟨min ε₀ (min ε₁ ε₂), by positivity, by simp⟩
  refine ⟨ε, hε, fun J₀ Γ hJ₀ hσ₀ hJJ hΓ hΓσ O ρ hρ N R W D hR hD Q hQ hQ' => ?_⟩
  set S := Γ.solutions 𝒜 n with hS
  have hsmall {r : ℝ} (h : ε ≤ r) (t) (ht : t ∈ Icc (0 : ℝ) 1) (u k p x) :
      IsWithin (σ t) (J t) r x (Γ.branch t u k p x) (J t x) :=
    isWithin_mono (hσ t) hε.le h (hΓ t ht u k p x)
  have hle (t) (ht : t ∈ Icc (0 : ℝ) 1) (u) : near S t u ≤ nearbyAt σ J t u :=
    h₁ J₀ Γ (hsmall hε1) t ht u
  have hRt := hR.isWindowed.isTemplate
  -- the branches are given by the values of the labels
  have hb {t u} (hu : 0 < ρ t u) (k p) :
      Γ.branch t u k p = movedField R (J₀ t) (D.value t u k) := by
    rw [hR.branch_eq t u hu, Labels.value_eq hD hu]
  have hsol {t u} (hu : 0 < ρ t u) (k) : u.IsHolomorphic (Γ.branch t u k) ↔
      u.IsHolomorphic fun _ => movedField R (J₀ t) (D.value t u k) :=
    isHolomorphic_congr fun p => by rw [hb hu]
  have hunit {t u} (hu : 0 < ρ t u) (hne : Nonempty u.carrier) (k y) :
      IsUnit (1 + ∑ j, D.value t u k j • structureAt (R j) y : E →L[ℝ] E) := by
    obtain ⟨r, hr, h⟩ := hR.exists_isUnit
    obtain ⟨p⟩ := hne
    rw [Labels.value_eq hD hu k p]
    exact (h t u k p _ (by simpa using hr.le)).2 y
  have htame {t u} (ht : t ∈ Icc (0 : ℝ) 1) (hu : 0 < ρ t u) (hne : Nonempty u.carrier) (k) :
      (σ t).IsTamed (movedField R (J₀ t) (D.value t u k)) := by
    obtain ⟨p⟩ := hne
    rw [← hb hu k p]
    exact hΓσ t ht u k p
  -- enough templates
  have hQ₁ : ∀ l : Ultrafilter (ℝ × BareMap (range i)), Q ∈ l →
      ∃ q ∈ Q, ↑l ≤ nearbyAt σ J q.1 q.2 := fun l hl =>
    let ⟨q, hq, h⟩ := hQ l hl
    ⟨q, hq, h.trans (hle _ (hQ' q hq).1 _)⟩
  obtain ⟨N', R', hR', hR'Q⟩ := exists_isTemplate_forall_isOntoFor hw
    (fun t => (hJ t).isAlmostComplexStructure) hσ hi hc hJ₀ hRt
    (Q := {x | (x.1.1, x.2) ∈ Q ∧ (∃ k, x.1.2 = D.value x.1.1 x.2 k) ∧
      x.2.IsHolomorphic fun _ => movedField R (J₀ x.1.1) x.1.2}) (fun l hl => by
      obtain ⟨⟨t, u⟩, hq, k, hlq⟩ := Labels.exists_le_iSup hρ hD hQ₁
        (fun q hq => (hQ' q hq).2.2.2) (mem_of_superset hl fun x hx => ⟨hx.1, hx.2.1⟩)
      obtain ⟨ht, hu, hcu, hne, hρu⟩ := hQ' _ hq
      have h3 : {x : (ℝ × (Fin N → ℝ)) × BareMap (range i) |
          x.2.IsHolomorphic (fun _ => movedField R (J₀ x.1.1) x.1.2) →
            u.IsHolomorphic fun _ => movedField R (J₀ t) (D.value t u k)} ∈
          ⨆ P : Finset u.carrier, (𝓝 (t, D.value t u k) ×ˢ nearly (σ t) (J t) u P).map
            fun x => (x.1, x.2.1) := mem_iSup.2 fun P => mem_map.2
        ((eventually_isHolomorphic_of_approach (hi t)
          (J' := fun e : ℝ × (Fin N → ℝ) => movedField R (J₀ e.1) e.2)
          (hRt.isSmoothFamily_movedField (hJ₀ t) (hunit hρu hne k))
          (htame ht hρu hne k) P).filter_mono (Filter.prod_mono le_rfl inf_le_left))
      obtain ⟨x, hx, hx'⟩ := l.nonempty_of_mem (inter_mem (hlq h3) hl)
      exact ⟨((t, D.value t u k), u), ⟨hq, ⟨k, rfl⟩, hx hx'.2.2⟩, hlq⟩)
    (by
      rintro ⟨⟨t, e⟩, u⟩ ⟨hq, ⟨k, hk⟩, hu⟩
      obtain rfl : e = D.value t u k := hk
      obtain ⟨ht, -, hcu, hne, hρu⟩ := hQ' _ hq
      exact ⟨hunit hρu hne k, htame ht hρu hne k, hcu, hu⟩)
  let φ : (Fin N → ℝ) →L[ℝ] (Fin (N + N') → ℝ) :=
    .pi fun l => Fin.addCases (fun j => .proj j) (fun _ => 0) l
  have hφ (c : Fin N → ℝ) : φ c = Fin.append c 0 := funext fun l => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l <;> simp [φ]
  let J' (e : ℝ × (Fin (N + N') → ℝ)) : EndoField E X := movedField (Fin.append R R') (J₀ e.1) e.2
  have hR₁ : IsTemplate (range i) (Fin.append R R') := hRt.append hR'
  have hJφ (t) (c : Fin N → ℝ) : J' (t, φ c) = movedField R (J₀ t) c := by
    show movedField _ _ (φ c) = _
    rw [hφ, movedField_append_zero]
  let O' : Set (ℝ × (Fin (N + N') → ℝ)) :=
    interior {e | IsSmoothFamily J' e ∧ (σ e.1).IsTamed (J' e)}
  have hO' {t u} (ht : t ∈ Icc (0 : ℝ) 1) (hu : 0 < ρ t u) (hne : Nonempty u.carrier) (k) :
      (t, φ (D.value t u k)) ∈ O' := by
    have h3 : IsSmoothFamily J' (t, φ (D.value t u k)) :=
      hR₁.isSmoothFamily_movedField (hJ₀ t) fun y => by
        have h4 := hunit hu hne k y
        rw [hφ]
        simpa [Fin.sum_univ_add] using h4
    have h4 : ∀ᶠ e in 𝓝 (t, φ (D.value t u k)), IsSmoothFamily J' e := by
      obtain ⟨U, hU, h4, h5⟩ := h3
      exact (eventually_mem_nhds_iff.2 hU).mono fun e he => ⟨U, he, h4, h5⟩
    refine mem_interior_iff_mem_nhds.2 (h4.and (hR₁.eventually_isTamed_fst hσ'
      (hJ t).isAlmostComplexStructure (hJ₀ t) hσ₀ h3.isAlmostComplexStructure ?_))
    have h5 := htame ht hu hne k
    rwa [← hJφ] at h5
  have hJL (e : ℝ × (Fin (N + N') → ℝ)) (m) : J' e (i m) = J e.1 (i m) := by
    obtain ⟨C, -, hCL, hC⟩ := hR₁.exists_support
    rw [← hJJ]
    exact movedField_eq fun j => .inr (hC j _ fun h => hCL.le_bot ⟨h, mem_range_self m⟩)
  -- the manifold of free curves
  obtain ⟨𝓜, _, _, κ, c, v, hM⟩ := exists_isCurveManifold (closes := closes) (J' := J') (O := O') hw
    hcl hc isOpen_interior (fun e he => (interior_subset he).1)
    (fun e he => ⟨σ e.1, hi e.1, (interior_subset he).2⟩)
    (fun e he => (hΩ e.1).exists_of_isTamed (hJ _).isAlmostComplexStructure
      (interior_subset he).1.isAlmostComplexStructure (hσ _) (interior_subset he).2 (hJL e))
  have hfree {t u} (hq : (t, u) ∈ Q) {k}
      (hk : u.IsHolomorphic fun _ => J' (t, φ (D.value t u k))) :
      IsFreeCurve i J' (t, φ (D.value t u k)) u := by
    obtain ⟨ht, -, hcu, hne, hρu⟩ := hQ' _ hq
    refine ⟨hne, hcu, hk, ?_⟩
    have h3 := hR'Q ((t, D.value t u k), u) ⟨hq, ⟨k, rfl⟩, by rwa [← hJφ]⟩
    rwa [← hφ] at h3
  have hiso {e} (he : IsAlmostComplexStructure (J' e)) {u u' : BareMap (range i)}
      (h : u'.IsIsomorphic u) (hu : u.IsHolomorphic fun _ => J' e) :
      u'.IsHolomorphic fun _ => J' e := by
    obtain ⟨f, hf, hfu⟩ := h
    exact hu.comp hf hfu fun _ => he.comp_self
  have hO'' {e} (he : e ∈ O') : IsSmoothFamily J' e ∧ (σ e.1).IsTamed (J' e) :=
    interior_subset (s := {e | IsSmoothFamily J' e ∧ (σ e.1).IsTamed (J' e)}) he
  have huK {t u} (hq : (t, u) ∈ Q) (p) : u.toFun p ∈ K := by
    obtain ⟨ht, ⟨⟨l, hl⟩, hu⟩, -⟩ := hQ' _ hq
    exact (hA t ht u _ (fun p => hsmall hε0 t ht u l p _) hl hu.1 hu.2).1 p
  have hQn {t u} (hq : (t, u) ∈ Q) {u'} (h : u.IsIsomorphic u') :
      IsNearlyHolomorphic (σ t) (J t) u' := by
    obtain ⟨ht, ⟨⟨k, hk⟩, hu⟩, hcu, hne, hρu⟩ := hQ' _ hq
    have h3 := hO'' (hO' ht hρu hne k)
    rw [hsol hρu, ← hJφ] at hk
    have h4 := hiso h3.1.isAlmostComplexStructure h.symm hk
    obtain ⟨f, hf, hfu⟩ := h
    have h5 : pure ((t, (t, φ (D.value t u k))),
        (⟨u', f⟩ : Σ v : BareMap (range i), u.carrier → v.carrier)) ≤
          𝓝 (t, (t, φ (D.value t u k))) ×ˢ u.exactApproach ∅ := by
      rw [← prod_pure_pure]
      exact Filter.prod_mono (pure_le_nhds _) (BareMap.pure_le_exactApproach hf hfu ∅)
    exact h5 (h₂ t ht J' _ h3.1 u (huK hq) (fun p => by
      rw [hJφ, ← hb hρu k p]
      exact hsmall hε2 t ht _ _ _ _) ∅) h4
  let G : Set (ℝ × 𝓜) := {q | 0 < ρ q.1 (v q.2) ∧ IsNearlyHolomorphic (σ q.1) (J q.1) (v q.2) ∧
    n ≤ eulerCharacteristic (v q.2).carrier ∧ ∃ A ∈ 𝒜, HasClass (range i) (v q.2).toFun A}
  have hGx {t u} (hq : (t, u) ∈ Q) {x} (hx : (v x).IsIsomorphic u) {k}
      (hcx : c x = (t, φ (D.value t u k))) : (t, x) ∈ interior G := by
    obtain ⟨ht, hu, hcu, hne, hρu⟩ := hQ' _ hq
    have hfx := (hM.isFreeCurve x).2
    have hsm : IsSmoothFamily J' (c x) := (interior_subset (hM.isFreeCurve x).1).1
    have htx : (σ t).IsTamed (J' (c x)) := by
      rw [hcx, hJφ]
      exact htame ht hρu hne k
    have hxK (p) : (v x).toFun p ∈ K := by
      obtain ⟨f, -, hf⟩ := hx
      rw [← hf]
      exact huK hq _
    have h3 := h₂ t ht J' (c x) hsm (v x) hxK fun p => by
      obtain ⟨p₀⟩ := hne
      rw [hcx, hJφ, ← hb hρu k p₀]
      exact hsmall hε2 t ht _ _ _ _
    have h4 : ∀ᶠ y in 𝓝 (t, x), IsNearlyHolomorphic (σ y.1) (J y.1) (v y.2) :=
      (hM.eventually_of_approach (p := fun q => q.2.IsHolomorphic (fun _ => J' q.1.2) →
        IsNearlyHolomorphic (σ q.1.1) (J q.1.1) q.2) h3).mono fun y hy =>
          hy (hM.isFreeCurve y.2).2.isHolomorphic
    have h5 : ∀ᶠ y in 𝓝 x, IsNearlyHolomorphic (σ t) (J t) (v y) :=
      (Continuous.prodMk_right t).continuousAt.eventually h4
    have h6 : ∀ᶠ y in 𝓝 (t, x), 0 < ρ y.1 (v y.2) := hM.eventually_of_nearly hx h5
      (p := fun q => 0 < ρ q.1 q.2) fun A => (hρ t u A).eventually (lt_mem_nhds hρu)
    have h7 : ∀ᶠ y in 𝓝 (t, x), ∃ A ∈ 𝒜, HasClass (range i) (v y.2).toFun A :=
      hM.eventually_of_nearly hx h5 (p := fun q => ∃ A ∈ 𝒜, HasClass (range i) q.2.toFun A)
        fun A => (tendsto_snd.eventually (eventually_hasClass ⟨(hi t).1.isEmbedding, hc⟩ u A)).mono
          fun q hq => hu.2.2.imp fun B hB => ⟨hB.1, (hq B).2 hB.2⟩
    have h8 : ∀ᶠ y in 𝓝 (t, x), n ≤ eulerCharacteristic (v y.2).carrier := by
      have h9 := hM.eventually_of_approach (t := t) (x := x)
        (p := fun q => q.2.IsHolomorphic (fun _ => J' q.1.2) →
          Nonempty ((v x).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier)) fun A =>
            ((continuous_snd.tendsto (t, c x)).prodMap tendsto_id).eventually
              (eventually_nonempty_diffeomorph (hi t) hsm htx A hc hfx.isHolomorphic hfx.isClean)
      filter_upwards [h9] with y hy
      obtain ⟨e⟩ := hy (hM.isFreeCurve y.2).2.isHolomorphic
      obtain ⟨f, -⟩ := hx
      rw [← eulerCharacteristic_eq_of_homeomorph e.toHomeomorph,
        eulerCharacteristic_eq_of_homeomorph f.toHomeomorph]
      exact hu.2.1
    exact mem_interior_iff_mem_nhds.2 (h6.and (h4.and (h8.and h7)))
  have hzero {q : ℝ × 𝓜} (hq : q ∈ manyZeros (labelDifference (D.map φ) c v) (interior G)) :
      ∃ k, c q.2 = (q.1, φ (D.value q.1 (v q.2) k)) := hq.2.2.imp fun k hk => by
    rw [← Labels.value_map]
    exact sub_eq_zero.1 hk
  have hzS {q : ℝ × 𝓜} (hq : q ∈ manyZeros (labelDifference (D.map φ) c v) (interior G)) :
      v q.2 ∈ S q.1 := by
    obtain ⟨k, hk⟩ := hzero hq
    obtain ⟨h1, -, h3, h4⟩ := interior_subset hq.1
    refine ⟨⟨k, ?_⟩, h3, h4⟩
    rw [hsol h1, ← hJφ, ← hk]
    exact (hM.isFreeCurve q.2).2.isHolomorphic
  -- the points over a solution
  have hzc {s w} (hw : 0 < ρ s w) (hne : Nonempty w.carrier) {x}
      (hx : x ∈ zerosOver (labelDifference (D.map φ) c v) (interior G) v (s, w)) :
      ∃ l, c x = (s, φ (D.value s w l)) := by
    obtain ⟨k, hk⟩ := hzero hx.1
    obtain ⟨l, hl⟩ := Labels.exists_value_eq hρ hD hw hx.2.symm (interior_subset hx.1.1).2.1 k
    exact ⟨l, by rw [hk, hl]⟩
  have hover {t u} (hq : (t, u) ∈ Q) {x} : x ∈ zerosOver (labelDifference (D.map φ) c v)
      (interior G) v (t, u) ↔ (v x).IsIsomorphic u ∧ ∃ k, c x = (t, φ (D.value t u k)) := by
    obtain ⟨ht, hu, hcu, hne, hρu⟩ := hQ' _ hq
    refine ⟨fun hx => ⟨hx.2, hzc hρu hne hx⟩, fun ⟨hx, k, hk⟩ => ?_⟩
    have h1 := hGx hq hx hk
    obtain ⟨π, hπ⟩ := Labels.exists_perm_value_eq hρ hD hρu hx.symm (interior_subset h1).2.1
    refine ⟨⟨h1, ht, π k, sub_eq_zero.2 ?_⟩, hx⟩
    rw [Labels.value_map, hπ]
    exact hk
  refine exists_isIndexOn (F := labelDifference (D.map φ) c v) (Ω := interior G) (v := v)
    hM.isOrientedAtlas isOpen_interior (fun q hq => ?_) hQ (fun q hq => ⟨hzS hq, ?_⟩)
      (fun q hq => ⟨?_, fun U hU => ?_⟩) fun q hq w hw U hU => ?_
  · have h1 : ∀ᶠ y in 𝓝 q, y ∈ G := mem_interior_iff_mem_nhds.1 hq
    refine hM.isManyContinuousAt_labelDifference hρ
      (fun t u hu k p q => congrArg φ (hD t u hu k p q)) (interior_subset hq).1 ?_
    exact ((Continuous.prodMk_right q.1).tendsto q.2).eventually (h1.mono fun y hy => hy.2.1)
  · refine tendsto_inf.2 ⟨?_, tendsto_principal.2
      (eventually_mem_nhdsWithin.mono fun q hq => hzS hq)⟩
    obtain ⟨A, hA'⟩ := hM.exists_tendsto q.2
    refine Tendsto.mono_right ?_ (le_iSup (fun P : Finset (v q.2).carrier =>
      (𝓝[Icc 0 1] q.1 ×ˢ (v q.2).exactApproach P).map
        fun q : ℝ × Σ v : BareMap (range i), _ → v.carrier => (q.1, q.2.1)) A)
    show Tendsto _ _ (map (Prod.map id Sigma.fst) _)
    rw [← prod_map_right]
    exact Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨continuousAt_fst.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun q hq => hq.2.1⟩)
      ((hA'.comp continuousAt_snd).mono_left nhdsWithin_le_nhds)
  · refine Set.Finite.of_injOn (f := c) (fun x hx => ?_) (fun x hx x' hx' h => ?_)
      (finite_range fun l => (q.1, φ (D.value q.1 q.2 l)))
    · exact (((hover hq).1 hx).2).imp fun l hl => hl.symm
    · exact hM.eq_of_isIsomorphic _ _ h (hx.2.trans hx'.2.symm)
  · obtain ⟨ht, hu, hcu, hne, hρu⟩ := hQ' _ hq
    have key (l) (A) : ∀ᶠ y in 𝓝 (q.1, φ (D.value q.1 q.2 l)) ×ˢ q.2.exactApproach A,
        y.2.1.IsHolomorphic (fun _ => J' y.1) →
          ∃ x ∈ U, c x = y.1 ∧ y.2.1.IsIsomorphic (v x) := by
      have h1 := hO' ht hρu hne l
      by_cases hl : q.2.IsHolomorphic fun _ => J' (q.1, φ (D.value q.1 q.2 l))
      · obtain ⟨x, hcx, hx⟩ := hM.exists_eq _ h1 _ (hfree hq hl)
        have h2 := hM.eventually_exists_eq x U
          (mem_nhdsSet_iff_forall.1 hU x ((hover hq).2 ⟨hx.symm, l, hcx⟩))
        obtain ⟨f, hf, hfu⟩ := hx
        rw [← hcx]
        exact (tendsto_id.prodMap (BareMap.tendsto_exactApproach hf hfu A)).eventually (h2 _)
      · exact (eventually_isHolomorphic_of_approach (hi _) (hO'' h1).1 (hO'' h1).2 A).mono
          fun y hy h => absurd (hy h) hl
    have h1 : {y : ℝ × BareMap (range i) | 0 < ρ y.1 y.2 ∧ ∀ k,
        y.2.IsHolomorphic (fun _ => J' (y.1, φ (D.value y.1 y.2 k))) →
          ∃ x ∈ U, c x = (y.1, φ (D.value y.1 y.2 k)) ∧ y.2.IsIsomorphic (v x)} ∈
        nearbyAt σ J q.1 q.2 := mem_iSup.2 fun P => mem_map.2
      (((hρ q.1 q.2 P).eventually (lt_mem_nhds hρu)).and (Labels.eventually_forall_value hρ hD hρu
        (p := fun x => x.2.IsHolomorphic (fun _ => J' (x.1.1, φ x.1.2)) →
          ∃ x' ∈ U, c x' = (x.1.1, φ x.1.2) ∧ x.2.IsIsomorphic (v x')) fun k => by
        have h2 : Continuous fun e : ℝ × (Fin N → ℝ) => (e.1, φ e.2) := by fun_prop
        exact ((h2.tendsto (q.1, D.value q.1 q.2 k)).prodMap (tendsto_id'.2 inf_le_left)).eventually
          (key k P)))
    filter_upwards [hle _ ht _ h1] with y ⟨hy, hy'⟩ x hx
    have hne' : Nonempty y.2.carrier := by
      obtain ⟨f, -⟩ := hx.2
      exact ⟨f (hM.isFreeCurve x).2.nonempty.some⟩
    obtain ⟨l, hl⟩ := hzc hy hne' hx
    have h2 := hM.isFreeCurve x
    rw [hl] at h2
    obtain ⟨x', hx'U, hcx', hx'⟩ := hy' l
      (hiso (hO'' h2.1).1.isAlmostComplexStructure hx.2.symm h2.2.isHolomorphic)
    rwa [← hM.eq_of_isIsomorphic x' x (by rw [hcx', hl]) (hx'.symm.trans hx.2.symm)]
  · obtain ⟨t, u⟩ := q
    obtain ⟨ht, hu, hcu, hne, hρu⟩ := hQ' _ hq
    obtain ⟨J'', s, ⟨-, O₁, huO₁, hO₁, hOJ⟩, hs, rfl⟩ := hw.exists_eq
    have := ChartedSpace.locallyConnectedSpace E X
    let β (k) : ℝ × (Fin (N + N') → ℝ) := (t, φ (D.value t u k))
    let b (x) (k) : ℝ × (Fin (N + N') → ℝ) := (t, φ (D.value t (v x) k))
    let Z : Set X := ⋃ p, connectedComponent (u.toFun p)
    have hZo : IsOpen Z := (isClopen_iUnion_connectedComponent u.toFun).isOpen
    have huZ (p) : u.toFun p ∈ Z := mem_iUnion.2 ⟨p, mem_connectedComponent⟩
    -- the branches that `u` solves are frozen
    have hβJ (k) (hk : u.IsHolomorphic fun _ => J' (β k)) : ∀ x ∈ Z, J' (β k) x = J'' k t x :=
      fun x hx => by
        obtain ⟨p, hp⟩ := mem_iUnion.1 hx
        show J' (t, φ (D.value t u k)) x = _
        rw [hJφ, ← hb hρu k p]
        refine (hs k ((hsol hρu k).2 ?_)).1 p x hp
        rwa [← hJφ]
    have hbπ {x} (hx : (v x).IsIsomorphic u) : ∃ π : Equiv.Perm (Fin Γ.number), ∀ k,
        b x (π k) = β k := by
      obtain ⟨π, hπ⟩ := Labels.exists_perm_value_eq hρ hD hρu hx.symm (hQn hq hx.symm)
      exact ⟨π, fun k => by simp only [b, β, hπ]⟩
    have hnear {x} (hx : (v x).IsIsomorphic u) (hcx : c x ∈ range β) :
        ∀ᶠ y in 𝓝 x, (t, y) ∈ interior G := by
      obtain ⟨k, hk⟩ := hcx
      exact (Continuous.prodMk_right t).continuousAt.eventually
        (isOpen_interior.mem_nhds (hGx hq hx hk.symm))
    have hbc {x} (hx : (v x).IsIsomorphic u) (hcx : c x ∈ range β) :
        ∀ᶠ y in 𝓝 x, IsManyContinuousAt b y := by
      filter_upwards [(hnear hx hcx).eventually_nhds] with y hy
      have h1 := hM.isManyContinuousAt_value (q := (t, y)) (D := D.map φ) hρ
        (fun t u hu k p q => congrArg φ (hD t u hu k p q)) (interior_subset hy.self_of_nhds).1
        (hy.mono fun y hy => (interior_subset hy).2.1)
      have h2 : IsManyContinuousAt (fun y k => φ (D.value t (v y) k)) y := fun ε hε => by
        have h2 := (Continuous.prodMk_right t).continuousAt.eventually (h1 ε hε)
        simpa only [Labels.value_map] using h2
      exact h2.comp (G := fun q => (t, q.1)) fun k => by fun_prop
    have hfr {x} (hx : (v x).IsIsomorphic u) (hcx : c x ∈ range β) : ∀ᶠ q in 𝓝 (c x, x),
        (∃ k, b q.2 k = q.1) → ∀ s ∈ Icc (0 : ℝ) 1, c q.2 = q.1 + s • (c x - q.1) →
          (v q.2).IsHolomorphic fun _ => J' (c x) := by
      have hxt : (c x).1 = t := by
        obtain ⟨k, hk⟩ := hcx
        rw [← hk]
      have hxJ : IsAlmostComplexStructure (J' (c x)) :=
        (hO'' (hM.isFreeCurve x).1).1.isAlmostComplexStructure
      let p (e : ℝ × (Fin (N + N') → ℝ)) : Prop := e.1 = t ∧ ∀ z ∈ Z,
        moveEquation (structureAt (J₀ t) z) (structureAt (J' (c x)) z)
          (fun j => structureAt (Fin.append R R' j) z) e.2 =
            structureAt (J' (c x)) z - structureAt (J₀ t) z
      have hp {e} (he : ¬ p e) : ∀ᶠ w in 𝓝 e, ¬ p w := by
        obtain he | he := not_and_or.1 he
        · exact (continuousAt_fst.eventually_ne he).mono fun w hw h => hw h.1
        · push Not at he
          obtain ⟨z, hz, he⟩ := he
          exact (((LinearMap.continuous_of_finiteDimensional _).comp
            continuous_snd).continuousAt.eventually_ne he).mono fun w hw h => hw (h.2 z hz)
      have hpJ {e} (he : IsAlmostComplexStructure (J' e)) (het : e.1 = t) :
          p e ↔ ∀ z ∈ Z, J' e z = J' (c x) z := by
        obtain ⟨_, e⟩ := e
        obtain rfl := het
        exact (and_iff_right rfl).trans (forall₂_congr fun z _ =>
          (conjugateStructure_sum_eq_iff (isUnit_of_movedField he z)).symm)
      have hpx : p (c x) := (hpJ hxJ hxt).2 fun _ _ => rfl
      -- nearby maps go to the same components
      have hZ : ∀ᶠ y in 𝓝 x, ⋃ p, connectedComponent ((v y).toFun p) = Z := by
        have h1 := hM.eventually_of_nearly (t := t) hx ((hnear hx hcx).mono fun y hy =>
          (interior_subset hy).2.1)
            (p := fun q => ⋃ p, connectedComponent (q.2.toFun p) = Z) fun A =>
              tendsto_snd.eventually (mem_inf_of_left (eventually_iUnion_connectedComponent_eq u A))
        exact (Continuous.prodMk_right t).continuousAt.eventually h1
      have hyO : ∀ᶠ y in 𝓝 x, (t, v y) ∈ O₁ :=
        (Continuous.prodMk_right t).continuousAt.eventually (hM.eventually_of_nearly (t := t) hx
          ((hnear hx hcx).mono fun y hy => (interior_subset hy).2.1) (p := fun q => q ∈ O₁)
            (hO₁ _ huO₁))
      have hbJ {y} (hy : (t, y) ∈ interior G) (k) : IsAlmostComplexStructure (J' (b y k)) :=
        let h := hO'' (hO' ht (interior_subset hy).1 (hM.isFreeCurve y).2.nonempty k)
        h.1.isAlmostComplexStructure
      have hux : u.IsHolomorphic fun _ => J' (c x) :=
        hiso hxJ hx.symm (hM.isFreeCurve x).2.isHolomorphic
      have h1 : ∀ᶠ y in 𝓝 x, ∃ π : Equiv.Perm (Fin Γ.number), ∀ k, p (b x k) → p (b y (π k)) := by
        filter_upwards [hnear hx hcx, hZ, hyO] with y hy hyZ hyO
        obtain ⟨π, hπ⟩ := hOJ _ hyO
        obtain ⟨π₀, hπ₀⟩ := hbπ hx
        refine ⟨π₀.symm.trans π, fun k hk => ?_⟩
        obtain ⟨l, rfl⟩ := π₀.surjective k
        rw [hπ₀] at hk
        rw [Equiv.trans_apply, π₀.symm_apply_apply]
        have h2 := (hpJ (hO'' (hO' ht hρu hne l)).1.isAlmostComplexStructure rfl).1 hk
        have h3 : u.IsHolomorphic fun _ => J' (β l) :=
          (isHolomorphic_congr fun p => h2 _ (huZ p)).2 hux
        refine (hpJ (hbJ hy _) rfl).2 fun z hz => ?_
        obtain ⟨p', hp'⟩ := mem_iUnion.1 (hyZ.symm ▸ hz)
        rw [← h2 z hz, hβJ l h3 z hz]
        show J' (t, φ _) z = _
        rw [hJφ, ← hb (interior_subset hy).1 _ p']
        exact hπ l ((hsol hρu l).2 (by rwa [← hJφ])) p' z hp'
      filter_upwards [(hbc hx hcx).self_of_nhds.eventually_forall (fun _ => hp) h1 hpx,
        continuousAt_snd.eventually hZ] with q h2 hqZ ⟨k, hk⟩ r hr hq
      obtain ⟨h3, h4⟩ := h2 k hk
      have h5 : p (c q.2) := by
        rw [hq]
        refine ⟨by simp [h3, hxt], fun z hz => ?_⟩
        rw [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, map_add, map_smul, map_sub, h4 z hz,
          hpx.2 z hz, sub_self, smul_zero, add_zero]
      refine (isHolomorphic_congr fun p' => ?_).1 (hM.isFreeCurve q.2).2.isHolomorphic
      exact (hpJ (hO'' (hM.isFreeCurve q.2).1).1.isAlmostComplexStructure h5.1).1 h5 _
        (hqZ ▸ mem_iUnion.2 ⟨p', mem_connectedComponent⟩)
    have hset : {x | (v x).IsIsomorphic u ∧ ∃ k, c x = b x k} =
        zerosOver (labelDifference (D.map φ) c v) (interior G) v (t, u) := by
      ext x
      rw [hover hq]
      refine and_congr_right fun hx => ?_
      obtain ⟨π, hπ⟩ := hbπ hx
      refine ⟨fun ⟨k, hk⟩ => ⟨π.symm k, hk.trans ?_⟩, fun ⟨k, hk⟩ => ⟨π k, hk.trans (hπ k).symm⟩⟩
      show _ = β (π.symm k)
      rw [← hπ, π.apply_symm_apply]
    have hβ (k) (hk : u.IsHolomorphic fun _ => J' (β k)) :
        β k ∈ O' ∧ IsFreeCurve i J' (β k) u ∧ HasSignFor (J' (β k)) i closes u.toFun (s k) :=
      ⟨hO' ht hρu hne k, hfree hq hk, (hs k ((hsol hρu k).2 (by rwa [← hJφ]))).2.congr
        (mem_of_superset (hZo.mem_nhdsSet.2 (range_subset_iff.2 huZ)) (hβJ k hk))⟩
    obtain ⟨V, hVU, hVo, hzV, hV⟩ := hM.exists_hasManyNumber_sub hβ
      (fun e he => (hO'' he).1.isAlmostComplexStructure) (fun x hx => hbπ hx)
      (fun x hx => hbc hx) (fun x hx => hfr hx) (hset ▸ hU)
    have h1 : labelDifference (D.map φ) c v t = fun x k => c x - b x k := by
      funext x k
      rw [labelDifference, Labels.value_map]
    refine ⟨V, hVU, hVo, hset ▸ hzV, _, h1 ▸ hV, ?_⟩
    simp only [hsol hρu, β, hJφ]

end BareCurves
