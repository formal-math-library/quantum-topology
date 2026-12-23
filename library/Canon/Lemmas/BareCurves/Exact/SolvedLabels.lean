/-
Near a bare map only the branches near those that it solves have solutions.
-/
import Canon.Lemmas.BareCurves.CurveCount.Near
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.Exact.Simple
import Canon.Lemmas.BareCurves.Labels.Family

/-!
# Solutions near a bare map

The structures `J₀ t` are moved by templates whose coefficients are labels, times a parameter.  If
there are solutions near a bare map for branches near one of its own, then it solves this branch.

## Main results

* `BareCurves.Labels.eventually_isHolomorphic`
* `BareCurves.Family.IsSimple.eventually_isHolomorphic`: the same for simple families.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {N n : ℕ} {R : Fin N → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}

/-- **If there are solutions near `u`** for branches near the branch `k` of `u`, then `u` solves
this branch. -/
theorem Labels.eventually_isHolomorphic (a : Labels σ J (range i) n (Fin N → ℝ)) {t : T}
    (hi : (σ t).IsLagrangianEmbedding (𝓡 3) i) (hJ₀ : IsSmoothFamily J₀ t)
    (hσ : (σ t).IsTamed (J₀ t)) (hR : IsTemplate (range i) R) {u : BareMap (range i)}
    {e : Fin N → ℝ} {k : Fin n} (he : ∀ p y, IsUnit
      (1 + ∑ j, (e * a.label t u k p) j • structureAt (R j) y : E →L[ℝ] E))
    (hp : ∀ p, ∀ v ≠ 0, 0 < (σ t).toFun (u.toFun p)
      ![v, movedField R (J₀ t) (e * a.label t u k p) (u.toFun p) v]) {P : Finset u.carrier}
    (he' : ∀ᶠ x in 𝓝 e ×ˢ a.near t u k P, ∀ p y, IsUnit
      (1 + ∑ j, (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 p) j • structureAt (R j) y : E →L[ℝ] E)) :
    ∀ᶠ x in 𝓝 e ×ˢ a.near t u k P, x.2.1.2.1.IsHolomorphic
      (fun p => movedField R (J₀ x.2.1.1) (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 p)) →
        u.IsHolomorphic fun p => movedField R (J₀ t) (e * a.label t u k p) := by
  by_contra hne
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  obtain ⟨K, hK, huK⟩ := exists_compact_superset (isCompact_range u.continuous_toFun)
  have hJ := hJ₀.isAlmostComplexStructure
  have hJ' : ∀ᶠ s in 𝓝 t, IsAlmostComplexStructure (J₀ s) := by
    obtain ⟨O, hO, hO', -⟩ := hJ₀
    exact mem_of_superset hO hO'
  set ℱ := 𝓝 e ×ˢ a.near t u k P
  have hq : Tendsto (fun x => x.2.1) ℱ (𝓝 t ×ˢ nearly (σ t) (J t) u P) :=
    (tendsto_fst.mono_left inf_le_left).comp tendsto_snd
  have hfst : Tendsto (fun x => x.2.1.1) ℱ (𝓝 t) := tendsto_fst.comp hq
  have hsnd : Tendsto (fun x => x.2.1.2) ℱ (u.exactApproach P) :=
    (tendsto_snd.comp hq).mono_right inf_le_left
  have hKu : ∀ᶠ x in ℱ, ∀ y, x.2.1.2.1.toFun y ∈ K :=
    (hfst.prodMk hsnd).eventually (eventually_forall_approach (R := fun q : T × X => q.2 ∈ K)
      (fun p => continuous_snd.continuousAt
        (mem_interior_iff_mem_nhds.1 (huK (mem_range_self p)))) P)
  have hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin N → ℝ) ∞ fun p => e * a.label t u k p :=
    (ContinuousLinearMap.mul ℝ (Fin N → ℝ) e).contMDiff.comp (a.contMDiff t u k)
  have hJs : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : u.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (movedField R (J₀ t) (e * a.label t u k q.1) q.2)) := fun q =>
    contMDiffAt_conjugateStructure (A := fun _ => J₀ t) (hc q.1) (fun j => hR.isSmoothEndoAt j q.2)
      ((hJ.contMDiff q.2).comp q contMDiffAt_snd) (he q.1 q.2)
  have h1 {O : Set u.carrier} (hO : IsOpen O) (hP : ↑P ⊆ O) {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ x in ℱ, ∀ p ∉ O, ∀ y ∈ K, IsWithin (σ t) (J₀ t) δ y
        (movedField R (J₀ x.2.1.1) (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 (x.2.1.2.2 p)) y)
        (movedField R (J₀ t) (e * a.label t u k p) y) := by
    have h2 := eventually_forall_isWithin_conjugateStructure hJ hσ (A := fun _ => J₀ t)
      (B := fun p y => ∑ j, (e * a.label t u k p) j • R j y) (hO.isClosed_compl.isCompact.prod hK)
      (fun q _ => (hJ.contMDiff q.2).comp q contMDiffAt_snd) (fun q _ =>
        contMDiffAt_sum_smul (hc q.1) fun j => hR.isSmoothEndoAt j q.2) (fun q _ => he q.1 q.2) hδ
    obtain ⟨δ', h2, hδ'⟩ := (h2.and self_mem_nhdsWithin).exists
    obtain ⟨η, hη, h3⟩ := hR.exists_forall_isWithin_sum hJ hσ hδ'
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (a.contMDiff t u k).continuous.continuousOn
    have h4 : ∀ᶠ r in 𝓝 (0 : ℝ), r < 1 ∧ r * (C + 1) + ‖e‖ * r < η := (gt_mem_nhds one_pos).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))
    obtain ⟨r, ⟨hr₁, hr₂⟩, hr⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h5 : ∀ᶠ x in a.near t u k P, ∀ p ∉ O,
        ‖a.label x.1.1 x.1.2.1 x.2 (x.1.2.2 p) - a.label t u k p‖ ≤ r :=
      mem_near.2 ⟨O, hO, hP, r, hr, .of_forall fun q l h => h⟩
    filter_upwards [tendsto_fst.eventually (Metric.closedBall_mem_nhds e hr),
      tendsto_snd.eventually h5, hfst.eventually (hJ₀.eventually_isWithin hσ hK hδ'), he']
      with x h4 h5 h6 h7 p hp y hy
    refine h2 (p, y) ⟨hp, hy⟩ _ _ (h7 _ y) (h6 y hy) (h3 _ _ (le_trans ?_ hr₂.le) y)
    have h8 := h5 p hp
    set b := a.label x.2.1.1 x.2.1.2.1 x.2.2 (x.2.1.2.2 p)
    have h9 : ‖b‖ ≤ C + 1 := by
      linarith [hC p (mem_univ p), norm_sub_norm_le b (a.label t u k p)]
    rw [show x.1 * b - e * a.label t u k p = (x.1 - e) * b + e * (b - a.label t u k p) by ring]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h8 (norm_nonneg e))))
    exact mul_le_mul (by simpa [dist_eq_norm] using h4) h9 (norm_nonneg b) hr.le
  let G := {x : (Fin N → ℝ) × (T × Σ v : BareMap (range i), u.carrier → v.carrier) × Fin n |
    x.2.1.2.1.IsHolomorphic
      (fun p => movedField R (J₀ x.2.1.1) (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 p)) ∧
    IsAlmostComplexStructure (J₀ x.2.1.1) ∧ ∀ p y, IsUnit
      (1 + ∑ j, (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 p) j • structureAt (R j) y : E →L[ℝ] E)}
  have hG : (comap (Subtype.val : G → _) ℱ).NeBot := by
    refine comap_neBot fun s hs => ?_
    by_contra! h2
    refine hne ?_
    filter_upwards [hs, hfst.eventually hJ', he'] with x h3 h4 h5 h6
    exact (h2 ⟨x, h6, h4, h5⟩ h3).elim
  refine hne (.of_forall fun _ _ => isHolomorphic_of_interior hi (fun p y =>
    conjugateStructure_mul_self (E := E) (he p y) (hJ.comp_self y)) hJs (fun p _ => hp p)
    fun p hp => isHolomorphicAt_of_forall_notMem u.continuous_toFun (fun p y =>
      conjugateStructure_mul_self (E := E) (he p y) (hJ.comp_self y)) hJs (P := P)
      (fun q hq hqP => ?_) hp)
  exact isHolomorphicAt_of_tendsto (l := comap (Subtype.val : G → _) ℱ) hJ hσ
    (u := fun x => x.1.2.1.2.1) (J' := fun x p =>
      movedField R (J₀ x.1.2.1.1) (x.1.1 * a.label x.1.2.1.1 x.1.2.1.2.1 x.1.2.2 p))
    (fun x p y => conjugateStructure_mul_self (E := E) (x.2.2.2 p y) (x.2.2.1.comp_self y))
    (fun x => x.2.1) (ψ := fun x => x.1.2.1.2.2) (hsnd.comp tendsto_comap) (fun p y =>
      conjugateStructure_mul_self (E := E) (he p y) (hJ.comp_self y)) hJs
    (fun O hO hP δ hδ => ((tendsto_comap.eventually (h1 hO hP hδ)).and
      (tendsto_comap.eventually hKu)).mono fun x hx p hp => hx.1 p hp _ (hx.2 _)) hq hqP

namespace Family.IsSimple

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V} {O : Set X}
  {W : Fin N → Set X} {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)}
  {m : ℤ} {A : Set T} {ε ε₁ : ℝ} {Λ : Family σ J J₀ (range i)} {ρ : T → BareMap (range i) → ℝ}
  {c : ℝ} {D a : Labels σ J (range i) Λ.number (Fin N → ℝ)} {κ : T → BareMap (range i) → Fin N → ℝ}
  (hs : Λ.IsSimple 𝒜 m A O ρ c R W D a κ)

include hs

omit [FiniteDimensional ℝ E] [NormedSpace ℝ T] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The structures of a simple family exist, also for coefficients near its own. -/
theorem exists_forall_isUnit : ∃ r > 0, ∀ t u k p c, ‖c - κ t u * a.label t u k p‖ ≤ r →
    ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E) :=
  let ⟨r, hr, h⟩ := hs.exists_isUnit
  ⟨r, hr, fun t u k p c hc => (h t u k p c (by rwa [hs.label_eq])).2⟩

variable (h : IsTamedFamily w σ J J₀ i) (hlim : HasCurveLimits σ J 𝒜 m A ε₁) (hε₀ : 0 ≤ ε)
  (hε : ε ≤ ε₁)
  (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x)) {t : T}
  (ht : t ∈ A) {u : BareMap (range i)} (hu : u ∈ Λ.solutions 𝒜 m t) (hρ : 0 < ρ t u)

include h hlim hε₀ hε hΛ ht hu hρ

/-- The structures of a simple family are tamed along its solutions. -/
theorem apply_pos (k : Fin Λ.number) (p q : u.carrier) {v : TangentSpace 𝓘(ℝ, E) (u.toFun q)}
    (hv : v ≠ 0) : 0 < (σ t).toFun (u.toFun q)
      ![v, movedField R (J₀ t) (κ t u * a.label t u k p) (u.toFun q) v] := by
  obtain ⟨⟨l, hl⟩, h1, h2⟩ := hu
  have h3 (k p x) : IsWithin (σ t) (J t) ε₁ x (Λ.branch t u k p x) (J t x) :=
    isWithin_mono (h.isTamed t) hε₀ hε (hΛ t ht u k p x)
  rw [← hs.label_eq, ← hs.branch_eq t u hρ]
  exact hlim.apply_pos (h.isTamed t) ⟨ht, Λ.comp_self t u l, fun p => h3 l p _, hl, h1, h2⟩ q
    (h3 k p _) hv

/-- **No solution near `u`** has a branch near one that `u` does not solve, also for coefficients
near those of `u`. -/
theorem eventually_isHolomorphic (k : Fin Λ.number) (P : Finset u.carrier) :
    ∀ᶠ x in 𝓝 (κ t u) ×ˢ a.near t u k P, x.2.1.2.1.IsHolomorphic
      (fun p => movedField R (J₀ x.2.1.1) (x.1 * a.label x.2.1.1 x.2.1.2.1 x.2.2 p)) →
        u.IsHolomorphic (Λ.branch t u k) := by
  have hb : Λ.branch t u k = fun p => movedField R (J₀ t) (κ t u * a.label t u k p) := by
    ext1 p
    rw [hs.branch_eq t u hρ, hs.label_eq]
  obtain ⟨r, hr, h1⟩ := hs.exists_forall_isUnit
  refine hb ▸ a.eventually_isHolomorphic (h.isLagrangianEmbedding t) (h.isSmoothFamily' t)
    (h.isTamed' t) hs.isWindowed.isTemplate (fun p => h1 t u k p _ (by simpa using hr.le))
    (fun p v hv => hs.apply_pos h hlim hε₀ hε hΛ ht hu hρ k p p hv) ?_
  obtain ⟨C, hC⟩ := hs.exists_bound
  have h2 : Tendsto (fun x => x.1 - κ x.2.1.1 x.2.1.2.1) (𝓝 (κ t u) ×ˢ a.near t u k P)
      (𝓝 (κ t u - κ t u)) := tendsto_fst.sub ((hs.isMapContinuous t u P).comp
        ((tendsto_fst.mono_left inf_le_left).comp tendsto_snd))
  filter_upwards [(h2.norm.mul_const C).eventually_le_const (by simpa : _ < r)] with x hx p
  refine h1 x.2.1.1 _ x.2.2 p _ ?_
  rw [← sub_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hC _ _ _ _) (norm_nonneg _)).trans hx)

end Family.IsSimple

end BareCurves
