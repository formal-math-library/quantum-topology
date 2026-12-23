/-
Lemmas only: curves for changed labels of a family of perturbations.
-/
import Canon.Lemmas.BareCurves.Exact.CarriedLabels
import Canon.Lemmas.BareCurves.Exact.ConstantLimit
import Canon.Lemmas.BareCurves.Exact.MovedFields
import Canon.Lemmas.BareCurves.Labels.Near

/-!
# Curves for changed labels

Let perturbations be given by labels.  The limits of curves for labels near these that are locally
constant over given windows are curves of this kind, too.

## Main definition

* `BareCurves.IsHeldCurve`: curves for changed labels.

## Main results

* `BareCurves.Labels.exists_tendsto_near`: branches have limits.
* `BareCurves.exists_isHeldCurve`: curves for changed labels have limits.
-/

open AlgebraicTopology Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X} {N : ℕ} {R : Fin N → EndoField E X}

/-- **Branches of maps along an ultrafilter** have a limit. -/
theorem Labels.exists_tendsto_near {T : Type} [TopologicalSpace T]
    {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J : T → EndoField E X} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (D : Labels σ J L N F) {t : T} {u : BareMap L} {P : Finset u.carrier}
    {α : Type*} (l : Ultrafilter α) {q : α → T × Σ v : BareMap L, u.carrier → v.carrier}
    (hq : Tendsto q l (𝓝 t ×ˢ nearly (σ t) (J t) u P)) (k : α → Fin N) :
    ∃ k₀, Tendsto (fun a => (q a, k a)) l (D.near t u k₀ P) := by
  by_contra! h
  simp only [tendsto_def, not_forall, exists_prop] at h
  choose S hS h using h
  obtain ⟨a, ⟨π, hπ⟩, ha⟩ := ((hq.eventually (Labels.eventually_exists_perm
    (R := fun k x => x ∈ S k) hS)).and
      (eventually_all.2 fun k => Ultrafilter.eventually_not.2 (h k))).exists
  exact ha (π.symm (k a)) (by simpa using hπ (π.symm (k a)))

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Coefficients of templates that are zero do not matter. -/
theorem movedField_congr_of_ne {J' : EndoField E X} {c c' : Fin N → ℝ} {x : X}
    (h : ∀ j, R j x ≠ 0 → c j = c' j) : movedField R J' c x = movedField R J' c' x := by
  refine congrArg (conjugateStructure (E := E) _) (Finset.sum_congr rfl fun j _ => ?_)
  by_cases hj : R j x = 0
  · rw [show structureAt (R j) x = 0 from hj, smul_zero, smul_zero]
  · rw [h j hj]

/-- **Curves for changed labels**: the curve `u` is holomorphic for the structure `J'`, moved by the
templates `R` with the coefficients `g`.  These are near the labels `c`, and locally constant where
the functions `α` are negative. -/
structure IsHeldCurve (J' : EndoField E X) (R : Fin N → EndoField E X) (α : Fin N → X → ℝ) (s : ℝ)
    (u : BareMap L) (c g : u.carrier → Fin N → ℝ) : Prop where
  norm_sub_le : ∀ p, ‖g p - c p‖ ≤ s
  eventually_eq : ∀ j p, α j (u.toFun p) < 0 → ∀ᶠ p' in 𝓝 p, g p' j = g p j
  isHolomorphic : u.IsHolomorphic fun p => movedField R J' (g p)

/-- Functions that are locally constant on an open set are, on a part of it, smooth functions. -/
theorem exists_contMDiff_of_eventually_eq {u : BareMap L} {c g : u.carrier → Fin N → ℝ}
    (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin N → ℝ) ∞ c) {α : Fin N → X → ℝ} (hα : ∀ j, Continuous (α j))
    (hg : ∀ j p, α j (u.toFun p) < 0 → ∀ᶠ p' in 𝓝 p, g p' j = g p j) {s : ℝ} (hs : 0 ≤ s)
    (hgs : ∀ j p, α j (u.toFun p) < 0 → |g p j - c p j| ≤ s) {r : ℝ} (hr : r < 0) :
    ∃ g' : u.carrier → Fin N → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin N → ℝ) ∞ g' ∧
      (∀ p, ‖g' p - c p‖ ≤ s) ∧ ∀ j p, α j (u.toFun p) ≤ r → g' p j = g p j := by
  have hα' (j) : Continuous fun p => α j (u.toFun p) := (hα j).comp u.continuous_toFun
  choose f hf0 hf1 hf using fun j => exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 2) (n := ⊤)
    (s := {p : u.carrier | r / 2 ≤ α j (u.toFun p)}) (t := {p | α j (u.toFun p) ≤ r})
    (isClosed_le continuous_const (hα' j)) (isClosed_le (hα' j) continuous_const)
    (disjoint_left.2 fun p (h : r / 2 ≤ _) (h' : _ ≤ r) => by linarith)
  refine ⟨fun p j => c p j + f j p * (g p j - c p j), contMDiff_pi_space.2 fun j p => ?_,
    fun p => (pi_norm_le_iff_of_nonneg hs).2 fun j => ?_, fun j p hp => ?_⟩
  · have hcj := contMDiff_pi_space.1 hc j
    by_cases hp : α j (u.toFun p) < 0
    · refine ContMDiffAt.congr_of_eventuallyEq (f := fun p' => c p' j + f j p' * (g p j - c p' j))
        ?_ ((hg j p hp).mono fun p' h => by beta_reduce; rw [h])
      exact (hcj p).add (((f j).contMDiff p).mul (contMDiffAt_const.sub (hcj p)))
    · refine (hcj p).congr_of_eventuallyEq ?_
      filter_upwards [(hα' j).continuousAt.eventually (lt_mem_nhds
        (show r / 2 < α j (u.toFun p) by linarith))] with p' h
      rw [hf0 j h.le, Pi.zero_apply, zero_mul, add_zero]
  · rw [Pi.sub_apply, add_sub_cancel_left, norm_mul, Real.norm_of_nonneg (hf j p).1]
    by_cases hp : α j (u.toFun p) < 0
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hf j p).2).trans (hgs j p hp)
    · rw [hf0 j (show r / 2 ≤ α j (u.toFun p) by linarith), Pi.zero_apply, zero_mul]
      exact hs
  · beta_reduce
    rw [hf1 j hp, Pi.one_apply, one_mul, add_sub_cancel]

variable [FiniteDimensional ℝ E] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V} {n : ℕ}

/-- Moved structures are uniformly continuous in the coefficients and the time. -/
theorem IsTamedFamily.eventually_forall_isWithin_movedField (h : IsTamedFamily w σ J J₀ i)
    (hR : IsTemplate (range i) R) {S : Set (Fin N → ℝ)} (hS : IsCompact S)
    (hS' : ∀ c ∈ S, ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E)) (t : T)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e in 𝓝 (t, (0 : Fin N → ℝ)), ∀ c ∈ S, ∀ x ∈ K, IsWithin (σ t) (J t) ε x
      (movedField R (J₀ e.1) (c + e.2) x) (movedField R (J₀ t) c x) := by
  refine hS.eventually_forall_of_forall_eventually fun c₀ hc₀ => ?_
  have h1 := (hR.isSmoothFamily_movedField (h.isSmoothFamily' t)
    (hS' c₀ hc₀)).eventually_forall_isWithin (h.isSmoothFamily t).isAlmostComplexStructure
    (h.isTamed t) hK (half_pos hε)
  have h2 : Tendsto (fun z : (T × (Fin N → ℝ)) × (Fin N → ℝ) => (z.1.1, z.2 + z.1.2))
      (𝓝 ((t, 0), c₀)) (𝓝 (t, c₀)) := by
    have h6 : Continuous fun z : (T × (Fin N → ℝ)) × (Fin N → ℝ) => (z.1.1, z.2 + z.1.2) := by
      fun_prop
    simpa using h6.tendsto ((t, 0), c₀)
  have h3 : Tendsto (fun z : (T × (Fin N → ℝ)) × (Fin N → ℝ) => (t, z.2)) (𝓝 ((t, 0), c₀))
      (𝓝 (t, c₀)) := Continuous.tendsto (by fun_prop) _
  filter_upwards [h2.eventually h1, h3.eventually h1] with z hz hz' x hx
  have h4 := isWithin_two_mul (h.isTamed t) (isWithin_symm (hz x hx)) (isWithin_symm (hz' x hx))
  rwa [mul_div_cancel₀ _ two_ne_zero] at h4

omit [ChartedSpace E X] in
/-- Maps near `u` have nearly the same values. -/
theorem eventually_forall_abs_sub_lt {a : X → ℝ} (ha : Continuous a) (u : BareMap L)
    (P : Finset u.carrier) {O : Set u.carrier} (hO : IsOpen O) (hPO : ↑P ⊆ O) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in u.exactApproach P, ∀ p ∉ O, |a (q.1.toFun (q.2 p)) - a (u.toFun p)| < δ := by
  have h1 : ∀ᶠ q in u.exactApproach P,
      BareMap.IsExactOff O {x : u.carrier × X | |a x.2 - a (u.toFun x.1)| < δ} q.2 :=
    mem_iInf_of_mem O (mem_iInf_of_mem ⟨hO, hPO⟩ (mem_iInf_of_mem _ (mem_iInf_of_mem
      ⟨isOpen_lt ((ha.comp continuous_snd).sub
        (ha.comp (u.continuous_toFun.comp continuous_fst))).abs continuous_const, fun p => by
          simpa using hδ⟩ (mem_principal_self _))))
  exact h1.mono fun q hq => hq.2.1

omit [FiniteDimensional ℝ E] [NormedSpace ℝ T] in
/-- **The coefficients have a limit**, too. -/
theorem exists_limit_of_isHeldCurve (D : Labels σ J L n (Fin N → ℝ)) {α : Fin N → X → ℝ}
    (hα : ∀ j, Continuous (α j)) (hα0 : ∀ j, ∀ x ∈ L, 0 ≤ α j x) {s B : ℝ}
    {ι : Type*} (l : Ultrafilter ι) {t : T} {u : BareMap L} {P : Finset u.carrier}
    {q : ι → T × Σ v : BareMap L, u.carrier → v.carrier} {k : ι → Fin n} {k₀ : Fin n}
    (hk : Tendsto (fun b => (q b, k b)) l (D.near t u k₀ P))
    {g : ∀ b, (q b).2.1.carrier → Fin N → ℝ}
    (hgB : ∀ b p, ‖g b p‖ ≤ B) (hgs : ∀ b p, ‖g b p - D.label (q b).1 (q b).2.1 (k b) p‖ ≤ s)
    (hg : ∀ b j p, α j ((q b).2.1.toFun p) < 0 → ∀ᶠ p' in 𝓝 p, g b p' j = g b p j) :
    ∃ g₀ : u.carrier → Fin N → ℝ,
      (∀ j p, α j (u.toFun p) < 0 → |g₀ p j - D.label t u k₀ p j| ≤ s) ∧
      (∀ j p, α j (u.toFun p) < 0 → ∀ᶠ p' in 𝓝 p, g₀ p' j = g₀ p j) ∧
      ∀ r < 0, ∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0, ∀ᶠ b in (l : Filter ι), ∀ j, ∀ p ∉ O,
        α j (u.toFun p) ≤ r → |g b ((q b).2.2 p) j - g₀ p j| ≤ ε := by
  have hb : Tendsto (fun b => (q b).2) l (u.exactApproach P) :=
    ((Labels.tendsto_near k₀).comp hk).mono_right inf_le_left
  choose g₀ hg₀B hg₀ hgg using fun j => exists_limit_of_eventually_eq (r := 0) l hb (hα j)
    (fun p hp => hα0 j _ (u.mapsTo_boundary hp)) (g := fun b p => g b p j) (B := B)
    (fun b p => (norm_le_pi_norm _ j).trans (hgB b p)) (fun b => hg b j)
  have hα' (j) : Continuous fun p => α j (u.toFun p) := (hα j).comp u.continuous_toFun
  have hDk (O : Set u.carrier) (hO : IsOpen O) (hPO : ↑P ⊆ O) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ b in (l : Filter ι), ∀ p ∉ O,
        ‖D.label (q b).1 (q b).2.1 (k b) ((q b).2.2 p) - D.label t u k₀ p‖ ≤ ε := by
    have h1 : {x : (T × Σ v : BareMap L, u.carrier → v.carrier) × Fin n | ∀ p ∉ O,
        ‖D.label x.1.1 x.1.2.1 x.2 (x.1.2.2 p) - D.label t u k₀ p‖ ≤ ε} ∈ D.near t u k₀ P :=
      Labels.mem_near.2 ⟨O, hO, hPO, ε, hε, .of_forall fun q l h => h⟩
    exact hk h1
  have hgs' (j p) (hpP : p ∉ P) (hp : α j (u.toFun p) < 0) :
      |g₀ j p - D.label t u k₀ p j| ≤ s := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hO : IsOpen ({p}ᶜ : Set u.carrier) := isOpen_compl_singleton
    have hPO : ↑P ⊆ ({p}ᶜ : Set u.carrier) := fun p' hp' h => hpP (mem_singleton_iff.1 h ▸ hp')
    obtain ⟨b, h1, h2⟩ := ((hgg j _ hp _ hO hPO (ε / 2) (half_pos hε)).and
      (hDk _ hO hPO (ε / 2) (half_pos hε))).exists
    have h3 := h1 p (by simp) le_rfl
    have h4 := (norm_le_pi_norm _ j).trans (h2 p (by simp))
    have h5 := (norm_le_pi_norm _ j).trans (hgs b ((q b).2.2 p))
    rw [Pi.sub_apply, Real.norm_eq_abs] at h4 h5
    rw [abs_le] at h3 h4 h5 ⊢
    constructor <;> linarith
  refine ⟨fun p j => g₀ j p, fun j p hp => ?_, hg₀, fun r hr O hO hPO ε hε =>
    eventually_all.2 fun j => hgg j r hr O hO hPO ε hε⟩
  have := u.neBot_punctured p
  have h1 : ∀ᶠ p' in 𝓝[≠] p, p' ∉ P := by
    have h2 : ((P : Set u.carrier) \ {p})ᶜ ∈ 𝓝 p :=
      (P.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with p' h3 h4 h5
      using h3 ⟨h5, h4⟩
  refine le_of_tendsto (f := fun p' => |g₀ j p - D.label t u k₀ p' j|) (x := 𝓝[≠] p) ?_ ?_
  · exact ((continuous_const.sub ((continuous_apply j).comp
      (D.contMDiff t u k₀).continuous)).abs.tendsto p).mono_left nhdsWithin_le_nhds
  · filter_upwards [h1, mem_nhdsWithin_of_mem_nhds (hg₀ j p hp), mem_nhdsWithin_of_mem_nhds
      ((hα' j).continuousAt.eventually (gt_mem_nhds hp))] with p' h2 h3 h4
    rw [← h3]
    exact hgs' j p' h2 h4

/-- Structures that are moved by templates with smooth coefficients are smooth. -/
theorem IsTemplate.contMDiff_movedField (hR : IsTemplate L R) {J' : EndoField E X}
    (hJ : IsAlmostComplexStructure J') {u : BareMap L} {g : u.carrier → Fin N → ℝ}
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin N → ℝ) ∞ g)
    (hu : ∀ p x, IsUnit (1 + ∑ j, g p j • structureAt (R j) x : E →L[ℝ] E)) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : u.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (movedField R J' (g q.1) q.2)) := fun q =>
  contMDiffAt_conjugateStructure (A := fun _ => J') (hg q.1) (fun j => hR.isSmoothEndoAt j q.2)
    ((hJ.contMDiff q.2).comp q contMDiffAt_snd) (hu q.1 q.2)

variable {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ}
  {A : Set T} {ε₁ : ℝ}

/-- **Curves for changed labels have limits**, which are curves for changed labels. -/
theorem exists_isHeldCurve (h : IsTamedFamily w σ J J₀ i) (hlim : HasCurveLimits σ J 𝒜 m A ε₁)
    (D : Labels σ J (range i) n (Fin N → ℝ)) (hR : IsTemplate (range i) R) {α : Fin N → X → ℝ}
    (hα : ∀ j, Continuous (α j)) (hα0 : ∀ j, ∀ x ∈ range i, 0 ≤ α j x)
    (hαR : ∀ j x, R j x ≠ 0 → α j x ≤ -1) {r s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hD : ∀ t u k p c, ‖c - D.label t u k p‖ ≤ r → ‖c‖ ≤ r⁻¹ ∧
      ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E))
    {β : Type 1} (l : Ultrafilter β) {τ : β → T} {v : β → BareMap (range i)} {k : β → Fin n}
    {g : ∀ b, (v b).carrier → Fin N → ℝ}
    (hv : ∀ b, IsHeldCurve (J₀ (τ b)) R α s (v b) (D.label (τ b) (v b) (k b)) (g b))
    (hv' : ∀ b, IsCurveWithin σ J 𝒜 m A ε₁ (τ b) (v b)
      fun p => movedField R (J₀ (τ b)) (g b p)) :
    ∃ t ∈ A, ∃ (u : BareMap (range i)) (P : Finset u.carrier)
      (l' : Ultrafilter (Σ b, u.carrier → (v b).carrier)), l'.map Sigma.fst = l ∧
        Tendsto (fun q : Σ b, u.carrier → (v b).carrier =>
          (τ q.1, (⟨v q.1, q.2⟩ : Σ v : BareMap (range i), u.carrier → v.carrier))) l'
            (𝓝 t ×ˢ nearly (σ t) (J t) u P) ∧
        m ≤ eulerCharacteristic u.carrier ∧ (∃ a ∈ 𝒜, HasClass (range i) u.toFun a) ∧
        ∃ k₀ g₀, IsHeldCurve (J₀ t) R α s u (D.label t u k₀) g₀ := by
  obtain ⟨t, ht, u, P, l', rfl, hq, hu, hcl⟩ := hlim.exists_tendsto l τ v _ (.of_forall hv')
  refine ⟨t, ht, u, P, l', rfl, hq, hu, hcl, ?_⟩
  obtain ⟨k₀, hk⟩ := D.exists_tendsto_near l' hq fun q => k q.1
  refine ⟨k₀, ?_⟩
  obtain ⟨g₀, hgs, hg₀, hgg⟩ := exists_limit_of_isHeldCurve D hα hα0 l' hk
    (g := fun q => g q.1) (fun q p => (hD _ _ _ p _ (((hv q.1).norm_sub_le p).trans hsr)).1)
    (fun q => (hv q.1).norm_sub_le) (fun q => (hv q.1).eventually_eq)
  obtain ⟨g₁, hg₁, hg₁s, hg₁g⟩ := exists_contMDiff_of_eventually_eq (D.contMDiff t u k₀) hα hg₀ hs
    hgs (r := -1 / 2) (by norm_num)
  have hα' (j) : Continuous fun p => α j (u.toFun p) := (hα j).comp u.continuous_toFun
  have hu₁ (p x) := (hD t u k₀ p _ ((hg₁s p).trans hsr)).2 x
  have h1 : u.IsHolomorphic fun p => movedField R (J₀ t) (g₁ p) := by
    refine hlim.isHolomorphic l' (fun q => τ q.1) (fun q => v q.1)
      (fun q p => movedField R (J₀ (τ q.1)) (g q.1 p)) (.of_forall fun q => hv' q.1) t ht u P
      (fun q => q.2) hq _ (fun p x => conjugateStructure_mul_self (E := E) (hu₁ p x)
        ((h.isSmoothFamily' t).isAlmostComplexStructure.comp_self x))
      (hR.contMDiff_movedField (h.isSmoothFamily' t).isAlmostComplexStructure hg₁ hu₁)
      fun O hO hPO K hK δ hδ => ?_
    have h2 := h.eventually_forall_isWithin_movedField hR (isCompact_range hg₁.continuous) (by
      rintro _ ⟨p, rfl⟩ x
      exact hu₁ p x) t hK hδ
    rw [nhds_prod_eq] at h2
    obtain ⟨S, hS, S', hS', h2⟩ := eventually_prod_iff.1 h2
    obtain ⟨η, hη, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hS'
    filter_upwards [(tendsto_fst.comp hq).eventually hS, hgg (-1 / 2) (by norm_num) O hO hPO η hη,
      eventually_all.2 fun j => ((tendsto_snd.comp hq).mono_right inf_le_left).eventually
        (eventually_forall_abs_sub_lt (hα j) u P hO hPO (half_pos one_pos))]
      with q h4 h5 h6 p hp x hx
    classical
    let c (j : Fin N) : ℝ := if R j x = 0 then g₁ p j else g q.1 (q.2 p) j
    have h7 : ‖c - g₁ p‖ ≤ η := (pi_norm_le_iff_of_nonneg hη.le).2 fun j => by
      simp only [c, Pi.sub_apply, Real.norm_eq_abs]
      split_ifs with hj
      · rw [sub_self, abs_zero]
        exact hη.le
      · have h8 : -(1 / 2) < α j x - α j (u.toFun p) := (abs_lt.1 (h6 j p hp)).1
        have h9 : α j (u.toFun p) ≤ -1 / 2 := by linarith [hαR j x hj]
        rw [hg₁g j p h9]
        exact h5 j p hp h9
    have h8 := h2 h4 (h3 (x := c - g₁ p) (by simpa using h7)) (g₁ p) (mem_range_self p) x hx
    rw [add_sub_cancel] at h8
    rwa [movedField_congr_of_ne (c := g q.1 (q.2 p)) (c' := c) fun j hj => (if_neg hj).symm]
  classical
  refine ⟨fun p j => if α j (u.toFun p) < 0 then g₀ p j else D.label t u k₀ p j, fun p =>
    (pi_norm_le_iff_of_nonneg hs).2 fun j => ?_, fun j p hp => ?_,
    (isHolomorphic_congr fun p => movedField_congr_of_ne fun j hj => ?_).1 h1⟩
  · beta_reduce
    rw [Pi.sub_apply, Real.norm_eq_abs]
    split_ifs with hp
    · exact hgs j p hp
    · rwa [sub_self, abs_zero]
  · filter_upwards [hg₀ j p hp, (hα' j).continuousAt.eventually (gt_mem_nhds hp)] with p' h1 h2
    rw [if_pos h2, if_pos hp, h1]
  · rw [if_pos (by linarith [hαR j _ hj]), hg₁g j p (by linarith [hαR j _ hj])]

end BareCurves
