/-
Orbits of families of complete smooth vector fields.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Logic.Relation

/-!
# Orbits of families of complete vector fields

Let `S` be a set of smooth vector fields on a finite-dimensional real normed space and `O` a set in
which the solutions of each field of `S` through each point of `O` exist for all times and which
they join.  An immersed piece of `O` is an immersion of an open set of `ℝ ^ k` with values in `O`.

* `FlowOrbit.exists_maximal`: there is a largest `k`, pieces of that dimension pass through
  every point of `O`, and the fields of `S` are tangent to them.
* `FlowOrbit.IsTangent.lieBracket`: the fields tangent to all pieces of one dimension are closed
  under the Lie bracket.
* `FlowOrbit.eventually_mem`: a solution of a tangent field that meets such a piece stays in
  `O` for a short time.

This is the part of the orbit theorem of Sussmann that needs no manifold structure on the orbit.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace FlowOrbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Φ` immerses the open set `V` of `ℝ ^ k` into the set `O`. -/
structure IsPiece (O : Set E) {k : ℕ} (Φ : (Fin k → ℝ) → E) (V : Set (Fin k → ℝ)) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen V
  /-- The map is smooth on the domain. -/
  contDiffOn : ContDiffOn ℝ ∞ Φ V
  /-- The derivative is injective on the domain. -/
  injective : ∀ t ∈ V, Injective (fderiv ℝ Φ t)
  /-- The values lie in the set. -/
  mapsTo : MapsTo Φ V O

/-- The field `G` is tangent to every piece of dimension `k` of `O`. -/
def IsTangent (O : Set E) (k : ℕ) (G : E → E) : Prop :=
  ∀ (Φ : (Fin k → ℝ) → E) (V : Set (Fin k → ℝ)), IsPiece O Φ V →
    ∀ t ∈ V, G (Φ t) ∈ range (fderiv ℝ Φ t)

/-- `γ` is a solution of `F` for all times that stays in `O`. -/
def IsCurve (O : Set E) (F : E → E) (γ : ℝ → E) : Prop :=
  ∀ t, HasDerivAt γ (F (γ t)) t ∧ γ t ∈ O

/-- One step along a solution of a field of the family. -/
def Step (O : Set E) (S : Set (E → E)) (x y : E) : Prop :=
  ∃ F ∈ S, ∃ γ : ℝ → E, IsCurve O F γ ∧ γ 0 = x ∧ ∃ t, γ t = y

variable {O : Set E} {k : ℕ}

/-- Two solutions of a field of class `C^1` on a closed interval that agree at a time are
equal. -/
theorem eqOn_of_hasDerivWithinAt [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ 1 F)
    {f g : ℝ → E} {a b c : ℝ} (hc : c ∈ Icc a b)
    (hf : ∀ s ∈ Icc a b, HasDerivWithinAt f (F (f s)) (Icc a b) s)
    (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (F (g s)) (Icc a b) s) (h : f c = g c) :
    EqOn f g (Icc a b) := by
  have hfc : ContinuousOn f (Icc a b) := fun s hs => (hf s hs).continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun s hs => (hg s hs).continuousWithinAt
  obtain ⟨R, hR⟩ :=
    (((isCompact_Icc.image_of_continuousOn hfc).union
      (isCompact_Icc.image_of_continuousOn hgc)).isBounded).subset_closedBall (0 : E)
  have hP : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨K, hK⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) R) (isCompact_closedBall _ _)
  have hfs : ∀ s ∈ Icc a b, f s ∈ Metric.closedBall (0 : E) R := fun s hs =>
    hR (Or.inl ⟨s, hs, rfl⟩)
  have hgs : ∀ s ∈ Icc a b, g s ∈ Metric.closedBall (0 : E) R := fun s hs =>
    hR (Or.inr ⟨s, hs, rfl⟩)
  have hright : EqOn f g (Icc c b) := by
    have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (fun _ _ => hK)
      (hfc.mono hsub) (fun s hs => ?_) (fun s hs => hfs s (hsub (Ico_subset_Icc_self hs)))
      (hgc.mono hsub) (fun s hs => ?_) (fun s hs => hgs s (hsub (Ico_subset_Icc_self hs))) h
    · exact (hf s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hc.1.trans hs.1, hs.2⟩)
    · exact (hg s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hc.1.trans hs.1, hs.2⟩)
  have hleft : EqOn f g (Icc a c) := by
    have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (fun _ _ => hK)
      (hfc.mono hsub) (fun s hs => ?_) (fun s hs => hfs s (hsub (Ioc_subset_Icc_self hs)))
      (hgc.mono hsub) (fun s hs => ?_) (fun s hs => hgs s (hsub (Ioc_subset_Icc_self hs))) h
    · exact (hf s (hsub (Ioc_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hs.1, hs.2.trans hc.2⟩)
    · exact (hg s (hsub (Ioc_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hs.1, hs.2.trans hc.2⟩)
  intro s hs
  rcases le_total c s with h' | h'
  · exact hright ⟨h', hs.2⟩
  · exact hleft ⟨hs.1, h'⟩

/-- Two solutions of a field of class `C^1` for all times that agree at a time are equal. -/
theorem eq_of_hasDerivAt [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ 1 F)
    {f g : ℝ → E} (hf : ∀ s, HasDerivAt f (F (f s)) s) (hg : ∀ s, HasDerivAt g (F (g s)) s)
    {c : ℝ} (h : f c = g c) : f = g :=
  funext fun t => eqOn_of_hasDerivWithinAt hF (a := min c t) (b := max c t)
    ⟨min_le_left _ _, le_max_left _ _⟩ (fun s _ => (hf s).hasDerivWithinAt)
    (fun s _ => (hg s).hasDerivWithinAt) h ⟨min_le_right _ _, le_max_right _ _⟩

/-- Near a solution and on a bounded interval of times, the solutions of a smooth field are
values of one smooth flow. -/
theorem exists_localFlow [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ ∞ F) {γ : ℝ → E}
    (hγ : ∀ s, HasDerivAt γ (F (γ s)) s) {T : ℝ} (hT : 0 ≤ T) :
    ∃ Θ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s x, Θ (-s) (Θ s x) = x) ∧ HasDerivAt (fun s => Θ s (γ 0)) (F (γ 0)) 0 ∧
      ∀ᶠ x in 𝓝 (γ 0), ∀ g : ℝ → E, g 0 = x → (∀ s, HasDerivAt g (F (g s)) s) →
        ∀ s ∈ Icc (-T) T, Θ s x = g s := by
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun s => (hγ s).continuousAt
  have hP : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := -T) (b := T)).image hcont).isBounded.subset_closedBall
    (0 : E)
  set R' : ℝ := max R 0 + 1 with hR'
  have hR'pos : 0 < R' := by positivity
  let ψ : ContDiffBump (0 : E) := ⟨R', R' + 1, hR'pos, by linarith⟩
  have hwsmooth : ContDiff ℝ ∞ fun x => ψ x • F x := ψ.contDiff.smul hF
  have hwsupp : HasCompactSupport fun x => ψ x • F x := ψ.hasCompactSupport.smul_right
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘadd, -⟩ := SmoothFlow.exists_contDiff_flow hwsmooth hwsupp
  have hw : ∀ x : E, ‖x‖ < R' → ψ x • F x = F x := fun x hx => by
    rw [ψ.one_of_mem_closedBall (by simpa using hx.le), one_smul]
  have hball : ∀ s ∈ Icc (-T) T, ‖γ s‖ < R' := fun s hs => by
    have h := hR ⟨s, hs, rfl⟩
    rw [mem_closedBall_zero_iff] at h
    rw [hR']
    linarith [le_max_left R 0]
  have hmem0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.2 hT, hT⟩
  have hsame : ∀ s ∈ Icc (-T) T, Θ s (γ 0) = γ s :=
    eqOn_of_hasDerivWithinAt (hwsmooth.of_le (by simp)) hmem0
      (fun s _ => (hΘd s (γ 0)).hasDerivWithinAt)
      (fun s hs => by rw [hw _ (hball s hs)]; exact (hγ s).hasDerivWithinAt) (hΘ0 _)
  refine ⟨Θ, hΘ, hΘ0, fun s x => by rw [← hΘadd, neg_add_cancel, hΘ0], ?_, ?_⟩
  · have h := hΘd 0 (γ 0)
    rwa [hΘ0, hw _ (hball 0 hmem0)] at h
  · have hev : ∀ s ∈ Icc (-T) T, ∀ᶠ p : ℝ × E in 𝓝 s ×ˢ 𝓝 (γ 0), ‖Θ p.1 p.2‖ < R' := by
      intro s hs
      rw [← nhds_prod_eq]
      refine (hΘ.continuous.norm).continuousAt.eventually_lt continuousAt_const ?_
      show ‖Θ s (γ 0)‖ < R'
      rw [hsame s hs]
      exact hball s hs
    have hall := isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun (x : E) (s : ℝ) => ‖Θ s x‖ < R') (x₀ := γ 0) fun s hs => by
        have h := hev s hs
        rw [← nhds_prod_eq] at h
        exact (continuous_swap.tendsto (γ 0, s)).eventually h
    filter_upwards [hall] with x hx g hg0 hg
    refine eqOn_of_hasDerivWithinAt (hF.of_le (by simp)) hmem0 (fun s hs => ?_)
      (fun s _ => (hg s).hasDerivWithinAt) (by rw [hΘ0, hg0])
    have h := (hΘd s x).hasDerivWithinAt (s := Icc (-T) T)
    rwa [hw _ (hx s hs)] at h

/-- A piece has dimension at most that of the space. -/
theorem IsPiece.le_finrank [FiniteDimensional ℝ E] {Φ : (Fin k → ℝ) → E} {V : Set (Fin k → ℝ)}
    (h : IsPiece O Φ V) {t : Fin k → ℝ} (ht : t ∈ V) : k ≤ Module.finrank ℝ E := by
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℝ Φ t).toLinearMap) (h.injective t ht)
  simpa using h1

/-- A field of the family that is transversal at one point extends a piece by one dimension. -/
theorem exists_piece_succ [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ ∞ F)
    (hcurve : ∀ x ∈ O, ∃ γ : ℝ → E, IsCurve O F γ ∧ γ 0 = x) {Φ : (Fin k → ℝ) → E}
    {V : Set (Fin k → ℝ)} (h : IsPiece O Φ V) {t : Fin k → ℝ} (ht : t ∈ V)
    (hnot : F (Φ t) ∉ range (fderiv ℝ Φ t)) :
    ∃ (Ψ : (Fin (k + 1) → ℝ) → E) (W : Set (Fin (k + 1) → ℝ)),
      IsPiece O Ψ W ∧ W.Nonempty := by
  obtain ⟨γ, hγ, hγ0⟩ := hcurve _ (h.mapsTo ht)
  obtain ⟨Θ, hΘ, hΘ0, -, hΘd, hev⟩ := exists_localFlow hF (fun s => (hγ s).1) zero_le_one
  rw [hγ0] at hev hΘd
  set Ψ : (Fin k → ℝ) × ℝ → E := fun p => Θ p.2 (Φ p.1) with hΨ
  have hΦt : ContDiffAt ℝ ∞ Φ t := h.contDiffOn.contDiffAt (h.isOpen.mem_nhds ht)
  have hΨsmooth : ContDiffOn ℝ ∞ Ψ (V ×ˢ univ) :=
    hΘ.comp_contDiffOn
      (contDiff_snd.contDiffOn.prodMk (h.contDiffOn.comp contDiff_fst.contDiffOn fun p hp => hp.1))
  have hVopen : IsOpen (V ×ˢ (univ : Set ℝ)) := h.isOpen.prod isOpen_univ
  have ht0 : ((t, (0 : ℝ)) : (Fin k → ℝ) × ℝ) ∈ V ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
  have hΨat : HasFDerivAt Ψ (fderiv ℝ Ψ (t, 0)) (t, 0) :=
    ((hΨsmooth.contDiffAt (hVopen.mem_nhds ht0)).differentiableAt (by simp)).hasFDerivAt
  -- the derivative in the two directions
  have h1 : ∀ u : Fin k → ℝ, fderiv ℝ Ψ (t, 0) (u, 0) = fderiv ℝ Φ t u := by
    intro u
    have hc := hΨat.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (0 : ℝ))
    have he : (Ψ ∘ fun u => (u, (0 : ℝ))) = Φ := funext fun u => by simp [Ψ, hΘ0]
    rw [he] at hc
    rw [hc.fderiv]
    simp
  have h2 : fderiv ℝ Ψ (t, 0) (0, 1) = F (Φ t) := by
    have hc := hΨat.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id 0))
    exact hc.unique hΘd
  have hinj : Injective (fderiv ℝ Ψ (t, 0)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, c⟩ hp
    have hsplit : ((u, c) : (Fin k → ℝ) × ℝ) = (u, 0) + c • ((0, 1) : (Fin k → ℝ) × ℝ) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, h1, h2] at hp
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, add_zero] at hp
      exact Prod.ext ((injective_iff_map_eq_zero _).1 (h.injective t ht) u hp) rfl
    · refine (hnot ⟨-(c⁻¹ • u), ?_⟩).elim
      rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left hp, smul_neg, neg_neg, inv_smul_smul₀ hc]
  have hinjev : ∀ᶠ p in 𝓝 (t, (0 : ℝ)), Injective (fderiv ℝ Ψ p) :=
    ((hΨsmooth.continuousOn_fderiv_of_isOpen hVopen (by simp)).continuousAt
      (hVopen.mem_nhds ht0)).eventually_mem (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  have hflowev : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (t, 0), ∀ g : ℝ → E, g 0 = Φ p.1 →
      (∀ s, HasDerivAt g (F (g s)) s) → ∀ s ∈ Icc (-1 : ℝ) 1, Θ s (Φ p.1) = g s :=
    (hΦt.continuousAt.tendsto.comp (continuous_fst.tendsto (t, (0 : ℝ)))).eventually hev
  have htime : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (t, 0), p.2 ∈ Icc (-1 : ℝ) 1 :=
    (continuous_snd.tendsto (t, (0 : ℝ))).eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨W, hW, hWopen, hWmem⟩ :=
    eventually_nhds_iff.1 (((hVopen.eventually_mem ht0).and hinjev).and (hflowev.and htime))
  obtain ⟨e⟩ : Nonempty ((Fin (k + 1) → ℝ) ≃L[ℝ] (Fin k → ℝ) × ℝ) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  refine ⟨Ψ ∘ e, e ⁻¹' W, ⟨hWopen.preimage e.continuous, ?_, fun q hq => ?_, fun q hq => ?_⟩,
    ⟨e.symm (t, 0), by simpa using hWmem⟩⟩
  · exact (hΨsmooth.mono fun p hp => (hW p hp).1.1).comp e.contDiff.contDiffOn fun q hq => hq
  · rw [e.comp_right_fderiv]
    exact (hW _ hq).1.2.comp e.injective
  · obtain ⟨g, hg, hg0⟩ := hcurve _ (h.mapsTo (hW _ hq).1.1.1)
    show Θ (e q).2 (Φ (e q).1) ∈ O
    rw [(hW _ hq).2.1 g hg0 (fun s => (hg s).1) _ (hW _ hq).2.2]
    exact (hg _).2

/-- The solutions of a field of the family carry a piece through one point to a piece through
the other points of the solution. -/
theorem exists_piece_step [FiniteDimensional ℝ E] {F : E → E} (hF : ContDiff ℝ ∞ F)
    (hcurve : ∀ x ∈ O, ∃ γ : ℝ → E, IsCurve O F γ ∧ γ 0 = x) {Φ : (Fin k → ℝ) → E}
    {V : Set (Fin k → ℝ)} (h : IsPiece O Φ V) {t : Fin k → ℝ} (ht : t ∈ V) {γ : ℝ → E}
    (hγ : IsCurve O F γ) (hγ0 : γ 0 = Φ t) (T : ℝ) :
    ∃ (Ψ : (Fin k → ℝ) → E) (W : Set (Fin k → ℝ)), IsPiece O Ψ W ∧ t ∈ W ∧ Ψ t = γ T := by
  obtain ⟨Θ, hΘ, -, hinv, -, hev⟩ := exists_localFlow hF (fun s => (hγ s).1) (abs_nonneg T)
  have hT : T ∈ Icc (-|T|) |T| := ⟨neg_abs_le T, le_abs_self T⟩
  have hTsmooth : ∀ s, ContDiff ℝ ∞ (Θ s) := fun s => hΘ.comp (contDiff_prodMk_right s)
  have hself : Θ T (γ 0) = γ T := hev.self_of_nhds γ rfl (fun s => (hγ s).1) T hT
  rw [hγ0] at hev
  have hcont : ContinuousAt Φ t := (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds ht)).continuousAt
  obtain ⟨W, hW, hWopen, hWmem⟩ :=
    eventually_nhds_iff.1 ((h.isOpen.eventually_mem ht).and (hcont.eventually hev))
  refine ⟨Θ T ∘ Φ, W, ⟨hWopen, (hTsmooth T).comp_contDiffOn
    (h.contDiffOn.mono fun q hq => (hW q hq).1), fun q hq => ?_, fun q hq => ?_⟩, hWmem, ?_⟩
  · have hΦq : DifferentiableAt ℝ Φ q :=
      (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (hW q hq).1)).differentiableAt (by simp)
    have hd : ∀ s y, DifferentiableAt ℝ (Θ s) y := fun s y =>
      ((hTsmooth s).differentiable (by simp)).differentiableAt
    have hid : (fderiv ℝ (Θ (-T)) (Θ T (Φ q))).comp (fderiv ℝ (Θ T) (Φ q)) =
        ContinuousLinearMap.id ℝ E := by
      rw [← fderiv_comp _ (hd _ _) (hd _ _)]
      have he : Θ (-T) ∘ Θ T = id := funext fun y => hinv T y
      rw [he, fderiv_id]
    rw [fderiv_comp _ (hd _ _) hΦq]
    exact (LeftInverse.injective (g := fderiv ℝ (Θ (-T)) (Θ T (Φ q)))
      fun v => DFunLike.congr_fun hid v).comp (h.injective q (hW q hq).1)
  · obtain ⟨g, hg, hg0⟩ := hcurve _ (h.mapsTo (hW q hq).1)
    show Θ T (Φ q) ∈ O
    rw [(hW q hq).2 g hg0 (fun s => (hg s).1) T hT]
    exact (hg T).2
  · show Θ T (Φ t) = γ T
    rw [← hγ0, hself]

/-- A point is a piece of dimension zero. -/
theorem isPiece_point {x : E} (hx : x ∈ O) : IsPiece O (fun _ : Fin 0 → ℝ => x) univ where
  isOpen := isOpen_univ
  contDiffOn := contDiffOn_const
  injective _ _ := injective_of_subsingleton _
  mapsTo _ _ := hx

/-- **Maximal pieces.**  There is a dimension in which pieces pass through every point of a
connected set and the fields of the family are tangent to all of them. -/
theorem exists_maximal [FiniteDimensional ℝ E] {S : Set (E → E)}
    (hS : ∀ F ∈ S, ContDiff ℝ ∞ F)
    (hcurve : ∀ F ∈ S, ∀ x ∈ O, ∃ γ : ℝ → E, IsCurve O F γ ∧ γ 0 = x)
    (hconn : ∀ x ∈ O, ∀ y ∈ O, Relation.EqvGen (Step O S) x y) :
    ∃ k, (∀ F ∈ S, IsTangent O k F) ∧
      ∀ x ∈ O, ∃ (Φ : (Fin k → ℝ) → E) (V : Set (Fin k → ℝ)) (t : Fin k → ℝ),
        IsPiece O Φ V ∧ t ∈ V ∧ Φ t = x := by
  classical
  rcases O.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun F _ Φ V h t ht => (h.mapsTo ht).elim, fun x hx => hx.elim⟩
  let P : ℕ → Prop := fun k => ∃ (Φ : (Fin k → ℝ) → E) (V : Set (Fin k → ℝ)),
    IsPiece O Φ V ∧ V.Nonempty
  set k := Nat.findGreatest P (Module.finrank ℝ E) with hk
  obtain ⟨Φ, V, hΦ, t, ht⟩ : P k :=
    Nat.findGreatest_spec (Nat.zero_le _) ⟨_, univ, isPiece_point hx₀, univ_nonempty⟩
  refine ⟨k, fun F hFS Ψ W hΨ s hs => ?_, ?_⟩
  · by_contra hnot
    obtain ⟨Ψ', W', hΨ', hne⟩ := exists_piece_succ (hS F hFS) (hcurve F hFS) hΨ hs hnot
    have hle : k + 1 ≤ Module.finrank ℝ E := hΨ'.le_finrank hne.some_mem
    exact Nat.findGreatest_is_greatest (hk ▸ Nat.lt_succ_self k) hle ⟨Ψ', W', hΨ', hne⟩
  · let Q : E → Prop := fun x => ∃ (Φ : (Fin k → ℝ) → E) (V : Set (Fin k → ℝ))
      (t : Fin k → ℝ), IsPiece O Φ V ∧ t ∈ V ∧ Φ t = x
    have hstep : ∀ {x y}, Relation.EqvGen (Step O S) x y → (Q x ↔ Q y) := by
      intro x y hxy
      induction hxy with
      | rel x y h =>
        obtain ⟨F, hFS, γ, hγ, rfl, T, rfl⟩ := h
        constructor
        · rintro ⟨Φ, V, t, hΦ, ht, he⟩
          obtain ⟨Ψ, W, hW, htW, hv⟩ :=
            exists_piece_step (hS F hFS) (hcurve F hFS) hΦ ht hγ he.symm T
          exact ⟨Ψ, W, t, hW, htW, hv⟩
        · rintro ⟨Φ, V, t, hΦ, ht, he⟩
          have hγ' : IsCurve O F fun s => γ (s + T) := fun s =>
            ⟨(hγ _).1.comp_add_const s T, (hγ _).2⟩
          obtain ⟨Ψ, W, hW, htW, hv⟩ :=
            exists_piece_step (hS F hFS) (hcurve F hFS) hΦ ht hγ' (by simpa using he.symm) (-T)
          exact ⟨Ψ, W, t, hW, htW, by simpa using hv⟩
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact fun x hx => (hstep (hconn _ (hΦ.mapsTo ht) x hx)).1 ⟨Φ, V, t, hΦ, ht, rfl⟩

/-- Near a point of a piece, a tangent field comes from a smooth field of the domain. -/
theorem exists_lift [FiniteDimensional ℝ E] {Φ : (Fin k → ℝ) → E} {V : Set (Fin k → ℝ)}
    (h : IsPiece O Φ V) {t : Fin k → ℝ} (ht : t ∈ V) {G : E → E} (hG : ContDiff ℝ ∞ G)
    (hGt : IsTangent O k G) :
    ∃ A : (Fin k → ℝ) → Fin k → ℝ, ContDiffAt ℝ ∞ A t ∧
      ∀ᶠ s in 𝓝 t, G (Φ s) = fderiv ℝ Φ s (A s) := by
  obtain ⟨L₀, hL₀⟩ := (fderiv ℝ Φ t).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (h.injective t ht))
  set L : E →L[ℝ] (Fin k → ℝ) := LinearMap.toContinuousLinearMap L₀
  set M : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := fun s => L.comp (fderiv ℝ Φ s) with hM
  have hΦ : ContDiffAt ℝ ∞ Φ t := h.contDiffOn.contDiffAt (h.isOpen.mem_nhds ht)
  have hMs : ContDiffAt ℝ ∞ M t := contDiffAt_const.clm_comp (hΦ.fderiv_right (by simp))
  have hMt : M t = ((ContinuousLinearEquiv.refl ℝ (Fin k → ℝ)) :
      (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    exact LinearMap.congr_fun hL₀ v
  have hinv : ContDiffAt ℝ ∞
      (ContinuousLinearMap.inverse (R := ℝ) (M := Fin k → ℝ) (M₂ := Fin k → ℝ)) (M t) := by
    rw [hMt]
    exact contDiffAt_map_inverse _
  refine ⟨fun s => (M s).inverse (L (G (Φ s))),
    (hinv.comp t hMs).clm_apply (L.contDiff.contDiffAt.comp t (hG.contDiffAt.comp t hΦ)), ?_⟩
  have hunit : ∀ᶠ s in 𝓝 t, M s ∈ range
      ((↑) : ((Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) :=
    hMs.continuousAt.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds ⟨_, hMt.symm⟩)
  filter_upwards [hunit, h.isOpen.eventually_mem ht] with s hs hsV
  obtain ⟨e, he⟩ := hs
  obtain ⟨a, ha⟩ := hGt Φ V h s hsV
  have hMa : (M s).inverse (L (G (Φ s))) = a := by
    rw [← ha, show L (fderiv ℝ Φ s a) = M s a from rfl, ← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply a
  rw [hMa, ha]

/-- **Brackets of tangent fields are tangent.** -/
theorem IsTangent.lieBracket [FiniteDimensional ℝ E] {F G : E → E} (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (hFt : IsTangent O k F) (hGt : IsTangent O k G) :
    IsTangent O k (VectorField.lieBracket ℝ F G) := by
  intro Φ V h t ht
  obtain ⟨A, hA, hAeq⟩ := exists_lift h ht hF hFt
  obtain ⟨B, hB, hBeq⟩ := exists_lift h ht hG hGt
  have hΦ : ContDiffAt ℝ ∞ Φ t := h.contDiffOn.contDiffAt (h.isOpen.mem_nhds ht)
  have hΦd : DifferentiableAt ℝ Φ t := hΦ.differentiableAt (by simp)
  have hdΦ : DifferentiableAt ℝ (fderiv ℝ Φ) t :=
    (hΦ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ (H : E → E) (C : (Fin k → ℝ) → Fin k → ℝ), ContDiff ℝ ∞ H →
      ContDiffAt ℝ ∞ C t → (∀ᶠ s in 𝓝 t, H (Φ s) = fderiv ℝ Φ s (C s)) → ∀ v,
      fderiv ℝ H (Φ t) (fderiv ℝ Φ t v) =
        fderiv ℝ (fderiv ℝ Φ) t v (C t) + fderiv ℝ Φ t (fderiv ℝ C t v) := by
    intro H C hH hC hev v
    have h1 : HasFDerivAt (fun s => H (Φ s)) ((fderiv ℝ H (Φ t)).comp (fderiv ℝ Φ t)) t :=
      ((hH.differentiable (by simp)).differentiableAt.hasFDerivAt).comp t hΦd.hasFDerivAt
    have h2 := (hdΦ.hasFDerivAt.clm_apply (hC.differentiableAt (by simp)).hasFDerivAt)
    have he := DFunLike.congr_fun
      ((h2.congr_of_eventuallyEq hev).unique h1) v
    simpa [add_comm] using he.symm
  refine ⟨fderiv ℝ B t (A t) - fderiv ℝ A t (B t), ?_⟩
  have e1 : F (Φ t) = fderiv ℝ Φ t (A t) := hAeq.self_of_nhds
  have e2 : G (Φ t) = fderiv ℝ Φ t (B t) := hBeq.self_of_nhds
  have hsymm := hΦ.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top) (A t) (B t)
  rw [VectorField.lieBracket, map_sub]
  simp only [e1, e2, key G B hG hB hBeq, key F A hF hA hAeq, hsymm]
  abel

/-- **A solution of a tangent field that meets a piece stays in the set for a short time.** -/
theorem eventually_mem [FiniteDimensional ℝ E] {X : E → E} (hX : ContDiff ℝ ∞ X)
    (hXt : IsTangent O k X) {Φ : (Fin k → ℝ) → E} {V : Set (Fin k → ℝ)} (h : IsPiece O Φ V)
    {t : Fin k → ℝ} (ht : t ∈ V) {γ : ℝ → E} {a b c : ℝ} (hc : c ∈ Icc a b)
    (hγ : ∀ s ∈ Icc a b, HasDerivWithinAt γ (X (γ s)) (Icc a b) s) (h0 : γ c = Φ t) :
    ∀ᶠ s in 𝓝[Icc a b] c, γ s ∈ O := by
  obtain ⟨A, hA, hAeq⟩ := exists_lift h ht hX hXt
  obtain ⟨τ, hτ0, ε, hε, hτ⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (hA.of_le (by simp)) c
  have hcε : c ∈ Ioo (c - ε) (c + ε) := ⟨by linarith, by linarith⟩
  have hgood : ∀ᶠ s in 𝓝 c, τ s ∈ V ∧ X (Φ (τ s)) = fderiv ℝ Φ (τ s) (A (τ s)) ∧
      s ∈ Ioo (c - ε) (c + ε) := by
    have hτc : ContinuousAt τ c := (hτ c hcε).continuousAt
    have h1 : ∀ᶠ s in 𝓝 c, τ s ∈ V :=
      hτc.eventually_mem (h.isOpen.mem_nhds (by rw [hτ0]; exact ht))
    have h2 : ∀ᶠ s in 𝓝 c, X (Φ (τ s)) = fderiv ℝ Φ (τ s) (A (τ s)) :=
      (hτc.tendsto.eventually (by rw [hτ0]; exact hAeq))
    exact h1.and (h2.and (isOpen_Ioo.eventually_mem hcε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hgood
  have hsmall : ∀ s ∈ Icc (max a (c - δ / 2)) (min b (c + δ / 2)), dist s c < δ := fun s hs => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right a (c - δ / 2), min_le_right b (c + δ / 2), hs.1, hs.2]
  have hsub : Icc (max a (c - δ / 2)) (min b (c + δ / 2)) ⊆ Icc a b :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have heq : EqOn γ (Φ ∘ τ) (Icc (max a (c - δ / 2)) (min b (c + δ / 2))) := by
    refine eqOn_of_hasDerivWithinAt (hX.of_le (by simp))
      ⟨max_le hc.1 (by linarith), le_min hc.2 (by linarith)⟩
      (fun s hs => (hγ s (hsub hs)).mono hsub) (fun s hs => ?_) (by rw [comp_apply, hτ0, h0])
    obtain ⟨hV, hXs, hI⟩ := hball (hsmall s hs)
    have hd := ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hV)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (hτ s hI)
    rw [← hXs] at hd
    exact hd.hasDerivWithinAt
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Icc_mem_nhds (show c - δ / 2 < c by linarith) (show c < c + δ / 2 by linarith))] with s h1 h2
  have hs : s ∈ Icc (max a (c - δ / 2)) (min b (c + δ / 2)) :=
    ⟨max_le h1.1 h2.1, le_min h1.2 h2.2⟩
  rw [heq hs]
  exact h.mapsTo (hball (hsmall s hs)).1

end FlowOrbit

end
