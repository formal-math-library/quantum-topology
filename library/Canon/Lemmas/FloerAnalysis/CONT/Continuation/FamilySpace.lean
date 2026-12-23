/-
The parameter space of perturbations of a family joining two nearly symmetric paths.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.FamilyConjugate
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.FamilyParameters
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.CONT.JoiningFamily
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.TRI.PerturbationTaming

/-!
# The space of perturbations of a joining family

A family `J t` of nearly symmetric paths, constant for `|t| ≥ T`, is conjugated at the point
`(s, t)` of the strip by `1 + Σ_j β_j(s, t) Y_j`, where the finitely many fields `Y_j` vanish on
the closure of `V` and span all endomorphisms near the tori, and `β` is a small series of bump
functions in the strip with countably many parameters.  For every value of the parameters this is
again such a family with the same ends.  The parameters form a Baire space.

## Main definitions and results

* `FloerAnalysis.Continuation.IsPerturbation A J T Y δ h O`: the hypotheses.
* `FloerAnalysis.Continuation.member J Y h c`: the family of the parameters `c`.
* `FloerAnalysis.Continuation.exists_isPerturbation`: such data exist for every joining family.
-/

open Set Filter Function Metric HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Continuation

variable {D : PointedDiagram} {A : NearlySymmetricData D} {m : ℕ}

/-- The family of the parameters `c`: at the time `t` the path conjugated by `1 + Σ β_j Y_j` with
`β` the value of the series at `(s, t)`. -/
def member (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (h : ℕ → ℝ × ℝ → ℝ) (c : ℕ → Fin m → ℝ) (t : ℝ) :
    EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
  fun s x => perturbed Y (series h c (s, t)) (J t s) x

/-- The data of a space of perturbations of the family `J`: a smooth family of paths of `A`,
constant for `|t| ≥ T`, fields that vanish on the closure of `V` and span on the open set `O`
about the tori, and small bump functions in the strip `|t| < T`, small enough for taming. -/
structure IsPerturbation (A : NearlySymmetricData D)
    (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (T : ℝ)
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (δ : ℝ) (h : ℕ → ℝ × ℝ → ℝ) (O : Set (SymmetricProductSpace D.Surface D.d)) : Prop where
  time_pos : 0 < T
  isPath : ∀ t, A.IsPath (J t)
  eq_bot : ∀ t ≤ -T, J t = J (-T)
  eq_top : ∀ t, T ≤ t → J t = J T
  contDiffOn : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
    (fun a : ℝ × (ℝ × (Fin D.d → ℂ)) => coefficients (J a.1) x₀ a.2)
    (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))
  bumps : IsBumpFamily (univ ×ˢ Ioo (-T) T) δ h
  contDiffOn_field : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (Y i) x₀)
    (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)
  field_eq_zero : ∀ i, ∀ x ∈ closure A.nearDiagonal, Y i 0 x = 0
  isOpen : IsOpen O
  tori_subset : torus (range ∘ D.lower) ∪ torus (range ∘ D.upper) ⊆ O
  span : ∀ x ∈ O, ∀ L : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ), ∃ α : Fin m → ℝ,
    ∑ i, α i • (Y i 0 x : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) = L
  isInvertible : ∀ β : Fin m → ℝ, ‖β‖ < 2 * δ → ∀ x, (conjugator Y β x).IsInvertible
  tame : ∀ β : Fin m → ℝ, ‖β‖ < 2 * δ → ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-T) T,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric
      fun _ => perturbed Y β (J z.2 z.1)
  delta_pos : 0 < δ

namespace IsPerturbation

variable {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  (H : IsPerturbation A J T Y δ h O) (c : ℕ → Fin m → ℝ)

include H

/-- The series is small. -/
theorem norm_series_lt (z : ℝ × ℝ) : ‖series h c z‖ < 2 * δ :=
  (H.bumps.norm_series_le c z).trans_lt (by linarith [H.delta_pos])

/-- The automorphisms of the members are invertible. -/
theorem isInvertible_series (z : ℝ × ℝ) (x : SymmetricProductSpace D.Surface D.d) :
    (conjugator Y (series h c z) x).IsInvertible :=
  H.isInvertible _ (H.norm_series_lt c z) x

/-- Beyond `T` a member is the unperturbed family. -/
theorem member_eq_self {t : ℝ} (ht : t ∉ Ioo (-T) T) : member J Y h c t = J t := by
  funext s x
  exact perturbed_eq_self fun i => Or.inl
    (congrFun (H.bumps.series_eq_zero c fun hz => ht hz.2) i)

/-- On the closure of `V` a member is the unperturbed family. -/
theorem member_apply_eq_self (t s : ℝ) {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ closure A.nearDiagonal) : member J Y h c t s x = J t s x :=
  perturbed_eq_self fun i => Or.inr (H.field_eq_zero i x hx)

/-- The coefficients of the conjugates of the points of the family are smooth. -/
theorem contDiffOn_perturbed (x₀ : SymmetricProductSpace D.Surface D.d) :
    ContDiffOn ℝ ∞ (fun b : (Fin m → ℝ) × ((ℝ × ℝ) × (Fin D.d → ℂ)) =>
        coefficients (fun _ => perturbed Y b.1 (J b.2.1.2 b.2.1.1)) x₀ (0, b.2.2))
      (ball 0 (2 * δ) ×ˢ ((Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ
        (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) := by
  refine contDiffOn_coefficients_perturbed H.contDiffOn_field
    (J := fun z : ℝ × ℝ => J z.2 z.1) ?_ fun β hβ => H.isInvertible β (mem_ball_zero_iff.1 hβ)
  exact ((H.contDiffOn x₀).comp ((contDiff_snd.comp contDiff_fst).prodMk
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
    fun q hq => ⟨mem_univ _, hq.1.1, hq.2⟩).congr fun q _ => rfl

/-- The coefficients of the members are smooth in finitely many moved parameters, the time, `s`
and the coordinates together. -/
theorem contDiffOn_member_moved {n : ℕ} (y : Fin n → ℕ × Fin m)
    (x₀ : SymmetricProductSpace D.Surface D.d) :
    ContDiffOn ℝ ∞ (fun b : ((Fin n → ℝ) × ℝ) × (ℝ × (Fin D.d → ℂ)) =>
        coefficients (member J Y h (moved c y b.1.1) b.1.2) x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) := by
  have hf : ContDiff ℝ ∞ fun b : ((Fin n → ℝ) × ℝ) × (ℝ × (Fin D.d → ℂ)) =>
      (series h (moved c y b.1.1) (b.2.1, b.1.2), ((b.2.1, b.1.2), b.2.2)) :=
    ((H.bumps.contDiff_series_moved c y).comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)))).prodMk
      (((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_snd))
  exact ((H.contDiffOn_perturbed x₀).comp hf.contDiffOn fun b hb =>
    ⟨mem_ball_zero_iff.2 (H.norm_series_lt _ _), ⟨hb.2.1, mem_univ _⟩, hb.2.2⟩).congr
    fun b _ => rfl

/-- The coefficients of a member are smooth in the time, `s` and the coordinates together. -/
theorem contDiffOn_member (x₀ : SymmetricProductSpace D.Surface D.d) :
    ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × (Fin D.d → ℂ)) => coefficients (member J Y h c a.1) x₀ a.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) := by
  refine ((H.contDiffOn_member_moved c (Fin.elim0 : Fin 0 → ℕ × Fin m) x₀).comp
    (((contDiff_const (c := (0 : Fin 0 → ℝ))).prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun a ha => ⟨mem_univ _, ha.2⟩).congr fun a _ => ?_
  show _ = coefficients
    (member J Y h (moved c (Fin.elim0 : Fin 0 → ℕ × Fin m) (0 : Fin 0 → ℝ)) a.1) x₀ a.2
  rw [moved_zero]

/-- The value of a member at a point tames or is the unperturbed value. -/
theorem nearlySymmetric_at (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∀ x ∈ A.nearDiagonal, ∀ v : Fin D.d → ℂ, member J Y h c t s x v = Complex.I • v) ∧
      ∀ p : Fin D.d → D.Surface, SymmetricProductSpace.mk p ∉ A.nearDiagonal →
        ∀ v w : Fin D.d → ℂ, v ≠ 0 →
        mfderiv (ModelWithCorners.pi fun _ : Fin D.d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin D.d → ℂ)
            SymmetricProductSpace.mk p w =
          member J Y h c t s (SymmetricProductSpace.mk p)
            (mfderiv (ModelWithCorners.pi fun _ : Fin D.d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin D.d → ℂ)
              SymmetricProductSpace.mk p v) →
        0 < ∑ k, A.metric.inner (p k) (Complex.I * v k) (w k) := by
  by_cases ht : t ∈ Ioo (-T) T
  · have h := H.tame _ (H.norm_series_lt c (s, t)) (s, t) ⟨hs, Ioo_subset_Icc_self ht⟩
    exact ⟨h.2.1 s hs, h.2.2 s hs⟩
  · rw [H.member_eq_self c ht]
    exact ⟨(H.isPath t).2.1 s hs, (H.isPath t).2.2 s hs⟩

/-- Every member consists of paths of the data. -/
theorem isPath_member (t : ℝ) : A.IsPath (member J Y h c t) := by
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : SymmetricProductSpace D.Surface D.d)
      (v : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x),
      member J Y h c t s x (member J Y h c t s x v) = -v := fun s hs x v =>
    perturbed_sq (H.isInvertible_series c _ x) ((H.isPath t).1.1 s hs x) v
  have hcoef : ∀ x₀, ContDiffOn ℝ ∞ (coefficients (member J Y h c t) x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target) := fun x₀ =>
    ((H.contDiffOn_member c x₀).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun q hq => ⟨mem_univ t, hq⟩ :)
  exact ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2 ⟨hsq, hcoef⟩,
    fun s hs => (H.nearlySymmetric_at c t hs).1, fun s hs => (H.nearlySymmetric_at c t hs).2⟩

/-- Every member is a joining family with the ends of `J`. -/
theorem isPathJoining_member : IsPathJoining (member J Y h c) (J (-T)) (J T) T :=
  ⟨fun t => (H.isPath_member c t).1,
    fun t ht => (H.member_eq_self c fun h => h.1.not_ge ht).trans (H.eq_bot t ht),
    fun t ht => (H.member_eq_self c fun h => h.2.not_ge ht).trans (H.eq_top t ht),
    H.contDiffOn_member c⟩

end IsPerturbation

/-- Near a compact set that misses a closed set `C`, finitely many fields that vanish on `C` span
all endomorphisms. -/
theorem exists_spanning_fields {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {L C : Set X} (hL : IsCompact L) (hC : IsClosed C)
    (hLC : Disjoint L C) :
    ∃ (m : ℕ) (Y : Fin m → EndomorphismPath 𝓘(ℝ, E) X) (O : Set X),
      (∀ i x₀, ContDiffOn ℝ ∞ (coefficients (Y i) x₀)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) ∧
      (∀ i, ∀ x ∈ C, Y i 0 x = 0) ∧ IsOpen O ∧ L ⊆ O ∧
      ∀ x ∈ O, ∀ Λ : E →L[ℝ] E, ∃ α : Fin m → ℝ, ∑ i, α i • (Y i 0 x : E →L[ℝ] E) = Λ := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  set b := Module.finBasis ℝ (E →L[ℝ] E)
  have hbump : ∀ x ∈ L, ∃ f : ContDiffBump ((0 : ℝ), extChartAt 𝓘(ℝ, E) x x),
      tsupport f ⊆ univ ×ˢ ((extChartAt 𝓘(ℝ, E) x).target ∩
        (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Cᶜ) := by
    intro x hx
    have hV : IsOpen ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Cᶜ) :=
      (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
        hC.isOpen_compl
    have hmem : extChartAt 𝓘(ℝ, E) x x ∈ (extChartAt 𝓘(ℝ, E) x).target ∩
        (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Cᶜ := by
      refine ⟨mem_extChartAt_target x, ?_⟩
      rw [mem_preimage, (extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)]
      exact hLC.notMem_of_mem_left hx
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_univ.prod hV).mem_nhds
        (show ((0 : ℝ), extChartAt 𝓘(ℝ, E) x x) ∈ univ ×ˢ _ from ⟨mem_univ _, hmem⟩))
    exact ⟨⟨r / 2, r, half_pos hr, half_lt_self hr⟩, by
      rw [ContDiffBump.tsupport_eq]; exact hsub⟩
  choose! f hf using hbump
  set N : X → Set X := fun x => (extChartAt 𝓘(ℝ, E) x).source ∩
    extChartAt 𝓘(ℝ, E) x ⁻¹' {y | f x ((0 : ℝ), y) ≠ 0} with hN
  have hNo : ∀ x, IsOpen (N x) := fun x =>
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      (isOpen_ne_fun ((f x).continuous.comp (continuous_const.prodMk continuous_id))
        continuous_const)
  have hxN : ∀ x, x ∈ N x := fun x => ⟨mem_extChartAt_source x, ne_of_gt ((f x).pos_of_mem_ball
    (mem_ball_self (f x).rOut_pos))⟩
  obtain ⟨F, hFL, hFcov⟩ := hL.elim_nhds_subcover N fun x _ => (hNo x).mem_nhds (hxN x)
  set e := (Fintype.equivFin (F × Fin (Module.finrank ℝ (E →L[ℝ] E))))
  let g : X → ℝ × E → ℝ := fun x => f x
  refine ⟨_, fun i => chartEndomorphism (e.symm i).1.1 (g (e.symm i).1.1) (b (e.symm i).2),
    ⋃ x ∈ F, N x, fun i x₀ => ?_, fun i y hy => ?_, isOpen_biUnion fun x _ => hNo x, hFcov,
    fun y hy Λ => ?_⟩
  · have hx := hFL _ (e.symm i).1.2
    exact contDiffOn_coefficients_chartEndomorphism (f _).contDiff (f _).hasCompactSupport
      ((hf _ hx).trans (prod_mono Subset.rfl inter_subset_left)) _ x₀
  · refine chartEndomorphism_eq_zero fun hys => image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h2 := (hf _ (hFL _ (e.symm i).1.2) hmem).2.2
    rw [mem_preimage, (extChartAt 𝓘(ℝ, E) _).left_inv (by rwa [extChartAt_source])] at h2
    exact h2 hy
  · obtain ⟨x, hx, hyx, hne⟩ := mem_iUnion₂.1 hy
    have hys : y ∈ (chartAt E x).source := by rwa [← extChartAt_source 𝓘(ℝ, E)]
    set Dp : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) y with hDp
    set Di : E →L[ℝ] E :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x y) with hDi
    have h1 : Di.comp Dp = ContinuousLinearMap.id ℝ E := mfderiv_extChartAt_symm_comp hys
    set r : ℝ := f x ((0 : ℝ), extChartAt 𝓘(ℝ, E) x y) with hr
    set co := b.repr (Dp.comp (Λ.comp Di))
    have hr0 : r ≠ 0 := hne
    have hval : ∀ j, (chartEndomorphism x (g x) (b j) 0 y : E →L[ℝ] E) =
        Di.comp ((r • b j).comp Dp) := fun j => chartEndomorphism_of_mem _ _ 0 hys
    refine ⟨fun i => if (e.symm i).1.1 = x then co (e.symm i).2 / r else 0, ?_⟩
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_eq_single (⟨x, hx⟩ : F)]
    · simp only [Equiv.symm_apply_apply, if_pos, hval]
      calc ∑ j, (co j / r) • Di.comp ((r • b j).comp Dp)
          = Di.comp ((∑ j, co j • b j).comp Dp) := by
            simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
              ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
              div_mul_cancel₀ _ hr0]
        _ = (Di.comp Dp).comp (Λ.comp (Di.comp Dp)) := by
            rw [b.sum_repr]; rfl
        _ = Λ := by rw [h1]; rfl
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Equiv.symm_apply_apply]
      rw [if_neg fun h => hx' (Subtype.ext h), zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- **Every joining family has such a space of perturbations.** -/
theorem exists_isPerturbation {A : AnalyticData D}
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
    (hT : 0 < T) (hJ : ∀ t, A.IsPath (J t))
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hjoin : IsPathJoining J J₀ J₁ T) :
    ∃ (m : ℕ) (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)) (δ : ℝ) (h : ℕ → ℝ × ℝ → ℝ)
      (O : Set (SymmetricProductSpace D.Surface D.d)),
      IsPerturbation A.toNearlySymmetricData J T Y δ h O := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨N, e, he⟩ := A.exists_isStripTarget
  obtain ⟨m, Y, O, hY, hY0, hO, hLO, hspan⟩ := exists_spanning_fields (E := Fin D.d → ℂ)
    (L := torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))
    (he.isClosed_one.union he.isClosed_zero).isCompact isClosed_closure A.disjoint_closure.symm
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_isInvertible hY)
  have hinv : ∀ β : Fin m → ℝ, ‖β‖ < r → ∀ x, (conjugator Y β x).IsInvertible := fun β hβ x =>
    hball (by rwa [dist_zero_right]) 0 (left_mem_Icc.2 zero_le_one) x
  set W : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-T) T with hW
  set Jt : (Fin m → ℝ) → ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x :=
    fun β z => if z ∈ W then perturbed Y β (J z.2 z.1) else J z.2 z.1 with hJt
  have hsmooth : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : (Fin m → ℝ) × ((ℝ × ℝ) × (Fin D.d → ℂ)) =>
        coefficients (fun _ => Jt b.1 b.2.1) x₀ (0, b.2.2))
      (ball 0 r ×ˢ (W ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) := fun x₀ => by
    refine (contDiffOn_coefficients_perturbed hY (J := fun z : ℝ × ℝ => J z.2 z.1) (D := W) ?_
      fun β hβ => hinv β (mem_ball_zero_iff.1 hβ)).congr fun b hb => ?_
    · exact ((hjoin.contDiffOn x₀).comp ((contDiff_snd.comp contDiff_fst).prodMk
        ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
        fun q hq => ⟨mem_univ _, hq.1.1, hq.2⟩).congr fun q _ => rfl
    · simp only [hJt, if_pos hb.2.1]
  have h0 : ∀ z, Jt 0 z = J z.2 z.1 := fun z => by
    simp only [hJt]
    split_ifs
    · exact funext fun x => perturbed_eq_self fun i => Or.inl rfl
    · rfl
  have htame := eventually_isNearlySymmetricPathFor_family A.isOpen_nearDiagonal A.diagonal_subset
    A.metric_mul_I (D := W) (K := W) (isCompact_Icc.prod isCompact_Icc) Subset.rfl isOpen_ball
    (mem_ball_self hr) (Jt := Jt) ?_ hsmooth ?_ ?_
  rotate_left
  · intro β hβ z hz x v
    simp only [hJt, if_pos hz]
    exact perturbed_sq (hinv β (mem_ball_zero_iff.1 hβ) x) ((hJ z.2).1.1 z.1 hz.1 x) v
  · intro z hz
    rw [h0]
    obtain ⟨hJ1, hJ2, hJ3⟩ := hJ z.2
    obtain ⟨hsq, hcoef⟩ := isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ1
    refine ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2 ⟨fun _ _ => hsq z.1 hz.1,
      fun x₀ => ?_⟩, fun _ _ => hJ2 z.1 hz.1, fun _ _ => hJ3 z.1 hz.1⟩
    exact ((hcoef x₀).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨hz.1, hq.2⟩).congr fun q _ => rfl
  · intro β z x hzx
    rw [h0]
    simp only [hJt]
    split_ifs with hz
    · rcases hzx with h | h
      · exact absurd hz h
      · exact perturbed_eq_self fun i => Or.inr (hY0 i x (subset_closure h))
    · rfl
  obtain ⟨r', hr', htame'⟩ := Metric.eventually_nhds_iff.1 htame
  obtain ⟨h, hh⟩ := exists_isBumpFamily (V := ℝ × ℝ) (isOpen_univ.prod isOpen_Ioo)
    (show 0 < min r r' / 4 by positivity)
  refine ⟨m, Y, min r r' / 4, h, O, ⟨hT, hJ, fun t ht => ?_, fun t ht => ?_, hjoin.contDiffOn, hh,
    hY, hY0, hO, hLO, hspan, fun β hβ => hinv β (by linarith [min_le_left r r']),
    fun β hβ z hz => ?_, by positivity⟩⟩
  · rw [hjoin.eq_bot t ht, hjoin.eq_bot (-T) le_rfl]
  · rw [hjoin.eq_top t ht, hjoin.eq_top T le_rfl]
  · have := htame' (y := β) (by rw [dist_zero_right]; linarith [min_le_right r r']) z hz
    rwa [show Jt β z = perturbed Y β (J z.2 z.1) from if_pos hz] at this

end FloerAnalysis.Continuation
