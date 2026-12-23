/-
Moving curves and the surface that they sweep out.
-/
import Canon.Lemmas.Bordism.Higher.EmbeddingImage

/-!
# Moving curves

Finitely many curves that move smoothly without meeting or stopping sweep out a closed surface in
space and time, submersive over the time, whose slices are the curves.

## Main definitions

* `FieldTheoryResults.FramedCurves.IsMovingSystem p X`: the curves `X i`, of period `p i`, move in this way.
* `FieldTheoryResults.FramedCurves.track X`: the surface.

## Main results

* `FieldTheoryResults.FramedCurves.IsMovingSystem.isSubmersiveOnAt_track`
* `FieldTheoryResults.FramedCurves.IsMovingSystem.continuousOn_track`: functions on the surface.
* `FieldTheoryResults.FramedCurves.IsMovingSystem.exists_isLocalEquation`: the slices.
-/

open Set Filter Topology Function Module
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The curves `X i`, of period `p i`, move without meeting or stopping and leave every ball at
their ends.  A curve of period zero is a line. -/
structure IsMovingSystem (p : ι → ℝ) (X : ι → ℝ × ℝ → E) : Prop where
  contDiff i : ContDiff ℝ ∞ (X i)
  periodic i s t : X i (s, t + p i) = X i (s, t)
  deriv_ne i s t : deriv (fun t => X i (s, t)) t ≠ 0
  eq_of_eq i j s t t' : X i (s, t) = X j (s, t') → i = j ∧ ∃ n : ℤ, t' = t + n * p i
  proper R : ∃ r, ∀ i s t, |s| ≤ R → ‖X i (s, t)‖ ≤ R → ∃ n : ℤ, |t + n * p i| ≤ r

/-- The set that the curves sweep out in space and time. -/
def track (X : ι → ℝ × ℝ → E) : Set (E × ℝ) :=
  {y | ∃ i t, X i (y.2, t) = y.1}

namespace IsMovingSystem

variable {p : ι → ℝ} {X : ι → ℝ × ℝ → E} (h : IsMovingSystem p X)
include h

/-- A whole number of periods does not change the point. -/
theorem add_int_mul (i : ι) (s t : ℝ) (n : ℤ) : X i (s, t + n * p i) = X i (s, t) := by
  have := (show Periodic (fun t => X i (s, t)) (p i) from h.periodic i s).int_mul n t
  exact this

/-- The curves at one time, which do not move. -/
theorem freeze (s₀ : ℝ) : IsMovingSystem p fun i x => X i (s₀, x.2) where
  contDiff i := (h.contDiff i).comp (contDiff_const.prodMk contDiff_snd)
  periodic i _ t := h.periodic i s₀ t
  deriv_ne i _ t := h.deriv_ne i s₀ t
  eq_of_eq i j _ t t' := h.eq_of_eq i j s₀ t t'
  proper R := by
    obtain ⟨r, hr⟩ := h.proper (max R |s₀|)
    exact ⟨r, fun i _ t _ ht => hr i s₀ t (le_max_right _ _) (ht.trans (le_max_left _ _))⟩

/-- Points near a given one come only from parameters near those of the given one. -/
theorem eventually_exists_mem [Finite ι] {y₀ : E × ℝ} {W : ι → Set (ℝ × ℝ)}
    (hW : ∀ i, IsOpen (W i))
    (hy : ∀ i t, X i (y₀.2, t) = y₀.1 → ∃ n : ℤ, (y₀.2, t + n * p i) ∈ W i) :
    ∀ᶠ y in 𝓝 y₀, ∀ i t, X i (y.2, t) = y.1 → ∃ n : ℤ, (y.2, t + n * p i) ∈ W i := by
  obtain ⟨r, hr⟩ := h.proper (max |y₀.2| ‖y₀.1‖ + 1)
  set R := max |y₀.2| ‖y₀.1‖ + 1
  let W' : ι → Set (ℝ × ℝ) := fun i => ⋃ n : ℤ, (fun x : ℝ × ℝ => (x.1, x.2 + n * p i)) ⁻¹' W i
  have hW' : ∀ i, IsOpen (W' i) := fun i => isOpen_iUnion fun n =>
    (hW i).preimage (by fun_prop)
  let K : ι → Set (ℝ × ℝ) := fun i => (Icc (-R) R ×ˢ Icc (-r) r) \ W' i
  have hK : ∀ i, IsCompact (K i) := fun i => (isCompact_Icc.prod isCompact_Icc).diff (hW' i)
  have hcl : IsClosed (⋃ i, (fun x : ℝ × ℝ => (X i x, x.1)) '' K i) :=
    isClosed_iUnion_of_finite fun i => ((hK i).image
      ((h.contDiff i).continuous.prodMk continuous_fst)).isClosed
  have hnot : y₀ ∉ ⋃ i, (fun x : ℝ × ℝ => (X i x, x.1)) '' K i := by
    rintro ⟨_, ⟨i, rfl⟩, ⟨s, t⟩, ⟨-, hx⟩, rfl⟩
    obtain ⟨n, hn⟩ := hy i t rfl
    exact hx (mem_iUnion.2 ⟨n, hn⟩)
  have h1 : ∀ᶠ y : E × ℝ in 𝓝 y₀, |y.2| ≤ R :=
    (continuous_snd.abs.continuousAt.eventually (Iio_mem_nhds (show |y₀.2| < R by
      linarith [le_max_left |y₀.2| ‖y₀.1‖]))).mono fun _ h => le_of_lt h
  have h2 : ∀ᶠ y : E × ℝ in 𝓝 y₀, ‖y.1‖ ≤ R :=
    (continuous_fst.norm.continuousAt.eventually (Iio_mem_nhds (show ‖y₀.1‖ < R by
      linarith [le_max_right |y₀.2| ‖y₀.1‖]))).mono fun _ h => le_of_lt h
  filter_upwards [hcl.isOpen_compl.mem_nhds hnot, h1, h2] with y hy1 hy2 hy3 i t ht
  obtain ⟨n, hn⟩ := hr i y.2 t hy2 (ht ▸ hy3)
  by_contra hcon
  refine hy1 (mem_iUnion.2 ⟨i, (y.2, t + n * p i), ⟨⟨abs_le.1 hy2, abs_le.1 hn⟩, fun hx => ?_⟩,
    Prod.ext ((h.add_int_mul i y.2 t n).trans ht) rfl⟩)
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx
  exact hcon ⟨n + m, by simpa [add_mul, add_assoc] using hm⟩

/-- The track of the curves is closed. -/
theorem isClosed_track [Finite ι] : IsClosed (track X) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
  filter_upwards [h.eventually_exists_mem (W := fun _ => ∅) (fun _ => isOpen_empty)
    fun i t ht => absurd ⟨i, t, ht⟩ hy] with z hz
  rintro ⟨i, t, ht⟩
  exact (hz i t ht).elim fun _ h => h.elim

/-- A function on the track is continuous if it is so in the parameters. -/
theorem continuousOn_track [Finite ι] {G : Type*} [TopologicalSpace G] {F : E × ℝ → G}
    {f : ι → ℝ × ℝ → G} (hf : ∀ i, Continuous (f i)) (hF : ∀ i x, F (X i x, x.1) = f i x) :
    ContinuousOn F (track X) := by
  intro y₀ _ V hV
  obtain ⟨V', hV'V, hV'o, hV'⟩ := mem_nhds_iff.1 hV
  have hFf : ∀ y : E × ℝ, ∀ i t, X i (y.2, t) = y.1 → F y = f i (y.2, t) := fun y i t ht => by
    rw [← hF i (y.2, t), ht]
  have hev := h.eventually_exists_mem (y₀ := y₀) (W := fun i => f i ⁻¹' V')
    (fun i => hV'o.preimage (hf i)) fun i t ht => ⟨0, by simpa [← hFf y₀ i t ht] using hV'⟩
  refine mem_map.2 ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with y hy hyT
  obtain ⟨i, t, ht⟩ := hyT
  obtain ⟨n, hn⟩ := hy i t ht
  refine hV'V (show F y ∈ V' from ?_)
  rw [hFf y i (t + n * p i) ((h.add_int_mul i y.2 t n).trans ht)]
  exact hn

/-- The track is a surface, submersive over the time. -/
theorem isSubmersiveOnAt_track [FiniteDimensional ℝ E] [Finite ι] {y : E × ℝ} (hy : y ∈ track X) :
    HigherBord.IsSubmersiveOnAt 2 (track X) (LinearMap.snd ℝ E ℝ) ⊤ y := by
  obtain ⟨i, t, ht⟩ := hy
  obtain ⟨x, s⟩ := y
  obtain rfl : X i (s, t) = x := ht
  have hi := h.contDiff i
  let Φ : ℝ × ℝ → E × ℝ := fun x => (X i x, x.1)
  have hΦ : ContDiff ℝ ∞ Φ := hi.prodMk contDiff_fst
  have hd : ∀ e : ℝ × ℝ, fderiv ℝ Φ (s, t) e = (fderiv ℝ (X i) (s, t) e, e.1) := fun e => by
    rw [((hi.differentiable (by simp) (s, t)).hasFDerivAt.prodMk hasFDerivAt_fst).fderiv]
    rfl
  have hv : fderiv ℝ (X i) (s, t) (0, 1) ≠ 0 := fun h0 => h.deriv_ne i s t (by
    rw [← h0]
    exact ((hi.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv)
  have huniv : HigherBord.IsSubmersiveOnAt 2 (univ : Set (ℝ × ℝ)) (LinearMap.fst ℝ ℝ ℝ) ⊤
      (s, t) := by
    refine ⟨trivial, 0, fun _ => 0, by simp, ⟨contDiff_const, fun v => ⟨0, Subsingleton.elim _ _⟩,
      univ, isOpen_univ, trivial, by ext; simp⟩, fun _ _ => trivial, fun w _ => ?_⟩
    exact ⟨(w, 0), Subsingleton.elim _ _, rfl⟩
  refine huniv.image (M' := track X) (Φ := Φ) hΦ ((injective_iff_map_eq_zero _).2 fun e he => ?_)
    (.of_forall fun z _ => ⟨i, z.2, rfl⟩) (fun W hW => ?_) fun e => ?_
  · rw [hd] at he
    have h1 : e.1 = 0 := congrArg Prod.snd he
    have h2 : fderiv ℝ (X i) (s, t) e = 0 := congrArg Prod.fst he
    rw [show e = e.2 • (0, 1) by ext <;> simp [h1], map_smul, smul_eq_zero] at h2
    exact Prod.ext h1 (h2.resolve_right hv)
  · classical
    obtain ⟨W', hW'W, hW'o, hW'⟩ := mem_nhds_iff.1 hW
    have hev := h.eventually_exists_mem (y₀ := (X i (s, t), s))
      (W := fun j => if j = i then W' else ∅)
      (fun j => by split_ifs <;> [exact hW'o; exact isOpen_empty]) fun j t' ht' => by
        obtain ⟨rfl, n, hn⟩ := h.eq_of_eq j i s t' t ht'
        exact ⟨n, by simpa [← hn] using hW'⟩
    filter_upwards [hev] with y hy
    rintro ⟨j, t', ht'⟩
    obtain ⟨n, hn⟩ := hy j t' ht'
    by_cases hj : j = i
    · subst hj
      simp only [if_true] at hn
      exact ⟨_, ⟨trivial, hW'W hn⟩, Prod.ext ((h.add_int_mul j y.2 t' n).trans ht') rfl⟩
    · simp [hj] at hn
  · rw [hd]
    rfl

/-- The curves at one time are a submanifold, whose tangent spaces are spanned by the velocities. -/
theorem exists_isLocalEquation [FiniteDimensional ℝ E] [Finite ι] (i : ι) (s t : ℝ) :
    (∃ (c : ℕ) (F : E → Fin c → ℝ), c + 1 = finrank ℝ E ∧
      HigherBord.IsLocalEquation {x | (x, s) ∈ track X} (X i (s, t)) F) ∧
    HigherBord.tangentSpace {x | (x, s) ∈ track X} (X i (s, t)) =
      Submodule.span ℝ {deriv (fun t => X i (s, t)) t} := by
  classical
  let Φ : ℝ → E := fun t => X i (s, t)
  have hΦ : ContDiff ℝ ∞ Φ := (h.contDiff i).comp (contDiff_prodMk_right s)
  have huniv : HigherBord.IsLocalEquation (univ : Set ℝ) t fun _ => (0 : Fin 0 → ℝ) :=
    ⟨contDiff_const, fun v => ⟨0, Subsingleton.elim _ _⟩, univ, isOpen_univ, trivial, by ext; simp⟩
  have hd : ∀ e : ℝ, fderiv ℝ Φ t e = e • deriv Φ t := fun e => by
    rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  have hinj : Injective (fderiv ℝ Φ t) := (injective_iff_map_eq_zero _).2 fun e he => by
    rw [hd, smul_eq_zero] at he
    exact he.resolve_right (h.deriv_ne i s t)
  have h1 : ∀ᶠ z in 𝓝 t, z ∈ univ → Φ z ∈ {x | (x, s) ∈ track X} :=
    .of_forall fun z _ => ⟨i, z, rfl⟩
  have h2 : ∀ W ∈ 𝓝 t, ∀ᶠ y in 𝓝 (Φ t), y ∈ {x | (x, s) ∈ track X} → y ∈ Φ '' (univ ∩ W) := by
    intro W hW
    obtain ⟨W', hW'W, hW'o, hW'⟩ := mem_nhds_iff.1 hW
    have hev := h.eventually_exists_mem (y₀ := (X i (s, t), s))
      (W := fun j => if j = i then univ ×ˢ W' else ∅)
      (fun j => by split_ifs <;> [exact isOpen_univ.prod hW'o; exact isOpen_empty])
      fun j t' ht' => by
        obtain ⟨rfl, n, hn⟩ := h.eq_of_eq j i s t' t ht'
        exact ⟨n, by simpa [← hn] using hW'⟩
    have hc : Tendsto (fun x : E => (x, s)) (𝓝 (Φ t)) (𝓝 (X i (s, t), s)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hc.eventually hev] with y hy
    rintro ⟨j, t', ht'⟩
    obtain ⟨n, hn⟩ := hy j t' ht'
    by_cases hj : j = i
    · subst hj
      simp only [if_true] at hn
      exact ⟨_, ⟨trivial, hW'W hn.2⟩, (h.add_int_mul j s t' n).trans ht'⟩
    · simp [hj] at hn
  refine ⟨?_, ?_⟩
  · obtain ⟨c, F, hc, hF, -⟩ := huniv.exists_image hΦ hinj h1 h2
    exact ⟨c, F, by simpa using hc, hF⟩
  · rw [HigherBord.tangentSpace_image huniv trivial hΦ hinj h1 h2,
      HigherBord.tangentSpace_eq_ker huniv trivial]
    refine Submodule.ext fun v => ⟨?_, fun hv => ?_⟩
    · rintro ⟨e, -, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨e, (hd e).symm⟩
    · obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 hv
      exact ⟨e, Subsingleton.elim _ _, hd e⟩

end IsMovingSystem

end FieldTheoryResults.FramedCurves
