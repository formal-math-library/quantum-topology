/-
Parameters at which a curve value is singular have null projections.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.NullPullback
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets.Preimage

/-!
# Singular curve values in a family of representations

Where the velocities of a family span first cohomology and one handle fixes only the centre, the
family moved by conjugations is a submersion onto the value of any generator off that handle.  So
the parameters with singular value, times the conjugations, are covered from dimension three less
than that of the product, and as singularity is invariant under conjugation, their linear
projections to spaces of dimension at most two less are null: almost every line misses them.

## Main results

* `Goldman.CompactErgodicity.surjective_rightLogDeriv_conjGen`: the submersion.
* `Goldman.CompactErgodicity.measure_image_singular_genValue_eq_zero`: the null projections.
-/

open Filter Function MeasureTheory Module Set LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  {B : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hpos : ∀ a : E, a ≠ 0 → 0 < B a a)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ρ : P → (π →* G)}

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ P] in
include e hB hsym hpos in
/-- **The submersion.** Moved by conjugations, the family moves the value of a generator off a
handle that fixes only the centre in every direction. -/
theorem surjective_rightLogDeriv_conjGen {x : P}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) x)
    (hspan : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ x a) (u b)) →
      ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) x v +
        (z - chartAd 𝓘(ℝ, E) (ρ x γ) z))
    {j : Fin g} (hfix : ∀ η, chartAd 𝓘(ℝ, E) (ρ x (e.symm (surfaceA g j))) η = η →
      chartAd 𝓘(ℝ, E) (ρ x (e.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G)
    (s : OffHandle j) :
    Surjective (rightLogDeriv 𝓘(ℝ, E) (fun w : E × P =>
      conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2) (e.symm (PresentedGroup.of s.1)))
      (origin 𝓘(ℝ, E) G, x)) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro η
  set o := origin 𝓘(ℝ, E) G
  set γ := e.symm (PresentedGroup.of s.1)
  obtain ⟨u₀, hu₀, huw⟩ := exists_cocycle_off_handle (ρ := adjointSurfaceRep (ρ x) e (E := E))
    (B := B.toBilinForm) (fun k a b => hB _ a b) (LinearMap.BilinForm.isSymm_def.2 hsym) hpos
    (fun h hh => mem_fixedSpace.2 fun i => by
      obtain ⟨h1, h2⟩ := mem_ker_handleDefect.1 hh
      have hc := hfix h h1 h2
      exact ⟨chartAd_apply_of_mem_centerSubmodule _ hc _,
        chartAd_apply_of_mem_centerSubmodule _ hc _⟩)
    (Pi.single s η)
  obtain ⟨v, z, hvz⟩ := hspan (fun γ => u₀ (e γ)) fun a b => by simp [hu₀, adjointSurfaceRep]
  have hp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (param 𝓘(ℝ, E) G) o :=
    contMDiffAt_param 𝓘(ℝ, E) (mem_extChartAt_target (1 : G))
  have hk : ContMDiffAt 𝓘(ℝ, E × P) 𝓘(ℝ, E) ∞ (fun w : E × P => param 𝓘(ℝ, E) G w.1) (o, x) :=
    ContMDiffAt.comp (o, x) (g := param 𝓘(ℝ, E) G) (f := Prod.fst) hp
      contDiff_fst.contDiffAt.contMDiffAt
  have hρ2 : ∀ γ, ContMDiffAt 𝓘(ℝ, E × P) 𝓘(ℝ, E) ∞ (fun w : E × P => ρ w.2 γ) (o, x) :=
    fun γ => ContMDiffAt.comp (o, x) (g := fun q => ρ q γ) (f := Prod.snd) (hρ γ)
      contDiff_snd.contDiffAt.contMDiffAt
  refine ⟨(z, v), ?_⟩
  have hkd : rightLogDeriv 𝓘(ℝ, E) (fun w : E × P => param 𝓘(ℝ, E) G w.1) (o, x) (z, v) = z := by
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := param 𝓘(ℝ, E) G) (f := Prod.fst) (q := (o, x)) hp
      differentiableAt_fst]
    have h0 : logDeriv 𝓘(ℝ, E) (param 𝓘(ℝ, E) G) o = ContinuousLinearMap.id ℝ E :=
      chartLogDeriv_origin 𝓘(ℝ, E) G
    simp [fderiv_fst, rightLogDeriv, o, h0]
  have hρd : rightLogDeriv 𝓘(ℝ, E) (fun w : E × P => ρ w.2 γ) (o, x) (z, v) =
      rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) x v := by
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := fun q => ρ q γ) (f := Prod.snd) (q := (o, x)) (hρ γ)
      differentiableAt_snd]
    simp [fderiv_snd]
  rw [rightLogDeriv_conjHom (ρ := fun w : E × P => ρ w.2) hk hρ2 γ (z, v), hkd, hρd,
    show param 𝓘(ℝ, E) G ((o, x) : E × P).1 = 1 from param_origin _, conjHom_one, chartAd_one,
    ContinuousLinearMap.id_apply]
  have h := hvz γ
  rw [show e γ = PresentedGroup.of s.1 from e.apply_symm_apply _, huw, Pi.single_eq_same] at h
  rw [h]
  abel

omit [T2Space G] [CompactSpace G] [ConnectedSpace G] in
/-- Near a point where it is onto, the velocity of a smooth map is onto. -/
theorem eventually_surjective_rightLogDeriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {y : X → G} {p : X} (hy : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ y q)
    (hsurj : Surjective (rightLogDeriv 𝓘(ℝ, E) y p)) :
    ∀ᶠ q in 𝓝 p, Surjective (rightLogDeriv 𝓘(ℝ, E) y q) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨R, hR⟩ := (rightLogDeriv 𝓘(ℝ, E) y p).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  let S : X → E →L[ℝ] E := fun q => rightLogDeriv 𝓘(ℝ, E) y q ∘L LinearMap.toContinuousLinearMap R
  have hS : ContinuousAt S p :=
    (((contDiffAt_chartAd 𝓘(ℝ, E) hy.self_of_nhds).clm_comp
      (contDiffAt_logDeriv 𝓘(ℝ, E) hy.self_of_nhds)).continuousAt).clm_comp continuousAt_const
  have hSp : S p = 1 := ContinuousLinearMap.ext fun v => LinearMap.congr_fun hR v
  have hopen : IsOpen {T : E →L[ℝ] E | IsUnit T} := Units.isOpen (R := E →L[ℝ] E)
  filter_upwards [hS.preimage_mem_nhds (hopen.mem_nhds (by rw [hSp]; exact isUnit_one))] with q hq
  intro η
  obtain ⟨T, hT⟩ := hq
  exact ⟨R ((↑T⁻¹ : E →L[ℝ] E) η), show S q ((↑T⁻¹ : E →L[ℝ] E) η) = η by
    rw [← hT, ← mul_apply_eq_comp, T.mul_inv, one_apply_eq_self]⟩

include e hB hsym hpos in
/-- **Singular values have null projections.**  In a smooth family of representations, the
parameters at which the velocities span first cohomology, the handle `j` fixes only the centre
and the value of a given other generator is singular have null image under every linear map to a
space of dimension at least that of the parameters less two. -/
theorem measure_image_singular_genValue_eq_zero {V : Set P} (hV : IsOpen V)
    (hρ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) y) {j : Fin g}
    (s : OffHandle j) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [ν.IsAddHaarMeasure] (L : P →L[ℝ] Y)
    (hdim : finrank ℝ P ≤ finrank ℝ Y + 2) :
    ν (L '' {y ∈ V |
      (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) →
        ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) y v +
          (z - chartAd 𝓘(ℝ, E) (ρ y γ) z)) ∧
      (∀ η, chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceA g j))) η = η →
        chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      ∃ a b, chartAd 𝓘(ℝ, E) (genValues e (ρ y) s.1) a = a ∧
        chartAd 𝓘(ℝ, E) (genValues e (ρ y) s.1) b = b ∧
          structureForm 𝓘(ℝ, E) G a b ≠ 0}) = 0 := by
  set T := {y ∈ V |
      (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) →
        ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) y v +
          (z - chartAd 𝓘(ℝ, E) (ρ y γ) z)) ∧
      (∀ η, chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceA g j))) η = η →
        chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      ∃ a b, chartAd 𝓘(ℝ, E) (genValues e (ρ y) s.1) a = a ∧
        chartAd 𝓘(ℝ, E) (genValues e (ρ y) s.1) b = b ∧
          structureForm 𝓘(ℝ, E) G a b ≠ 0} with hT
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : ProperSpace P := FiniteDimensional.proper_real P
  borelize E
  let volE : Measure E := Measure.addHaar
  set o := origin 𝓘(ℝ, E) G
  let Ψ : E × P → G := fun w =>
    conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2) (e.symm (PresentedGroup.of s.1))
  have key : ∀ x ∈ T, ∃ Q ∈ 𝓝 x, ν (L '' (T ∩ Q)) = 0 := by
    rintro x ⟨hxV, hspan, hfix, a, b, -, -, hab⟩
    have hd : 1 ≤ finrank ℝ E := by
      by_contra hd
      have : Subsingleton E := finrank_zero_iff.1 (by omega : finrank ℝ E = 0)
      exact hab (Subsingleton.elim _ _)
    have hsurj : Surjective (rightLogDeriv 𝓘(ℝ, E) Ψ (o, x)) :=
      surjective_rightLogDeriv_conjGen e hB hsym hpos (hρ x hxV) hspan hfix s
    have hsm : ∀ w ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target ×ˢ V,
        ContMDiffAt 𝓘(ℝ, E × P) 𝓘(ℝ, E) ∞ Ψ w := fun w hw => by
      have h1 : ContMDiffAt 𝓘(ℝ, E × P) 𝓘(ℝ, E) ∞ (fun w : E × P => param 𝓘(ℝ, E) G w.1) w :=
        ContMDiffAt.comp w (g := param 𝓘(ℝ, E) G) (f := Prod.fst)
          (contMDiffAt_param 𝓘(ℝ, E) hw.1) contDiff_fst.contDiffAt.contMDiffAt
      exact (h1.mul (ContMDiffAt.comp w (g := fun q => ρ q (e.symm (PresentedGroup.of s.1)))
        (f := Prod.snd) (hρ _ hw.2 _) contDiff_snd.contDiffAt.contMDiffAt)).mul h1.inv
    have hW₀ : (extChartAt 𝓘(ℝ, E) (1 : G)).target ×ˢ V ∈ 𝓝 (o, x) :=
      ((isOpen_extChartAt_target (1 : G)).prod hV).mem_nhds ⟨mem_extChartAt_target 1, hxV⟩
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 ((eventually_surjective_rightLogDeriv
      (Eventually.mono hW₀ hsm) hsurj).and hW₀)
    obtain ⟨f, D, hfD, hcov⟩ := exists_cover_singular_values B hB hpos hWo (φ := Ψ)
      (fun w hw => ((hsm w (hW w hw).2).of_le (WithTop.coe_le_coe.2 le_top)).contMDiffWithinAt)
      fun w hw => (hW w hw).1
    obtain ⟨A, hA, Q, hQ, hAQ⟩ := mem_nhds_prod_iff.1 (hWo.mem_nhds hxW)
    refine ⟨Q, hQ, ?_⟩
    set LL := (ContinuousLinearMap.id ℝ E).prodMap L
    have hsub : A ×ˢ (T ∩ Q) ⊆ ⋃ i, f i '' D i := by
      rintro ⟨X, y⟩ ⟨hX, ⟨-, -, -, a', b', ha, hb, hne⟩, hyQ⟩
      refine hcov ⟨hAQ (mk_mem_prod hX hyQ), ?_⟩
      set k := param 𝓘(ℝ, E) G X
      have hconj : ∀ c, chartAd 𝓘(ℝ, E) (genValues e (ρ y) s.1) c = c →
          chartAd 𝓘(ℝ, E) (Ψ (X, y)) (chartAd 𝓘(ℝ, E) k c) = chartAd 𝓘(ℝ, E) k c := fun c hc => by
        show chartAd 𝓘(ℝ, E) (k * genValues e (ρ y) s.1 * k⁻¹) _ = _
        rw [chartAd_mul, chartAd_mul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply,
          show chartAd 𝓘(ℝ, E) k⁻¹ (chartAd 𝓘(ℝ, E) k c) = c by
            simpa using chartAd_apply_inv 𝓘(ℝ, E) k⁻¹ c, hc]
      refine ⟨_, _, hconj _ ha, hconj _ hb, ?_⟩
      rw [← chartAd_structureForm]
      intro h
      have h' := congrArg (chartAd 𝓘(ℝ, E) k⁻¹) h
      rw [map_zero, show chartAd 𝓘(ℝ, E) k⁻¹ (chartAd 𝓘(ℝ, E) k
        (structureForm 𝓘(ℝ, E) G a' b')) = structureForm 𝓘(ℝ, E) G a' b' by
          simpa using chartAd_apply_inv 𝓘(ℝ, E) k⁻¹ (structureForm 𝓘(ℝ, E) G a' b')] at h'
      exact hne h'
    have h0 : (volE.prod ν) (A ×ˢ (L '' (T ∩ Q))) = 0 := by
      refine measure_mono_null ?_ (measure_image_eq_zero_of_subset_iUnion_image (μ := volE.prod ν)
        (P := EuclideanSpace ℝ (Fin (finrank ℝ (E × P) - 3))) (I := 𝓘(ℝ, E × P))
        (by rw [finrank_euclideanSpace_fin, finrank_prod, finrank_prod]; omega)
        (fun i => (hfD i).1) (fun i => contMDiffOn_iff_contDiffOn.2 (hfD i).2)
        isOpen_univ (g := LL) LL.contDiff.contMDiff.contMDiffOn (subset_univ _) hsub)
      rintro ⟨X, _⟩ ⟨hX, y, hy, rfl⟩
      exact ⟨(X, y), ⟨hX, hy⟩, rfl⟩
    rw [Measure.prod_prod, mul_eq_zero] at h0
    exact h0.resolve_left (Measure.measure_pos_of_mem_nhds volE hA).ne'
  choose! Q hQ hnull using key
  obtain ⟨t, htT, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := Q) (s := T)
    fun x hx => mem_nhdsWithin_of_mem_nhds (hQ x hx)
  refine measure_mono_null (t := ⋃ x ∈ t, L '' (T ∩ Q x)) ?_
    ((measure_biUnion_null_iff htc).2 fun x hx => hnull x (htT hx))
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  exact mem_iUnion₂.2 ⟨x, hx, y, ⟨hy, hyx⟩, rfl⟩

end Goldman.CompactErgodicity
