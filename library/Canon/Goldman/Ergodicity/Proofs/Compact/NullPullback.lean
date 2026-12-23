/-
Null conditions on the values of the generators off one handle are null conditions on classes.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.HandleNull
import Canon.Goldman.Ergodicity.Proofs.Compact.SubmersionNull
import Canon.Lemmas.Goldman.Ergodicity.HaarChart
import Canon.Lemmas.Goldman.Symplectic.Parametrization

/-!
# Pullback of null sets along all generators but those of one handle

Where the two letters of a handle fix only the centre infinitesimally, cocycles take arbitrary
values on the other generators.  So a family of representations whose velocities span first
cohomology, moved by conjugations, is a submersion onto the values of these generators, and a
conjugation invariant Haar null condition on them is a null condition on the parameters.

## Main results

* `Goldman.CompactErgodicity.exists_cocycle_off_handle`: arbitrary values off the handle.
* `Goldman.CompactErgodicity.measure_setOf_genValues_mem_eq_zero`: the null condition.
-/

open Filter Function MeasureTheory Module Set LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement ENNReal

noncomputable section

namespace Goldman.CompactErgodicity

/-- The generators outside one handle. -/
abbrev OffHandle {g : ℕ} (j : Fin g) : Type :=
  {s : Fin g ⊕ Fin g // Sum.elim id id s ≠ j}

/-- **Arbitrary values off one handle.** If what the handle fixes is fixed by all generators,
every assignment of values to the other generators extends to a cocycle. -/
theorem exists_cocycle_off_handle {g : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ρ : Representation ℝ (SurfaceGroup g) V}
    {B : LinearMap.BilinForm ℝ V} (hB : ∀ k x y, B (ρ k x) (ρ k y) = B x y) (hsym : B.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) {j : Fin g}
    (hfix : LinearMap.ker (handleDefect ρ (surfaceA g j) (surfaceB g j)) ≤
      fixedSpace ρ (surfaceA g) (surfaceB g))
    (w : OffHandle j → V) :
    ∃ u : SurfaceGroup g → V, (∀ a b, u (a * b) = u a + ρ a (u b)) ∧
      ∀ s : OffHandle j, u (PresentedGroup.of s.1) = w s := by
  classical
  let ξ₀ : (Fin g → V) × (Fin g → V) :=
    (fun i => if h : i ≠ j then w ⟨.inl i, h⟩ else 0,
      fun i => if h : i ≠ j then w ⟨.inr i, h⟩ else 0)
  set P := commutatorPrefix (surfaceA g) (surfaceB g) j
  set r := relatorDifferential ρ (surfaceA g) (surfaceB g) ξ₀
  have hnd := nondegenerate_of_pos hpos
  obtain ⟨p, hp⟩ : ρ P⁻¹ (-r) ∈
      LinearMap.range (handleMap ρ (surfaceA g j) (surfaceB g j)) := by
    rw [range_handleMap hB hsym hpos, LinearMap.BilinForm.mem_orthogonal_iff]
    intro h hh
    have hh' := hfix hh
    show B h (ρ P⁻¹ (-r)) = 0
    rw [← apply_left_eq hB, apply_eq_of_mem_closure hh' (commutatorPrefix_mem_closure _),
      map_neg, neg_eq_zero, ← hsym.eq]
    rw [← orthogonal_range_relatorDifferential hB hnd,
      LinearMap.BilinForm.mem_orthogonal_iff] at hh'
    exact hh' r (LinearMap.mem_range_self _ _)
  obtain ⟨u, hu, huv⟩ := exists_surfaceCocycle (ρ := ρ)
    (ξ₀ + (Pi.single j p.1, Pi.single j p.2)) (by
    rw [map_add, relatorDifferential_single, hp, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply, add_neg_cancel])
  refine ⟨u, hu, fun ⟨s, hs⟩ => ?_⟩
  rcases s with i | i
  · have hi : i ≠ j := hs
    exact (huv i).1.trans (by simp [ξ₀, hi])
  · have hi : i ≠ j := hs
    exact (huv i).2.trans (by simp [ξ₀, hi])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
  {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  {B : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hpos : ∀ a : E, a ≠ 0 → 0 < B a a)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
  [BorelSpace P] {ρ : P → (π →* G)}

omit [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] in
include e hB hsym hpos in
/-- The family moved by conjugations is a submersion onto the values off the handle. -/
theorem surjective_fderiv_offHandle {x : P}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) x)
    (hspan : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ x a) (u b)) →
      ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) x v +
        (z - chartAd 𝓘(ℝ, E) (ρ x γ) z))
    {j : Fin g} (hfix : ∀ η, chartAd 𝓘(ℝ, E) (ρ x (e.symm (surfaceA g j))) η = η →
      chartAd 𝓘(ℝ, E) (ρ x (e.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) :
    ContDiffAt ℝ ∞ (fun (w : E × P) (s : OffHandle j) =>
      genCoord (𝕜 := ℝ) (E := E) e (genValues e (ρ x))
        (conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2)) s.1) (origin 𝓘(ℝ, E) G, x) ∧
      Surjective (fderiv ℝ (fun (w : E × P) (s : OffHandle j) =>
        genCoord (𝕜 := ℝ) (E := E) e (genValues e (ρ x))
          (conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2)) s.1) (origin 𝓘(ℝ, E) G, x)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set o := origin 𝓘(ℝ, E) G
  let fam : E × P → (π →* G) := fun w => conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2)
  have hfam0 : fam (o, x) = ρ x := by simp [fam, o, conjHom_one]
  have hp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (param 𝓘(ℝ, E) G) o :=
    contMDiffAt_param 𝓘(ℝ, E) (mem_extChartAt_target (1 : G))
  have hk : ContMDiffAt 𝓘(ℝ, E × P) 𝓘(ℝ, E) ∞ (fun w : E × P => param 𝓘(ℝ, E) G w.1) (o, x) :=
    ContMDiffAt.comp (o, x) (g := param 𝓘(ℝ, E) G) (f := Prod.fst) hp
      contDiff_fst.contDiffAt.contMDiffAt
  have hρ2 : ∀ γ, ContMDiffAt 𝓘(ℝ, E × P) 𝓘(ℝ, E) ∞ (fun w : E × P => ρ w.2 γ) (o, x) :=
    fun γ => ContMDiffAt.comp (o, x) (g := fun q => ρ q γ) (f := Prod.snd) (hρ γ)
      contDiff_snd.contDiffAt.contMDiffAt
  have hfam : ∀ γ, ContMDiffAt 𝓘(ℝ, E × P) 𝓘(ℝ, E) ∞ (fun w => fam w γ) (o, x) :=
    fun γ => (hk.mul (hρ2 γ)).mul hk.inv
  have hc : ContDiffAt ℝ ∞ (fun w => genCoord (𝕜 := ℝ) (E := E) e (genValues e (ρ x)) (fam w))
      (o, x) := by
    simpa only [hfam0] using contDiffAt_genCoord (𝕜 := ℝ) (E := E) e hfam
  refine ⟨contDiffAt_pi.2 fun s => contDiffAt_pi.1 hc s.1, fun η => ?_⟩
  -- a cocycle with the prescribed values
  obtain ⟨u₀, hu₀, huw⟩ := exists_cocycle_off_handle (ρ := adjointSurfaceRep (ρ x) e (E := E))
    (B := B.toBilinForm) (fun k a b => hB _ a b) (LinearMap.BilinForm.isSymm_def.2 hsym) hpos
    (fun h hh => mem_fixedSpace.2 fun i => by
      obtain ⟨h1, h2⟩ := mem_ker_handleDefect.1 hh
      have hc := hfix h h1 h2
      exact ⟨chartAd_apply_of_mem_centerSubmodule _ hc _,
        chartAd_apply_of_mem_centerSubmodule _ hc _⟩)
    fun s : OffHandle j => chartAd 𝓘(ℝ, E) (genValues e (ρ x) s.1) (η s)
  obtain ⟨v, z, hvz⟩ := hspan (fun γ => u₀ (e γ)) fun a b => by simp [hu₀, adjointSurfaceRep]
  refine ⟨(z, v), funext fun s => ?_⟩
  rw [fderiv_pi fun s : OffHandle j =>
    (contDiffAt_pi.1 hc s.1).differentiableAt (by simp)]
  show fderiv ℝ (fun w => genCoord (𝕜 := ℝ) (E := E) e (genValues e (ρ x)) (fam w) s.1) (o, x)
    (z, v) = η s
  have h1 := fderiv_genCoord e hfam (z, v) s.1
  rw [hfam0] at h1
  rw [fderiv_apply (hc.differentiableAt (by simp))]
  show fderiv ℝ (fun w => genCoord (𝕜 := ℝ) (E := E) e (genValues e (ρ x)) (fam w)) (o, x) (z, v)
    s.1 = η s
  have hkd : rightLogDeriv 𝓘(ℝ, E) (fun w : E × P => param 𝓘(ℝ, E) G w.1) (o, x) (z, v) = z := by
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := param 𝓘(ℝ, E) G) (f := Prod.fst) (q := (o, x)) hp
      differentiableAt_fst]
    have h0 : logDeriv 𝓘(ℝ, E) (param 𝓘(ℝ, E) G) o = ContinuousLinearMap.id ℝ E :=
      chartLogDeriv_origin 𝓘(ℝ, E) G
    simp [fderiv_fst, rightLogDeriv, o, h0]
  have hρd : ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun w : E × P => ρ w.2 γ) (o, x) (z, v) =
      rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) x v := fun γ => by
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := fun q => ρ q γ) (f := Prod.snd) (q := (o, x)) (hρ γ)
      differentiableAt_snd]
    simp [fderiv_snd]
  have hu : u₀ (PresentedGroup.of s.1) = rightLogDeriv 𝓘(ℝ, E)
      (fun w : E × P => fam w (e.symm (PresentedGroup.of s.1))) (o, x) (z, v) := by
    have h := rightLogDeriv_conjHom (ρ := fun w : E × P => ρ w.2) hk hρ2
      (e.symm (PresentedGroup.of s.1)) (z, v)
    rw [h, hkd, hρd, show param 𝓘(ℝ, E) G ((o, x) : E × P).1 = 1 from param_origin _,
      conjHom_one, chartAd_one, ContinuousLinearMap.id_apply]
    have h' := hvz (e.symm (PresentedGroup.of s.1))
    rw [e.apply_symm_apply] at h'
    rw [h']
    abel
  rw [huw, h1] at hu
  have := congrArg (chartAd 𝓘(ℝ, E) (genValues e (ρ x) s.1)⁻¹) hu
  simpa [← ContinuousLinearMap.comp_apply, ← chartAd_mul, genValues] using this.symm

include e hB hsym hpos in
/-- **Null conditions off one handle are null.**  In a smooth family of representations, the
parameters at which the velocities span first cohomology, the letters of the handle `j` fix only
the centre, and the values of the other generators lie in a conjugation invariant Haar null set
form a null set. -/
theorem measure_setOf_genValues_mem_eq_zero (μG : Measure G) [μG.IsHaarMeasure] (μ : Measure P)
    [μ.IsAddHaarMeasure] {V : Set P}
    (hρ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) y) (j : Fin g)
    {N : Set (OffHandle j → G)} (hN : Measure.pi (fun _ : OffHandle j => μG) N = 0)
    (hNinv : ∀ (k : G), ∀ f ∈ N, (fun s => k * f s * k⁻¹) ∈ N) :
    μ {y ∈ V | (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) →
        ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) y v +
          (z - chartAd 𝓘(ℝ, E) (ρ y γ) z)) ∧
      (∀ η, chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceA g j))) η = η →
        chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      (fun s : OffHandle j => genValues e (ρ y) s.1) ∈ N} = 0 := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : ProperSpace P := FiniteDimensional.proper_real P
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  borelize E
  let volE : Measure E := Measure.addHaar
  obtain ⟨O, hO, hO0, hOt, a, b, ha, -, -, -, hab⟩ := exists_haar_pi_chart μG volE
  refine measure_null_of_locally_null _ fun x ⟨hxV, hspan, hfix, _⟩ => ?_
  obtain ⟨hc, hsurj⟩ := surjective_fderiv_offHandle e hB hsym hpos (hρ x hxV) hspan hfix
  set o := origin 𝓘(ℝ, E) G
  set Φ := fun (w : E × P) (s : OffHandle j) => genCoord (𝕜 := ℝ) (E := E) e (genValues e (ρ x))
    (conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2)) s.1 with hΦ
  obtain ⟨W, hWo, hW, hnull⟩ := exists_nhds_null_iff_of_surjective_fderiv (volE.prod μ)
    (Measure.pi fun _ : OffHandle j => volE) (hc.of_le (by simp)) hsurj
  -- the null set of coordinates
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  set box := univ.pi fun _ : OffHandle j => O
  set mv : (OffHandle j → E) → OffHandle j → G :=
    fun ξ s => genValues e (ρ x) s.1 * param 𝓘(ℝ, E) G (ξ s)
  have hbox : IsOpen box := isOpen_set_pi finite_univ fun _ _ => hO
  have hmv : ContinuousOn mv box := continuousOn_pi.2 fun s => continuousOn_const.mul
    ((continuousOn_extChartAt_symm (1 : G)).comp (continuous_apply s).continuousOn
      fun ξ hξ => hOt (hξ s (mem_univ s)))
  set T := box ∩ mv ⁻¹' N'
  have hTm : MeasurableSet T := by
    convert hbox.measurableSet.subtype_image (hmv.domRestrict.measurable hN'm) using 1
    ext ξ
    simp [T, domRestrict_apply, and_comm]
  have hT0 : Measure.pi (fun _ : OffHandle j => volE) T = 0 := by
    have h := (hab (OffHandle j) (fun s => genValues e (ρ x) s.1) T inter_subset_left hTm).1
    rw [measure_mono_null (s := (fun ξ i => genValues e (ρ x) i.1 * param 𝓘(ℝ, E) G (ξ i)) '' T)
      (image_subset_iff.2 fun ξ hξ => hξ.2) hN'0] at h
    exact (mul_eq_zero.1 (le_antisymm h zero_le)).resolve_left (pow_ne_zero _ ha)
  -- near the point the conjugates are read in the coordinates
  have hΦ0 : Φ (o, x) = fun _ => o := funext fun s => by
    show chart 𝓘(ℝ, E) G ((genValues e (ρ x) s.1)⁻¹ *
      (param 𝓘(ℝ, E) G o * genValues e (ρ x) s.1 * (param 𝓘(ℝ, E) G o)⁻¹)) = o
    rw [show param 𝓘(ℝ, E) G o = 1 from param_origin _]
    simp only [one_mul, inv_one, mul_one, inv_mul_cancel]
    rfl
  have hev : ∀ᶠ w in 𝓝 (o, x), w ∈ W ∧ Φ w ∈ box ∧
      ∀ s : OffHandle j, (genValues e (ρ x) s.1)⁻¹ *
        genValues e (conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2)) s.1 ∈
          (extChartAt 𝓘(ℝ, E) (1 : G)).source := by
    refine Eventually.and (hWo.mem_nhds hW) (Eventually.and (hc.continuousAt.eventually
      (hbox.mem_nhds (by rw [hΦ0]; exact fun s _ => hO0))) ?_)
    refine eventually_all.2 fun s => ?_
    have hp : ContinuousAt (fun w : E × P => param 𝓘(ℝ, E) G w.1) (o, x) :=
      ContinuousAt.comp (g := param 𝓘(ℝ, E) G) (f := Prod.fst) (x := (o, x))
        (contMDiffAt_param 𝓘(ℝ, E) (mem_extChartAt_target (1 : G))).continuousAt continuousAt_fst
    have hq : ContinuousAt (fun w : E × P => ρ w.2 (e.symm (PresentedGroup.of s.1))) (o, x) :=
      ContinuousAt.comp (g := fun y => ρ y (e.symm (PresentedGroup.of s.1))) (f := Prod.snd)
        (x := (o, x)) (hρ x hxV _).continuousAt continuousAt_snd
    refine ((continuousAt_const.mul ((hp.mul hq).mul hp.inv))).eventually
      ((isOpen_extChartAt_source (1 : G)).mem_nhds ?_)
    simp [genValues, o]
  obtain ⟨A, hA, Q, hQ, hAQ⟩ := mem_nhds_prod_iff.1 hev
  set S := {y ∈ Q | (fun s : OffHandle j => genValues e (ρ y) s.1) ∈ N} with hS
  refine ⟨_, inter_mem_nhdsWithin _ hQ,
    measure_mono_null (t := S) (fun y hy => ⟨hy.2, hy.1.2.2.2⟩) ?_⟩
  have hsub : A ×ˢ S ⊆ W ∩ Φ ⁻¹' T := by
    rintro ⟨X, y⟩ ⟨hX, hyQ, hyN⟩
    obtain ⟨hw, hbox', hsrc⟩ := hAQ (mk_mem_prod hX hyQ)
    refine ⟨hw, hbox', hNN' ?_⟩
    have : mv (Φ (X, y)) = fun s => param 𝓘(ℝ, E) G X * genValues e (ρ y) s.1 *
        (param 𝓘(ℝ, E) G X)⁻¹ := funext fun s => by
      show genValues e (ρ x) s.1 * param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G _) = _
      rw [show param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G ((genValues e (ρ x) s.1)⁻¹ *
          genValues e (conjHom (param 𝓘(ℝ, E) G X) (ρ y)) s.1)) = _ from
        (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv (hsrc s), mul_inv_cancel_left]
      rfl
    show mv (Φ (X, y)) ∈ N
    rw [this]
    exact hNinv _ _ hyN
  have h0 := measure_mono_null hsub (((hnull W subset_rfl hWo).2 T).1 hT0)
  rw [Measure.prod_prod, mul_eq_zero] at h0
  exact h0.resolve_left (Measure.measure_pos_of_mem_nhds volE hA).ne'

end Goldman.CompactErgodicity
