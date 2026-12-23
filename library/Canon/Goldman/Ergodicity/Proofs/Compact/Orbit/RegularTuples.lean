/-
Parameters at which the commutator of a handle is a critical value form a null set.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.HandleDifferential
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SingularSmall
import Canon.Goldman.Ergodicity.Proofs.Compact.SmoothExponential
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.CriticalValues

/-!
# Regular tuples of commutators

In a family of representations whose velocities span first cohomology the commutator of a handle
that fixes only central vectors, moved by conjugations and central exponentials, is a submersion
as soon as another handle fixes only central vectors.  The critical values of the commutator have
codimension one and are kept by both motions, so the parameters at which the commutator of the
handle is a critical value form a null set: almost every tuple of commutators is regular.

## Main results

* `Goldman.CompactErgodicity.Orbit.surjective_rightLogDeriv_conjCommutator`: the submersion.
* `Goldman.CompactErgodicity.Orbit.measure_setOf_criticalValue_eq_zero`: the null set.
-/

open Filter Function MeasureTheory Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  {B : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hpos : ∀ a : E, a ≠ 0 → 0 < B a a)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {ρ : P → (π →* G)}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
/-- The critical condition is kept by conjugation and by elements acting trivially. -/
theorem criticalValue_conj_mul {a b k : G} {η : E} (hne : ∃ u, structureForm 𝓘(ℝ, E) G η u ≠ 0)
    (ha : chartAd 𝓘(ℝ, E) a η = η) (hb : chartAd 𝓘(ℝ, E) b η = η)
    (hk : chartAd 𝓘(ℝ, E) k = chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * b⁻¹)) {z h : G}
    (hz : chartAd 𝓘(ℝ, E) z = ContinuousLinearMap.id ℝ E) :
    ∃ (a' b' : G) (η' : E), (∃ u, structureForm 𝓘(ℝ, E) G η' u ≠ 0) ∧
      chartAd 𝓘(ℝ, E) a' η' = η' ∧ chartAd 𝓘(ℝ, E) b' η' = η' ∧
      chartAd 𝓘(ℝ, E) (z * (h * k * h⁻¹)) = chartAd 𝓘(ℝ, E) (a' * b' * a'⁻¹ * b'⁻¹) := by
  have hl : ∀ v : E, chartAd 𝓘(ℝ, E) h⁻¹ (chartAd 𝓘(ℝ, E) h v) = v := fun v => by
    simpa using chartAd_apply_inv 𝓘(ℝ, E) h⁻¹ v
  have hfix : ∀ c : G, chartAd 𝓘(ℝ, E) c η = η →
      chartAd 𝓘(ℝ, E) (h * c * h⁻¹) (chartAd 𝓘(ℝ, E) h η) = chartAd 𝓘(ℝ, E) h η := fun c hc => by
    rw [chartAd_mul, chartAd_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hl, hc]
  obtain ⟨u, hu⟩ := hne
  refine ⟨h * a * h⁻¹, h * b * h⁻¹, chartAd 𝓘(ℝ, E) h η,
    ⟨chartAd 𝓘(ℝ, E) h u, fun h0 => hu ?_⟩, hfix a ha, hfix b hb, ?_⟩
  · rw [← chartAd_structureForm] at h0
    rw [← hl (structureForm 𝓘(ℝ, E) G η u), h0, map_zero]
  · rw [show h * a * h⁻¹ * (h * b * h⁻¹) * (h * a * h⁻¹)⁻¹ * (h * b * h⁻¹)⁻¹ =
      h * (a * b * a⁻¹ * b⁻¹) * h⁻¹ by group, chartAd_mul, hz, ContinuousLinearMap.id_comp,
      chartAd_mul, chartAd_mul, hk, ← chartAd_mul, ← chartAd_mul]

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] [ConnectedSpace G] [MeasurableSpace P]
  [BorelSpace P] [FiniteDimensional ℝ P] in
/-- The commutator of a handle, moved by a conjugation and by a central exponential, is smooth. -/
theorem contMDiffAt_conjCommutator {ex : E → G} (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex)
    {Z : Submodule ℝ E} (i : Fin g) {w : E × Z × P}
    (hX : w.1 ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target)
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) w.2.2) :
    ContMDiffAt 𝓘(ℝ, E × Z × P) 𝓘(ℝ, E) ∞ (fun w : E × Z × P => ex (w.2.1 : E) *
      ⁅conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2.2) (e.symm (PresentedGroup.of (.inl i))),
        conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2.2) (e.symm (PresentedGroup.of (.inr i)))⁆) w := by
  have hk : ContMDiffAt 𝓘(ℝ, E × Z × P) 𝓘(ℝ, E) ∞
      (fun w : E × Z × P => param 𝓘(ℝ, E) G w.1) w :=
    ContMDiffAt.comp w (g := param 𝓘(ℝ, E) G) (f := Prod.fst)
      (contMDiffAt_param 𝓘(ℝ, E) hX) contDiff_fst.contDiffAt.contMDiffAt
  have hval : ∀ γ, ContMDiffAt 𝓘(ℝ, E × Z × P) 𝓘(ℝ, E) ∞
      (fun w : E × Z × P => conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2.2) γ) w := fun γ =>
    (hk.mul (ContMDiffAt.comp w (g := fun q => ρ q γ) (f := fun w : E × Z × P => w.2.2) (hρ γ)
      (contDiff_snd.comp contDiff_snd).contDiffAt.contMDiffAt)).mul hk.inv
  simp only [commutatorElement_def]
  exact ((hexs _).comp w (Z.subtypeL.contDiff.comp
    (contDiff_fst.comp contDiff_snd)).contDiffAt.contMDiffAt).mul
      ((((hval _).mul (hval _)).mul (hval _).inv).mul (hval _).inv)

omit [T2Space G] [CompactSpace G] [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ P] in
include e hB hsym hpos in
/-- **The moved commutator is a submersion** where the velocities span first cohomology and the
handles `i` and `j ≠ i` fix only the centre. -/
theorem surjective_rightLogDeriv_conjCommutator {ex : E → G}
    (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex) (hex0 : ex 0 = 1)
    (hexd : ∀ v, rightLogDeriv 𝓘(ℝ, E) (fun t : ℝ => ex (t • v)) 0 1 = v) {x : P}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) x) {i j : Fin g} (hij : i ≠ j)
    (hspan : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ x a) (u b)) →
      ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) x v +
        (z - chartAd 𝓘(ℝ, E) (ρ x γ) z))
    (hj : ∀ η, chartAd 𝓘(ℝ, E) (ρ x (e.symm (surfaceA g j))) η = η →
      chartAd 𝓘(ℝ, E) (ρ x (e.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G)
    (hi : ∀ η, chartAd 𝓘(ℝ, E) (genValues e (ρ x) (.inl i)) η = η →
      chartAd 𝓘(ℝ, E) (genValues e (ρ x) (.inr i)) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) :
    Surjective (rightLogDeriv 𝓘(ℝ, E) (fun w : E × centerSubmodule 𝓘(ℝ, E) G × P =>
      ex (w.2.1 : E) *
        ⁅conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2.2) (e.symm (PresentedGroup.of (.inl i))),
        conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2.2) (e.symm (PresentedGroup.of (.inr i)))⁆)
      (origin 𝓘(ℝ, E) G, 0, x)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set Z := centerSubmodule 𝓘(ℝ, E) G
  set o := origin 𝓘(ℝ, E) G
  let gen : Fin g ⊕ Fin g → π := fun s => e.symm (PresentedGroup.of s)
  let val : Fin g ⊕ Fin g → E × Z × P → G := fun s w =>
    conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2.2) (gen s)
  show Surjective (rightLogDeriv 𝓘(ℝ, E)
    (fun w : E × Z × P => ex (w.2.1 : E) * ⁅val (.inl i) w, val (.inr i) w⁆) (o, 0, x))
  have hk : ContMDiffAt 𝓘(ℝ, E × Z × P) 𝓘(ℝ, E) ∞
      (fun w : E × Z × P => param 𝓘(ℝ, E) G w.1) (o, 0, x) :=
    ContMDiffAt.comp _ (g := param 𝓘(ℝ, E) G) (f := Prod.fst)
      (contMDiffAt_param 𝓘(ℝ, E) (mem_extChartAt_target 1)) contDiff_fst.contDiffAt.contMDiffAt
  have hρ3 : ∀ γ, ContMDiffAt 𝓘(ℝ, E × Z × P) 𝓘(ℝ, E) ∞
      (fun w : E × Z × P => ρ w.2.2 γ) (o, 0, x) := fun γ =>
    ContMDiffAt.comp (g := fun q => ρ q γ)
      (f := fun w : E × Z × P => w.2.2) (o, (0 : Z), x) (hρ γ)
      (contDiff_snd.comp contDiff_snd).contDiffAt.contMDiffAt
  have hval : ∀ s, ContMDiffAt 𝓘(ℝ, E × Z × P) 𝓘(ℝ, E) ∞ (val s) (o, 0, x) := fun s =>
    (hk.mul (hρ3 _)).mul hk.inv
  have hexZ : ContMDiffAt 𝓘(ℝ, E × Z × P) 𝓘(ℝ, E) ∞
      (fun w : E × Z × P => ex (w.2.1 : E)) (o, 0, x) :=
    (hexs _).comp _ (Z.subtypeL.contDiff.comp
      (contDiff_fst.comp contDiff_snd)).contDiffAt.contMDiffAt
  intro η
  -- split the direction into a central and an orthogonal part
  obtain ⟨c, hc, w, hw, rfl⟩ := Submodule.mem_sup.1
    ((LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
      (B := B.toBilinForm) (LinearMap.BilinForm.IsSymm.isRefl ⟨hsym⟩) (W := Z) ⟨fun p hp => by
          by_contra h
          exact (hpos p fun h0 => h (Subtype.ext h0)).ne' (hp p),
        fun p hp => by
          by_contra h
          exact (hpos p fun h0 => h (Subtype.ext h0)).ne' (hp p)⟩).sup_eq_top.symm ▸
      Submodule.mem_top (x := η))
  obtain ⟨p, hp⟩ : w ∈ LinearMap.range (handleMap (chartAdRep 𝓘(ℝ, E))
      (genValues e (ρ x) (.inl i)) (genValues e (ρ x) (.inr i))) := by
    rw [range_handleMap (B := B.toBilinForm) (fun k a b => hB k a b) ⟨hsym⟩ hpos]
    exact LinearMap.BilinForm.orthogonal_le (fun z hz =>
      hi z (mem_ker_handleDefect.1 hz).1 (mem_ker_handleDefect.1 hz).2) hw
  have hine : (Sum.inl i : Fin g ⊕ Fin g) ≠ .inl j := fun h => hij (Sum.inl_injective h)
  let sa : OffHandle j := ⟨.inl i, hij⟩
  let sb : OffHandle j := ⟨.inr i, hij⟩
  obtain ⟨u, hu, huw⟩ := exists_cocycle_off_handle (ρ := adjointSurfaceRep (ρ x) e (E := E))
    (B := B.toBilinForm) (fun k a b => hB _ a b) (LinearMap.BilinForm.isSymm_def.2 hsym) hpos
    (fun h hh => mem_fixedSpace.2 fun m => by
      obtain ⟨h1, h2⟩ := mem_ker_handleDefect.1 hh
      have hc := hj h h1 h2
      exact ⟨chartAd_apply_of_mem_centerSubmodule _ hc _,
        chartAd_apply_of_mem_centerSubmodule _ hc _⟩)
    (Pi.single sa p.1 + Pi.single sb p.2)
  obtain ⟨v, z, hvz⟩ := hspan (fun γ => u (e γ)) fun a b => by simp [hu, adjointSurfaceRep]
  refine ⟨(z, ⟨c, hc⟩, v), ?_⟩
  have hkd : rightLogDeriv 𝓘(ℝ, E) (fun w : E × Z × P => param 𝓘(ℝ, E) G w.1)
      (o, (0 : Z), x) (z, ⟨c, hc⟩, v) = z := by
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := param 𝓘(ℝ, E) G) (f := Prod.fst)
      (contMDiffAt_param 𝓘(ℝ, E) (mem_extChartAt_target (1 : G))) differentiableAt_fst]
    have h0 : logDeriv 𝓘(ℝ, E) (param 𝓘(ℝ, E) G) o = ContinuousLinearMap.id ℝ E :=
      chartLogDeriv_origin 𝓘(ℝ, E) G
    simp [fderiv_fst, rightLogDeriv, o, h0]
  have hρd : ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun w : E × Z × P => ρ w.2.2 γ) (o, (0 : Z), x)
      (z, ⟨c, hc⟩, v) = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) x v := fun γ => by
    let pr : E × Z × P →L[ℝ] P :=
      (ContinuousLinearMap.snd ℝ Z P).comp (ContinuousLinearMap.snd ℝ E (Z × P))
    rw [show (fun w : E × Z × P => ρ w.2.2 γ) = fun w => (fun q => ρ q γ) (pr w) from rfl,
      rightLogDeriv_comp 𝓘(ℝ, E) (y := fun q => ρ q γ) (f := fun w : E × Z × P => pr w)
      (q := (o, (0 : Z), x)) (hρ γ) pr.differentiableAt, pr.fderiv]
    rfl
  have hexd' : rightLogDeriv 𝓘(ℝ, E) (fun w : E × Z × P => ex (w.2.1 : E)) (o, (0 : Z), x)
      (z, ⟨c, hc⟩, v) = c := by
    let pr : E × Z × P →L[ℝ] E := Z.subtypeL.comp
      ((ContinuousLinearMap.fst ℝ Z P).comp (ContinuousLinearMap.snd ℝ E (Z × P)))
    have h1 : (rightLogDeriv 𝓘(ℝ, E) ex 0) c = c := by
      have h := hexd c
      rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := ex) (f := fun t : ℝ => t • c) (hexs _)
        (differentiableAt_id.smul_const c)] at h
      simpa [show deriv (fun t : ℝ => t • c) 0 = c by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).deriv] using h
    rw [show (fun w : E × Z × P => ex (w.2.1 : E)) = fun w => ex (pr w) from rfl,
      rightLogDeriv_comp 𝓘(ℝ, E) (y := ex) (f := fun w : E × Z × P => pr w)
      (q := (o, (0 : Z), x)) (hexs _) pr.differentiableAt, pr.fderiv]
    simpa [pr] using h1
  have hvals : ∀ s, rightLogDeriv 𝓘(ℝ, E) (val s) (o, (0 : Z), x) (z, ⟨c, hc⟩, v) =
      u (PresentedGroup.of s) := fun s => by
    show rightLogDeriv 𝓘(ℝ, E) (fun w : E × Z × P =>
      conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2.2) (gen s)) _ _ = _
    rw [rightLogDeriv_conjHom (ρ := fun w : E × Z × P => ρ w.2.2) hk hρ3
      (gen s) (z, ⟨c, hc⟩, v), hkd, hρd,
      show param 𝓘(ℝ, E) G ((o, (0 : Z), x) : E × Z × P).1 = 1 from param_origin _, conjHom_one,
      chartAd_one, ContinuousLinearMap.id_apply]
    have h := hvz (gen s)
    rw [show e (gen s) = PresentedGroup.of s from e.apply_symm_apply _] at h
    rw [h]
    abel
  rw [rightLogDeriv_mul 𝓘(ℝ, E) (x := fun w : E × Z × P => ex (w.2.1 : E)) hexZ
    (by simp only [commutatorElement_def]
        exact (((hval _).mul (hval _)).mul (hval _).inv).mul
          (hval _).inv), add_apply, ContinuousLinearMap.comp_apply, hexd',
    show (((o, (0 : Z), x) : E × Z × P).2.1 : E) = 0 from rfl, hex0, chartAd_one,
    ContinuousLinearMap.id_apply, rightLogDeriv_commutator (hval _) (hval _),
    hvals, hvals, huw sa, huw sb]
  have hsab : sa ≠ sb := fun h => by cases congrArg Subtype.val h
  have hv : ∀ s, val s (o, (0 : Z), x) = genValues e (ρ x) s := fun s => by
    simp [val, gen, o, genValues]
  rw [hv, hv, Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same,
    Pi.single_eq_of_ne hsab, Pi.single_eq_of_ne hsab.symm, add_zero, zero_add, hp]

include e hB hsym hpos in
/-- **Critical commutators are null.**  In a smooth family, the parameters at which the velocities
span first cohomology, the handles `i` and `j ≠ i` fix only the centre and the commutator of the
handle `i` acts as the commutator of two elements fixing a common non-central vector form a null
set. -/
theorem measure_setOf_criticalValue_eq_zero {V : Set P} (hV : IsOpen V)
    (hρ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) y) {i j : Fin g}
    (hij : i ≠ j) (μ : Measure P) [μ.IsAddHaarMeasure] :
    μ {y ∈ V |
      (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) →
        ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) y v +
          (z - chartAd 𝓘(ℝ, E) (ρ y γ) z)) ∧
      (∀ η, chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceA g j))) η = η →
        chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      (∀ η, chartAd 𝓘(ℝ, E) (genValues e (ρ y) (.inl i)) η = η →
        chartAd 𝓘(ℝ, E) (genValues e (ρ y) (.inr i)) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      ∃ (a b : G) (η : E), (∃ u, structureForm 𝓘(ℝ, E) G η u ≠ 0) ∧
        chartAd 𝓘(ℝ, E) a η = η ∧ chartAd 𝓘(ℝ, E) b η = η ∧
        chartAd 𝓘(ℝ, E) ⁅genValues e (ρ y) (.inl i), genValues e (ρ y) (.inr i)⁆ =
          chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * b⁻¹)} = 0 := by
  classical
  set T := {y ∈ V |
      (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) →
        ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) y v +
          (z - chartAd 𝓘(ℝ, E) (ρ y γ) z)) ∧
      (∀ η, chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceA g j))) η = η →
        chartAd 𝓘(ℝ, E) (ρ y (e.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      (∀ η, chartAd 𝓘(ℝ, E) (genValues e (ρ y) (.inl i)) η = η →
        chartAd 𝓘(ℝ, E) (genValues e (ρ y) (.inr i)) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      ∃ (a b : G) (η : E), (∃ u, structureForm 𝓘(ℝ, E) G η u ≠ 0) ∧
        chartAd 𝓘(ℝ, E) a η = η ∧ chartAd 𝓘(ℝ, E) b η = η ∧
        chartAd 𝓘(ℝ, E) ⁅genValues e (ρ y) (.inl i), genValues e (ρ y) (.inr i)⁆ =
          chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * b⁻¹)} with hT
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : ProperSpace P := FiniteDimensional.proper_real P
  obtain ⟨N, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨ex, hex, hexs, hex0, -, -, -, hexd⟩ := exists_smooth_exponential (E := E) hι hinj
  set Z := centerSubmodule 𝓘(ℝ, E) G
  have hexc : ∀ c ∈ Z, chartAd 𝓘(ℝ, E) (ex c) = ContinuousLinearMap.id ℝ E := fun c hc => by
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨γ, hγ, -, h0, -, -, hd⟩ := exists_oneParameter_of_injective hι hinj c
    rw [show ex c = γ 1 from hinj (by rw [hex, hγ, one_smul])]
    exact (chartAd_oneParameter_eq_id_iff h0 hd).2 hc 1
  borelize E
  have : ProperSpace E := FiniteDimensional.proper_real E
  let volE : Measure E := Measure.addHaar
  have : ProperSpace Z := FiniteDimensional.proper_real Z
  let volZ : Measure Z := Measure.addHaar
  have : (volZ.prod μ).IsAddHaarMeasure := inferInstance
  have : (volE.prod (volZ.prod μ)).IsAddHaarMeasure := inferInstance
  set o := origin 𝓘(ℝ, E) G
  let gen : Fin g ⊕ Fin g → π := fun s => e.symm (PresentedGroup.of s)
  let val : Fin g ⊕ Fin g → E × Z × P → G := fun s w =>
    conjHom (param 𝓘(ℝ, E) G w.1) (ρ w.2.2) (gen s)
  let Φ : E × Z × P → G := fun w => ex (w.2.1 : E) * ⁅val (.inl i) w, val (.inr i) w⁆
  obtain ⟨f, D, hfD, hcov⟩ := exists_cover_criticalValues B hB hsym hpos
  have key : ∀ x ∈ T, ∃ Q ∈ 𝓝 x, μ (T ∩ Q) = 0 := by
    rintro x ⟨hxV, hspan, hj, hi, a₀, b₀, η₀, ⟨u₀, hu₀⟩, -, -, -⟩
    have hd : 1 ≤ finrank ℝ E := by
      by_contra hd
      have : Subsingleton E := finrank_zero_iff.1 (by omega : finrank ℝ E = 0)
      exact hu₀ (Subsingleton.elim _ _)
    have hW₀ : (extChartAt 𝓘(ℝ, E) (1 : G)).target ×ˢ (univ : Set Z) ×ˢ V ∈ 𝓝 (o, (0 : Z), x) :=
      ((isOpen_extChartAt_target (1 : G)).prod (isOpen_univ.prod hV)).mem_nhds
        ⟨mem_extChartAt_target 1, mem_univ _, hxV⟩
    have hsm : ∀ w ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target ×ˢ (univ : Set Z) ×ˢ V,
        ContMDiffAt 𝓘(ℝ, E × Z × P) 𝓘(ℝ, E) ∞ Φ w := fun w hw =>
      contMDiffAt_conjCommutator e hexs i hw.1 (hρ _ hw.2.2)
    have hw₀ : (o, (0 : Z), x) ∈
        (extChartAt 𝓘(ℝ, E) (1 : G)).target ×ˢ (univ : Set Z) ×ˢ V :=
      ⟨mem_extChartAt_target 1, mem_univ _, hxV⟩
    have hsurj : Surjective (rightLogDeriv 𝓘(ℝ, E) Φ (o, (0 : Z), x)) :=
      surjective_rightLogDeriv_conjCommutator e hB hsym hpos hexs hex0 hexd (hρ x hxV) hij hspan
        hj hi
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 ((eventually_surjective_rightLogDeriv
      (Eventually.mono hW₀ hsm) hsurj).and hW₀)
    -- the cover near the base point
    set w₀ : E × Z × P := (o, (0 : Z), x)
    have hl : ∀ (k : G) (v : E), chartAd 𝓘(ℝ, E) k⁻¹ (chartAd 𝓘(ℝ, E) k v) = v := fun k v => by
      simpa using chartAd_apply_inv 𝓘(ℝ, E) k⁻¹ v
    obtain ⟨g', D', hgD, O, hO, hsub⟩ := exists_local_cover_preimage
      (k := finrank ℝ (E × Z × P) - 1) (by rw [finrank_euclideanSpace_fin]; omega)
      (fun m => (hfD m).1) (f := fun m q => (Φ w₀)⁻¹ * f m q)
      (fun m => contMDiffOn_const.mul (hfD m).2) (s := (fun k => (Φ w₀)⁻¹ * k) '' ⋃ m, f m '' D m)
      (by
        rintro _ ⟨k, hk', rfl⟩
        obtain ⟨m, q, hq, rfl⟩ := mem_iUnion.1 hk'
        exact mem_iUnion.2 ⟨m, q, hq, rfl⟩)
      (φ := fun y => (Φ w₀)⁻¹ * Φ y) (x₀ := w₀)
      (contMDiffAt_const.mul ((hsm _ hw₀).of_le (WithTop.coe_le_coe.2 le_top))) (by
        rw [inv_mul_cancel]
        intro y
        obtain ⟨w, hw⟩ := hsurj (chartAd 𝓘(ℝ, E) (Φ w₀) y)
        refine ⟨w, ?_⟩
        have h := congrArg (chartAd 𝓘(ℝ, E) (Φ w₀)⁻¹) hw
        simp only [rightLogDeriv, ContinuousLinearMap.comp_apply, hl] at h
        exact h)
    obtain ⟨A, hA, CQ, hCQ, hAQ⟩ := mem_nhds_prod_iff.1 (inter_mem (hWo.mem_nhds hxW) hO)
    obtain ⟨C, hC, Q, hQ, hCsub⟩ := mem_nhds_prod_iff.1 hCQ
    refine ⟨Q, hQ, ?_⟩
    have hsub' : A ×ˢ C ×ˢ (T ∩ Q) ⊆ ⋃ m, g' m '' D' m := by
      rintro ⟨X, cz, y⟩ ⟨hX, hcz, ⟨-, -, -, -, a, b, η, hne, ha, hb, hab⟩, hyQ⟩
      have hmem := hAQ (mk_mem_prod hX (hCsub (mk_mem_prod hcz hyQ)))
      refine hsub _ hmem.2 (mem_image_of_mem _ (hcov ?_))
      set k := param 𝓘(ℝ, E) G X
      have hΦ : Φ (X, cz, y) = ex (cz : E) *
          (k * ⁅genValues e (ρ y) (.inl i), genValues e (ρ y) (.inr i)⁆ * k⁻¹) := by
        simp only [Φ, val, gen, genValues, commutatorElement_def, k]
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
      rw [hΦ]
      exact criticalValue_conj_mul hne ha hb hab (hexc _ cz.2)
    have h0 : (volE.prod (volZ.prod μ)) (A ×ˢ C ×ˢ (T ∩ Q)) = 0 := by
      have h := measure_image_eq_zero_of_subset_iUnion_image (μ := volE.prod (volZ.prod μ))
        (P := EuclideanSpace ℝ (Fin (finrank ℝ (E × Z × P) - 1))) (I := 𝓘(ℝ, E × Z × P))
        (by rw [finrank_euclideanSpace_fin, finrank_prod]; omega)
        (fun m => (hgD m).1) (fun m => contMDiffOn_iff_contDiffOn.2 (hgD m).2)
        isOpen_univ (g := id) contMDiff_id.contMDiffOn (subset_univ _) hsub'
      rwa [image_id] at h
    rw [Measure.prod_prod, Measure.prod_prod, mul_eq_zero, mul_eq_zero] at h0
    exact (h0.resolve_left (Measure.measure_pos_of_mem_nhds volE hA).ne').resolve_left
      (Measure.measure_pos_of_mem_nhds volZ hC).ne'
  choose! Q hQ hnull using key
  exact measure_null_of_locally_null _ fun x hx =>
    ⟨T ∩ Q x, inter_mem_nhdsWithin _ (hQ x hx), hnull x hx⟩

end Goldman.CompactErgodicity.Orbit
