/-
Gluings of the two parts of the library: a gluing of a surgery on a framed link presents a framed surgery.
-/
import Canon.Bridge.Proofs.Clasper.Surgery
import Canon.Clasper.FramedSurgery

/-!
# A gluing on circle tubes presents a framed surgery

Let `ψ` and `σ` be a gluing of surgery on the framed link `τ` of circle tubes.  Read on `ℝ × ℂ`,
with the new solid tori run backwards, they present the same surgery in the sense of
`Clasper.IsFramedSurgery`: the map `ψ` itself is kept.

## Main results

* `Canon.IsFramedLinkTubes.isFramedTubes`: a framed link read on `ℝ × ℂ` gives framed solid tori.
* `Canon.IsFramedSurgeryGluing.isFramedSurgery`: the comparison of gluings.
-/

noncomputable section

open Set Topology Metric Filter
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N} {ι : Type*}
  {τ : ι → Circle × ℂ → M}

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The cores of a framed link read on `ℝ × ℂ` are its core circles. -/
theorem tubeCores_solidTorusCover (τ : ι → Circle × ℂ → M) :
    Clasper.GraphClasper.tubeCores (fun i => solidTorusCover (τ i)) =
      ⋃ i, coreCircle (τ i) := by
  refine iUnion_congr fun i => Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨Circle.exp t, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨Complex.arg (z : ℂ), congrArg (τ i) (Prod.ext (Circle.exp_arg z) rfl)⟩

/-- Two angles give one point of the circle exactly when their exponentials agree. -/
theorem circleExp_eq_iff_cexp (s t : ℝ) : Circle.exp s = Circle.exp t ↔
    Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
  rw [Circle.ext_iff, Circle.coe_exp, Circle.coe_exp]

/-- A framed link read on `ℝ × ℂ` gives framed solid tori. -/
theorem IsFramedLinkTubes.isFramedTubes (h : IsFramedLinkTubes o.toOther τ) :
    Clasper.IsFramedTubes o fun i => solidTorusCover (τ i) := by
  have := h.finite
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have h' : IsFramedLinkTubes o.toOther (τ ∘ e.symm) :=
    ⟨fun i => h.tube _, fun _ _ hij => h.disjoint (e.symm.injective.ne hij), inferInstance⟩
  obtain ⟨L, T, hTo, hTe, -⟩ := h'.exists_tube
  have hTi : ∀ i, solidTorusCover (τ i) = T (e i) := fun i => by simp [hTe]
  refine ⟨inferInstance, fun i => ?_, fun i q _ => ?_, fun i j q _ q' _ => ?_⟩
  · show ContMDiffOn _ _ _ (solidTorusCover (τ i)) _
    rw [hTi]
    exact (T.contMDiff_self (e i)).contMDiffOn
  · show Manifold.Orientation.PreservesAt _ o (solidTorusCover (τ i)) q
    rw [hTi]
    exact hTo (e i) q
  · constructor
    · intro hq
      have hij : i = j := by
        by_contra hne
        exact disjoint_left.1 (h.disjoint hne) ⟨_, rfl⟩ ⟨_, hq.symm⟩
      subst hij
      have hp := (h.tube i).isOpenEmbedding.injective hq
      exact ⟨rfl, (Prod.ext_iff.1 hp).2, (circleExp_eq_iff_cexp _ _).1 (Prod.ext_iff.1 hp).1⟩
    · rintro ⟨rfl, h2, he⟩
      exact congrArg (τ i) (Prod.ext ((circleExp_eq_iff_cexp _ _).2 he) h2)

variable {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- The exchanged coordinates of a point of a punctured disc, with the angle run backwards. -/
theorem exchangeCircles_exp (t φ r : ℝ) (hr : 0 < r) :
    exchangeCircles (Circle.exp t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      (Circle.exp φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  refine Prod.ext (Circle.ext ?_) ?_
  · have hn : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
      simp [Complex.norm_exp, abs_of_pos hr]
    have h := Complex.norm_mul_exp_arg_mul_I ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    rw [hn, mul_right_inj' (Complex.ofReal_ne_zero.2 hr.ne')] at h
    simp only [exchangeCircles, Circle.coe_exp]
    exact h
  · simp [exchangeCircles, Complex.norm_exp, abs_of_pos hr]

/-- **A gluing of surgery presents a framed surgery**, with the same map. -/
theorem IsFramedSurgeryGluing.isFramedSurgery
    (g : IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ) :
    Clasper.IsFramedSurgery o (fun i => solidTorusCover (τ i)) o' ψ
      fun i => Manifold3.reversedCover (σ i) := by
  refine ⟨g.link.isFramedTubes, ?_⟩
  have := g.link.finite
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have g' := g.reindex e.symm
  obtain ⟨L, T, hTo, hTe, hTc⟩ := g'.link.exists_tube
  have hU : (⋃ i, coreCircle (τ i)) = L.carrier := by
    rw [← T.iUnion_coreCircle_circleTube, hTc]
    exact (e.symm.iSup_congr fun _ => rfl).symm
  have hor : ∀ p ∈ (⋃ i, coreCircle (τ i))ᶜ, o.PreservesAt o' ψ p := fun p hp =>
    (o.preservesAt_iff_other o' ψ p).2 (g.orientation p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩))
  set S := Manifold3.surgeryMap T (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ => 0)
  have hST : ∀ j (t u θ : ℝ), S (T j (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      T j (θ, Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) :=
    Clasper.TubeSurgery.surgeryMap_exchange_apply T
  have hmem : ∀ j (y : ℝ × ℂ), y.2 ≠ 0 → S (T j y) ∈ (⋃ k, coreCircle (τ k))ᶜ := by
    intro j y hy
    obtain ⟨u, θ, hw⟩ := Manifold3.SurgeryData.exists_exp_eq hy
    rw [hU, show y = (y.1, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) from Prod.ext rfl hw.symm,
      hST]
    exact T.mem_complement _ _ (Complex.exp_ne_zero _)
  have hkey : ∀ i (q : ℝ × ℂ), q.2 ≠ 0 →
      Manifold3.reversedCover (σ i) q = ψ (S (T (e i) q)) := by
    intro i q hq
    obtain ⟨u, θ, hw⟩ := Manifold3.SurgeryData.exists_exp_eq hq
    have hq' : q = (q.1, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := Prod.ext rfl hw.symm
    have hexp : ∀ a : ℝ, Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I) =
        ((Real.exp u : ℝ) : ℂ) * Complex.exp ((a : ℂ) * Complex.I) := fun a => by
      rw [Complex.exp_add, ← Complex.ofReal_exp]
    rw [hq', hST, hTe]
    show σ i (Circle.exp (-q.1), _) = ψ (τ (e.symm (e i)) (Circle.exp θ, _))
    rw [e.symm_apply_apply, g.gluing i _ _ (Complex.exp_ne_zero _), hexp, hexp,
      exchangeCircles_exp _ _ _ (Real.exp_pos u)]
  rw [Clasper.IsTubeRegluing, tubeCores_solidTorusCover]
  refine ⟨g.contMDiffOn, g.injOn, hor, fun i q _ =>
    (Manifold3.isLocalDiffeomorphAt_reversedCover (g.newTube_isLocalDiffeomorph i)
      q).contMDiffAt.contMDiffWithinAt, fun i q _ => ?_, fun i j q _ q' _ => ?_,
    fun i s => ?_, ?_, fun i t φ r hr => ?_⟩
  · set x : ℝ × ℂ := ((0 : ℝ), ((1 / 2 : ℝ) : ℂ))
    have h0 : x.2 ≠ 0 := by simp [x]
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) isPreconnected_univ
      (fun x _ => Manifold3.isLocalDiffeomorphAt_reversedCover (g.newTube_isLocalDiffeomorph i) x)
      (mem_univ x) ?_ (mem_univ q)
    obtain ⟨u, θ, hw⟩ := Manifold3.SurgeryData.exists_exp_eq h0
    have hx : x = Manifold3.expCoord (x.1, (u : ℂ) + (θ : ℂ) * Complex.I) :=
      Prod.ext rfl hw.symm
    have hS1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ S (T (e i) x) := by
      rw [hx]; exact Manifold3.contMDiffAt_surgeryMap T _ _ _ _ (e i) _
    have hS2 : o.PreservesAt o S (T (e i) x) := by
      rw [hx]; exact Manifold3.preservesAt_surgeryMap T hTo (fun _ => by norm_num) (e i) _
    have d1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (e i)) x :=
      (T.contMDiff_self (e i) x).mdifferentiableAt (by simp)
    have d2 : MDifferentiableAt (𝓡 3) (𝓡 3) S (T (e i) x) := hS1.mdifferentiableAt (by simp)
    have d3 : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (S (T (e i) x)) :=
      (g.contMDiffOn.contMDiffAt (((hU ▸ L.isClosed_carrier).isOpen_compl).mem_nhds
        (hmem (e i) x h0))).mdifferentiableAt (by simp)
    have p1 := Manifold.Orientation.PreservesAt.comp (g := S) (f := T (e i)) hS2 (hTo _ x) d2 d1
    have p2 := Manifold.Orientation.PreservesAt.comp (g := ψ) (f := S ∘ T (e i))
      (hor _ (hmem (e i) x h0)) p1 d3 (d2.comp x d1)
    refine p2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds h0] with y hy
      using (hkey i y hy).symm
  · constructor
    · intro hq
      have hij : i = j := by
        by_contra hne
        by_cases hz : q.2 = 0 ∨ q'.2 = 0
        · have hcore : ∀ (a b : ι) (y z : ℝ × ℂ),
              Manifold3.reversedCover (σ a) y = Manifold3.reversedCover (σ b) z → y.2 = 0 →
                a = b := by
            intro a b y z hyz hy
            have hmemσ : ∀ a (y : ℝ × ℂ), y.2 = 0 →
                Manifold3.reversedCover (σ a) y ∈ coreCircle (σ a) := fun a y hy =>
              ⟨Circle.exp (-y.1), by simp [Manifold3.reversedCover, hy]⟩
            by_cases hz' : z.2 = 0
            · by_contra hab
              exact disjoint_left.1 (g.newTube_disjoint hab) (hmemσ a y hy)
                (hyz ▸ hmemσ b z hz')
            · exfalso
              have himg : Manifold3.reversedCover (σ b) z ∈ ψ '' (⋃ k, coreCircle (τ k))ᶜ := by
                rw [hkey b z hz']
                exact mem_image_of_mem _ (hmem _ z hz')
              rw [g.image_compl, ← hyz] at himg
              exact himg (mem_iUnion.2 ⟨a, hmemσ a y hy⟩)
          rcases hz with hz | hz
          · exact hne (hcore i j q q' hq hz)
          · exact hne (hcore j i q' q hq.symm hz).symm
        · push Not at hz
          rw [hkey i q hz.1, hkey j q' hz.2] at hq
          obtain ⟨u, θ, hw⟩ := Manifold3.SurgeryData.exists_exp_eq hz.1
          obtain ⟨u', θ', hw'⟩ := Manifold3.SurgeryData.exists_exp_eq hz.2
          rw [show q = (q.1, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) from Prod.ext rfl hw.symm,
            show q' = (q'.1, Complex.exp ((u' : ℂ) + (θ' : ℂ) * Complex.I)) from
              Prod.ext rfl hw'.symm, hST, hST] at hq
          have h2 := g.injOn (hU ▸ T.mem_complement _ _ (Complex.exp_ne_zero _))
            (hU ▸ T.mem_complement _ _ (Complex.exp_ne_zero _)) hq
          exact hne (e.injective (T.injective h2).1)
      subst hij
      have hp := (g.newTube_isOpenEmbedding i).injective hq
      exact ⟨rfl, (Prod.ext_iff.1 hp).2, (circleExp_eq_iff_cexp _ _).1
        (by simpa using (Prod.ext_iff.1 hp).1)⟩
    · rintro ⟨rfl, h2, he⟩
      exact congrArg (σ i) (Prod.ext
        (by rw [Circle.exp_neg, Circle.exp_neg, (circleExp_eq_iff_cexp _ _).2 he]) h2)
  · rw [g.image_compl]
    exact fun hn => hn (mem_iUnion.2 ⟨i, Circle.exp (-s), rfl⟩)
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : ∃ i, y ∈ coreCircle (σ i)
    · obtain ⟨i, z, rfl⟩ := hy
      exact Or.inr (mem_iUnion.2 ⟨i, (-Complex.arg (z : ℂ), 0),
        ⟨mem_univ _, mem_ball_self one_pos⟩,
        by simp [Manifold3.reversedCover, Circle.exp_arg]⟩)
    · left
      rw [g.image_compl]
      simpa using hy
  · show ψ (τ i (Circle.exp t, _)) = σ i (Circle.exp (- -φ), _)
    rw [g.gluing i _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)),
      exchangeCircles_exp _ _ _ hr.1, neg_neg]

end Canon
