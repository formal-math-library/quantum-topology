/-
The domain of a glued disc on a split stabilisation.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.SplitRegular
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.WindingMap
import Canon.Lemmas.FloerAnalysis.Stab.MapPoints
import Canon.Lemmas.FloerAnalysis.Stab.QuarticTransport

/-!
# The domain of a glued disc

Adding a constant point outside the image keeps the winding about the image of a point, so the
domain of the glued disc of a class free of the basepoints is the old domain, continued.

## Main results

* `FarFloer.Based.hasWindingAt_glueDisk`: the winding.
* `FarFloer.Based.IsSplitStabilisation.domain_glueDisk`: the domain.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Based

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] {d : ℕ}
  {e : OpenPartialHomeomorph S S'} {W : Set S'} {c : S'}

/-- **Gluing a constant point keeps the winding** about the image of a point. -/
theorem hasWindingAt_glueDisk (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) (hd : Disjoint e.target W) (hc : c ∈ W)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ a ∈ points (u z), a ∈ e.source) {p : S} (hp : p ∈ e.source)
    (hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (u z)) {n : ℤ}
    (hn : HasWindingAt p u n) : HasWindingAt (e p) (glueDisk e c u) n := by
  classical
  -- the disc in the domain
  set T : TopologicalSpace.Opens S := ⟨e.source, e.open_source⟩
  have hT : Nonempty T := ⟨⟨p, hp⟩⟩
  set v₀ := T.openPartialHomeomorphSubtypeCoe hT
  have hv₀ : v₀.target = e.source := by simp [v₀, T]
  set F₀ := Stab.mapPoints d v₀
  have hsrc : ∀ z, u z ∈ F₀.target := fun z a ha => hv₀.symm ▸ hs z a ha
  let u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace T d) :=
    ⟨fun z => F₀.symm (u z), F₀.continuousOn_symm.comp_continuous u.continuous hsrc⟩
  let F₁ : C(SymmetricProductSpace T d, SymmetricProductSpace S d) :=
    ⟨SymmetricProductSpace.map Subtype.val,
      (continuousOn_map isOpen_univ continuous_subtype_val.continuousOn).comp_continuous
        continuous_id fun _ _ _ => mem_univ _⟩
  have hmc : Continuous (e ∘ (Subtype.val : T → S)) :=
    e.continuousOn.comp_continuous continuous_subtype_val fun a => a.2
  let F₂ : C(SymmetricProductSpace T d, SymmetricProductSpace S' (d + 1)) :=
    ⟨fun s => appendPoint (SymmetricProductSpace.map (e ∘ Subtype.val) s, c),
      continuous_appendPoint.comp (((continuousOn_map isOpen_univ hmc.continuousOn).comp_continuous
        continuous_id fun _ _ _ => mem_univ _).prodMk continuous_const)⟩
  have h₁ : F₁.comp u₀ = u := ContinuousMap.ext fun z => F₀.right_inv (hsrc z)
  have h₂ : F₂.comp u₀ = glueDisk e c u := ContinuousMap.ext fun z => by
    rw [glueDisk_apply hs z, ← h₁]
    exact SymmetricProductSpace.ext (by
      simp [F₂, F₁, u₀, points_map, points_gluePoint, points_appendPoint, Multiset.map_map])
  have hbd₀ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (⟨p, hp⟩ : T) ∉ points (u₀ z) :=
    fun z hz hm => hbd z hz (by rw [← h₁]; exact Multiset.mem_map_of_mem Subtype.val hm)
  obtain ⟨m, hm⟩ := exists_hasWindingAt (w := (⟨p, hp⟩ : T)) (u := u₀) fun z hz P hP k hk => by
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    refine hbd₀ ⟨z, hz'⟩ hz ?_
    rw [diskExtension, dif_pos hz'] at hP
    rw [← hP]
    exact mem_points_mk.2 ⟨k, hk⟩
  have hchart : ∀ a : T, chartAt ℂ (⟨p, hp⟩ : T) a = chartAt ℂ p a.1 := fun a => rfl
  have hm₁ := Stab.hasWindingAt_comp (f := (Subtype.val : T → S)) (F := F₁) (R := 0)
    (q := ⟨p, hp⟩) (q' := p) (fun s => by rw [zero_add]; exact points_map _ s)
    (Multiset.notMem_zero _) (fun a => ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩)
    continuous_subtype_val.continuousAt (Eventually.of_forall fun a => (hchart a).symm) hbd₀ hm
  rw [h₁] at hm₁
  obtain rfl : m = n := hm₁.unique hn
  have hps : p ∈ (e ≫ₕ chartAt ℂ (e p)).source := ⟨hp, mem_chart_source ℂ (e p)⟩
  have hat : e ≫ₕ chartAt ℂ (e p) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
    Stab.trans_chart_mem_maximalAtlas he hes (IsManifold.chart_mem_maximalAtlas _)
  have hdd := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas p) hat
    (mem_chart_source ℂ p) hps).hasDerivAt
  have hd0 := ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas p) hat
    (mem_chart_source ℂ p) hps
  have hm₂ := Stab.hasWindingAt_comp_of_hasFDerivAt (f := e ∘ (Subtype.val : T → S))
    (F := F₂) (R := {c}) (q := ⟨p, hp⟩) (q' := e p)
    (fun s => by simp [F₂, points_appendPoint, points_map])
    (by
      rw [Multiset.mem_singleton]
      exact fun h : e p = c => disjoint_left.1 hd (e.map_source hp) (by rw [h]; exact hc))
    (fun a => ⟨fun h => Subtype.ext (e.injOn a.2 hp h), fun h => h ▸ rfl⟩) hmc.continuousAt
    (φ := chartAt ℂ (e p) ∘ e ∘ (chartAt ℂ p).symm)
    (hdd.hasFDerivAt.restrictScalars ℝ) ?_ ?_ hbd₀ hm
  · rwa [h₂] at hm₂
  · exact det_restrictScalars_pos _ (by simpa using hd0)
  · filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with a ha'
    rw [hchart]
    simp [(chartAt ℂ p).left_inv ha']

end

namespace IsSplitStabilisation

variable {B B' : BasedDiagram} {f : OpenPartialHomeomorph B.Surface B'.Surface}
  {W : Set B'.Surface} {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
  (h : IsSplitStabilisation B B' f W σ τ c K)

include h

/-- **The domain of a glued disc** of a class free of the basepoints is the continued one. -/
theorem domain_glueDisk {x y : B.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace B.Surface B.d)}
    (hs : ∀ z, ∀ p ∈ points (u z), p ∈ f.source)
    (hu : IsWhitneyDisk (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) y u)
    (hu' : IsWhitneyDisk (torus (range ∘ (B'.recount (d_eq σ)).lower))
      (torus (range ∘ (B'.recount (d_eq σ)).upper))
      (h.generatorEquiv x : SymmetricProductSpace B'.Surface (B.d + 1)) (h.generatorEquiv y).1
      (glueDisk f c u))
    {F : B.Surface → ℤ} (hF : IsDomain (range ∘ B.lower) (range ∘ B.upper)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
        (x : SymmetricProductSpace B.Surface B.d) y) F)
    {G : B'.Surface → ℤ} (hG : IsDomain (range ∘ (B'.recount (d_eq σ)).lower)
      (range ∘ (B'.recount (d_eq σ)).upper)
      (Quot.mk _ ⟨_, hu'⟩ : WhitneyClass (torus (range ∘ (B'.recount (d_eq σ)).lower))
        (torus (range ∘ (B'.recount (d_eq σ)).upper))
        (h.generatorEquiv x : SymmetricProductSpace B'.Surface (B.d + 1)) (h.generatorEquiv y).1) G)
    (m : Fin B.k) (hw : F (B.w m) = 0) {q : B'.Surface}
    (hq : q ∈ offCurves (range ∘ (B'.recount (d_eq σ)).lower)
      (range ∘ (B'.recount (d_eq σ)).upper)) :
    G q = carryDomain f F (B.w m) q := by
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves hq
  have hcW := h.lower_new h.mem_new.1
  by_cases hqt : q ∈ f.target
  · have hp := f.map_target hqt
    have hpo : f.symm q ∈ offCurves (range ∘ B.lower) (range ∘ B.upper) := by
      rw [(B'.iUnion_range_recount (d_eq σ)).2.2, ← f.right_inv hqt,
        h.apply_mem_offCurves_iff hp] at hq
      exact hq
    obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hpo
    have hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → f.symm q ∉ points (u z) :=
      fun z hz hm => by
        rcases le_total 0 (z : ℂ).re with hre | hre
        exacts [FloerAnalysis.notMem_points_of_mem_torus hpa (hu.2.2.1 z hz hre) hm,
          FloerAnalysis.notMem_points_of_mem_torus hpb (hu.2.2.2 z hz hre) hm]
    have h₁ := hasWindingAt_glueDisk h.contMDiffOn h.contMDiffOn_symm h.disjoint hcW hs hp hbd
      (hasWindingAt_of_isDomain hu hF hpa hpb)
    rw [f.right_inv hqt] at h₁
    rw [carryDomain_of_mem hqt]
    exact (hasWindingAt_of_isDomain hu' hG hqa hqb).unique h₁
  · rw [carryDomain_of_notMem hqt, hw]
    refine (((hG q hq 0).1 (hasClassMultiplicity_zero_of_notMem_points hu' fun z hz => ?_))).symm
    rw [glueDisk_apply hs, points_gluePoint, Multiset.mem_cons, Multiset.mem_map] at hz
    rcases hz with rfl | ⟨r, hr, rfl⟩
    · rw [(B'.iUnion_range_recount (d_eq σ)).2.2] at hq
      exact hq (Or.inl (mem_iUnion.2 ⟨σ none, h.mem_new.1⟩))
    · exact hqt (f.map_source (hs z r hr))

end IsSplitStabilisation

end FarFloer.Based

end
