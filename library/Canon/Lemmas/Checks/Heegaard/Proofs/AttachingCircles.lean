/-
Disjoint circles on a closed surface have a connected complement exactly when they are linearly
independent in homology; the form of the sources for the attaching circles of a Heegaard diagram.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.CircleSmoothing
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.DiagramHomology
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.DoubledFamily
import Canon.Lemmas.FloerAnalysis.CLS.DegreeRelation
import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.Manifold.LevelSurfaceComplex
import Canon.Skein.Surface.IntersectionForm

/-!
# Attaching circles

On a closed orientable surface let finitely many embedded circles be disjoint.  Their complement is
connected exactly when their classes in the first integral homology of the surface are linearly
independent.

If the complement is in two parts, the indicator of one of them jumps by a constant number across
each circle, and not all these numbers are zero; the circles taken as many times as the jumps bound
a part of the surface, so this combination of their classes is zero.  If the complement is
connected, each circle has a map of the surface to the circle that winds once along it and not at
all along the others.

So the attaching circles of a Heegaard diagram are those of Ozsváth and Szabó, *Holomorphic disks
and topological invariants for closed three-manifolds*, Section 2.1, who ask for the linear
independence of the circles in homology.

## Main results

* `Checks.Heegaard.isConnected_compl_iff_linearIndependent`: circles on a closed surface.
* `Checks.Heegaard.isHeegaardDiagram_iff_linearIndependent`: the circles of a Heegaard diagram.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open Surface.PolygonIntersection (freeClass homologyMap homologyMap_freeClass
  circleHomologyOneEquiv_freeClass)
open scoped Manifold ContDiff Real

noncomputable section

namespace Checks.Heegaard

/-! ### Relations between the circles -/

/-- **Circles that separate a closed surface satisfy a relation**: a combination of them, not all
coefficients zero, on which no map to the circle turns. -/
theorem exists_relation_of_not_isPreconnected {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] [PreconnectedSpace X] {n : ℕ} {c : Fin n → Circle → X}
    (hc : IsCurveFamily c) (hsep : ¬IsPreconnected (⋃ i, range (c i))ᶜ) :
    ∃ m : Fin n → ℤ, m ≠ 0 ∧ ∀ u : C(X, Circle),
      ∑ i, m i * Circle.degree (u.comp ⟨c i, hc.continuous i⟩) = 0 := by
  classical
  have hcl : IsClosed (⋃ i, range (c i)) :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (hc.continuous i)).isClosed
  -- the two parts
  obtain ⟨u, v, hu, hv, hsub, ⟨x₁, hx₁, hx₁u⟩, ⟨x₂, hx₂, hx₂v⟩, hne⟩ :
      ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ (⋃ i, range (c i))ᶜ ⊆ u ∪ v ∧
        ((⋃ i, range (c i))ᶜ ∩ u).Nonempty ∧ ((⋃ i, range (c i))ᶜ ∩ v).Nonempty ∧
          ¬((⋃ i, range (c i))ᶜ ∩ (u ∩ v)).Nonempty := by
    simpa [IsPreconnected] using hsep
  set f : X → ℤ := fun x => if x ∈ u then 1 else 0 with hfdef
  have hf : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, f z = f p := fun p hp => by
    have hO := hcl.isOpen_compl.eventually_mem (show p ∈ (⋃ i, range (c i))ᶜ from hp)
    rcases hsub hp with h | h
    · exact (hu.eventually_mem h).mono fun z hz => by simp [f, h, hz]
    · filter_upwards [hO, hv.eventually_mem h] with z hz hzv
      have h1 : z ∉ u := fun hzu => hne ⟨z, hz, hzu, hzv⟩
      have h2 : p ∉ u := fun hpu => hne ⟨p, hp, hpu, h⟩
      simp [f, h1, h2]
  -- the jump is constant along each circle
  have hother : ∀ i θ, ∀ᶠ y in 𝓝 (c i (Circle.exp θ)), y ∉ range (c i) → y ∉ ⋃ k, range (c k) :=
    fun i θ => by
      have hK : IsClosed (⋃ k : {k : Fin n // k ≠ i}, range (c k)) :=
        isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed
      have hx : c i (Circle.exp θ) ∈ (⋃ k : {k : Fin n // k ≠ i}, range (c k))ᶜ := fun h => by
        obtain ⟨⟨k, hk⟩, hkx⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hc.disjoint hk) hkx (mem_range_self _)
      filter_upwards [hK.isOpen_compl.eventually_mem hx] with y hy hyi h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      by_cases hki : k = i
      · exact hyi (hki ▸ hk)
      · exact hy (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)
  have hloc : ∀ i θ, ∃ n : ℤ, ∀ᶠ a in 𝓝 θ, HasJump f (c i) a n := fun i θ => by
    obtain ⟨n, -, hn⟩ := exists_eventually_hasJump (hc.injective i) (hc.contMDiff i)
      (hc.velocity_ne_zero i) (x₀ := c i (Circle.exp θ)) (θ := θ) (mem_chart_source ℂ _) (f := f)
      ((hother i θ).mono fun y hy h => hf y (hy h))
    exact ⟨n, hn.mono fun a ha => ha.1⟩
  choose m hm using hloc
  have hml : ∀ i, IsLocallyConstant (m i) := fun i =>
    (IsLocallyConstant.iff_eventually_eq _).2 fun θ =>
      (hm i θ).mono fun a ha => (hm i a).self_of_nhds.unique ha
  have hJ : ∀ i θ, HasJump f (c i) θ (m i 0) := fun i θ =>
    (hml i).apply_eq_of_preconnectedSpace 0 θ ▸ (hm i θ).self_of_nhds
  refine ⟨fun i => m i 0, fun h0 => ?_, fun w => ?_⟩
  · -- without jumps the function is constant
    have hset : (⋃ _ : Fin 1, Manifold3.circleSet c) = ⋃ i, range (c i) := by
      simp [Manifold3.circleSet, iUnion_const]
    have key := HS.eq_zero_of_hasJump_zero (C := fun _ : Fin 1 => c) (fun _ => hc)
      (Z := ∅) finite_empty (fun i i' h => absurd (Subsingleton.elim i i') h) (g := f)
      (fun p hp q hq => ?_) (fun _ i θ _ => ?_) (y₀ := x₂) (by rw [hset]; exact hx₂)
      (notMem_empty _) ?_ x₁ (by rw [hset, union_empty]; exact hx₁)
    · simp [f, hx₁u] at key
    · rw [hset] at hp hq
      have hfc : ContinuousOn f (⋃ i, range (c i))ᶜ := fun y hy =>
        (tendsto_nhds_of_eventually_eq (hf y hy)).mono_left nhdsWithin_le_nhds
      exact isPreconnected_connectedComponentIn.constant
        (hfc.mono (connectedComponentIn_subset _ _)) hq (mem_connectedComponentIn hp)
    · have h := congrFun h0 i
      simp only [Pi.zero_apply] at h
      exact h ▸ hJ i θ
    · have : x₂ ∉ u := fun h => hne ⟨x₂, hx₂, h, hx₂v⟩
      simp [f, this]
  · choose H hH using fun i => Surgery.exists_isCircleLift w (hc.continuous i)
    have key := sum_jump_mul_degree_eq_zero (m := 1) (c := fun _ => c) (fun _ => hc) (f := f)
      (A := fun _ i => m i 0) (u := w) (H := fun _ => H)
      (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun p hp => hf p fun h => hp (mem_iUnion.2 ⟨0, h⟩))
      (fun _ i θ _ => hJ i θ) (fun _ => hH)
      (n := fun _ i => Circle.degree (w.comp ⟨c i, hc.continuous i⟩))
      (fun _ i θ => Circle.lift_add_two_pi (f := w.comp ⟨c i, hc.continuous i⟩) (hH i).1
        (hH i).2 θ)
    simpa using key

/-- **Disjoint circles on a closed surface are smooth circles of a Riemann surface.** -/
theorem exists_isCurveFamily {X : Type*} [TopologicalSpace X] {g n : ℕ}
    (hX : Surface.IsOfType X g 0 0) {c : Fin n → Circle → X} (hc : ∀ i, IsEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : ChartedSpace ℂ L) (_ : RiemannSurface L)
      (e : X ≃ₜ L) (c' : Fin n → Circle → L), IsCurveFamily c' ∧ (∀ i, IsEmbedding (c' i)) ∧
        ∀ i, range (c' i) = e '' range (c i) := by
  obtain ⟨e₀⟩ := SmallGenus.nonempty_homeomorph_standard hX
  obtain ⟨cs, hR, -⟩ := Manifold.exists_riemannSurface_regularLevel
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) (Surface.contDiff_defect g) isOpen_univ
    fun q _ hq => Surface.StandardModel.fderiv_defect_ne_zero
      ((Surface.isRegularLevelSet_standard g).mem_iff q |>.2 hq)
  let L := Manifold.levelSurface (Surface.StandardModel.defect g) univ
  let e : X ≃ₜ L := e₀.trans (Homeomorph.setCongr (Set.ext fun q =>
    ((Surface.isRegularLevelSet_standard g).mem_iff q).trans (and_iff_right (mem_univ q)).symm))
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  have : CompactSpace L := (e₀.symm.trans e).compactSpace
  obtain ⟨T, c', -, -, -, hc', hr⟩ := Surface.exists_isotopy_smooth_circles (X := L)
    (a := fun i => e ∘ c i) (fun i => e.isEmbedding.comp (hc i))
    (fun i j hij => by
      simpa only [range_comp] using (disjoint_image_iff e.injective).2 (hd hij))
    isClosed_empty fun _ => disjoint_empty _
  have hr' : ∀ i, range (c' i) = e.trans (T 1) '' range (c i) := fun i => by
    rw [hr i, range_comp, image_image]
    rfl
  refine ⟨L, inferInstance, cs, hR, e.trans (T 1), c', Diag.isCurveFamily_of_isSmoothEmbedding hc'
    fun i j hij => ?_, fun i => (hc' i).isEmbedding, hr'⟩
  simpa only [hr'] using (disjoint_image_iff (e.trans (T 1)).injective).2 (hd hij)

/-! ### Homology -/

/-- A class of the first homology of a closed surface that every map to the circle kills is zero. -/
theorem eq_zero_of_forall_homologyMap_eq_zero {X : Type} [TopologicalSpace X] {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) {x : Surface.PolygonIntersection.Homology X}
    (h : ∀ u : C(X, Circle), homologyMap u x = 0) : x = 0 := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
    (ULift.moduleEquiv.symm.toModuleIso : ModuleCat.of ℤ ℤ ≅ ModuleCat.of ℤ (ULift.{0} ℤ))
  have hinj : Injective (F.hom.app (TopCat.of X)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  refine hinj ?_
  rw [map_zero]
  refine hX.eq_zero_of_forall_map_eq_zero _ fun u => ?_
  have hn := F.hom.naturality (TopCat.ofHom u)
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hn) x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  refine Eq.trans h1.symm ?_
  exact (congrArg _ (h u)).trans (map_zero _)

/-- **Relations in homology.**  A combination of loops of a closed surface is null-homologous
exactly when no map of the surface to the circle turns along it. -/
theorem linearCombination_loopClass_eq_zero_iff {X : Type} [TopologicalSpace X] {g n : ℕ}
    (hX : Surface.IsOfType X g 0 0) (c : Fin n → C(Circle, X)) (m : Fin n → ℤ) :
    Fintype.linearCombination ℤ (fun i => loopClass ℤ (c i)) m = 0 ↔
      ∀ u : C(X, Circle), ∑ i, m i * Circle.degree (u.comp (c i)) = 0 := by
  let E := Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
  have hval : ∀ u : C(X, Circle), E (homologyMap u
      (Fintype.linearCombination ℤ (fun i => loopClass ℤ (c i)) m)) =
        ∑ i, m i * Circle.degree (u.comp (c i)) := fun u => by
    rw [Fintype.linearCombination_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, E.map_smul, FiniteTypeSurface.loopClass_eq_freeClass,
      homologyMap_freeClass, circleHomologyOneEquiv_freeClass, smul_eq_mul]
  refine ⟨fun h u => by rw [← hval, h, map_zero, map_zero], fun h =>
    eq_zero_of_forall_homologyMap_eq_zero hX fun u => E.injective ?_⟩
  rw [hval, h, map_zero]

/-- Disjoint circles with connected complement have maps to the circle whose degrees along them
form the identity matrix. -/
theorem exists_dual_maps {X : Type} [TopologicalSpace X] {g n : ℕ} (hX : Surface.IsOfType X g 0 0)
    {c : Fin n → C(Circle, X)} (hc : ∀ i, IsEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hconn : IsConnected (⋃ i, range (c i))ᶜ) :
    ∃ v : Fin n → C(X, Circle),
      ∀ i k, Circle.degree ((v i).comp (c k)) = if i = k then 1 else 0 := by
  have hS := hX.isSurfaceOfType
  have := hS.compactSpace
  have := (SmallGenus.nonempty_homeomorph_standard hX).some.isEmbedding.t2Space
  have hplane : Canon.HasPlaneCharts X := by
    refine Canon.hasPlaneCharts_of_manifoldInterior_eq_univ (compl_empty_iff.1 ?_)
    have := hS.boundaryComponents.some.isEmpty
    exact eq_empty_of_forall_notMem fun x hx => isEmptyElim (ConnectedComponents.mk
      (⟨x, hx⟩ : Canon.manifoldBoundary 2 X))
  obtain ⟨B, hBe, hBd, hBA⟩ := BDC.exists_circles_subset hplane
    (isClosed_iUnion_of_finite fun i => (isCompact_range (hc i).continuous).isClosed).isOpen_compl
    hconn.nonempty n
  obtain ⟨_, _, o, hs, -, -⟩ := Bridge.exists_smooth_curveSystem hS (fun i => c i) B
    (fun i : Fin 0 => i.elim0) hc hBe hd hBd fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp.2
      exact absurd hp.1 (hBA i hi)
  choose f hf hfr using hs
  exact BDC.exists_dual_circleMaps o hf (fun i j hij => by simpa only [hfr] using hd hij)
    (by simpa only [hfr] using hconn.isPreconnected) c hc fun i => (hfr i).symm

/-- **Disjoint circles on a closed surface have a connected complement exactly when their classes
in first homology are linearly independent.** -/
theorem isConnected_compl_iff_linearIndependent {X : Type} [TopologicalSpace X] {g n : ℕ}
    (hX : Surface.IsOfType X g 0 0) {c : Fin n → C(Circle, X)} (hc : ∀ i, IsEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    IsConnected (⋃ i, range (c i))ᶜ ↔ LinearIndependent ℤ fun i => loopClass ℤ (c i) := by
  classical
  have := hX.connectedSpace
  rw [linearIndependent_iff_injective_fintypeLinearCombination, injective_iff_map_eq_zero]
  refine ⟨fun hconn m hm => funext fun i => ?_, fun hind => ?_⟩
  · obtain ⟨v, hv⟩ := exists_dual_maps hX hc hd hconn
    simpa [hv] using (linearCombination_loopClass_eq_zero_iff hX c m).1 hm (v i)
  · obtain ⟨L, _, _, _, e, c', hc', hce, hr⟩ := exists_isCurveFamily hX hc hd
    have : PreconnectedSpace L := e.surjective.denseRange.preconnectedSpace e.continuous
    have : CompactSpace L := by
      have := hX.isSurfaceOfType.compactSpace
      exact e.compactSpace
    have himg : (⋃ i, range (c' i))ᶜ = e '' (⋃ i, range (c i))ᶜ := by
      rw [e.image_compl, image_iUnion]
      simp only [hr]
    obtain ⟨x⟩ := hX.nonempty
    have : Nonempty L := ⟨e x⟩
    refine ⟨?_, by_contra fun hsep => ?_⟩
    · have h := (dense_compl_iUnion_range hc').nonempty
      rw [himg] at h
      exact h.of_image
    · obtain ⟨m, hm0, hm⟩ := exists_relation_of_not_isPreconnected hc' fun h => hsep <| by
        rw [himg] at h
        exact e.isEmbedding.isInducing.isPreconnected_image.1 h
      choose ε hε using fun i => BDC.exists_units_degree_comp ⟨c' i, hc'.continuous i⟩
        ((e : C(X, L)).comp (c i)) (hce i) (e.isEmbedding.comp (hc i)) (by
          rw [ContinuousMap.coe_mk, hr i]
          exact (range_comp e (c i)).symm)
      have hrel : Fintype.linearCombination ℤ (fun i => loopClass ℤ (c i))
          (fun i => m i * ε i) = 0 :=
        (linearCombination_loopClass_eq_zero_iff hX c _).2 fun u => by
          rw [← hm (u.comp (e.symm : C(L, X)))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hε, mul_assoc]
          congr 3
          ext z
          simp
      refine hm0 (funext fun i => ?_)
      exact (mul_eq_zero.1 (congrFun (hind _ hrel) i)).resolve_right (Units.ne_zero (ε i))

/-! ### Heegaard diagrams -/

/-- **Heegaard diagrams by linear independence.**  On the surface of a Heegaard splitting of genus
`g` let two families of `g` disjoint simple closed curves bound discs in the lower and in the upper
handlebody.  They form a Heegaard diagram exactly when the classes of each family are linearly
independent in the first integral homology of the surface. -/
theorem isHeegaardDiagram_iff_linearIndependent {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    {a b : Fin g → C(Circle, ↥(H₁ ∩ H₂))} (ha : ∀ i, Injective (a i)) (hb : ∀ i, Injective (b i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (haF : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₁ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₂ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = a i u)
    (hbF : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = b i u) :
    Manifold3.IsHeegaardDiagram g H₁ H₂ (fun i z => a i z) (fun i z => b i z) ↔
      (LinearIndependent ℤ fun i => loopClass ℤ (a i)) ∧
        LinearIndependent ℤ fun i => loopClass ℤ (b i) := by
  obtain ⟨e⟩ := hs.nonempty_homeomorph_inter
  have hX : Surface.IsOfType ↥(H₁ ∩ H₂) g 0 0 :=
    (Manifold3.isOfType_frontier_handlebody g).of_homeomorph e.symm
  have hval : IsEmbedding (Subtype.val : ↥(H₁ ∩ H₂) → M) := .subtypeVal
  have hemb : ∀ {c : Fin g → C(Circle, ↥(H₁ ∩ H₂))}, (∀ i, Injective (c i)) → ∀ i,
      IsEmbedding (c i) := fun {c} hc i => ((c i).continuous.isClosedEmbedding (hc i)).isEmbedding
  have hcon : ∀ c : Fin g → C(Circle, ↥(H₁ ∩ H₂)),
      IsConnected ((H₁ ∩ H₂) \ ⋃ i, range fun z => (c i z : M)) ↔
        IsConnected (⋃ i, range (c i))ᶜ := fun c => by
    have himg : (H₁ ∩ H₂) \ (⋃ i, range fun z => (c i z : M)) =
        Subtype.val '' (⋃ i, range (c i))ᶜ := by
      rw [image_compl_eq_range_sdiff_image hval.injective, Subtype.range_coe, image_iUnion]
      simp only [← range_comp]
      rfl
    rw [himg]
    exact ⟨fun h => ⟨h.nonempty.of_image, hval.isInducing.isPreconnected_image.1 h.isPreconnected⟩,
      fun h => h.image _ hval.continuous.continuousOn⟩
  have hdis : ∀ {c : Fin g → C(Circle, ↥(H₁ ∩ H₂))},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range fun z => (c i z : M)) (range fun z => (c j z : M)) :=
    fun hc i j hij => by
      have h := (disjoint_image_iff hval.injective).2 (hc hij)
      rwa [← range_comp, ← range_comp] at h
  rw [← isConnected_compl_iff_linearIndependent hX (hemb ha) had,
    ← isConnected_compl_iff_linearIndependent hX (hemb hb) hbd, ← hcon, ← hcon]
  exact ⟨fun h => ⟨h.lower_connected, h.upper_connected⟩, fun h =>
    { isHeegaardSplitting := hs
      lower_isEmbedding := fun i => hval.comp (hemb ha i)
      upper_isEmbedding := fun i => hval.comp (hemb hb i)
      lower_subset := fun i => range_subset_iff.2 fun z => (a i z).2
      upper_subset := fun i => range_subset_iff.2 fun z => (b i z).2
      lower_disjoint := hdis had
      upper_disjoint := hdis hbd
      lower_bounds := haF
      upper_bounds := hbF
      lower_connected := h.1
      upper_connected := h.2 }⟩

end Checks.Heegaard

end
