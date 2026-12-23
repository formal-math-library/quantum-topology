/-
Discs for the complex structure of a symmetric product that avoid a set of points of the surface
have their moving points outside the closure of that set.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.StandardDisk
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Canon.Lemmas.SymmetricProduct.RootSum
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Analysis.Complex.AbsMax

/-!
# Localisation of holomorphic discs in a symmetric product

Let `u` be a disc in the symmetric product that is holomorphic for the complex structure.  A
point `q` that is a limit of points which `u` avoids is either avoided inside or belongs to every
tuple of `u`: otherwise, by the minimum modulus principle, a nearby avoided point would be taken.
So when the domain vanishes outside an open set `U`, all the points of the disc lie in `U` or are
constant.

## Main results

* `FloerAnalysis.NICE.eventually_mem_points`: the points of the closure of the avoided set are
  constant.
* `FloerAnalysis.NICE.mem_or_mem_ends`: a point of the disc moves inside `U` or is an entry of
  both ends.
* `FloerAnalysis.NICE.filter_points_eq`: the constant part of a disc.
* `FloerAnalysis.NICE.differentiableAt_sum_points`: sums of a holomorphic function over the
  points of the disc are holomorphic.
-/

noncomputable section

namespace FloerAnalysis

namespace NICE

open Set Metric Complex Filter SymmetricProductSpace
open HeegaardFloer
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- Near an unordered tuple, the neighbourhoods within a set are the images of those of a
tuple that represents it. -/
theorem map_nhdsWithin_mk (A : Set (SymmetricProductSpace S d)) (p : Fin d → S) :
    Filter.map (mk : (Fin d → S) → SymmetricProductSpace S d) (𝓝[mk ⁻¹' A] p) = 𝓝[A] mk p := by
  rw [nhdsWithin, nhdsWithin, ← comap_principal, Filter.push_pull,
    isOpenQuotientMap_mk.map_nhds_eq]

/-- The sum of a function over the points is continuous on the tuples of points of a set on which
the function is continuous. -/
theorem continuousOn_sum_points {C : Set S} {g : S → ℂ} (hg : ContinuousOn g C) :
    ContinuousOn (fun x : SymmetricProductSpace S d => ((points x).map g).sum)
      {x | ∀ q ∈ points x, q ∈ C} := by
  intro x hx
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [ContinuousWithinAt, ← map_nhdsWithin_mk, Filter.tendsto_map'_iff,
    preimage_mk_setOf_forall_mem]
  have hp : p ∈ {p : Fin d → S | ∀ k, p k ∈ C} := fun k => hx _ (mem_points_mk.2 ⟨k, rfl⟩)
  have hsum : ContinuousWithinAt (fun p : Fin d → S => ∑ k, g (p k))
      {p | ∀ k, p k ∈ C} p :=
    (continuousOn_finsetSum _ fun k _ =>
      hg.comp (continuous_apply k).continuousOn fun q hq => (Set.mem_ofPred_eq (p := fun p : Fin d → S => ∀ k, p k ∈ C)).mp hq k) p hp
  simpa [Function.comp_def, points_mk, List.sum_ofFn] using hsum.tendsto

/-- The tuples with all points in a closed set form a closed set. -/
theorem isClosed_setOf_forall_mem {C : Set S} (hC : IsClosed C) :
    IsClosed {x : SymmetricProductSpace S d | ∀ q ∈ points x, q ∈ C} := by
  rw [← isQuotientMap_mk.isClosed_preimage, preimage_mk_setOf_forall_mem,
    show {p : Fin d → S | ∀ k, p k ∈ C} = ⋂ k, (fun p : Fin d → S => p k) ⁻¹' C by ext p; simp]
  exact isClosed_iInter fun k => hC.preimage (continuous_apply k)

/-- Near a tuple, and among tuples of points of `K` and a finite set outside it, the number of
entries equal to a point outside `K` does not change. -/
theorem eventually_count_eq [T2Space S] [DecidableEq S] {K : Set S} (hK : IsClosed K) {T : Set S}
    (hT : T.Finite) {t : S} (htK : t ∉ K) (x : SymmetricProductSpace S d) :
    ∀ᶠ y in 𝓝[{y | ∀ q ∈ points y, q ∈ K ∪ T}] x,
      (points y).count t = (points x).count t := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [← map_nhdsWithin_mk, Filter.eventually_map, preimage_mk_setOf_forall_mem]
  have hcl : IsClosed (K ∪ (T \ {t})) := hK.union (hT.sdiff.isClosed)
  have hev : ∀ᶠ p' in 𝓝 p, ∀ k,
      (p k = t → p' k ∉ K ∪ (T \ {t})) ∧ (p k ≠ t → p' k ≠ t) := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : p k = t
    · filter_upwards [(continuous_apply k).continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds
        (show p k ∈ (K ∪ (T \ {t}))ᶜ by simp [hk, htK]))] with p' hp'
      exact ⟨fun _ => hp', fun h => absurd hk h⟩
    · filter_upwards [(continuous_apply k).continuousAt.eventually_ne hk] with p' hp'
      exact ⟨fun h => absurd h hk, fun _ => hp'⟩
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with p' hp' hmem
  have hiff : ∀ k, p' k = t ↔ p k = t := fun k => by
    refine ⟨fun h => by_contra fun hk => (hp' k).2 hk h, fun h => by_contra fun hne => ?_⟩
    rcases hmem k with h' | h'
    · exact (hp' k).1 h (Or.inl h')
    · exact (hp' k).1 h (Or.inr ⟨h', hne⟩)
  rw [points_mk, points_mk, ← Fin.univ_val_map, ← Fin.univ_val_map, Multiset.count_map,
    Multiset.count_map]
  congr 1
  exact Multiset.filter_congr fun k _ => by simp only [eq_comm (a := t), hiff]

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- In the chart of a point of the open disc the coefficients of the tuples of a disc are complex
differentiable, and there all points lie in the chart of the surface that gives the chart. -/
theorem exists_chart (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) 1 ∧
      (∀ q ∈ points (diskExtension u z), q ∈ φ.source) ∧
      DifferentiableAt ℂ (fun w => coefficients φ (diskExtension u w)) z := by
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec
    (exists_mem_maximalAtlas_forall_mem_source (diskExtension u z₀))
  refine ⟨_, hφ, ?_⟩
  have hc : ContinuousAt (diskExtension u) z₀ :=
    (MultiplicityUnique.continuousOn_diskExtension u).continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz₀) ball_subset_closedBall)
  filter_upwards [isOpen_ball.mem_nhds hz₀, hc.preimage_mem_nhds
    ((chartAt (Fin d → ℂ) (diskExtension u z₀)).open_source.mem_nhds
      (mem_chart_source _ _))] with z hz hz'
  exact ⟨hz, hz', StandardDisk.differentiableAt_chartAt_comp hu hz hz'⟩

/-- The sum over the points of a disc of a function that is holomorphic on an open set containing
the points at `z₀` is complex differentiable at `z₀`. -/
theorem differentiableAt_sum_points
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {W : Set S} (hW : IsOpen W) {g : S → ℂ}
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g W) (hmem : ∀ q ∈ points (diskExtension u z₀), q ∈ W) :
    DifferentiableAt ℂ (fun z => ((points (diskExtension u z)).map g).sum) z₀ := by
  obtain ⟨φ, hφ, hev⟩ := exists_chart hu hz₀
  obtain ⟨-, hsrc₀, hd₀⟩ := hev.self_of_nhds
  set Ω := φ.target ∩ φ.symm ⁻¹' W
  have hΩ : IsOpen Ω := φ.isOpen_inter_preimage_symm hW
  have hgd : DifferentiableOn ℂ (g ∘ φ.symm) Ω := by
    rw [← mdifferentiableOn_iff_differentiableOn]
    exact hg.comp (((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).mono inter_subset_left)
      fun _ h => h.2
  have hroots : ∀ w ∈ (monicPolynomial (coefficients φ (diskExtension u z₀))).roots, w ∈ Ω := by
    intro w hw
    rw [roots_monicPolynomial_coefficients] at hw
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hw
    refine ⟨φ.map_source (hsrc₀ q hq), ?_⟩
    rw [mem_preimage, φ.left_inv (hsrc₀ q hq)]
    exact hmem q hq
  refine (((analyticAt_sum_roots hΩ hgd hroots).differentiableAt).comp z₀ hd₀).congr_of_eventuallyEq ?_
  filter_upwards [hev] with z hz
  simp only [Function.comp_apply, roots_monicPolynomial_coefficients, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => by
    simp [φ.left_inv (hz.2.1 q hq)])

/-- The set of the points of the surface that a disc avoids inside. -/
def avoidedPoints (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Set S :=
  {q | ∀ z ∈ ball (0 : ℂ) 1, q ∉ points (diskExtension u z)}

/-- A point of a tuple of a holomorphic disc that is a limit of avoided points is a point of all
nearby tuples. -/
theorem eventually_mem_points (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {q : S} (hq : q ∈ points (diskExtension u z₀))
    (hA : q ∈ closure (avoidedPoints u)) :
    ∀ᶠ z in 𝓝 z₀, q ∈ points (diskExtension u z) := by
  obtain ⟨φ, -, hev⟩ := exists_chart hu hz₀
  have hqs : q ∈ φ.source := hev.self_of_nhds.2.1 q hq
  set e : ℂ → Fin d → ℂ := fun z => coefficients φ (diskExtension u z) with he
  set F : ℂ → ℂ → ℂ := fun c z => c ^ d + ∑ i : Fin d, e z i * c ^ (i : ℕ)
  have hF : ∀ c z, F c z = 0 ↔ ∃ r ∈ points (diskExtension u z), φ r = c := by
    intro c z
    obtain ⟨p, hp⟩ := mk_surjective (diskExtension u z)
    have : F c z = ∏ k, (c - φ (p k)) := by
      rw [prod_sub_eq]
      simp only [F, he, ← hp]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [show (fun k => φ (p k)) = φ ∘ p from rfl, ← map_mk, coefficients_map]
      rfl
    simp only [this, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, ← hp,
      mem_points_mk]
    exact ⟨fun ⟨k, hk⟩ => ⟨p k, ⟨k, rfl⟩, hk.symm⟩, fun ⟨_, ⟨k, hk⟩, hr⟩ => ⟨k, by rw [hk, hr]⟩⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hFd : ∀ c, DifferentiableOn ℂ (F c) (ball z₀ ρ) := fun c z hz =>
    ((differentiableAt_const (c ^ d)).add (DifferentiableAt.fun_sum fun i _ =>
      (differentiableAt_pi.1 (hball z hz).2.2 i).mul_const _)).differentiableWithinAt
  have hc₀ : F (φ q) z₀ = 0 := (hF _ _).2 ⟨q, hq, rfl⟩
  rcases ((hFd (φ q)).analyticAt (ball_mem_nhds z₀ hρ)).eventually_eq_zero_or_eventually_ne_zero
    with h0 | h0
  · filter_upwards [h0, hev] with z hz hzev
    obtain ⟨r, hr, hre⟩ := (hF _ _).1 hz
    rwa [← φ.injOn (hzev.2.1 r hr) hqs hre]
  · exfalso
    obtain ⟨δ₁, hδ₁, hne⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h0)
    set r := min ρ δ₁ / 2 with hr
    have hr0 : 0 < r := by
      have := lt_min hρ hδ₁
      linarith
    have hsub : closedBall z₀ r ⊆ ball z₀ ρ :=
      closedBall_subset_ball (by have := min_le_left ρ δ₁; linarith)
    have hsph : ∀ z ∈ sphere z₀ r, F (φ q) z ≠ 0 := fun z hz => by
      refine hne z (mem_ball.2 ?_) (fun h => ?_)
      · rw [mem_sphere.1 hz]
        have := min_le_right ρ δ₁
        linarith
      · rw [h, mem_sphere, dist_self] at hz
        exact hr0.ne hz
    have hFc : ∀ c, ContinuousOn (F c) (closedBall z₀ r) := fun c => (hFd c).continuousOn.mono hsub
    have hcont : ∀ z ∈ closedBall z₀ r, ContinuousAt (Function.uncurry F) (φ q, z) := fun z hz => by
      have hec : ContinuousAt e z := ((hball z (hsub hz)).2.2).continuousAt
      exact (continuousAt_fst.pow d).add (tendsto_finsetSum _ fun i _ =>
        (ContinuousAt.comp_of_eq (f := Prod.snd) (x := (φ q, z))
          ((continuous_apply i).continuousAt.comp hec) continuousAt_snd rfl).mul
          (continuousAt_fst.pow _))
    obtain ⟨zm, hzm, hmin⟩ := (isCompact_sphere z₀ r).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hr0.le) ((hFc (φ q)).norm.mono sphere_subset_closedBall)
    set δ := ‖F (φ q) zm‖
    have hδ : 0 < δ := norm_pos_iff.2 (hsph zm hzm)
    have hev1 : ∀ᶠ c in 𝓝 (φ q), ∀ z ∈ sphere z₀ r, δ / 2 < ‖F c z‖ := by
      refine (isCompact_sphere z₀ r).eventually_forall_of_forall_eventually fun z hz => ?_
      have h1 : δ / 2 < ‖Function.uncurry F (φ q, z)‖ := by
        have : δ ≤ ‖F (φ q) z‖ := hmin hz
        simp only [Function.uncurry_apply_pair]
        linarith
      exact (hcont z (sphere_subset_closedBall hz)).norm.eventually (lt_mem_nhds h1)
    have hev2 : ∀ᶠ c in 𝓝 (φ q), ‖F c z₀‖ < δ / 2 := by
      have h1 : ContinuousAt (fun c => F c z₀) (φ q) :=
        (hcont z₀ (mem_closedBall_self hr0.le)).comp (f := fun c => (c, z₀))
          (continuousAt_id.prodMk continuousAt_const)
      exact h1.norm.eventually (gt_mem_nhds (by simp only [hc₀, norm_zero]; linarith))
    have hev3 : ∀ᶠ q' in 𝓝 q, q' ∈ φ.source ∧
        (∀ z ∈ sphere z₀ r, δ / 2 < ‖F (φ q') z‖) ∧ ‖F (φ q') z₀‖ < δ / 2 :=
      (φ.open_source.eventually_mem hqs).and
        (((φ.continuousAt hqs).eventually (hev1.and hev2)))
    obtain ⟨q', hq', hq'A⟩ := mem_closure_iff_nhds.1 hA _ hev3
    obtain ⟨hq's, hbig, hsmall⟩ := hq'
    have hnz : ∀ z ∈ closedBall z₀ r, F (φ q') z ≠ 0 := fun z hz h => by
      obtain ⟨r', hr', hre⟩ := (hF _ _).1 h
      obtain ⟨hzb, hsrcz, -⟩ := hball z (hsub hz)
      exact hq'A z hzb (φ.injOn (hsrcz r' hr') hq's hre ▸ hr')
    have hcl : closure (ball z₀ r) = closedBall z₀ r := closure_ball z₀ hr0.ne'
    have hle : ‖(F (φ q') z₀)⁻¹‖ ≤ (δ / 2)⁻¹ := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => (F (φ q') z)⁻¹)
        isBounded_ball ⟨((hFd _).mono (ball_subset_closedBall.trans hsub)).inv
          fun z hz => hnz z (ball_subset_closedBall hz), ?_⟩ (fun z hz => ?_) ?_
      · rw [hcl]
        exact (hFc _).inv₀ hnz
      · rw [frontier_ball z₀ hr0.ne'] at hz
        rw [norm_inv]
        exact inv_anti₀ (by linarith) (hbig z hz).le
      · rw [hcl]
        exact mem_closedBall_self hr0.le
    rw [norm_inv] at hle
    have h5 : 0 < ‖F (φ q') z₀‖ := norm_pos_iff.2 (hnz z₀ (mem_closedBall_self hr0.le))
    exact absurd hsmall (not_lt.2 ((inv_le_inv₀ h5 (by linarith)).1 hle))

/-- A point of a tuple of a holomorphic disc inside, which is a limit of avoided points, is a
point of all its tuples. -/
theorem mem_points_of_mem_closure (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {q : S} (hq : q ∈ points (diskExtension u z₀))
    (hA : q ∈ closure (avoidedPoints u)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, q ∈ points (diskExtension u z) := by
  have hclosed : IsClosed {x : SymmetricProductSpace S d | q ∈ points x} := by
    have h : {x : SymmetricProductSpace S d | q ∈ points x}ᶜ =
        {x | ∀ r ∈ points x, r ∈ ({q}ᶜ : Set S)} := by
      ext x
      exact ⟨fun h r hr hrq => h (hrq ▸ hr), fun h hx => h q hx rfl⟩
    exact isOpen_compl_iff.1 (h ▸ isOpen_setOf_forall_mem isOpen_compl_singleton)
  have hcu := MultiplicityUnique.continuousOn_diskExtension u
  set Z := {z ∈ ball (0 : ℂ) 1 | q ∈ points (diskExtension u z)}
  have hZo : IsOpen Z := isOpen_iff_mem_nhds.2 fun z hz =>
    inter_mem (isOpen_ball.mem_nhds hz.1) (eventually_mem_points hu hz.1 hz.2 hA)
  have hsub : ball (0 : ℂ) 1 ⊆ Z := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hZo
      ⟨z₀, hz₀, hz₀, hq⟩ ?_
    rintro z ⟨hzc, hzb⟩
    exact ⟨hzb, hclosed.closure_subset_iff.2 (by rintro _ ⟨w, hw, rfl⟩; exact hw.2)
      (ContinuousWithinAt.mem_closure_image
        ((hcu.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hzb) ball_subset_closedBall)
          ).continuousWithinAt) hzc)⟩
  intro z hz
  refine closure_minimal (s := diskExtension u '' ball (0 : ℂ) 1) ?_ hclosed ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact (hsub hw).2
  · exact ((hcu z hz).mono ball_subset_closedBall).mem_closure_image
      (by rwa [closure_ball _ one_ne_zero])

/-- If every point outside `U` is a limit of avoided points, then a point of the disc inside lies
in `U` or is an entry of both ends. -/
theorem mem_or_mem_ends (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u) {U : Set S}
    (hU : ∀ q ∉ U, q ∈ closure (avoidedPoints u)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {q : S}
    (hq : q ∈ points (diskExtension u z)) :
    q ∈ U ∨ (q ∈ points (diskExtension u (-I)) ∧ q ∈ points (diskExtension u I)) :=
  (em (q ∈ U)).imp_right fun h =>
    ⟨mem_points_of_mem_closure hu hz hq (hU q h) _ (by simp),
      mem_points_of_mem_closure hu hz hq (hU q h) _ (by simp)⟩

/-- Let every point outside `U` be a limit of avoided points, `K` be a closed set containing `U`,
and no point of `K` be an entry of both ends.  Then the tuples of the disc consist of points of
`K` and of entries common to the two ends, and their part outside `K` is constant. -/
theorem filter_points_eq (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u) {U K : Set S}
    (hU : ∀ q ∉ U, q ∈ closure (avoidedPoints u)) (hK : IsClosed K) (hUK : U ⊆ K)
    [DecidablePred fun q => q ∉ K] :
    ∀ z ∈ closedBall (0 : ℂ) 1,
      (∀ q ∈ points (diskExtension u z), q ∈ K ∨
        (q ∈ points (diskExtension u (-I)) ∧ q ∈ points (diskExtension u I))) ∧
      (points (diskExtension u z)).filter (fun q => q ∉ K) =
        (points (diskExtension u (-I))).filter fun q => q ∉ K := by
  classical
  set T : Set S := {q | q ∈ points (diskExtension u (-I)) ∧ q ∈ points (diskExtension u I)}
  have hT : T.Finite :=
    ((points (diskExtension u (-I))).toFinset.finite_toSet).subset fun q hq =>
      Multiset.mem_toFinset.2 hq.1
  set A : Set (SymmetricProductSpace S d) := {x | ∀ q ∈ points x, q ∈ K ∪ T}
  have hA : IsClosed A := isClosed_setOf_forall_mem (hK.union hT.isClosed)
  have hcu := MultiplicityUnique.continuousOn_diskExtension u
  have hmem : MapsTo (diskExtension u) (closedBall 0 1) A := fun z hz =>
    closure_minimal (s := diskExtension u '' ball (0 : ℂ) 1)
      (by
        rintro _ ⟨w, hw, rfl⟩ q hq
        exact (mem_or_mem_ends hu hU hw hq).imp (fun h => hUK h) id) hA
      (((hcu z hz).mono ball_subset_closedBall).mem_closure_image
        (by rwa [closure_ball _ one_ne_zero]))
  intro z hz
  refine ⟨hmem hz, Multiset.ext.2 fun t => ?_⟩
  rw [Multiset.count_filter, Multiset.count_filter]
  split_ifs with ht
  · rfl
  refine (convex_closedBall (0 : ℂ) 1).isPreconnected.constant
    (f := fun z => (points (diskExtension u z)).count t) ?_ hz (by simp)
  · intro w hw
    rw [ContinuousWithinAt, nhds_discrete]
    exact tendsto_pure.2 (((hcu w hw).tendsto_nhdsWithin hmem).eventually
      (eventually_count_eq hK hT ht _))

end NICE

end FloerAnalysis
