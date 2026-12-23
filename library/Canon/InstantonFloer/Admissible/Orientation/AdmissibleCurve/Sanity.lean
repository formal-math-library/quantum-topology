/-
Tests for admissible curves.
-/
import Mathlib.Tactic
import Canon.InstantonFloer.Admissible.Operators
import Canon.InstantonFloer.Admissible.Orientation.AdmissibleCurve
import Canon.Lemmas.InstantonFloer.Admissible.AdmissibleCurve
import Canon.Lemmas.InstantonFloer.Admissible.RegularFibre
import Canon.Lemmas.InstantonFloer.Admissible.SectionCurve
import Canon.Lemmas.InstantonFloer.CrossingArcs
import Canon.Lemmas.InstantonFloer.TorusTrochoid
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CircleMapCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DeterminantOne
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Lemmas.InstantonFloer.TorusParallel

/-!
# Tests for admissible curves

A coordinate circle of the three-torus is admissible, and together with a parallel copy it is not:
the line bundle of the two has even degree on every surface.  Three parallel circles are admissible
again.  Two coordinate circles that meet are no admissible curve, and neither is a closed curve with
a loop or with a cusp.  A simply connected manifold has none.  Neither the empty set nor a point is
one, and in a disjoint union a curve in one summand is not.  The map to the circle may have critical
points.
-/

noncomputable section

namespace InstantonFloer.Admissible.AdmissibleCurveSanity

open scoped Manifold ContDiff
open Set Topology
open GaugeAnalysis.TwistedTorus (dualCircle)
open FurtherProofs.InstantonKnot

/-- **A coordinate circle of the three-torus is admissible.** -/
theorem isAdmissibleCurve_torus :
    IsAdmissibleCurve (Manifold.FlatTorus.orientation 3) dualCircle :=
  GaugeAnalysis.TwistedTorus.isAdmissibleCurve_dualCircle _

section Arcs

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] [BoundarylessManifold I M]

/-- **Near a point an admissible curve is one arc**: two arcs in it that pass through the point meet
again. -/
theorem exists_eq_of_isAdmissibleCurve {o : Manifold.Orientation I M} {w : Set M}
    (h : IsAdmissibleCurve o w) {α β : ℝ → M} (hα : Continuous α) (hβ : Continuous β)
    (h0 : α 0 = β 0) (hαw : ∀ t, α t ∈ w) (hβw : ∀ t, β t ∈ w) {ε : ℝ} (hε : 0 < ε)
    (hαi : InjOn α (Icc (-ε) ε)) (hβi : InjOn β (Icc (-ε) ε)) :
    ∃ s ∈ Icc (-ε) ε, ∃ t ∈ Icc (-ε) ε, s ≠ 0 ∧ α s = β t := by
  obtain ⟨n, c, hc, hd, rfl, -⟩ := h
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hαw 0)
  have hnear {γ : ℝ → M} (hγ : Continuous γ) (hγ0 : γ 0 ∈ range (c k))
      (hγw : ∀ t, γ t ∈ ⋃ k, range (c k)) : ∀ᶠ t in 𝓝 0, γ t ∈ range (c k) := by
    have h1 : IsClosed (⋃ l ∈ {l | l ≠ k}, range (c l)) :=
      (toFinite _).isClosed_biUnion fun l _ =>
        (isCompact_range (c l).contMDiff.continuous).isClosed
    have h2 : γ 0 ∉ ⋃ l ∈ {l | l ≠ k}, range (c l) := fun h => by
      obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hd hl) h hγ0
    filter_upwards [hγ.continuousAt.eventually (h1.isOpen_compl.mem_nhds h2)] with t ht
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hγw t)
    by_cases hlk : l = k
    · exact hlk ▸ hl
    · exact absurd (mem_iUnion₂.2 ⟨l, hlk, hl⟩) ht
  exact InstantonFloer.CrossingArcs.exists_eq_of_isEmbedding (hc k).1 hα hβ h0
    (hnear hα hk hαw) (hnear hβ (h0 ▸ hk) hβw) hε hαi hβi

end Arcs

section Torus

open InstantonFloer.TorusAxis Manifold.FlatTorus

/-- **The circles of a curve are disjoint**: two coordinate circles of the three-torus that meet are
no admissible curve, though a surface crosses them once. -/
theorem not_isAdmissibleCurve_cross : ¬ IsAdmissibleCurve (Manifold.FlatTorus.orientation 3)
    (range (circle 1 0) ∪ range (circle 2 0)) := by
  intro hw
  have hmem (j : Fin 3) (t : ℝ) : curve j 0 t ∈ range (circle j 0) := by
    rw [range_circle, ← range_curve]
    exact ⟨t, rfl⟩
  have hint {r : ℝ} {m : ℤ} (hr : |r| ≤ 2) (hm : r = m * (2 * Real.pi)) : r = 0 := by
    have h1 : |(m : ℝ)| < 1 := by
      by_contra! h1
      rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hr
      nlinarith [Real.two_le_pi]
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hm, Int.cast_zero, zero_mul]
  have hinj (j : Fin 3) : InjOn (curve j 0) (Icc (-1) 1) := fun s hs t ht h => by
    obtain ⟨m, hm⟩ := exists_of_curve_eq j 0 h
    exact sub_eq_zero.1 (hint (abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩) hm)
  obtain ⟨s, hs, t, ht, hne, h⟩ := exists_eq_of_isAdmissibleCurve hw
    (contMDiff_curve 1 0).continuous (contMDiff_curve 2 0).continuous
    ((curve_zero _ _).trans (curve_zero _ _).symm) (fun t => .inl (hmem 1 t))
    (fun t => .inr (hmem 2 t)) one_pos (hinj 1) (hinj 2)
  obtain ⟨m, hm⟩ := proj_eq_proj_iff.1 h 1
  rw [line_apply_self, line_apply_of_ne 2 0 t (by decide)] at hm
  refine hne (hint (m := -m) (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) ?_)
  have := Real.pi_ne_zero
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := rfl
  rw [h0] at hm
  push_cast
  field_simp at hm ⊢
  linarith

/-- **The circles of a curve are embedded**: a smooth closed curve with a loop is not admissible,
though a surface crosses it once. -/
theorem not_isAdmissibleCurve_loop : ¬ IsAdmissibleCurve (Manifold.FlatTorus.orientation 3)
    (range (trochoid (Real.pi / 2))) := fun hw => by
  have hcont (a : ℝ) : Continuous fun t => trochoid (Real.pi / 2) (Circle.exp (a + t)) :=
    (trochoid _).contMDiff.continuous.comp (Circle.exp.continuous.comp (continuous_const.add
      continuous_id))
  obtain ⟨s, hs, t, ht, hne, h⟩ := exists_eq_of_isAdmissibleCurve hw (hcont (Real.pi / 2))
    (hcont (-(Real.pi / 2))) (by simpa using trochoid_loop) (fun _ => mem_range_self _)
    (fun _ => mem_range_self _) one_pos (injOn_arc (.inl rfl)) (injOn_arc (.inr rfl))
  exact hne (eq_zero_of_arc_eq hs ht h)

/-- **The circles of a curve are smooth**: a closed curve with a cusp is not admissible, though it
is an embedded circle that has a smooth parametrisation, and a surface crosses it once. -/
theorem not_isAdmissibleCurve_cusp : ¬ IsAdmissibleCurve (Manifold.FlatTorus.orientation 3)
    (range (trochoid 1)) := by
  rintro ⟨n, c, hc, -, hw, -⟩
  obtain ⟨k, z, hz⟩ := mem_iUnion.1 (hw ▸ mem_range_self (Circle.exp Real.pi))
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hd : MDifferentiableAt (𝓡 1) (𝓡 3) (c k) (Circle.exp t) :=
    (c k).contMDiff.mdifferentiableAt (by simp)
  have hi := Manifold.injective_of_ne_zero_of_finrank_eq_one (V := EuclideanSpace ℝ (Fin 1))
    (W := EuclideanSpace ℝ (Fin 3)) (A := mfderiv (𝓡 1) (𝓡 3) (c k) (Circle.exp t)) (by simp)
    ((hc k).2 _)
  exact Manifold.mfderiv_comp_circleExp_ne_zero hd hi <| eq_zero_of_cusp
    (hd.comp t (contMDiff_circleExp.mdifferentiableAt one_ne_zero)).hasMFDerivAt
    (fun s => hw ▸ mem_iUnion.2 ⟨k, _, rfl⟩) hz

end Torus

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] [BoundarylessManifold I M]

/-- **The trivial line bundle is not odd on a surface**: the empty curve is not admissible. -/
theorem not_isAdmissibleCurve_empty [Nonempty M] (o : Manifold.Orientation I M) :
    ¬ IsAdmissibleCurve o ∅ := by
  rintro ⟨n, c, -, -, -, h⟩
  obtain ⟨θ, -, -, ho⟩ := h (Classical.arbitrary M)
  simp at ho

/-- A point is no admissible curve, though a surface through it contains an odd number of its
points. -/
theorem not_isAdmissibleCurve_singleton (o : Manifold.Orientation I M) (p : M) :
    ¬ IsAdmissibleCurve o {p} := by
  rintro ⟨n, c, hc, -, h, -⟩
  obtain ⟨k, z, rfl⟩ := mem_iUnion.1 (h ▸ mem_singleton p)
  have h1 (z' : Circle) : c k z' = c k z := mem_singleton_iff.1 (h ▸ mem_iUnion.2 ⟨k, z', rfl⟩)
  exact absurd ((hc k).1.injective ((h1 1).trans (h1 (-1)).symm)) (by
    intro h2
    have := congrArg (fun z : Circle => (z : ℂ)) h2
    norm_num at this)

/-- Admissible curves are closed. -/
theorem isClosed_of_isAdmissibleCurve {o : Manifold.Orientation I M} {w : Set M}
    (h : IsAdmissibleCurve o w) : IsClosed w := by
  obtain ⟨n, c, -, -, rfl, -⟩ := h
  exact isClosed_iUnion_of_finite fun k => (isCompact_range (c k).contMDiff.continuous).isClosed

/-- **Any smooth map to the circle will do**: it may have critical points on its fibre over `1` and
elsewhere, if only its restrictions to the circles of the curve are regular over `1`. So the manifold
need not fibre over the circle. -/
theorem isAdmissibleCurve_of_smooth_map (o : Manifold.Orientation I M) {n : ℕ}
    {c : Fin n → C^∞⟮𝓡 1, Circle; I, M⟯}
    (hc : ∀ k, IsEmbedding (c k) ∧ ∀ z, mfderiv (𝓡 1) I (c k) z ≠ 0)
    (hd : Pairwise fun k l => Disjoint (range (c k)) (range (c l)))
    (h : ∀ y : M, ∃ θ : C^∞⟮I, M; 𝓡 1, Circle⟯,
      (∀ k z, θ (c k z) = 1 → mfderiv (𝓡 1) (𝓡 1) (θ ∘ c k) z ≠ 0) ∧
        Odd {x ∈ ⋃ k, range (c k) | θ x = 1 ∧ x ∈ connectedComponent y}.ncard) :
    IsAdmissibleCurve o (⋃ k, range (c k)) := by
  refine ⟨n, c, hc, hd, rfl, fun y => ?_⟩
  obtain ⟨θ, hθ, ho⟩ := h y
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I (M := M)
  obtain ⟨θ', h1, h2, h3⟩ := exists_regular_fibre (fun k => (hc k).1.injective) hd
    (⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ : IsClopen (connectedComponent y))
    θ hθ
  exact ⟨θ', h1, h2, h3 ▸ ho⟩

/-- **Every component has an odd surface**: in a disjoint union no curve in one summand is
admissible. -/
theorem not_isAdmissibleCurve_sum {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [CompactSpace N] [T2Space N] [BoundarylessManifold I N] [Nonempty N]
    (o : Manifold.Orientation I (M ⊕ N)) {w : Set (M ⊕ N)} (hw : w ⊆ range Sum.inl) :
    ¬ IsAdmissibleCurve o w := by
  rintro ⟨n, c, -, -, -, h⟩
  let y : M ⊕ N := .inr (Classical.arbitrary N)
  obtain ⟨θ, -, -, ho⟩ := h y
  have hy : connectedComponent y ⊆ range Sum.inr :=
    isClopen_range_inr.connectedComponent_subset ⟨_, rfl⟩
  have h0 : {x ∈ w | θ x = 1 ∧ x ∈ connectedComponent y} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨a, rfl⟩ := hw hx.1
      obtain ⟨b, hb⟩ := hy hx.2.2
      exact Sum.inr_ne_inl hb
  rw [h0, ncard_empty] at ho
  exact absurd ho (by decide)

end General

section Closed

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] (o : Manifold.Orientation (𝓡 3) Y)

/-- A curve on which the double covers of all maps to the circle are trivial is not admissible. -/
theorem not_isAdmissibleCurve_of_hasSign [ConnectedSpace Y] {w : Set Y}
    (h : ∀ ρ : PathTransport Y ℤˣ, HasSign ρ w 1) : ¬ IsAdmissibleCurve o w := fun hw => by
  obtain ⟨θ, hθ, h1, -, ht, ho⟩ := isAdmissibleCurve_iff.1 hw
  obtain ⟨ρ, hρ, -⟩ := exists_pathTransport_of_isCircleMap ⟨hθ, h1⟩
  have := (hρ w ht).unique (h ρ)
  rw [ho.neg_one_pow] at this
  exact absurd this (by decide)

/-- The whole manifold is no admissible curve. -/
theorem not_isAdmissibleCurve_univ [ConnectedSpace Y] : ¬ IsAdmissibleCurve o (univ : Set Y) :=
  fun h => by
    obtain ⟨θ, -, -, -, ht, -⟩ := isAdmissibleCurve_iff.1 h
    have h1 := Official.dense_compl (Official.isLocallyStraight_of_isTransverseCurve ht).2
    rw [compl_univ] at h1
    exact not_nonempty_empty h1.nonempty

/-- **A simply connected manifold has no admissible curve**: every line bundle on it has degree zero
on a surface that a map to the circle gives. -/
theorem not_isAdmissibleCurve_of_simplyConnected [SimplyConnectedSpace Y] (w : Set Y) :
    ¬ IsAdmissibleCurve o w := fun hw => by
  obtain ⟨n, c, hc, hd, hcw, -⟩ := id hw
  refine not_isAdmissibleCurve_of_hasSign o (fun ρ => ⟨n, fun k => (c k : C(Circle, Y)),
    fun k => (hc k).1, hd, hcw, Finset.prod_eq_one fun k _ => ?_⟩) hw
  have h1 : ρ.toFun (Path.refl (c k 1)) = 1 := by
    have h2 := ρ.map_trans (Path.refl (c k 1)) (Path.refl (c k 1))
    rw [Path.refl_trans_refl] at h2
    exact left_eq_mul.1 h2
  exact (ρ.map_homotopic (SimplyConnectedSpace.paths_homotopic _ _)).trans h1

/-- The three-sphere has none. -/
theorem not_isAdmissibleCurve_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (w : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : ¬ IsAdmissibleCurve o w :=
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  not_isAdmissibleCurve_of_simplyConnected o w

/-- If every map to the circle has an angle, no curve is admissible. -/
theorem not_isAdmissibleCurve_of_forall_exists_exp_eq [ConnectedSpace Y]
    (h : ∀ Θ : C(Y, Circle), ∃ φ : C(Y, ℝ), ∀ y, Circle.exp (φ y) = Θ y) (w : Set Y) :
    ¬ IsAdmissibleCurve o w := fun hw => by
  obtain ⟨n, c, hc, hd, hcw, -⟩ := id hw
  obtain ⟨θ, hθ, h1, -, ht, ho⟩ := isAdmissibleCurve_iff.1 hw
  obtain ⟨ρ, hρ, hval⟩ := exists_pathTransport_of_isCircleMap ⟨hθ, h1⟩
  obtain ⟨φ, hφ⟩ := h ⟨fun y => ⟨θ y, mem_sphere_zero_iff_norm.2 (h1 y)⟩,
    hθ.continuous.subtype_mk _⟩
  have h2 := (hρ w ht).unique ⟨n, fun k => (c k : C(Circle, Y)), fun k => (hc k).1, hd, hcw,
    Finset.prod_eq_one fun k _ => (hval _ _ _ (fun t => (2 * Real.pi)⁻¹ *
      φ ((FundamentalGroup.circleLoop (c k : C(Circle, Y))).extend t)) (by fun_prop) fun t => by
        rw [Path.extend_apply _ t.2]
        refine (congrArg ((↑) : Circle → ℂ) (hφ _)).symm.trans ?_
        rw [Circle.coe_exp]
        congr 2
        push_cast
        field_simp).trans (by simp)⟩
  rw [ho.neg_one_pow] at h2
  exact absurd h2 (by decide)

/-- **Real projective space has no admissible curve**, though the class of a line is not zero modulo
two: a map to the circle has an angle on the sphere above, and the angle is the same at opposite
points.  Projective space is given as any closed manifold `Y` with a projection `p` from the
three-sphere that identifies the opposite points and no others. -/
theorem not_isAdmissibleCurve_projectiveSpace
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y} (hπ : Continuous p)
    (hs : Function.Surjective p) (hp : ∀ x y, p x = p y ↔ x = y ∨ x = -y)
    (w : Set Y) : ¬ IsAdmissibleCurve o w := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have : ConnectedSpace Y := hs.connectedSpace hπ
  refine not_isAdmissibleCurve_of_forall_exists_exp_eq o (fun Θ => ?_) w
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Classical.arbitrary _
  obtain ⟨r, hr⟩ := Circle.exp_surjective (Θ (p x₀))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (Θ.comp ⟨_, hπ⟩) x₀ r hr
  have hF' (x) : Circle.exp (F x) = Θ (p x) := congrFun hF x
  have hneg : Continuous fun x => F (-x) := by fun_prop
  obtain ⟨a, ha⟩ : (0 : ℝ) ∈ range fun x => F (-x) - F x := by
    refine mem_range_of_exists_le_of_exists_ge (hneg.sub F.continuous) ?_ ?_
    · rcases le_total (F (-x₀)) (F x₀) with h | h
      · exact ⟨x₀, sub_nonpos.2 h⟩
      · exact ⟨-x₀, by simpa using h⟩
    · rcases le_total (F (-x₀)) (F x₀) with h | h
      · exact ⟨-x₀, by simpa using h⟩
      · exact ⟨x₀, sub_nonneg.2 h⟩
  have h1 : (fun x => F (-x)) = F := Circle.isCoveringMap_exp.eq_of_comp_eq hneg F.continuous
    (funext fun x => (hF' _).trans ((congrArg Θ
      ((hp (-x) x).2 (.inr rfl))).trans (hF' x).symm)) a
        (sub_eq_zero.1 ha)
  have hq : IsQuotientMap (⟨_, hπ⟩ : C(_, Y)) :=
    hπ.isClosedMap.isQuotientMap hπ hs
  have hfac : Function.FactorsThrough F (⟨_, hπ⟩ : C(_, Y)) :=
    fun x y h => by
      rcases (hp x y).1 h with rfl | rfl
      exacts [rfl, congrFun h1 y]
  refine ⟨hq.lift F hfac, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  rw [← hF']
  exact congrArg _ (DFunLike.congr_fun (hq.lift_comp F hfac) x)

/-- **A curve and a parallel copy are not admissible together**: the line bundle dual to the two has
even degree on every surface. -/
theorem not_isAdmissibleCurve_union [ConnectedSpace Y] {w : Set Y} {f : C(Y, Y)}
    (hf : f.Homotopic (.id Y)) (hi : InjOn f w) (hd : Disjoint w (f '' w)) (hw : IsCompact w)
    {θ : Y → ℂ} (ht : IsTransverseCurve (𝓡 3) θ w) : ¬ IsAdmissibleCurve o (w ∪ f '' w) := by
  refine not_isAdmissibleCurve_of_hasSign o fun ρ => ?_
  obtain ⟨ε, hε⟩ := exists_hasSign ht ρ
  have h1 := HasSign.image_of_homotopic hf.symm hw (injOn_id w) hi (by simpa using hε)
  simpa [Int.units_mul_self] using hε.union h1 hd

end Closed

section Parallel

open InstantonFloer.TorusAxis

/-- **Parallel circles**: `n` parallel coordinate circles of the three-torus are an admissible curve
exactly if `n` is odd.  Three of them are, though every surface crosses them in a multiple of three
points, counted with signs. -/
theorem isAdmissibleCurve_parallel_iff (n : ℕ) :
    IsAdmissibleCurve (Manifold.FlatTorus.orientation 3) (⋃ k, range (parallel n k)) ↔ Odd n := by
  have := connectedSpace
  have hc (k : Fin n) := isEmbedding_of_section (phase 2) (parallel n k) (phase_parallel n k)
  refine ⟨fun hw => ?_, fun hn => ⟨n, parallel n, hc, pairwise_disjoint_parallel n, rfl, fun y =>
    ⟨phase 2, fun x _ => mfderiv_phase_ne_zero 2 x,
      fun k z _ => mfderiv_comp_ne_zero (phase_parallel n k) z, ?_⟩⟩⟩
  · by_contra hn
    refine not_isAdmissibleCurve_of_hasSign _ (fun ρ => ⟨n, fun k => (parallel n k : C(Circle, _)),
      fun k => (hc k).1, pairwise_disjoint_parallel n, rfl, ?_⟩) hw
    obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.1 hn
    obtain rfl | hm := m.eq_zero_or_pos
    · rfl
    · rw [Finset.prod_congr rfl fun k _ => ρ.toFun_circleLoop_eq_of_homotopic
        (homotopic_parallel _ k ⟨0, by omega⟩).some, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, pow_add, Int.units_mul_self]
  · have e : {x ∈ ⋃ k, range (parallel n k) | phase 2 x = 1 ∧ x ∈ connectedComponent y} =
        (fun k => parallel n k 1) '' univ := by
      ext x
      simp only [PreconnectedSpace.connectedComponent_eq_univ, mem_iUnion, mem_univ, and_true,
        image_univ]
      constructor
      · rintro ⟨⟨k, z, rfl⟩, hz⟩
        exact ⟨k, congrArg (parallel n k) ((phase_parallel n k z).symm.trans hz).symm⟩
      · rintro ⟨k, rfl⟩
        exact ⟨⟨k, 1, rfl⟩, phase_parallel n k 1⟩
    rw [e, ncard_image_of_injective _ fun k l h => ?_, ncard_univ, Nat.card_fin]
    · exact hn
    · by_contra hkl
      exact disjoint_left.1 (pairwise_disjoint_parallel n hkl) ⟨1, rfl⟩ ⟨1, h.symm⟩

end Parallel

end InstantonFloer.Admissible.AdmissibleCurveSanity

end
