/-
Coordinates with a parameter on a symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.FamilyChart
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.RootSum
import Canon.Lemmas.SymmetricProduct.Vieta

/-!
# Polynomial coordinates with a parameter on the symmetric product

A chart with a parameter `φ t` of a surface gives coordinates with a parameter on the unordered
tuples of points of its domain: the coefficients of the monic polynomial with roots the values of
`φ t`.  They are continuous in the parameter and the tuple together, and where the changes of
charts are holomorphic for each parameter, their changes are smooth in the parameter and the
coordinates together.

## Main results

* `FloerAnalysis.SymFamily.continuous_tag`: attaching a parameter to every point of a tuple is
  continuous.
* `FloerAnalysis.SymFamily.IsFamilyChart.contDiffAt_coord_transition`: the changes of coordinates
  are smooth.
-/

open Set Function SymmetricProductSpace
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.SymFamily

variable {d : ℕ}

/-- The unordered tuple of the pairs of `t` and the points of `x`. -/
def tag {Y : Type*} [TopologicalSpace Y] (p : ℝ × SymmetricProductSpace Y d) :
    SymmetricProductSpace (ℝ × Y) d :=
  map (Prod.mk p.1) p.2

theorem mem_points_tag {Y : Type*} [TopologicalSpace Y] {p : ℝ × SymmetricProductSpace Y d}
    {q : ℝ × Y} : q ∈ points (tag p) ↔ q.1 = p.1 ∧ q.2 ∈ points p.2 := by
  rw [tag, points_map, Multiset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.2, h2, Prod.ext h1.symm rfl⟩

theorem continuous_tag {Y : Type*} [TopologicalSpace Y] :
    Continuous (tag : ℝ × SymmetricProductSpace Y d → SymmetricProductSpace (ℝ × Y) d) := by
  rw [← (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).continuous_comp_iff]
  have h : (tag ∘ Prod.map (id : ℝ → ℝ) (mk : (Fin d → Y) → SymmetricProductSpace Y d)) =
      mk ∘ fun p : ℝ × (Fin d → Y) => fun k => (p.1, p.2 k) := funext fun p => map_mk _ _
  rw [h]
  exact mk.continuous.comp (continuous_pi fun k =>
    continuous_fst.prodMk ((continuous_apply k).comp continuous_snd))

namespace IsFamilyChart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {I : Set ℝ} {U : Set S} {φ : ℝ → S → ℂ}

/-- The pairs of a parameter and an unordered tuple on which the coordinates are defined. -/
def symSource (_h : IsFamilyChart I U φ) (d : ℕ) : Set (ℝ × SymmetricProductSpace S d) :=
  {p | p.1 ∈ I ∧ ∀ x ∈ points p.2, x ∈ U}

/-- The pairs of a parameter and coordinates that occur. -/
def symTarget (h : IsFamilyChart I U φ) (d : ℕ) : Set (ℝ × (Fin d → ℂ)) :=
  {y | y.1 ∈ I ∧ ∀ z ∈ (monicPolynomial y.2).roots, (y.1, z) ∈ h.toFibred.target}

/-- The coordinates of the chart at the parameter `t`, on unordered tuples. -/
noncomputable def coord (_h : IsFamilyChart I U φ) (t : ℝ) (x : SymmetricProductSpace S d) :
    Fin d → ℂ :=
  coefficients (φ t) x

/-- The unordered tuple with the given coordinates at the parameter `t`. -/
noncomputable def point (h : IsFamilyChart I U φ) (t : ℝ) (e : Fin d → ℂ) :
    SymmetricProductSpace S d :=
  ofCoefficients (h.inv t) e

omit [RiemannSurface S] [Nonempty S] in
theorem isOpen_symSource (h : IsFamilyChart I U φ) (d : ℕ) : IsOpen (h.symSource d) := by
  have heq : h.symSource d =
      (Prod.fst ⁻¹' I) ∩ tag ⁻¹' {s | ∀ q ∈ points s, q ∈ I ×ˢ U} := by
    ext p
    simp only [symSource, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_points_tag, mem_prod]
    exact ⟨fun hp => ⟨hp.1, fun q hq => ⟨hq.1 ▸ hp.1, hp.2 _ hq.2⟩⟩,
      fun hp => ⟨hp.1, fun x hx => (hp.2 (p.1, x) ⟨rfl, hx⟩).2⟩⟩
  rw [heq]
  exact (h.isOpen_times.preimage continuous_fst).inter
    ((isOpen_setOf_forall_mem (h.isOpen_times.prod h.isOpen_domain)).preimage continuous_tag)

theorem isOpen_symTarget (h : IsFamilyChart I U φ) (d : ℕ) : IsOpen (h.symTarget d) := by
  have heq : h.symTarget d = (Prod.fst ⁻¹' I) ∩
      (fun y : ℝ × (Fin d → ℂ) => tag (y.1, ofCoefficients (fun z => z) y.2)) ⁻¹'
        {s | ∀ q ∈ points s, q ∈ h.toFibred.target} := by
    ext y
    simp only [symTarget, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_points_tag,
      points_ofCoefficients, Multiset.map_id']
    exact ⟨fun hp => ⟨hp.1, fun q hq => by
        rw [show q = (y.1, q.2) from Prod.ext hq.1 rfl]
        exact hp.2 _ hq.2⟩,
      fun hp => ⟨hp.1, fun z hz => hp.2 (y.1, z) ⟨rfl, hz⟩⟩⟩
  rw [heq]
  exact (h.isOpen_times.preimage continuous_fst).inter
    ((isOpen_setOf_forall_mem h.toFibred.open_target).preimage
      (continuous_tag.comp (continuous_fst.prodMk
        (continuous_ofCoefficients_id.comp continuous_snd))))

theorem coord_mem (h : IsFamilyChart I U φ) {p : ℝ × SymmetricProductSpace S d}
    (hp : p ∈ h.symSource d) : (p.1, h.coord p.1 p.2) ∈ h.symTarget d := by
  refine ⟨hp.1, fun z hz => ?_⟩
  rw [coord, roots_monicPolynomial_coefficients, Multiset.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact h.mem_toFibred_target hp.1 (hp.2 x hx)

theorem point_mem (h : IsFamilyChart I U φ) {y : ℝ × (Fin d → ℂ)} (hy : y ∈ h.symTarget d) :
    (y.1, h.point y.1 y.2) ∈ h.symSource d := by
  refine ⟨hy.1, fun x hx => ?_⟩
  rw [point, points_ofCoefficients, Multiset.mem_map] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact h.inv_mem (y := (y.1, z)) (hy.2 z hz)

theorem point_coord (h : IsFamilyChart I U φ) {p : ℝ × SymmetricProductSpace S d}
    (hp : p ∈ h.symSource d) : h.point p.1 (h.coord p.1 p.2) = p.2 := by
  rw [point, coord, ofCoefficients_coefficients]
  conv_rhs => rw [← map_id' p.2]
  exact map_congr fun x hx => h.inv_apply hp.1 (hp.2 x hx)

theorem coord_point (h : IsFamilyChart I U φ) {y : ℝ × (Fin d → ℂ)} (hy : y ∈ h.symTarget d) :
    h.coord y.1 (h.point y.1 y.2) = y.2 :=
  coefficients_ofCoefficients _ _ _ fun z hz => h.apply_inv (y := (y.1, z)) (hy.2 z hz)

omit [RiemannSurface S] [Nonempty S] in
theorem continuousOn_coord (h : IsFamilyChart I U φ) :
    ContinuousOn (fun p : ℝ × SymmetricProductSpace S d => h.coord p.1 p.2) (h.symSource d) := by
  have hfun : (fun p : ℝ × SymmetricProductSpace S d => h.coord p.1 p.2) =
      coefficients (uncurry φ) ∘ tag := funext fun p => by
    simp only [coord, tag, comp_apply, coefficients_map]
    rfl
  rw [hfun]
  refine (continuousOn_coefficients (h.isOpen_times.prod h.isOpen_domain)
    h.contMDiffOn.continuousOn).comp continuous_tag.continuousOn fun p hp q hq => ?_
  rw [mem_points_tag] at hq
  exact ⟨hq.1 ▸ hp.1, hp.2 _ hq.2⟩

theorem continuousOn_point (h : IsFamilyChart I U φ) :
    ContinuousOn (fun y : ℝ × (Fin d → ℂ) => h.point y.1 y.2) (h.symTarget d) := by
  have hfun : (fun y : ℝ × (Fin d → ℂ) => h.point y.1 y.2) =
      map (fun q : ℝ × ℂ => h.inv q.1 q.2) ∘
        fun y => tag (y.1, ofCoefficients (fun z => z) y.2) := funext fun y => by
    simp only [point, tag, comp_apply, map_map]
    rw [ofCoefficients_eq_map]
    rfl
  rw [hfun]
  refine (continuousOn_map h.toFibred.open_target h.contMDiffOn_inv.continuousOn).comp
    (continuous_tag.comp (continuous_fst.prodMk
      (continuous_ofCoefficients_id.comp continuous_snd))).continuousOn fun y hy q hq => ?_
  rw [mem_points_tag, points_ofCoefficients, Multiset.map_id'] at hq
  rw [show q = (y.1, q.2) from Prod.ext hq.1 rfl]
  exact hy.2 _ hq.2

variable {I' : Set ℝ} {U' : Set S} {ψ : ℝ → S → ℂ}

/-- The change from the chart `φ` to the chart `ψ` is holomorphic for every parameter. -/
def IsHolomorphicTransition (h : IsFamilyChart I U φ) (I' : Set ℝ) (U' : Set S)
    (ψ : ℝ → S → ℂ) : Prop :=
  ∀ t, DifferentiableOn ℂ (fun z => ψ t (h.inv t z)) {z | (t, z) ∈ h.transitionDomain I' U'}

/-- Where the change of charts is holomorphic for each parameter, the change of coordinates of
the symmetric product is smooth in the parameter and the coordinates together. -/
theorem contDiffAt_coord_transition (h : IsFamilyChart I U φ) (h' : IsFamilyChart I' U' ψ)
    (hhol : h.IsHolomorphicTransition I' U' ψ) {y : ℝ × (Fin d → ℂ)} (hy : y ∈ h.symTarget d)
    (hy' : (y.1, h.point y.1 y.2) ∈ h'.symSource d) :
    ContDiffAt ℝ ∞ (fun y : ℝ × (Fin d → ℂ) => h'.coord y.1 (h.point y.1 y.2)) y := by
  have h0 := contDiffAt_coefficients_ofCoefficients (d := d)
    (h.isOpen_transitionDomain h') (g := fun t z => ψ t (h.inv t z))
    (h.contDiffOn_transition h') hhol (t₀ := y.1) (e₀ := y.2) fun z hz => ⟨hy.2 z hz, by
      rw [mem_preimage, h.symm_toFibred (hy.2 z hz)]
      refine ⟨hy'.1, hy'.2 _ ?_⟩
      rw [point, points_ofCoefficients]
      exact Multiset.mem_map_of_mem _ hz⟩
  refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp only [coord, point]
  rw [ofCoefficients_eq_map, coefficients_map]
  rfl

end IsFamilyChart

end FloerAnalysis.SymFamily
