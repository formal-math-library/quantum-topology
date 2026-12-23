/-
Bigons and triangles as boundary conditions on maps of the disc.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TRI.CloseHomotopy

/-!
# Boundary conditions of bigons and triangles

A Whitney disk and a Whitney triangle are maps of the disc that send every point of the circle
into a set that depends on the point only: an edge, or a vertex.  In this form the splicing along
pinched discs and the homotopies between close maps apply to both.  In particular two Whitney
triangles that are close at every point have one class.

## Main results

* `FloerAnalysis.boundaryIn_discBoundary`, `FloerAnalysis.boundaryIn_triangleBoundary`.
* `FloerAnalysis.triangleClass_eq_of_close`: close triangles have one class.
* `FloerAnalysis.eventually_triangleClass_eq`: the class is locally constant.
-/

open Complex Metric Set HeegaardFloer FloerAnalysis.CloseMaps
open scoped Topology

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc : Set X} {x y v : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- The set into which a Whitney disk from `x` to `y` sends the point `z` of the circle. -/
def discBoundary (Ta Tb : Set X) (x y : X) (z : closedBall (0 : ℂ) 1) : Set X :=
  {p | ((z : ℂ) = -I → p = x) ∧ ((z : ℂ) = I → p = y) ∧
    (0 ≤ (z : ℂ).re → p ∈ Ta) ∧ ((z : ℂ).re ≤ 0 → p ∈ Tb)}

/-- The set into which a Whitney triangle connecting `x`, `y` and `v` sends the point `z` of the
circle. -/
def triangleBoundary (Ta Tb Tc : Set X) (x y v : X) (z : closedBall (0 : ℂ) 1) : Set X :=
  {p | ((z : ℂ) = -I → p = x) ∧ ((z : ℂ) = -1 → p = y) ∧ ((z : ℂ) = I → p = v) ∧
    (0 ≤ (z : ℂ).re → p ∈ Ta) ∧ ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → p ∈ Tb) ∧
    ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → p ∈ Tc)}

/-- Whitney disks are the maps with the boundary condition of a bigon. -/
theorem boundaryIn_discBoundary :
    BoundaryIn (discBoundary Ta Tb x y) u ↔ IsWhitneyDisk Ta Tb x y u := by
  refine ⟨fun h => ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hr => (h z hn).2.2.1 hr,
    fun z hn hr => (h z hn).2.2.2 hr⟩, fun h z hn => ⟨h.1 z, h.2.1 z, h.2.2.1 z hn, h.2.2.2 z hn⟩⟩
  · exact (h z (by rw [hz, norm_neg, norm_I])).1 hz
  · exact (h z (by rw [hz, norm_I])).2.1 hz

/-- Whitney triangles are the maps with the boundary condition of a triangle. -/
theorem boundaryIn_triangleBoundary :
    BoundaryIn (triangleBoundary Ta Tb Tc x y v) u ↔ IsWhitneyTriangle Ta Tb Tc x y v u := by
  refine ⟨fun h => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hn hr => (h z hn).2.2.2.1 hr, fun z hn hr => (h z hn).2.2.2.2.1 hr,
    fun z hn hr => (h z hn).2.2.2.2.2 hr⟩, fun h z hn => ⟨h.1 z, h.2.1 z, h.2.2.1 z,
    h.2.2.2.1 z hn, h.2.2.2.2.1 z hn, h.2.2.2.2.2 z hn⟩⟩
  · exact (h z (by rw [hz, norm_neg, norm_I])).1 hz
  · exact (h z (by rw [hz, norm_neg, norm_one])).2.1 hz
  · exact (h z (by rw [hz, norm_I])).2.2.1 hz

/-- A point of the circle with real part zero is `-i` or `i`, according to its imaginary part. -/
theorem eq_neg_I_or_eq_I {z : ℂ} (hz : ‖z‖ = 1) (hr : z.re = 0) :
    z = -I ∧ z.im = -1 ∨ z = I ∧ z.im = 1 := by
  have h : z.im * z.im = 1 := by
    have h := normSq_apply z
    rw [normSq_eq_norm_sq, hz, one_pow, hr, mul_zero, zero_add] at h
    exact h.symm
  rcases mul_self_eq_one_iff.1 h with hi | hi
  · exact Or.inr ⟨Complex.ext (by simp [hr]) (by simp [hi]), hi⟩
  · exact Or.inl ⟨Complex.ext (by simp [hr]) (by simp [hi]), hi⟩

/-- A point of the circle with imaginary part zero and non-positive real part is `-1`. -/
theorem eq_neg_one_of_im_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (hi : z.im = 0) (hr : z.re ≤ 0) :
    z = -1 := by
  have h : z.re * z.re = 1 := by
    have h := normSq_apply z
    rw [normSq_eq_norm_sq, hz, one_pow, hi, mul_zero, add_zero] at h
    exact h.symm
  rcases mul_self_eq_one_iff.1 h with hr' | hr'
  · linarith
  · exact Complex.ext (by simp [hr']) (by simp [hi])

/-- The three closed edges of the triangle, in the order of `Ta`, `Tb`, `Tc`. -/
def triangleEdge : Fin 3 → Set (closedBall (0 : ℂ) 1) :=
  ![{z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).re}, {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).re ≤ 0 ∧ (z : ℂ).im ≤ 0},
    {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).re ≤ 0 ∧ 0 ≤ (z : ℂ).im}]

/-- Two Whitney triangles connecting the same points that are close at every point are homotopic
through such triangles. -/
theorem homotopicWith_triangle_of_close {N : Set (X × X)}
    (hN : JoinsCloseMaps ![Ta, Tb, Tc] N) {u' : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Ta Tb Tc x y v u) (hu' : IsWhitneyTriangle Ta Tb Tc x y v u')
    (h : ∀ z, (u z, u' z) ∈ N) :
    ContinuousMap.HomotopicWith u u' (IsWhitneyTriangle Ta Tb Tc x y v) := by
  have hvert : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (z : ℂ).re = 0 ∨ ((z : ℂ).re ≤ 0 ∧ (z : ℂ).im = 0) →
      (triangleBoundary Ta Tb Tc x y v z).Subsingleton := by
    intro z hz hd p hp p' hp'
    obtain hr | ⟨hr, hi⟩ := hd
    · obtain ⟨e, -⟩ | ⟨e, -⟩ := eq_neg_I_or_eq_I hz hr
      · rw [hp.1 e, hp'.1 e]
      · rw [hp.2.2.1 e, hp'.2.2.1 e]
    · rw [hp.2.1 (eq_neg_one_of_im_eq_zero hz hi hr),
        hp'.2.1 (eq_neg_one_of_im_eq_zero hz hi hr)]
  have hEq : IsWhitneyTriangle Ta Tb Tc x y v = BoundaryIn (triangleBoundary Ta Tb Tc x y v) :=
    funext fun w => propext boundaryIn_triangleBoundary.symm
  rw [hEq]
  refine hN.homotopicWith triangleEdge (fun i => ?_) (fun i z hz => ?_) (fun z hz => ?_)
      (fun i z hz p hp => ?_) (fun z hz => ?_) (fun i j hij z hz => ?_)
      (boundaryIn_triangleBoundary.2 hu) (boundaryIn_triangleBoundary.2 hu') h
  · have hn : Continuous fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖ := by fun_prop
    have hr : Continuous fun z : closedBall (0 : ℂ) 1 => (z : ℂ).re := by fun_prop
    have him : Continuous fun z : closedBall (0 : ℂ) 1 => (z : ℂ).im := by fun_prop
    fin_cases i
    · exact (isClosed_eq hn continuous_const).inter (isClosed_le continuous_const hr)
    · exact (isClosed_eq hn continuous_const).inter
        ((isClosed_le hr continuous_const).inter (isClosed_le him continuous_const))
    · exact (isClosed_eq hn continuous_const).inter
        ((isClosed_le hr continuous_const).inter (isClosed_le continuous_const him))
  · fin_cases i <;> exact hz.1
  · rcases le_total 0 (z : ℂ).re with hr | hr
    · exact ⟨0, hz, hr⟩
    · rcases le_total (z : ℂ).im 0 with hi | hi
      · exact ⟨1, hz, hr, hi⟩
      · exact ⟨2, hz, hr, hi⟩
  · fin_cases i
    · exact hp.2.2.2.1 hz.2
    · exact hp.2.2.2.2.1 hz.2.1 hz.2.2
    · exact hp.2.2.2.2.2 hz.2.1 hz.2.2
  · by_cases hd : (z : ℂ).re = 0 ∨ ((z : ℂ).re ≤ 0 ∧ (z : ℂ).im = 0)
    · exact Or.inl (hvert z hz hd)
    simp only [not_or, not_and] at hd
    obtain ⟨hr, hi⟩ := hd
    refine Or.inr ?_
    have hne : (z : ℂ) ≠ -I ∧ (z : ℂ) ≠ I :=
      ⟨fun e => hr (by simp [e]), fun e => hr (by simp [e])⟩
    have hne1 : (z : ℂ) ≠ -1 := fun e => hi (by simp [e]) (by simp [e])
    rcases lt_or_gt_of_ne hr with hr' | hr'
    · rcases lt_or_gt_of_ne (hi hr'.le) with hi' | hi'
      · exact ⟨1, ⟨hz, hr'.le, hi'.le⟩, fun p hp => ⟨fun e => absurd e hne.1,
          fun e => absurd e hne1, fun e => absurd e hne.2, fun e => absurd e (not_le.2 hr'),
          fun _ _ => hp, fun _ e => absurd e (not_le.2 hi')⟩⟩
      · exact ⟨2, ⟨hz, hr'.le, hi'.le⟩, fun p hp => ⟨fun e => absurd e hne.1,
          fun e => absurd e hne1, fun e => absurd e hne.2, fun e => absurd e (not_le.2 hr'),
          fun _ e => absurd e (not_le.2 hi'), fun _ _ => hp⟩⟩
    · exact ⟨0, ⟨hz, hr'.le⟩, fun p hp => ⟨fun e => absurd e hne.1,
        fun e => absurd e hne1, fun e => absurd e hne.2, fun _ => hp,
        fun e => absurd e (not_le.2 hr'), fun e => absurd e (not_le.2 hr')⟩⟩
  · obtain ⟨hi, hj⟩ := hz
    refine hvert z ?_ ?_
    · fin_cases i <;> exact hi.1
    · fin_cases i <;> fin_cases j <;>
        simp [triangleEdge] at hi hj hij ⊢ <;>
        first
          | exact Or.inl (le_antisymm hi.2.1 hj.2)
          | exact Or.inl (le_antisymm hj.2.1 hi.2)
          | exact Or.inr ⟨hi.2.1, le_antisymm hi.2.2 hj.2.2⟩
          | exact Or.inr ⟨hi.2.1, le_antisymm hj.2.2 hi.2.2⟩

/-- Two close Whitney triangles have one class. -/
theorem triangleClass_eq_of_close {N : Set (X × X)} (hN : JoinsCloseMaps ![Ta, Tb, Tc] N)
    {u' : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Ta Tb Tc x y v u) (hu' : IsWhitneyTriangle Ta Tb Tc x y v u')
    (h : ∀ z, (u z, u' z) ∈ N) :
    (Quot.mk _ ⟨u, hu⟩ : TriangleClass Ta Tb Tc x y v) = Quot.mk _ ⟨u', hu'⟩ :=
  Quot.sound (homotopicWith_triangle_of_close hN hu hu' h)

/-- The class of a Whitney triangle is locally constant in the topology of uniform
convergence. -/
theorem eventually_triangleClass_eq {N : Set (X × X)} (hN : JoinsCloseMaps ![Ta, Tb, Tc] N)
    (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N) (hu : IsWhitneyTriangle Ta Tb Tc x y v u) :
    ∀ᶠ u' in 𝓝 u, ∀ hu' : IsWhitneyTriangle Ta Tb Tc x y v u',
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass Ta Tb Tc x y v) = Quot.mk _ ⟨u', hu'⟩ := by
  filter_upwards [eventually_forall_mem hopen hdiag u] with u' h hu'
  exact triangleClass_eq_of_close hN hu hu' h

end FloerAnalysis
