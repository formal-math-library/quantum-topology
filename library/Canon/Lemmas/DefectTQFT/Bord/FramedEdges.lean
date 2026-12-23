/-
Framed homeomorphisms are linear near the vertices at the ends.
-/
import Canon.Lemmas.DefectTQFT.Bord.BareEdges
import Canon.Lemmas.DefectTQFT.Bord.Suspension

/-!
# Framed homeomorphisms near the ends

A framed homeomorphism is linear on the simplices that meet a set `E` of vertices.  Therefore it is
piecewise linear there, and standard on the edges without walls that meet `E`.

## Main results

* `DefectTQFT.StratifiedComplex.IsFramed.isPLAt`
* `DefectTQFT.StratifiedComplex.IsFramed.isStandardAt`
-/

open Set Topology Filter
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {P Q : StratifiedComplex L 0} {a b : ℕ} {κ : ℕ → ℕ} {E : Set ℕ}
  {h : P.Space ≃ₜ Q.Space}

/-- The linear map that takes the vertices of `P` to their images. -/
noncomputable def markMap (P : StratifiedComplex L 0) (κ : ℕ → ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  LinearMap.pi fun j => ∑ v ∈ P.vertexFinset.filter (κ · = j), LinearMap.proj v

theorem markMap_apply (w : ℕ → ℝ) : markMap P κ w = markPoint κ P.vertexFinset w :=
  funext fun j => by simp [markMap, markPoint, LinearMap.sum_apply]

/-- Different vertices go to different vertices. -/
theorem injOn_of_apply_vertex
    (hv : ∀ (x : P.Space) v, x.1 = Pi.single v 1 → (h x).1 = Pi.single (κ v) 1) :
    InjOn κ P.vertices := fun v hvP w hwP e => by
  have h1 := hv ⟨_, single_mem_points hvP⟩ v rfl
  have h2 := hv ⟨_, single_mem_points hwP⟩ w rfl
  have h3 := congrArg Subtype.val (h.injective (Subtype.ext (h1.trans (e ▸ h2.symm))))
  by_contra hne
  have := congrFun h3 v
  simp [hne] at this

theorem IsFramed.injOn (hF : IsFramed h κ E) : InjOn κ P.vertices :=
  injOn_of_apply_vertex hF.apply_vertex

theorem IsFramed.apply_eq (hF : IsFramed h κ E) {x : P.Space} (hx : ∃ v ∈ E, x.1 v ≠ 0) :
    (h x).1 = markMap P κ x.1 := by
  rw [hF.apply_star x hx, markMap_apply]
  exact (markPoint_eq_of_subset (Finset.filter_subset _ _) fun v _ hv =>
    eq_zero_of_support_subset x subset_rfl hv).symm

/-- A framed homeomorphism is piecewise linear near the vertices in `E`. -/
theorem IsFramed.isPLAt (hF : IsFramed h κ E) {x : P.Space} (hx : ∃ v ∈ E, x.1 v ≠ 0) :
    IsPLAt h x := by
  obtain ⟨v, hv, hxv⟩ := hx
  refine PL.isAffineSelectionAt_of_eventually_eq_affine (markMap P κ).toAffineMap ?_
  filter_upwards [(((continuous_apply v).comp continuous_subtype_val).tendsto x).eventually_ne hxv]
    with y hy
  exact hF.apply_eq ⟨v, hv, hy⟩

theorem markMap_single (hκ : InjOn κ P.vertices) {v : ℕ} (hv : v ∈ P.vertices) :
    markMap P κ (Pi.single v 1) = Pi.single (κ v) 1 := by
  funext j
  rw [markMap_apply]
  by_cases hj : j = κ v
  · rw [hj, markPoint_apply hκ (mem_vertexFinset.2 hv), Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj]
    refine Finset.sum_eq_zero fun w hw => Pi.single_eq_of_ne (fun hwv => hj ?_) _
    rw [← hwv]
    exact (Finset.mem_filter.1 hw).2.symm

/-- A framed homeomorphism is standard on the edges without walls that meet `E`. -/
theorem IsFramed.isStandardAt (hF : IsFramed h κ E) (hab : P.IsBareEdge a b)
    (hE : a ∈ E ∨ b ∈ E) : IsStandardAt h a b (κ a) (κ b) := by
  have hV : a ∈ P.vertices ∧ b ∈ P.vertices := by
    obtain ⟨-, x, hx, -⟩ := hab
    exact ⟨mem_vertices_of_mem x.2.2.2.1 (by simp [hx]),
      mem_vertices_of_mem x.2.2.2.1 (by simp [hx])⟩
  have hm := markMap_single hF.injOn hV.1
  have hma (z : (P.link a).Space) : markMap P κ z.1 (κ a) = 0 := by
    rw [markMap_apply, markPoint_apply hF.injOn (mem_vertexFinset.2 hV.1)]
    exact apply_eq_zero_of_link z
  -- the homeomorphism is linear near the open edge
  have key (z : (P.link a).Space) (hz : z.1 b ≠ 0) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
      (h (rayPoint z t)).1 = ray (κ a) t (markMap P κ z.1) := by
    rw [hF.apply_eq]
    · show markMap P κ (ray a t z.1) = _
      rw [ray, map_add, map_smul, map_smul, hm]
      rfl
    · rcases hE with hE | hE
      · refine ⟨a, hE, ?_⟩
        rw [rayPoint_apply_self]
        exact fun h => h1 (Subtype.ext (sub_eq_zero.1 h).symm)
      · refine ⟨b, hE, ?_⟩
        rw [show (rayPoint z t).1 b = t * z.1 b from ray_of_ne hab.1.symm _ _]
        exact mul_ne_zero (fun h => h0 (Subtype.ext h)) hz
  have hex (z : (P.link a).Space) (hz : z.1 b ≠ 0) :
      ∃ x : (Q.link (κ a)).Space, x.1 = markMap P κ z.1 := by
    have h1 := key z hz half half_ne_zero half_ne_one
    obtain ⟨x, r, -, -, h4, h5⟩ := exists_rayPoint_eq (w := κ a) (h (rayPoint z half))
      (by rw [h1, ray_self (hma z)]; norm_num [half])
      (by rw [h1, ray_self (hma z)]; norm_num [half])
    have hr : (r : ℝ) = 1 / 2 := by
      rw [h4, h1, ray_self (hma z)]
      norm_num [half]
    refine ⟨x, funext fun k => ?_⟩
    by_cases hk : k = κ a
    · rw [hk, hma, apply_eq_zero_of_link]
    · have h6 : ray (κ a) r x.1 k = ray (κ a) half (markMap P κ z.1) k := by
        rw [← h1, ← h5]
        rfl
      rw [ray_of_ne hk, ray_of_ne hk, hr] at h6
      simpa [half] using h6
  obtain ⟨z₀, hz₀, -⟩ := isBareEdge_iff.1 hab
  have : Nonempty (Q.link (κ a)).Space :=
    let ⟨x, _⟩ := hex z₀ (by simp [hz₀])
    ⟨x⟩
  let φ : (P.link a).Space → (Q.link (κ a)).Space := fun z =>
    Classical.epsilon fun x => x.1 = markMap P κ z.1
  have hφ (z : (P.link a).Space) (hz : z.1 b ≠ 0) : (φ z).1 = markMap P κ z.1 :=
    Classical.epsilon_spec (hex z hz)
  refine ⟨φ, fun z hz => ?_⟩
  have hzb : z.1 b ≠ 0 := by simp [hz]
  have hzb' : ∀ᶠ z' in 𝓝 z, z'.1 b ≠ 0 :=
    (((continuous_apply b).comp continuous_subtype_val).tendsto z).eventually_ne hzb
  have hφz : (φ z).1 = Pi.single (κ b) 1 := by rw [hφ z hzb, hz, markMap_single hF.injOn hV.2]
  refine ⟨hφz, PL.isAffineSelectionAt_of_eventually_eq_affine (markMap P κ).toAffineMap ?_,
    fun t => Subtype.ext ?_, ?_⟩
  · filter_upwards [hzb'] with z' hz'
    exact hφ z' hz'
  · rcases eq_or_ne t 0 with rfl | h0
    · rw [hF.apply_vertex _ a (ray_zero a z.1)]
      exact (ray_zero _ _).symm
    · rcases eq_or_ne t 1 with rfl | h1
      · have h2 (w : ℕ) (y : ℕ → ℝ) : ray w (1 : I) y = y := by simp [ray]
        rw [hF.apply_vertex _ b ((h2 a z.1).trans hz)]
        exact ((h2 _ _).trans hφz).symm
      · rw [key z hzb t h0 h1, ← hφ z hzb]
        rfl
  · filter_upwards [(continuous_fst.tendsto (z, half)).eventually hzb',
      (continuous_snd.tendsto (z, half)).eventually_ne half_ne_zero,
      (continuous_snd.tendsto (z, half)).eventually_ne half_ne_one] with q h1 h2 h3
    refine Subtype.ext ?_
    rw [key q.1 h1 q.2 h2 h3, ← hφ q.1 h1]
    rfl

end DefectTQFT.StratifiedComplex
