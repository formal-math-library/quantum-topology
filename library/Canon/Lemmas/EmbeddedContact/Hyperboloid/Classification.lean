/-
The currents of index one bounded by the hyperbolic circle.
-/
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Index
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Slice
import Canon.Lemmas.RiemannSurface.DegreeOne

/-!
# The currents from the hyperbolic circle to the empty orbit set

For the hyperboloid form the circle is the only closed Reeb orbit.  For the adapted structure the
currents from it to the empty orbit set are the translates of the plane; their only index is one.
No current goes the other way.

## Main results

* `EmbeddedContact.Hyperboloid.range_eq_circle_of_isReebOrbit`.
* `EmbeddedContact.Hyperboloid.eq_translate_planeCurrent`, `not_isCurrent_zero_circle`.
* `EmbeddedContact.Hyperboloid.hasECHIndex_translate_planeCurrent_iff`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm

noncomputable section

namespace EmbeddedContact.Hyperboloid

/-- Every closed orbit fills the circle. -/
theorem range_eq_circle_of_isReebOrbit {γ : ℝ → Space3} {T : ℝ} (h : IsReebOrbit form γ T) :
    range γ = range circle := by
  obtain ⟨hT, hγ, hper, -⟩ := h
  have e : γ = fun t => flow t (γ 0) :=
    Reeb.trajectory_eq isContactForm_form isReebFlow_flow hγ (isReebFlow_flow.2.2 (γ 0)) (t₀ := 0)
      (isReebFlow_flow.2.1 (γ 0)).symm
  set p := γ 0
  have hp : flow T p = p := by
    have h0 : γ T = γ 0 := by simpa using hper 0
    rw [e] at h0
    simpa [flow_zero] using h0
  have h1 : heightAt T p = p 2 := by
    have := congrArg (fun v : Space3 => v 2) hp
    simpa [flow] using this
  have h2 : levelAt T p = reeb p 2 := by rw [← reeb_flow_two, hp]
  simp only [heightAt, levelAt] at h1 h2
  have hc : 1 < Real.cosh T := Real.one_lt_cosh.2 hT.ne'
  have hs := Real.sinh_pos_iff.2 hT
  have hcs := Real.cosh_sq_sub_sinh_sq T
  have hp2 : p 2 = 0 := by
    have e2 : p 2 * ((Real.cosh T - 1) ^ 2 - Real.sinh T ^ 2) = 0 := by
      linear_combination (Real.cosh T - 1) * h1 - Real.sinh T * h2
    have hne : (Real.cosh T - 1) ^ 2 - Real.sinh T ^ 2 ≠ 0 := by nlinarith
    exact (mul_eq_zero.1 e2).resolve_right hne
  have hr : radiusSq p = 1 := by
    have hR : reeb p 2 = 0 := by
      rw [hp2, zero_mul, zero_add] at h1
      exact (mul_eq_zero.1 h1).resolve_right hs.ne'
    rw [reeb_two, hp2, root_zero, one_mul, div_eq_zero_iff] at hR
    rcases hR with h | h
    · linarith
    · exact absurd h (one_add_radiusSq_pos p).ne'
  obtain ⟨a, ha⟩ := exists_circle_eq hr hp2
  ext x
  rw [e, ← ha]
  simp only [flow_circle, mem_range]
  exact ⟨fun ⟨t, ht⟩ => ⟨t + a, ht⟩, fun ⟨t, ht⟩ => ⟨t - a, by rw [sub_add_cancel, ht]⟩⟩

variable {u : Parametrisation Space3}

/-- Every end is at the circle. -/
theorem eq_circle_of_isEnd {p : u.Domain} {σ : ℤˣ} {C : Set Space3} {m : ℕ}
    (h : u.IsEnd form p σ C m) : C = range circle := by
  obtain ⟨-, γ, T, c, hγ, hC, -⟩ := h
  rw [← hC]
  exact range_eq_circle_of_isReebOrbit hγ

/-- A curve with some positive end has a positive orbit set there. -/
theorem apply_circle_pos {P N : Set Space3 →₀ ℕ} (hu : u.IsCurve form adaptedStructure)
    (h : u.HasEnds form P N) : 0 < P (range circle) := by
  classical
  obtain ⟨σ, C, k, hend, hP, -⟩ := h
  obtain ⟨q, hq, C', m, hq'⟩ := exists_positive_end hu
  have hσ : σ q = 1 := (hend q hq).sign_unique hq'
  rw [hP, Finsupp.finsetSum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨hq, hσ⟩))
  rw [eq_circle_of_isEnd (hend q hq), Finsupp.single_eq_same]
  exact (hend q hq).1

/-- The point of the plane is not changed by the choice of the structure. -/
theorem adaptedStructure_eq {p : Space3} (hp : p 2 = 0) : adaptedStructure p = structureMap p :=
  ContinuousLinearMap.ext fun v => adaptedTurn_eq_turn hp v

/-- A curve with positive ends in the plane has the whole plane as image. -/
theorem image_eq_plane (hu : u.IsCurve form structureMap) (him : u.image ⊆ range planeFun)
    (hpos : ∀ p ∈ u.punctures, ∃ C m, u.IsEnd form p 1 C m) : u.image = range planeFun := by
  obtain ⟨hc, hT2, hconn, hM, -, -, -, z₀, hz₀, hone, himm⟩ := id hu
  have : IsManifold 𝓘(ℂ) 1 u.Domain := IsManifold.of_le (n := ω) le_top
  set h := imageCoordinate u
  set O := u.interior
  have hO : IsOpen O := isOpen_interior
  have hmd := mdifferentiableOn_imageCoordinate hu him
  have hs := isSimpleAt_of_immersed hu him hz₀ himm
  have hOc : IsPreconnected O := by
    have := RiemannSurface.Trap.isPreconnected_sdiff_finite isOpen_univ
      (isPreconnected_univ (α := u.Domain)) u.punctures.finite_toSet
    rwa [← compl_eq_univ_sdiff] at this
  have hne : ∀ z ∈ O, ¬ ∀ᶠ y in 𝓝 z, h y = h z := by
    have hA : IsOpen {z ∈ O | ∀ᶠ y in 𝓝 z, h y = h z} := by
      refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hc⟩ => ?_
      filter_upwards [hO.mem_nhds hz, hc.eventually_nhds] with y hy hyc
      exact ⟨hy, hyc.mono fun x hx => hx.trans hyc.self_of_nhds.symm⟩
    have hB : IsOpen {z ∈ O | ¬ ∀ᶠ y in 𝓝 z, h y = h z} := by
      refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hc⟩ => ?_
      have := eventually_nhdsWithin_iff.1
        (RiemannSurface.DegreeOne.eventually_isSimpleAt hO hmd hz hc)
      filter_upwards [hO.mem_nhds hz, this] with y hy hys
      refine ⟨hy, ?_⟩
      by_cases hyz : y = z
      · exact hyz ▸ hc
      · exact (hys hyz).not_eventually_const
    intro z hz hc
    obtain ⟨y, -, hy, hy'⟩ := hOc _ _ hA hB
      (fun y hy => (em _).imp (fun e => ⟨hy, e⟩) fun e => ⟨hy, e⟩) ⟨z, hz, hz, hc⟩
      ⟨z₀, hz₀, hz₀, hs.not_eventually_const⟩
    exact hy'.2 hy.2
  have hop : IsOpen (h '' O) := isOpen_iff_mem_nhds.2 fun w ⟨z, hz, e⟩ => e ▸
    RiemannSurface.DegreeOne.nhds_le_map_nhds hO hmd hz (hne z hz)
      (image_mem_map (hO.mem_nhds hz))
  have hprop : ∀ R : ℝ, IsCompact (O ∩ h ⁻¹' Metric.closedBall 0 R) := fun R => by
    refine IsClosed.isCompact (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_))
    by_cases hzi : z ∈ O
    · have hz' : h z ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := fun e => hz ⟨hzi, e⟩
      filter_upwards [(hmd.continuousOn.continuousAt (hO.mem_nhds hzi)).preimage_mem_nhds
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz')] with y hy hy'
      exact hy hy'.2
    · obtain ⟨C, m, hend⟩ := hpos z (not_not.1 hzi)
      filter_upwards [eventually_lt_norm_imageCoordinate him hend R] with y hy hy'
      have := hy hy'.1 (fun e => hzi (e ▸ hy'.1))
      exact this.not_ge (by simpa using hy'.2)
  have hcl : IsClosed (h '' O) := isClosed_of_closure_subset fun w hw => by
    set K := O ∩ h ⁻¹' Metric.closedBall 0 (‖w‖ + 1)
    have hK : IsClosed (h '' K) :=
      ((hprop _).image_of_continuousOn (hmd.continuousOn.mono inter_subset_left)).isClosed
    have hmem : w ∈ closure (h '' K) := by
      rw [Metric.mem_closure_iff] at hw ⊢
      intro ε hε
      obtain ⟨_, ⟨z, hz, rfl⟩, hzd⟩ := hw (min ε 1) (lt_min hε one_pos)
      have h1 : dist w (h z) < 1 := hzd.trans_le (min_le_right _ _)
      refine ⟨h z, ⟨z, ⟨hz, ?_⟩, rfl⟩, hzd.trans_le (min_le_left _ _)⟩
      show h z ∈ Metric.closedBall (0 : ℂ) (‖w‖ + 1)
      rw [Metric.mem_closedBall]
      calc dist (h z) 0 ≤ dist (h z) w + dist w 0 := dist_triangle _ _ _
        _ ≤ ‖w‖ + 1 := by rw [dist_comm (h z), dist_zero_right]; linarith
    rw [hK.closure_eq] at hmem
    exact image_mono inter_subset_left hmem
  have hall : h '' O = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨_, z₀, hz₀, rfl⟩
  refine Subset.antisymm him ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨z, hz, e⟩ : w ∈ h '' O := hall ▸ mem_univ w
  exact ⟨z, hz, (map_eq_planeFun him hz).trans (congrArg planeFun e)⟩

/-- The current carried by the plane. -/
def planeCurrent : Set (ℝ × Space3) →₀ ℕ := Finsupp.single (range planeFun) 1

/-- A current between orbit sets on the circle has a component for each unit at most. -/
theorem sum_apply_circle {p m : Set Space3 →₀ ℕ} {𝒞 : Set (ℝ × Space3) →₀ ℕ}
    (h : IsCurrent form adaptedStructure p m 𝒞) :
    ∑ S ∈ 𝒞.support, 𝒞 S ≤ p (range circle) := by
  obtain ⟨v, hv, -, P, N, hends, hp, -⟩ := h
  rw [hp, Finsupp.finsetSum_apply, ← Finset.sum_coe_sort 𝒞.support]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact Nat.le_mul_of_pos_right _ (apply_circle_pos (hv k) (hends k))

/-- No current goes from the empty orbit set to a non-empty one. -/
theorem not_isCurrent_zero_circle {m : Set Space3 →₀ ℕ} (hm : m ≠ 0)
    (𝒞 : Set (ℝ × Space3) →₀ ℕ) : ¬ IsCurrent form adaptedStructure 0 m 𝒞 := fun h => by
  have h0 := sum_apply_circle h
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.le_zero, Finset.sum_eq_zero_iff] at h0
  obtain ⟨v, -, -, P, N, -, -, hN⟩ := h
  refine hm (hN.trans (Finset.sum_eq_zero fun k _ => ?_))
  rw [h0 k k.2, zero_smul]

/-- **Every current from the circle to the empty orbit set is a translate of the plane.** -/
theorem eq_translate_planeCurrent {𝒞 : Set (ℝ × Space3) →₀ ℕ}
    (h : IsCurrent form adaptedStructure (Finsupp.single (range circle) 1) 0 𝒞) :
    ∃ c : ℝ, 𝒞 = translate c planeCurrent := by
  classical
  have hsum := sum_apply_circle h
  rw [Finsupp.single_eq_same] at hsum
  obtain ⟨v, hv, him, P, N, hends, hp, hN⟩ := h
  obtain ⟨S, hS⟩ : 𝒞.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hp' := congrArg (fun f : Set Space3 →₀ ℕ => f (range circle)) hp
    have : IsEmpty ↥𝒞.support := by rw [he]; infer_instance
    simp at hp'
  have hpos : ∀ R ∈ 𝒞.support, 0 < 𝒞 R := fun R hR =>
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hR)
  have hsupp : 𝒞.support = {S} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hS, fun R hR => ?_⟩
    by_contra hne
    have h2 := Finset.sum_le_sum_of_subset (f := 𝒞)
      (show ({R, S} : Finset (Set (ℝ × Space3))) ⊆ 𝒞.support from
        Finset.insert_subset hR (Finset.singleton_subset_iff.2 hS))
    rw [Finset.sum_pair hne] at h2
    have := hpos R hR
    have := hpos S hS
    omega
  have h1 : 𝒞 S = 1 := by
    rw [hsupp, Finset.sum_singleton] at hsum
    have := hpos S hS
    omega
  let k : ↥𝒞.support := ⟨S, hS⟩
  have hNk : N k = 0 := by
    have := Finset.sum_eq_zero_iff.1 hN.symm k (Finset.mem_univ _)
    rwa [show 𝒞 (k : Set (ℝ × Space3)) = 1 from h1, one_smul] at this
  have hposend : ∀ p ∈ (v k).punctures, ∃ m, (v k).IsEnd form p 1 (range circle) m := fun p hp => by
    obtain ⟨C, m, he⟩ := forall_positive_end (hends k) hNk p hp
    exact ⟨m, eq_circle_of_isEnd he ▸ he⟩
  obtain ⟨c, hc⟩ := exists_subset_translate_plane (hv k) hposend
  have hplane : ((v k).shift c).image = range planeFun := by
    refine image_eq_plane (((hv k).shift c).congr_structure fun q hq => ?_) hc fun p hp => ?_
    · obtain ⟨w, rfl⟩ := hc hq
      exact adaptedStructure_eq (discMap_two w)
    · obtain ⟨m, hm⟩ := hposend p hp
      exact ⟨_, m, hm.shift c⟩
  refine ⟨-c, ?_⟩
  obtain h𝒞 : 𝒞 = Finsupp.single S 1 := by
    rw [← h1]
    exact (Finsupp.support_eq_singleton.1 hsupp).2
  rw [planeCurrent, translate, Finsupp.mapDomain_single, ← hplane, image_shift, image_image,
    him k]
  simpa [k] using h𝒞

/-- **The translates of the plane have index one and no other.** -/
theorem hasECHIndex_translate_planeCurrent_iff (c : ℝ) (I : ℤ) :
    HasECHIndex form adaptedStructure (Finsupp.single (range circle) 1) 0
      (translate c planeCurrent) I ↔ I = 1 := by
  refine (hasECHIndex_translate_iff c).trans (Iff.trans ?_
    ((hasECHIndex_plane_iff one_ne_zero I).trans (by simp)))
  have hcur : ∀ S ∈ planeCurrent.support, ∀ q ∈ S,
      adaptedStructure q.2 = structureMap q.2 := fun S hS q hq => by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hS)
    obtain ⟨w, rfl⟩ := hq
    exact adaptedStructure_eq (discMap_two w)
  have horb : ∀ C ∈ (Finsupp.single (range circle) 1).support ∪ (0 : Set Space3 →₀ ℕ).support,
      ∀ y ∈ C, adaptedStructure y = structureMap y := fun C hC y hy => by
    obtain rfl : C = range circle := by simpa using hC
    obtain ⟨t, rfl⟩ := hy
    exact adaptedStructure_eq (by simp [circle])
  have hflow : ∀ C ∈ (Finsupp.single (range circle) 1).support ∪ (0 : Set Space3 →₀ ℕ).support,
      ∀ φ, IsReebFlow form φ → ∀ y ∈ C, ∀ t, φ t y ∈ C := fun C hC φ hφ y hy t => by
    obtain rfl : C = range circle := by simpa using hC
    obtain ⟨a, rfl⟩ := hy
    exact ⟨t + a, by rw [eq_flow hφ, flow_circle]⟩
  exact ⟨fun h => h.congr_structure isCompatibleStructure_structureMap hcur horb hflow,
    fun h => h.congr_structure isCompatibleStructure_adaptedStructure
      (fun S hS q hq => (hcur S hS q hq).symm) (fun C hC y hy => (horb C hC y hy).symm) hflow⟩

/-- The translates of the plane are currents from the circle to the empty orbit set. -/
theorem isCurrent_translate_planeCurrent (c : ℝ) :
    IsCurrent form adaptedStructure (Finsupp.single (range circle) 1) 0
      (translate c planeCurrent) := by
  obtain ⟨-, -, -, -, v, hv, -⟩ := (hasECHIndex_translate_planeCurrent_iff c 1).2 rfl
  exact ⟨v, hv⟩

end EmbeddedContact.Hyperboloid

end
