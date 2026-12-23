/-
The apex of the open cone on the real projective plane is not a manifold point.
-/
import Canon.Lemmas.Topology.ConvexPuncture
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Lifting

/-!
# The apex of the cone on the projective plane

Identify each vector of `ℝ³` with its opposite.  The quotient is the open cone on the real
projective plane, and the image of zero is its apex.  It has no neighbourhood homeomorphic to an
open subset of the closed half-space.

Away from the apex the quotient map is a covering with two sheets.  A small neighbourhood of a
point of the half-space is simply connected when the point is removed, so over the corresponding
neighbourhood of the apex the covering would have a section.  Compared with the identity of a
small sphere, this section would give a continuous choice of a sign that is opposite at opposite
points, which is impossible because the sphere is connected.

The quotient is described by a continuous open map `f` defined on `ℝ³`, with `f x = f y` exactly
when `x = y` or `x = -y`, into any space.

## Main results

* `ComparisonTheorems.IdealTriangulation.isCoveringMapOn_of_eq_iff`: the covering away from the apex.
* `ComparisonTheorems.IdealTriangulation.notMem_source_of_eq_iff`: the apex lies in the domain of no
  chart with values in the half-space.
-/

open Set Topology Metric

namespace ComparisonTheorems.IdealTriangulation

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]

/-- A continuous open map that identifies exactly the opposite vectors is a covering map away from
the image of zero. -/
theorem isCoveringMapOn_of_eq_iff {f : E → X} (hf : Continuous f) (ho : IsOpenMap f)
    (h : ∀ x y, f x = f y ↔ x = y ∨ x = -y) : IsCoveringMapOn f (f '' {0}ᶜ) := by
  rintro _ ⟨e, he, rfl⟩
  have : Nonempty (X → E) := ⟨fun _ => 0⟩
  let s : Bool → ℝ := fun b => if b then 1 else -1
  let U : Bool → Set E := fun b => {x | 0 < s b * inner ℝ x e}
  have hneg : ∀ b x, x ∈ U b → -x ∈ U !b := fun b x hx => by
    cases b <;> simpa [U, s] using hx
  have hU : ∀ b, IsOpen (U b) := fun b =>
    isOpen_lt continuous_const (continuous_const.mul (continuous_id.inner continuous_const))
  have hV : ∀ b, f '' U true ⊆ f '' U b := fun b => by
    rintro _ ⟨x, hx, rfl⟩
    cases b
    · exact ⟨-x, hneg true x hx, (h _ _).2 (Or.inr rfl)⟩
    · exact ⟨x, hx, rfl⟩
  have hinj : ∀ b, (U b).InjOn f := fun b x hx y hy hxy => by
    rcases (h x y).1 hxy with rfl | rfl
    · rfl
    · have h1 : 0 < s b * inner ℝ (-y) e := hx
      have h2 : 0 < s b * inner ℝ y e := hy
      rw [inner_neg_left] at h1
      linarith
  refine (IsEvenlyCovered.of_trivialization (I := Bool)
    (t := IsOpen.trivializationDiscrete U (f '' U true) (ho _ (hU true))
      (fun b {W} hW => ⟨fun hWo => (hWo.preimage hf).inter (hU b), fun hWo => ?_⟩) hinj hV
      (fun b c hbc => Set.disjoint_left.2 fun x hx hx' => ?_) ?_) ?_).to_isEvenlyCovered_preimage
  · convert ho _ hWo using 1
    rw [inter_comm, image_inter_preimage, inter_eq_right.2 (hW.trans (hV b))]
  · have h1 : 0 < s b * inner ℝ x e := hx
    have h2 : 0 < s c * inner ℝ x e := hx'
    cases b <;> cases c <;> simp_all [s] <;> linarith
  · rintro y ⟨x, hx, hxy⟩
    rcases (h x y).1 hxy with rfl | rfl
    · exact mem_iUnion.2 ⟨true, hx⟩
    · exact mem_iUnion.2 ⟨false, by simpa using hneg true _ hx⟩
  · refine ⟨e, ?_, rfl⟩
    show 0 < 1 * inner ℝ e e
    rw [one_mul]
    exact real_inner_self_pos.2 he

/-- If a continuous open map `f` identifies exactly the opposite vectors, its restriction to a
sphere does not factor through an injective map from a simply connected, locally path-connected
space into the image of the nonzero vectors. -/
theorem false_of_factors_sphere (hE : 1 < Module.rank ℝ E) {f : E → X} (hf : Continuous f)
    (ho : IsOpenMap f) (h : ∀ x y, f x = f y ↔ x = y ∨ x = -y) {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (j : C(A, X))
    (hj : ∀ a, j a ∈ f '' {0}ᶜ) (hinj : Function.Injective j) {r : ℝ} (hr : 0 < r)
    (k : C(sphere (0 : E) r, A)) (hk : ∀ x, j (k x) = f x) : False := by
  have hconn := isConnected_sphere hE (0 : E) hr.le
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (isCoveringMapOn_of_eq_iff hf ho h).existsUnique_continuousMap_lifts j
    (a₀ := k ⟨x₀, hx₀⟩) (e₀ := x₀) (hk ⟨x₀, hx₀⟩).symm hj
  have hor : ∀ x : sphere (0 : E) r, F (k x) = x ∨ F (k x) = -x := fun x =>
    (h _ _).1 ((congrFun hF (k x)).trans (hk x))
  have hkneg : ∀ x : sphere (0 : E) r, k (-x) = k x := fun x =>
    hinj ((hk _).trans (((h _ _).2 (Or.inr rfl)).trans (hk x).symm))
  let g : sphere (0 : E) r → ℝ := fun x => inner ℝ (F (k x)) x
  have hg : Continuous g := (F.continuous.comp k.continuous).inner continuous_subtype_val
  have hg0 : ∀ x, g x ≠ 0 := fun x => by
    have hx : inner ℝ (x : E) (x : E) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]
      positivity
    rcases hor x with hx' | hx' <;> simpa [g, hx'] using hx
  have hgneg : ∀ x, g (-x) = -g x := fun x => by simp [g, hkneg]
  have : PreconnectedSpace (sphere (0 : E) r) :=
    isPreconnected_iff_preconnectedSpace.1 hconn.isPreconnected
  let x₁ : sphere (0 : E) r := ⟨x₀, hx₀⟩
  have hmem : (0 : ℝ) ∈ range g := by
    rcases le_total (g x₁) 0 with h0 | h0
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨x₁, h0⟩ ⟨-x₁, by rw [hgneg]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨-x₁, by rw [hgneg]; linarith⟩ ⟨x₁, h0⟩
  obtain ⟨x, hx⟩ := hmem
  exact hg0 x hx

/-- Every neighbourhood of a point of the closed half-space, in dimension at least three, contains
an open neighbourhood that is simply connected when the point is removed: a small ball if the
point is interior, and a small half-ball, which is then star-shaped, if it lies on the bounding
hyperplane. -/
theorem exists_isSimplyConnected_diff_singleton {n : ℕ} [NeZero n] (hn : 2 < n)
    (v : EuclideanHalfSpace n) {N : Set (EuclideanHalfSpace n)} (hN : N ∈ 𝓝 v) :
    ∃ B ⊆ N, IsOpen B ∧ v ∈ B ∧ IsSimplyConnected (B \ {v}) := by
  rw [nhds_induced, Filter.mem_comap] at hN
  obtain ⟨t, ht, hsub⟩ := hN
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ht
  have hopen : ∀ δ, IsOpen (Subtype.val ⁻¹' ball v.1 δ : Set (EuclideanHalfSpace n)) := fun δ =>
    isOpen_ball.preimage continuous_subtype_val
  have himage : ∀ δ, Subtype.val '' ((Subtype.val ⁻¹' ball v.1 δ : Set (EuclideanHalfSpace n)) \
      {v}) = {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0 ∧ y ∈ ball v.1 δ ∧ y ≠ v.1} := fun δ => by
    ext y
    constructor
    · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
      exact ⟨u.2, hu, fun h => hne (Subtype.ext h)⟩
    · rintro ⟨h0, hy, hne⟩
      exact ⟨⟨y, h0⟩, ⟨hy, fun h => hne (congrArg Subtype.val h)⟩, rfl⟩
  rcases eq_or_lt_of_le v.2 with hv | hv
  · refine ⟨Subtype.val ⁻¹' ball v.1 ε, (preimage_mono hb).trans hsub, hopen ε,
      mem_ball_self hε, ?_⟩
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, himage]
    set c : EuclideanSpace ℝ (Fin n) := v.1 + (ε / 2) • EuclideanSpace.single 0 (1 : ℝ) with hc
    have hc0 : c 0 = ε / 2 := by simp [hc, ← hv]
    have hcb : c ∈ ball v.1 ε := by
      rw [mem_ball_iff_norm, hc, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one,
        mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hstar : StarConvex ℝ c {y | 0 ≤ y 0 ∧ y ∈ ball v.1 ε ∧ y ≠ v.1} := by
      rintro y ⟨hy0, hyb, hyv⟩ a b ha hb hab
      have h0 : (a • c + b • y) 0 = a * (ε / 2) + b * y 0 := by simp [hc0]
      have hby := mul_nonneg hb hy0
      refine ⟨h0 ▸ by positivity, (convex_ball v.1 ε).starConvex hcb hyb ha hb hab, fun h => ?_⟩
      rcases eq_or_lt_of_le ha with rfl | ha'
      · obtain rfl : b = 1 := by linarith
        exact hyv (by simpa using h)
      · have : a * (ε / 2) + b * y 0 = 0 := by rw [← h0, h, ← hv]
        have := mul_pos ha' (half_pos hε)
        linarith
    have := hstar.contractibleSpace ⟨c, by rw [hc0]; positivity, hcb, fun h => by
      rw [h, ← hv] at hc0
      linarith⟩
    exact SimplyConnectedSpace.ofContractible _
  · refine ⟨Subtype.val ⁻¹' ball v.1 (min ε (v.1 0)),
      (preimage_mono ((ball_subset_ball (min_le_left _ _)).trans hb)).trans hsub, hopen _,
      mem_ball_self (lt_min hε hv), ?_⟩
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, himage]
    have hball : {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0 ∧ y ∈ ball v.1 (min ε (v.1 0)) ∧
        y ≠ v.1} = ball v.1 (min ε (v.1 0)) \ {v.1} := by
      ext y
      refine ⟨fun hy => hy.2, fun hy => ⟨?_, hy⟩⟩
      have h1 := (PiLp.norm_apply_le (y - v.1) 0).trans_lt
        ((mem_ball_iff_norm.1 hy.1).trans_le (min_le_right _ _))
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      linarith [(abs_lt.1 h1).1]
    rw [hball]
    exact (convex_ball _ _).isSimplyConnected_diff_singleton
      (by rwa [finrank_euclideanSpace_fin]) isOpen_ball (mem_ball_self (lt_min hε hv))

/-- If a continuous open map `f` identifies exactly the opposite vectors, the image of zero lies in
the domain of no chart with values in a space whose points have arbitrarily small open
neighbourhoods that are simply connected when the point is removed. -/
theorem notMem_source_of_isSimplyConnected (hE : 1 < Module.rank ℝ E) {f : E → X}
    (hf : Continuous f) (ho : IsOpenMap f) (h : ∀ x y, f x = f y ↔ x = y ∨ x = -y) {H : Type*}
    [TopologicalSpace H] [T1Space H] [LocallyPathConnectedSpace H]
    (hH : ∀ v : H, ∀ N ∈ 𝓝 v, ∃ B ⊆ N, IsOpen B ∧ v ∈ B ∧ IsSimplyConnected (B \ {v}))
    (Φ : OpenPartialHomeomorph X H) : f 0 ∉ Φ.source := by
  intro hp
  obtain ⟨B, hBN, hB, hvB, hBs⟩ := hH (Φ (f 0)) (Φ.target ∩ Φ.symm ⁻¹' range f)
    (Filter.inter_mem (Φ.open_target.mem_nhds (Φ.map_source hp))
      ((Φ.continuousAt_symm (Φ.map_source hp)).preimage_mem_nhds
        (ho.isOpen_range.mem_nhds (by rw [Φ.left_inv hp]; exact mem_range_self 0))))
  have : SimplyConnectedSpace ↥(B \ {Φ (f 0)}) := hBs
  have : LocallyPathConnectedSpace ↥(B \ {Φ (f 0)}) :=
    (hB.sdiff isClosed_singleton).locallyPathConnectedSpace
  have hnhds : f ⁻¹' (Φ.source ∩ Φ ⁻¹' B) ∈ 𝓝 (0 : E) :=
    hf.continuousAt.preimage_mem_nhds (Filter.inter_mem (Φ.open_source.mem_nhds hp)
      ((Φ.continuousAt hp).preimage_mem_nhds (hB.mem_nhds hvB)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hmem : ∀ x : sphere (0 : E) (ε / 2), f x ∈ Φ.source ∧ Φ (f x) ∈ B := fun x =>
    hball (by rw [mem_ball_zero_iff, norm_eq_of_mem_sphere x]; exact half_lt_self hε)
  refine false_of_factors_sphere hE hf ho h (A := ↥(B \ {Φ (f 0)}))
    ⟨fun a => Φ.symm a, Φ.continuousOn_symm.comp_continuous continuous_subtype_val
      fun a => (hBN a.2.1).1⟩ (fun a => ?_) (fun a b hab => ?_) (half_pos hε)
    ⟨fun x => ⟨Φ (f x), (hmem x).2, fun hx => ?_⟩, ?_⟩ (fun x => Φ.left_inv (hmem x).1)
  · obtain ⟨x, hx⟩ := (hBN a.2.1).2
    have hxa : Φ (f x) = a := by rw [hx, Φ.right_inv (hBN a.2.1).1]
    exact ⟨x, fun hx0 => a.2.2 (by rw [mem_singleton_iff, ← hxa, mem_singleton_iff.1 hx0]), hx⟩
  · exact Subtype.ext (Φ.symm.injOn (hBN a.2.1).1 (hBN b.2.1).1 hab)
  · have h0 : (x : E) = 0 := by simpa using (h _ _).1 (Φ.injOn (hmem x).1 hp hx)
    have := norm_eq_of_mem_sphere x
    rw [h0, norm_zero] at this
    linarith
  · exact (Φ.continuousOn.comp_continuous (hf.comp continuous_subtype_val)
      fun x => (hmem x).1).subtype_mk _

/-- **The apex of the cone on a projective space is not a manifold point.**  If a continuous open
map `f` identifies exactly the opposite vectors, the image of zero lies in the domain of no chart
with values in the closed half-space of dimension at least three. -/
theorem notMem_source_of_eq_iff (hE : 1 < Module.rank ℝ E) {f : E → X} (hf : Continuous f)
    (ho : IsOpenMap f) (h : ∀ x y, f x = f y ↔ x = y ∨ x = -y) {n : ℕ} [NeZero n] (hn : 2 < n)
    (Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n)) : f 0 ∉ Φ.source :=
  have : T1Space (EuclideanHalfSpace n) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  notMem_source_of_isSimplyConnected hE hf ho h
    (fun v _ hN => exists_isSimplyConnected_diff_singleton hn v hN) Φ

end ComparisonTheorems.IdealTriangulation
