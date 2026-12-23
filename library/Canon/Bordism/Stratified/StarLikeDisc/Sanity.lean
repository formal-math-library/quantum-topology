/-
Tests for star-like stratified discs and the standard neighbourhoods of 1-strata.
-/
import Canon.Bordism.Stratified.StarLikeDisc
import Canon.Lemmas.Complex.UnitDirection
import Canon.Lemmas.LinearAlgebra.FrameOrientation
import Canon.Lemmas.Topology.UnitDiscPieces

/-!
# Tests for the standard neighbourhoods of 1-strata

The disc: the directions of the radial segments are the `p`-th roots of unity, counted
anticlockwise from `1`; the segments lie in the punctured disc and do not meet; the disc is the
disjoint union of the centre, the segments and `Σ₂`; the cases `p = 0, 1, 2, 4`.

Oriented strata of frames: dimension, directions and points; the sign `+` makes the frame a
positive basis, the sign `-` makes the frame with one vector reversed a positive basis; the
frames of the disc and of the cylinder are linearly independent; the list of the oriented
strata of the disc and of the cylinder.

Standard neighbourhoods: the four cylinders for each `p` and each tuple of signs, and the one of
the source; the list of the oriented strata; every point lies in exactly one stratum; the axis,
the sheets and the strata of dimension 3, with their points, their directions and the meaning of
the signs for their orientations; there are `p` sheets; the number of sheets and the signs are
determined; the cases `p = 0` and `p = 2`; the end points of the axis.

Non-examples: the cylinders over `[0, 2]` and over the closed disc; a standard neighbourhood
with a stratum left out or with no strata; a standard neighbourhood read with another sign.
-/

namespace StarLikeDisc

open Set

section Disc

/-- Value: the first radial segment points along the positive real axis. -/
theorem direction_zero {p : ℕ} (h : 0 < p) : direction p ⟨0, h⟩ = 1 :=
  Complex.exp_two_pi_mul_I_mul_zero_div p

/-- Value: for `p = 2` the second radial segment points along the negative real axis. -/
theorem direction_two_one : direction 2 1 = -1 :=
  Complex.exp_two_pi_mul_I_mul_one_div_two

/-- Value: for `p = 4` the second radial segment points along the positive imaginary axis: the
segments are counted anticlockwise. -/
theorem direction_four_one : direction 4 1 = Complex.I :=
  Complex.exp_two_pi_mul_I_mul_one_div_four

/-- Property: the directions of the radial segments have norm one. -/
theorem norm_direction (p : ℕ) (α : Fin p) : ‖direction p α‖ = 1 :=
  Complex.norm_exp_two_pi_mul_I_mul_natCast_div _ _

/-- Property: the directions of the `p` radial segments are `p`-th roots of unity. -/
theorem direction_pow (p : ℕ) (α : Fin p) : direction p α ^ p = 1 :=
  Complex.exp_two_pi_mul_I_mul_natCast_div_pow _ (Nat.ne_zero_of_lt α.2)

/-- Property: the `p` radial segments have `p` distinct directions. -/
theorem direction_injective (p : ℕ) : Function.Injective (direction p) := fun α β h =>
  Fin.ext (Complex.exp_two_pi_mul_I_mul_natCast_div_inj α.2 β.2 h)

/-- Property: a radial segment lies in the open unit disc and misses the centre. -/
theorem ray_subset_ball (p : ℕ) (α : Fin p) : ray p α ⊆ Metric.ball 0 1 \ {0} := by
  rintro z ⟨r, hr0, hr1, rfl⟩
  refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') fun h => ?_⟩
  · rwa [Metric.mem_ball, dist_zero_right, norm_mul, norm_direction, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
  · have := norm_direction p α
    rw [h, norm_zero] at this
    exact zero_ne_one this

/-- Property: a point of a radial segment is its distance to the centre times the direction of
the segment. -/
theorem eq_norm_mul_direction {p : ℕ} {α : Fin p} {z : ℂ} (hz : z ∈ ray p α) :
    z = ‖z‖ * direction p α := by
  obtain ⟨r, hr0, hr1, rfl⟩ := hz
  rw [norm_mul, norm_direction, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]

/-- Property: two different radial segments do not meet. -/
theorem disjoint_ray {p : ℕ} {α β : Fin p} (h : α ≠ β) : Disjoint (ray p α) (ray p β) := by
  rw [Set.disjoint_left]
  rintro z ⟨r, hr0, -, rfl⟩ ⟨s, hs0, -, hz⟩
  exact h (direction_injective p ((Complex.ofReal_mul_eq_ofReal_mul_iff hr0 hs0
    (norm_direction p α) (norm_direction p β)).1 hz).2)

/-- Example: for `p = 1` the radial segment is the segment `(0, 1)` of the real axis. -/
theorem ray_one : ray 1 0 = {z : ℂ | z.im = 0 ∧ 0 < z.re ∧ z.re < 1} := by
  ext z
  rw [ray, show direction 1 0 = 1 from direction_zero Nat.one_pos]
  constructor
  · rintro ⟨r, hr0, hr1, rfl⟩
    simpa using ⟨hr0, hr1⟩
  · rintro ⟨him, hre0, hre1⟩
    exact ⟨z.re, hre0, hre1, by rw [mul_one]; exact Complex.ext rfl (by simpa using him)⟩

/-- Example: for `p = 2` the second radial segment is the segment `(-1, 0)` of the real axis. -/
theorem ray_two_one : ray 2 1 = {z : ℂ | z.im = 0 ∧ -1 < z.re ∧ z.re < 0} := by
  ext z
  rw [ray, direction_two_one]
  constructor
  · rintro ⟨r, hr0, hr1, rfl⟩
    simp only [mem_ofPred_eq, mul_neg, mul_one, Complex.neg_im, Complex.ofReal_im, neg_zero,
      Complex.neg_re, Complex.ofReal_re, neg_lt_neg_iff, Left.neg_neg_iff, true_and]
    exact ⟨hr1, hr0⟩
  · rintro ⟨him, hre0, hre1⟩
    refine ⟨-z.re, by linarith, by linarith, Complex.ext (by simp) (by simpa using him)⟩

/-- Example: for `p = 4` the point `i/2` lies on the second radial segment. -/
theorem half_I_mem_ray_four_one : Complex.I / 2 ∈ ray 4 1 :=
  ⟨1 / 2, by norm_num, by norm_num, by rw [direction_four_one]; push_cast; ring⟩

/-- Non-example: the point `-1/2` does not lie on the radial segment for `p = 1`, and the point
`2` does not either. -/
theorem neg_half_notMem_ray_one : (-(1 / 2) : ℂ) ∉ ray 1 0 ∧ (2 : ℂ) ∉ ray 1 0 := by
  rw [ray_one]
  constructor
  · rintro ⟨-, h, -⟩
    norm_num at h
  · rintro ⟨-, -, h⟩
    norm_num at h

/-- Example: for `p = 0` the part `Σ₂` is the open unit disc without its centre. -/
theorem twoDimensionalPart_zero : twoDimensionalPart 0 = Metric.ball 0 1 \ {0} := by
  rw [twoDimensionalPart, iUnion_of_empty, union_empty]

/-- Example: for `p = 2` the part `Σ₂` is the open unit disc without its real points. -/
theorem twoDimensionalPart_two : twoDimensionalPart 2 = {z : ℂ | ‖z‖ < 1 ∧ z.im ≠ 0} := by
  ext z
  have h0 : ray 2 0 = {z : ℂ | z.im = 0 ∧ 0 < z.re ∧ z.re < 1} := by
    ext z
    rw [ray, show direction 2 0 = 1 from direction_zero Nat.two_pos]
    constructor
    · rintro ⟨r, hr0, hr1, rfl⟩
      simpa using ⟨hr0, hr1⟩
    · rintro ⟨him, hre0, hre1⟩
      exact ⟨z.re, hre0, hre1, by rw [mul_one]; exact Complex.ext rfl (by simpa using him)⟩
  simp only [twoDimensionalPart, mem_sdiff, Metric.mem_ball, dist_zero_right, mem_union,
    mem_singleton_iff, mem_iUnion, Fin.exists_fin_two, h0, ray_two_one, mem_ofPred_eq, not_or,
    not_and, not_lt]
  constructor
  · rintro ⟨hz, hz0, h1, h2⟩
    refine ⟨hz, fun him => ?_⟩
    rcases lt_trichotomy z.re 0 with h | h | h
    · have : ‖z‖ = |z.re| := by
        rw [← Complex.re_add_im z, him]; simp
      rw [this, abs_of_neg h] at hz
      linarith [h2 him (by linarith)]
    · exact hz0 (Complex.ext h him)
    · have : ‖z‖ = |z.re| := by
        rw [← Complex.re_add_im z, him]; simp
      rw [this, abs_of_pos h] at hz
      linarith [h1 him h]
  · rintro ⟨hz, him⟩
    exact ⟨hz, fun h => him (by rw [h]; rfl), fun h => absurd h him, fun h => absurd h him⟩

/-- Property: the open unit disc is the union of the centre, the radial segments and `Σ₂`, and
these do not meet. -/
theorem ball_eq_union (p : ℕ) :
    Metric.ball (0 : ℂ) 1 = {0} ∪ (⋃ α, ray p α) ∪ twoDimensionalPart p ∧
      Disjoint ({0} ∪ ⋃ α, ray p α) (twoDimensionalPart p) ∧
        Disjoint ({0} : Set ℂ) (⋃ α, ray p α) := by
  refine ⟨?_, disjoint_sdiff_self_right, ?_⟩
  · rw [twoDimensionalPart, union_sdiff_cancel]
    refine union_subset (singleton_subset_iff.2 (Metric.mem_ball_self one_pos))
      (iUnion_subset fun α => (ray_subset_ball p α).trans sdiff_subset)
  · rw [disjoint_singleton_left, mem_iUnion]
    rintro ⟨α, h⟩
    exact (ray_subset_ball p α h).2 rfl

/-- Property: for every `p` the part `Σ₂` has a point. -/
theorem twoDimensionalPart_nonempty (p : ℕ) : (twoDimensionalPart p).Nonempty := by
  refine ⟨(1 / 2 : ℝ) * Complex.exp ((Real.pi / p : ℝ) * Complex.I), ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real]
    norm_num
  · rw [mem_union, mem_singleton_iff, mem_iUnion, not_or]
    refine ⟨mul_ne_zero (by norm_num) (Complex.exp_ne_zero _), ?_⟩
    rintro ⟨α, r, hr0, -, h⟩
    have hp : p ≠ 0 := Nat.ne_zero_of_lt α.2
    have h1 := ((Complex.ofReal_mul_eq_ofReal_mul_iff (by norm_num) hr0
      (Complex.norm_exp_ofReal_mul_I _) (norm_direction p α)).1 h).2
    have h2 := direction_pow p α
    rw [← h1, ← Complex.exp_nat_mul] at h2
    have h3 : (p : ℂ) * (((Real.pi / p : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [h3, Complex.exp_pi_mul_I] at h2
    norm_num at h2

end Disc

section OfFrame

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {j : ℕ}

/-- Property: the oriented stratum of a set, a sign and a frame does not change when these are
replaced by equal ones. -/
theorem ofFrame_congr {S S' : Set V} {σ σ' : ℤˣ} {v w : Fin j → V} (hS : S = S') (hσ : σ = σ')
    (hvw : v = w) (hv : LinearIndependent ℝ v) (hw : LinearIndependent ℝ w) :
    ofFrame S σ v hv = ofFrame S' σ' w hw := by
  subst hS hσ hvw
  rfl

/-- Property: the oriented stratum of a frame has the dimension of the frame, the span of the
frame as its subspace of directions, and the given set of points. -/
theorem ofFrame_fst (S : Set V) (σ : ℤˣ) (v : Fin j → V) (h : LinearIndependent ℝ v) :
    (ofFrame S σ v h).1 = j ∧ (ofFrame S σ v h).2.1 = Submodule.span ℝ (range v) ∧
      (ofFrame S σ v h).2.2.1 = S ∧ Module.finrank ℝ (ofFrame S σ v h).2.1 = j := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  change Module.finrank ℝ (Submodule.span ℝ (range v)) = j
  rw [Module.finrank_eq_card_basis (Module.Basis.span h), Fintype.card_fin]

/-- Property: with the same frame, two oriented strata are equal exactly when they have the same
points and the same sign: reversing the sign gives another oriented stratum. -/
theorem ofFrame_eq_ofFrame_iff {S S' : Set V} {σ τ : ℤˣ} {v : Fin j → V}
    (h : LinearIndependent ℝ v) : ofFrame S σ v h = ofFrame S' τ v h ↔ S = S' ∧ σ = τ := by
  refine ⟨fun he => ?_, fun ⟨h₁, h₂⟩ => ofFrame_congr h₁ h₂ rfl h h⟩
  have h1 := eq_of_heq (Sigma.mk.inj_iff.1 he).2
  have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  exact ⟨(Prod.mk.inj h2).1, (Module.Ray.intUnits_smul_left_inj _).1 (Prod.mk.inj h2).2⟩

/-- Property: the frame is a positive basis for the orientation of the oriented stratum exactly
when the sign is `+`. -/
theorem exists_basis_orientation_eq_ofFrame_iff (S : Set V) (σ : ℤˣ) {v : Fin j → V}
    (h : LinearIndependent ℝ v) :
    (∃ b : Module.Basis (Fin j) ℝ (ofFrame S σ v h).2.1, (∀ i, (b i : V) = v i) ∧
      b.orientation = (ofFrame S σ v h).2.2.2) ↔ σ = 1 :=
  Module.Basis.exists_orientation_eq_intUnits_smul_span_iff h σ

/-- Property: the frame with one vector reversed is a positive basis for the orientation of the
oriented stratum exactly when the sign is `-`. -/
theorem exists_basis_update_neg_orientation_eq_ofFrame_iff (S : Set V) (σ : ℤˣ) {v : Fin j → V}
    (h : LinearIndependent ℝ v) (i : Fin j) :
    (∃ b : Module.Basis (Fin j) ℝ (ofFrame S σ v h).2.1,
      (∀ k, (b k : V) = Function.update v i (-v i) k) ∧
        b.orientation = (ofFrame S σ v h).2.2.2) ↔ σ = -1 :=
  Module.Basis.exists_update_neg_orientation_eq_intUnits_smul_span_iff h σ i

end OfFrame

section Frames

variable {p : ℕ} {ε : Fin (p + 2) → ℤˣ} {I : Set ℝ}

/-- Property: the frames of the strata of the disc are linearly independent, so every one of
them gives an oriented stratum. -/
theorem linearIndependent_of_mem_discFrames {x : Σ j : ℕ, Set ℂ × ℤˣ × (Fin j → ℂ)}
    (hx : x ∈ discFrames p ε) : LinearIndependent ℝ x.2.2.2 := by
  rcases hx with rfl | ⟨α, rfl⟩ | ⟨z, -, rfl⟩
  · exact linearIndependent_empty_type
  · exact linearIndependent_unique_iff.2 fun h => by
      have := norm_direction p α
      rw [show direction p α = 0 from h, norm_zero] at this
      exact zero_ne_one this
  · exact Complex.linearIndependent_real_one_I

/-- Property: the frames of the strata of the cylinder are linearly independent, so every one of
them gives an oriented stratum. -/
theorem linearIndependent_of_mem_cylinderFrames
    {y : Σ j : ℕ, Set (ℂ × ℝ) × ℤˣ × (Fin j → ℂ × ℝ)} (hy : y ∈ cylinderFrames p ε I) :
    LinearIndependent ℝ y.2.2.2 := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact (linearIndependent_of_mem_discFrames hx).finSnoc_inl

/-- Property: the direction of a radial segment is not zero. -/
theorem direction_ne_zero (p : ℕ) (α : Fin p) : direction p α ≠ 0 := fun h => by
  have := norm_direction p α
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- Property: the oriented strata of the disc `D_{p,ε}` are the centre, with the orientation of
a point given by the sign `ε_{p+1}`; the `p` radial segments, the `α`-th oriented by its
direction away from the centre when `ε_α = +`; and the connected components of `Σ₂`, oriented
by the frame `(1, i)` of `ℂ` when `ε_{p+2} = +`. -/
theorem mem_orientedStrata_discFrames
    {s : Σ (j : ℕ) (W : Submodule ℝ ℂ), Set ℂ × Orientation ℝ W (Fin j)} :
    s ∈ orientedStrata (discFrames p ε) ↔
      s = ofFrame {0} (ε (Fin.last p).castSucc) ![] linearIndependent_empty_type ∨
      (∃ α : Fin p, s = ofFrame (ray p α) (ε (Fin.castAdd 2 α)) ![direction p α]
        (linearIndependent_unique_iff.2 (direction_ne_zero p α))) ∨
      ∃ z ∈ twoDimensionalPart p, s = ofFrame (connectedComponentIn (twoDimensionalPart p) z)
        (ε (Fin.last (p + 1))) ![1, Complex.I] Complex.linearIndependent_real_one_I := by
  constructor
  · rintro ⟨x, hx, h, rfl⟩
    rcases hx with rfl | ⟨α, rfl⟩ | ⟨z, hz, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨α, rfl⟩)
    · exact Or.inr (Or.inr ⟨z, hz, rfl⟩)
  · rintro (rfl | ⟨α, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨_, Or.inl rfl, linearIndependent_empty_type, rfl⟩
    · exact ⟨_, Or.inr (Or.inl ⟨α, rfl⟩), linearIndependent_unique_iff.2 (direction_ne_zero p α),
        rfl⟩
    · exact ⟨_, Or.inr (Or.inr ⟨z, hz, rfl⟩), Complex.linearIndependent_real_one_I, rfl⟩

/-- Property: the oriented strata of the cylinder `D_{p,ε} × I` are the axis `{0} × I`, oriented
by the upward direction `(0, 1)` when `ε_{p+1} = +`; the `p` sheets `Σ₁^α × I`, the `α`-th
oriented by the direction away from the axis followed by the upward direction when `ε_α = +`;
and the products `C × I` for `C` a connected component of `Σ₂`, oriented by the frame `(1, 0)`,
`(i, 0)`, `(0, 1)` when `ε_{p+2} = +`. -/
theorem mem_orientedStrata_cylinderFrames
    {s : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)), Set (ℂ × ℝ) × Orientation ℝ W (Fin j)} :
    s ∈ orientedStrata (cylinderFrames p ε I) ↔
      s = ofFrame (({0} : Set ℂ) ×ˢ I) (ε (Fin.last p).castSucc) ![((0 : ℂ), (1 : ℝ))]
        (linearIndependent_zero_one ℂ) ∨
      (∃ α : Fin p, s = ofFrame (ray p α ×ˢ I) (ε (Fin.castAdd 2 α))
        ![(direction p α, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))]
        (linearIndependent_inl_zero_one (direction_ne_zero p α))) ∨
      ∃ z ∈ twoDimensionalPart p,
        s = ofFrame (connectedComponentIn (twoDimensionalPart p) z ×ˢ I) (ε (Fin.last (p + 1)))
          ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)]
          Complex.linearIndependent_one_I_zero_one := by
  have e0 : (Fin.snoc (fun i => ((![] : Fin 0 → ℂ) i, (0 : ℝ))) ((0 : ℂ), (1 : ℝ)) :
      Fin 1 → ℂ × ℝ) = ![((0 : ℂ), (1 : ℝ))] := by
    funext i
    fin_cases i
    rfl
  have e1 : ∀ u : ℂ, (Fin.snoc (fun i => ((![u] : Fin 1 → ℂ) i, (0 : ℝ))) ((0 : ℂ), (1 : ℝ)) :
      Fin 2 → ℂ × ℝ) = ![(u, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))] := by
    intro u
    funext i
    fin_cases i <;> rfl
  have e2 : (Fin.snoc (fun i => ((![1, Complex.I] : Fin 2 → ℂ) i, (0 : ℝ))) ((0 : ℂ), (1 : ℝ)) :
      Fin 3 → ℂ × ℝ) = ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] := by
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, h, rfl⟩
    rcases hx with rfl | ⟨α, rfl⟩ | ⟨z, hz, rfl⟩
    · exact Or.inl (ofFrame_congr rfl rfl e0 _ _)
    · exact Or.inr (Or.inl ⟨α, ofFrame_congr rfl rfl (e1 _) _ _⟩)
    · exact Or.inr (Or.inr ⟨z, hz, ofFrame_congr rfl rfl e2 _ _⟩)
  · rintro (rfl | ⟨α, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨_, ⟨_, Or.inl rfl, rfl⟩, linearIndependent_empty_type.finSnoc_inl,
        ofFrame_congr rfl rfl e0.symm _ _⟩
    · exact ⟨_, ⟨_, Or.inr (Or.inl ⟨α, rfl⟩), rfl⟩,
        (linearIndependent_unique_iff.2 (direction_ne_zero p α)).finSnoc_inl,
        ofFrame_congr rfl rfl (e1 _).symm _ _⟩
    · exact ⟨_, ⟨_, Or.inr (Or.inr ⟨z, hz, rfl⟩), rfl⟩,
        Complex.linearIndependent_real_one_I.finSnoc_inl, ofFrame_congr rfl rfl e2.symm _ _⟩

end Frames

section Cylinder

variable {p : ℕ} {ε : Fin (p + 2) → ℤˣ} {I : Set ℝ}

/-- Property: the strata of a cylinder lie in the cylinder, and every point of the cylinder lies
in exactly one of them. -/
theorem existsUnique_mem_orientedStrata_cylinderFrames :
    (∀ s ∈ orientedStrata (cylinderFrames p ε I), s.2.2.1 ⊆ Metric.ball (0 : ℂ) 1 ×ˢ I) ∧
      ∀ x ∈ Metric.ball (0 : ℂ) 1 ×ˢ I,
        ∃! s, s ∈ orientedStrata (cylinderFrames p ε I) ∧ x ∈ s.2.2.1 := by
  have hcomp : ∀ z ∈ twoDimensionalPart p,
      connectedComponentIn (twoDimensionalPart p) z ⊆ twoDimensionalPart p := fun z _ =>
    connectedComponentIn_subset _ _
  constructor
  · intro s hs
    rcases mem_orientedStrata_cylinderFrames.1 hs with rfl | ⟨α, rfl⟩ | ⟨z, hz, rfl⟩
    · exact prod_mono (singleton_subset_iff.2 (Metric.mem_ball_self one_pos)) Subset.rfl
    · exact prod_mono ((ray_subset_ball p α).trans sdiff_subset) Subset.rfl
    · exact prod_mono ((hcomp z hz).trans sdiff_subset) Subset.rfl
  · rintro ⟨z, t⟩ ⟨hz, ht⟩
    by_cases h0 : z = 0
    · subst h0
      refine ⟨_, ⟨mem_orientedStrata_cylinderFrames.2 (Or.inl rfl), ⟨rfl, ht⟩⟩, ?_⟩
      rintro s ⟨hs, hxs⟩
      rcases mem_orientedStrata_cylinderFrames.1 hs with rfl | ⟨α, rfl⟩ | ⟨w, hw, rfl⟩
      · rfl
      · exact absurd rfl (ray_subset_ball p α hxs.1).2
      · exact absurd (Or.inl rfl) (hcomp w hw hxs.1).2
    by_cases h1 : ∃ α, z ∈ ray p α
    · obtain ⟨α, hα⟩ := h1
      refine ⟨_, ⟨mem_orientedStrata_cylinderFrames.2 (Or.inr (Or.inl ⟨α, rfl⟩)), ⟨hα, ht⟩⟩, ?_⟩
      rintro s ⟨hs, hxs⟩
      rcases mem_orientedStrata_cylinderFrames.1 hs with rfl | ⟨β, rfl⟩ | ⟨w, hw, rfl⟩
      · exact absurd hxs.1 h0
      · have hβ : β = α := by
          by_contra hne
          exact Set.disjoint_left.1 (disjoint_ray hne) hxs.1 hα
        subst hβ
        rfl
      · exact absurd (Or.inr (mem_iUnion.2 ⟨α, hα⟩)) (hcomp w hw hxs.1).2
    · have hz2 : z ∈ twoDimensionalPart p :=
        ⟨hz, fun h => h.elim h0 fun h' => h1 (mem_iUnion.1 h')⟩
      refine ⟨_, ⟨mem_orientedStrata_cylinderFrames.2 (Or.inr (Or.inr ⟨z, hz2, rfl⟩)),
        ⟨mem_connectedComponentIn hz2, ht⟩⟩, ?_⟩
      rintro s ⟨hs, hxs⟩
      rcases mem_orientedStrata_cylinderFrames.1 hs with rfl | ⟨β, rfl⟩ | ⟨w, hw, rfl⟩
      · exact absurd hxs.1 h0
      · exact absurd ⟨β, hxs.1⟩ h1
      · exact ofFrame_congr (by rw [connectedComponentIn_eq hxs.1]) rfl rfl _ _

/-- Property: for nonempty `I`, the sheets over two radial segments have the same points only
when the segments are the same. -/
theorem ray_prod_injective (hI : I.Nonempty) {α β : Fin p} (h : ray p α ×ˢ I = ray p β ×ˢ I) :
    α = β := by
  obtain ⟨t, ht⟩ := hI
  have hmem : (((1 / 2 : ℝ) : ℂ) * direction p α, t) ∈ ray p α ×ˢ I :=
    ⟨⟨1 / 2, by norm_num, by norm_num, rfl⟩, ht⟩
  rw [h] at hmem
  by_contra hne
  exact Set.disjoint_left.1 (disjoint_ray hne) ⟨1 / 2, by norm_num, by norm_num, rfl⟩ hmem.1

/-- Property: for nonempty `I`, the cylinder has exactly `p` strata of dimension 2. -/
theorem ncard_sheets_cylinderFrames (hI : I.Nonempty) :
    {s ∈ orientedStrata (cylinderFrames p ε I) | s.1 = 2}.ncard = p := by
  have hrange : {s ∈ orientedStrata (cylinderFrames p ε I) | s.1 = 2} =
      range fun α : Fin p => ofFrame (ray p α ×ˢ I) (ε (Fin.castAdd 2 α))
        ![(direction p α, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))]
        (linearIndependent_inl_zero_one (direction_ne_zero p α)) := by
    ext s
    constructor
    · rintro ⟨hs, h2⟩
      rcases mem_orientedStrata_cylinderFrames.1 hs with rfl | ⟨α, rfl⟩ | ⟨z, hz, rfl⟩
      · exact ((by decide : (1 : ℕ) ≠ 2) h2).elim
      · exact ⟨α, rfl⟩
      · exact ((by decide : (3 : ℕ) ≠ 2) h2).elim
    · rintro ⟨α, rfl⟩
      exact ⟨mem_orientedStrata_cylinderFrames.2 (Or.inr (Or.inl ⟨α, rfl⟩)), rfl⟩
  have hinj : Function.Injective fun α : Fin p => ofFrame (ray p α ×ˢ I) (ε (Fin.castAdd 2 α))
      ![(direction p α, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))]
      (linearIndependent_inl_zero_one (direction_ne_zero p α)) := fun α β h =>
    ray_prod_injective hI (congrArg (fun s => s.2.2.1) h)
  rw [hrange, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]

/-- Property: for nonempty `I`, the oriented strata of the cylinder determine the signs: two
tuples of signs that give the same oriented strata are equal. -/
theorem orientedStrata_cylinderFrames_injective (hI : I.Nonempty) {ε' : Fin (p + 2) → ℤˣ}
    (h : orientedStrata (cylinderFrames p ε I) = orientedStrata (cylinderFrames p ε' I)) :
    ε = ε' := by
  funext i
  induction i using Fin.addCases with
  | left α =>
    have hmem : ofFrame (ray p α ×ˢ I) (ε (Fin.castAdd 2 α))
        ![(direction p α, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))]
        (linearIndependent_inl_zero_one (direction_ne_zero p α)) ∈
        orientedStrata (cylinderFrames p ε' I) :=
      h ▸ mem_orientedStrata_cylinderFrames.2 (Or.inr (Or.inl ⟨α, rfl⟩))
    rcases mem_orientedStrata_cylinderFrames.1 hmem with h' | ⟨β, h'⟩ | ⟨z, hz, h'⟩
    · exact ((by decide : (2 : ℕ) ≠ 1) (congrArg Sigma.fst h')).elim
    · obtain rfl : α = β := ray_prod_injective hI (congrArg (fun s => s.2.2.1) h')
      exact ((ofFrame_eq_ofFrame_iff _).1 h').2
    · exact ((by decide : (2 : ℕ) ≠ 3) (congrArg Sigma.fst h')).elim
  | right k =>
    fin_cases k
    · have hmem : ofFrame (({0} : Set ℂ) ×ˢ I) (ε (Fin.last p).castSucc) ![((0 : ℂ), (1 : ℝ))]
          (linearIndependent_zero_one ℂ) ∈ orientedStrata (cylinderFrames p ε' I) :=
        h ▸ mem_orientedStrata_cylinderFrames.2 (Or.inl rfl)
      rcases mem_orientedStrata_cylinderFrames.1 hmem with h' | ⟨β, h'⟩ | ⟨z, hz, h'⟩
      · exact ((ofFrame_eq_ofFrame_iff _).1 h').2
      · exact ((by decide : (1 : ℕ) ≠ 2) (congrArg Sigma.fst h')).elim
      · exact ((by decide : (1 : ℕ) ≠ 3) (congrArg Sigma.fst h')).elim
    · obtain ⟨z, hz⟩ := twoDimensionalPart_nonempty p
      have hmem : ofFrame (connectedComponentIn (twoDimensionalPart p) z ×ˢ I)
          (ε (Fin.last (p + 1))) ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)]
          Complex.linearIndependent_one_I_zero_one ∈ orientedStrata (cylinderFrames p ε' I) :=
        h ▸ mem_orientedStrata_cylinderFrames.2 (Or.inr (Or.inr ⟨z, hz, rfl⟩))
      rcases mem_orientedStrata_cylinderFrames.1 hmem with h' | ⟨β, h'⟩ | ⟨w, hw, h'⟩
      · exact ((by decide : (3 : ℕ) ≠ 1) (congrArg Sigma.fst h')).elim
      · exact ((by decide : (3 : ℕ) ≠ 2) (congrArg Sigma.fst h')).elim
      · have h2 := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h').2)).2
        exact (Module.Ray.intUnits_smul_left_inj _).1 (Prod.mk.inj h2).2

end Cylinder

section StandardNeighbourhood

variable {p : ℕ} {ε : Fin (p + 2) → ℤˣ} {N : Set (ℂ × ℝ)}
  {𝒮 : Set (Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)), Set (ℂ × ℝ) × Orientation ℝ W (Fin j))}

/-- Example: for every `p`, every tuple of signs and each of the four intervals, the cylinder
with its oriented strata is a standard neighbourhood; among them the one of the source, with
`p = 3` and the signs `(+, +, -, -, -)`. -/
theorem isStandardNeighbourhood_cylinder (p : ℕ) (ε : Fin (p + 2) → ℤˣ) :
    IsStandardNeighbourhood p ε (Metric.ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1)
        (orientedStrata (cylinderFrames p ε (Icc 0 1))) ∧
      IsStandardNeighbourhood p ε (Metric.ball (0 : ℂ) 1 ×ˢ Ico (0 : ℝ) 1)
        (orientedStrata (cylinderFrames p ε (Ico 0 1))) ∧
      IsStandardNeighbourhood p ε (Metric.ball (0 : ℂ) 1 ×ˢ Ioc (0 : ℝ) 1)
        (orientedStrata (cylinderFrames p ε (Ioc 0 1))) ∧
      IsStandardNeighbourhood p ε (Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1)
        (orientedStrata (cylinderFrames p ε (Ioo 0 1))) ∧
      IsStandardNeighbourhood 3 ![1, 1, -1, -1, -1] (Metric.ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1)
        (orientedStrata (cylinderFrames 3 ![1, 1, -1, -1, -1] (Icc 0 1))) :=
  ⟨⟨_, Or.inl rfl, rfl, rfl⟩, ⟨_, Or.inr (Or.inl rfl), rfl, rfl⟩,
    ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl, rfl⟩, ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl, rfl⟩,
    ⟨_, Or.inl rfl, rfl, rfl⟩⟩

/-- Property: the oriented strata of a standard neighbourhood `N` with `p` sheets and signs `ε`
are: the axis, the points of `N` over the centre, oriented by the upward direction `(0, 1)`
when `ε_{p+1} = +`; the `p` sheets, the points of `N` over the radial segments, the `α`-th
oriented by the direction away from the axis followed by the upward direction when `ε_α = +`;
and the points of `N` over each connected component of `Σ₂`, oriented by the frame `(1, 0)`,
`(i, 0)`, `(0, 1)` when `ε_{p+2} = +`. -/
theorem IsStandardNeighbourhood.mem_iff (h : IsStandardNeighbourhood p ε N 𝒮)
    {s : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)), Set (ℂ × ℝ) × Orientation ℝ W (Fin j)} :
    s ∈ 𝒮 ↔
      s = ofFrame {x ∈ N | x.1 = 0} (ε (Fin.last p).castSucc) ![((0 : ℂ), (1 : ℝ))]
        (linearIndependent_zero_one ℂ) ∨
      (∃ α : Fin p, s = ofFrame {x ∈ N | x.1 ∈ ray p α} (ε (Fin.castAdd 2 α))
        ![(direction p α, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))]
        (linearIndependent_inl_zero_one (direction_ne_zero p α))) ∨
      ∃ z ∈ twoDimensionalPart p,
        s = ofFrame {x ∈ N | x.1 ∈ connectedComponentIn (twoDimensionalPart p) z}
          (ε (Fin.last (p + 1))) ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)]
          Complex.linearIndependent_one_I_zero_one := by
  obtain ⟨I, -, rfl, rfl⟩ := h
  have h0 : ({0} : Set ℂ) ×ˢ I = {x ∈ Metric.ball (0 : ℂ) 1 ×ˢ I | x.1 = 0} :=
    prod_eq_sep_fst I (singleton_subset_iff.2 (Metric.mem_ball_self one_pos))
  have h1 : ∀ α : Fin p, ray p α ×ˢ I = {x ∈ Metric.ball (0 : ℂ) 1 ×ˢ I | x.1 ∈ ray p α} :=
    fun α => prod_eq_sep_fst I ((ray_subset_ball p α).trans sdiff_subset)
  have h2 : ∀ z : ℂ, connectedComponentIn (twoDimensionalPart p) z ×ˢ I =
      {x ∈ Metric.ball (0 : ℂ) 1 ×ˢ I | x.1 ∈ connectedComponentIn (twoDimensionalPart p) z} :=
    fun z => prod_eq_sep_fst I ((connectedComponentIn_subset _ _).trans sdiff_subset)
  rw [mem_orientedStrata_cylinderFrames, h0]
  simp only [h1, h2]

/-- Property: in a standard neighbourhood the strata lie in the neighbourhood and every point
lies in exactly one stratum. -/
theorem IsStandardNeighbourhood.existsUnique_mem (h : IsStandardNeighbourhood p ε N 𝒮) :
    (∀ s ∈ 𝒮, s.2.2.1 ⊆ N) ∧ ∀ x ∈ N, ∃! s, s ∈ 𝒮 ∧ x ∈ s.2.2.1 := by
  obtain ⟨I, -, rfl, rfl⟩ := h
  exact existsUnique_mem_orientedStrata_cylinderFrames

/-- Property: a standard neighbourhood has exactly one stratum of dimension 1, the axis, made
of the points over the centre, along the line spanned by `(0, 1)`; it points upwards, that is
`(0, 1)` is a positive basis, exactly when `ε_{p+1} = +`, and downwards exactly when
`ε_{p+1} = -`. -/
theorem IsStandardNeighbourhood.axis (h : IsStandardNeighbourhood p ε N 𝒮)
    {W : Submodule ℝ (ℂ × ℝ)} {S : Set (ℂ × ℝ)} {o : Orientation ℝ W (Fin 1)}
    (hs : (⟨1, W, S, o⟩ : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)),
      Set (ℂ × ℝ) × Orientation ℝ W (Fin j)) ∈ 𝒮) :
    S = {x ∈ N | x.1 = 0} ∧ W = Submodule.span ℝ {((0 : ℂ), (1 : ℝ))} ∧
      ((∃ b : Module.Basis (Fin 1) ℝ W, (∀ i, (b i : ℂ × ℝ) = ![((0 : ℂ), (1 : ℝ))] i) ∧
        b.orientation = o) ↔ ε (Fin.last p).castSucc = 1) ∧
      ((∃ b : Module.Basis (Fin 1) ℝ W, (∀ i, (b i : ℂ × ℝ) = ![((0 : ℂ), (-1 : ℝ))] i) ∧
        b.orientation = o) ↔ ε (Fin.last p).castSucc = -1) := by
  rcases h.mem_iff.1 hs with h' | ⟨α, h'⟩ | ⟨z, hz, h'⟩
  · clear hs
    rw [ofFrame] at h'
    cases h'
    refine ⟨rfl, by rw [Matrix.range_cons, Matrix.range_empty, union_empty], ?_, ?_⟩
    · exact Module.Basis.exists_orientation_eq_intUnits_smul_span_iff _ _
    · have hli := linearIndependent_zero_one ℂ
      have key := Module.Basis.exists_update_neg_orientation_eq_intUnits_smul_span_iff hli
        (ε (Fin.last p).castSucc) 0
      have hu : Function.update ![((0 : ℂ), (1 : ℝ))] 0 (-![((0 : ℂ), (1 : ℝ))] 0) =
          ![((0 : ℂ), (-1 : ℝ))] := by
        funext i
        fin_cases i
        simp
      rwa [hu] at key
  · exact ((by decide : (1 : ℕ) ≠ 2) (congrArg Sigma.fst h')).elim
  · exact ((by decide : (1 : ℕ) ≠ 3) (congrArg Sigma.fst h')).elim

/-- Property: the strata of dimension 2 of a standard neighbourhood are the sheets, made of the
points over a radial segment, along the plane spanned by the direction of the segment and
`(0, 1)`; the `α`-th sheet is oriented by the direction away from the axis followed by the
upward direction exactly when `ε_α = +`, and by the direction towards the axis followed by the
upward direction exactly when `ε_α = -`. -/
theorem IsStandardNeighbourhood.sheet (h : IsStandardNeighbourhood p ε N 𝒮)
    {W : Submodule ℝ (ℂ × ℝ)} {S : Set (ℂ × ℝ)} {o : Orientation ℝ W (Fin 2)}
    (hs : (⟨2, W, S, o⟩ : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)),
      Set (ℂ × ℝ) × Orientation ℝ W (Fin j)) ∈ 𝒮) :
    ∃ α : Fin p, S = {x ∈ N | x.1 ∈ ray p α} ∧
      W = Submodule.span ℝ {(direction p α, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))} ∧
      ((∃ b : Module.Basis (Fin 2) ℝ W,
        (∀ i, (b i : ℂ × ℝ) = ![(direction p α, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))] i) ∧
          b.orientation = o) ↔ ε (Fin.castAdd 2 α) = 1) ∧
      ((∃ b : Module.Basis (Fin 2) ℝ W,
        (∀ i, (b i : ℂ × ℝ) = ![(-direction p α, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))] i) ∧
          b.orientation = o) ↔ ε (Fin.castAdd 2 α) = -1) := by
  rcases h.mem_iff.1 hs with h' | ⟨α, h'⟩ | ⟨z, hz, h'⟩
  · exact ((by decide : (2 : ℕ) ≠ 1) (congrArg Sigma.fst h')).elim
  · clear hs
    rw [ofFrame] at h'
    cases h'
    refine ⟨α, rfl, ?_, ?_, ?_⟩
    · rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
    · exact Module.Basis.exists_orientation_eq_intUnits_smul_span_iff _ _
    · have hli := linearIndependent_inl_zero_one (direction_ne_zero p α)
      have key := Module.Basis.exists_update_neg_orientation_eq_intUnits_smul_span_iff hli
        (ε (Fin.castAdd 2 α)) 0
      have hu : Function.update ![(direction p α, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))] 0
          (-![(direction p α, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))] 0) =
          ![(-direction p α, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))] := by
        funext i
        fin_cases i <;> simp
      rwa [hu] at key
  · exact ((by decide : (2 : ℕ) ≠ 3) (congrArg Sigma.fst h')).elim

/-- Property: the strata of dimension 3 of a standard neighbourhood are made of the points over
a connected component of `Σ₂`; their directions are all of `ℂ × ℝ`; each has the orientation of
`ℝ³`, for which `(1, 0)`, `(i, 0)`, `(0, 1)` is a positive basis, exactly when `ε_{p+2} = +`,
and the opposite one exactly when `ε_{p+2} = -`. -/
theorem IsStandardNeighbourhood.solid (h : IsStandardNeighbourhood p ε N 𝒮)
    {W : Submodule ℝ (ℂ × ℝ)} {S : Set (ℂ × ℝ)} {o : Orientation ℝ W (Fin 3)}
    (hs : (⟨3, W, S, o⟩ : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)),
      Set (ℂ × ℝ) × Orientation ℝ W (Fin j)) ∈ 𝒮) :
    (∃ z ∈ twoDimensionalPart p,
      S = {x ∈ N | x.1 ∈ connectedComponentIn (twoDimensionalPart p) z}) ∧ W = ⊤ ∧
      ((∃ b : Module.Basis (Fin 3) ℝ W,
        (∀ i, (b i : ℂ × ℝ) = ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] i) ∧
          b.orientation = o) ↔ ε (Fin.last (p + 1)) = 1) ∧
      ((∃ b : Module.Basis (Fin 3) ℝ W,
        (∀ i, (b i : ℂ × ℝ) = ![((-1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] i) ∧
          b.orientation = o) ↔ ε (Fin.last (p + 1)) = -1) := by
  rcases h.mem_iff.1 hs with h' | ⟨α, h'⟩ | ⟨z, hz, h'⟩
  · exact ((by decide : (3 : ℕ) ≠ 1) (congrArg Sigma.fst h')).elim
  · exact ((by decide : (3 : ℕ) ≠ 2) (congrArg Sigma.fst h')).elim
  · clear hs
    rw [ofFrame] at h'
    cases h'
    refine ⟨⟨z, hz, rfl⟩, ?_, ?_, ?_⟩
    · have e2 : (![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] : Fin 3 → ℂ × ℝ) =
          Fin.snoc (fun i => ((![1, Complex.I] : Fin 2 → ℂ) i, (0 : ℝ))) ((0 : ℂ), (1 : ℝ)) := by
        funext i
        fin_cases i <;> rfl
      rw [e2, Submodule.span_range_finSnoc_inl, ← Complex.coe_basisOneI,
        Complex.basisOneI.span_eq, Submodule.prod_top]
    · exact Module.Basis.exists_orientation_eq_intUnits_smul_span_iff _ _
    · have hli := Complex.linearIndependent_one_I_zero_one
      have key := Module.Basis.exists_update_neg_orientation_eq_intUnits_smul_span_iff hli
        (ε (Fin.last (p + 1))) 0
      have hu : Function.update ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] 0
          (-![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] 0) =
          ![((-1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] := by
        funext i
        fin_cases i <;> simp
      rwa [hu] at key

/-- Property: the strata of a standard neighbourhood have dimension 1, 2 or 3, and the
directions along a stratum of dimension `j` form a subspace of dimension `j`. -/
theorem IsStandardNeighbourhood.dimension (h : IsStandardNeighbourhood p ε N 𝒮)
    {s : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)), Set (ℂ × ℝ) × Orientation ℝ W (Fin j)}
    (hs : s ∈ 𝒮) : (s.1 = 1 ∨ s.1 = 2 ∨ s.1 = 3) ∧ Module.finrank ℝ s.2.1 = s.1 := by
  rcases h.mem_iff.1 hs with rfl | ⟨α, rfl⟩ | ⟨z, hz, rfl⟩
  · exact ⟨Or.inl rfl, (ofFrame_fst _ _ _ _).2.2.2⟩
  · exact ⟨Or.inr (Or.inl rfl), (ofFrame_fst _ _ _ _).2.2.2⟩
  · exact ⟨Or.inr (Or.inr rfl), (ofFrame_fst _ _ _ _).2.2.2⟩

/-- Property: the strata of a standard neighbourhood are not empty. -/
theorem IsStandardNeighbourhood.nonempty_of_mem (h : IsStandardNeighbourhood p ε N 𝒮)
    {s : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)), Set (ℂ × ℝ) × Orientation ℝ W (Fin j)}
    (hs : s ∈ 𝒮) : s.2.2.1.Nonempty := by
  obtain ⟨I, hI, rfl, rfl⟩ := h
  have ht : (1 / 2 : ℝ) ∈ I := by
    rcases hI with rfl | rfl | rfl | rfl <;> constructor <;> norm_num
  rcases mem_orientedStrata_cylinderFrames.1 hs with rfl | ⟨α, rfl⟩ | ⟨z, hz, rfl⟩
  · exact ⟨(0, 1 / 2), rfl, ht⟩
  · exact ⟨(((1 / 2 : ℝ) : ℂ) * direction p α, 1 / 2), ⟨1 / 2, by norm_num, by norm_num, rfl⟩, ht⟩
  · exact ⟨(z, 1 / 2), mem_connectedComponentIn hz, ht⟩

/-- Property: a standard neighbourhood with `p` sheets has exactly `p` strata of dimension 2. -/
theorem IsStandardNeighbourhood.ncard_sheets (h : IsStandardNeighbourhood p ε N 𝒮) :
    {s ∈ 𝒮 | s.1 = 2}.ncard = p := by
  obtain ⟨I, hI, rfl, rfl⟩ := h
  refine ncard_sheets_cylinderFrames ⟨1 / 2, ?_⟩
  rcases hI with rfl | rfl | rfl | rfl <;> constructor <;> norm_num

/-- Property: a standard neighbourhood determines its number of sheets and its signs: if the
same set with the same oriented strata is a standard neighbourhood with `p` sheets and with
`p'` sheets then `p = p'`, and if it is one for the signs `ε` and for the signs `ε'` then
`ε = ε'`. -/
theorem IsStandardNeighbourhood.unique (h : IsStandardNeighbourhood p ε N 𝒮) :
    (∀ {p' : ℕ} {ε' : Fin (p' + 2) → ℤˣ}, IsStandardNeighbourhood p' ε' N 𝒮 → p = p') ∧
      ∀ {ε' : Fin (p + 2) → ℤˣ}, IsStandardNeighbourhood p ε' N 𝒮 → ε = ε' := by
  refine ⟨fun h' => by rw [← h.ncard_sheets, h'.ncard_sheets], fun {ε'} h' => ?_⟩
  obtain ⟨I, hI, rfl, rfl⟩ := h
  obtain ⟨I', -, hN, hS⟩ := h'
  have ht : (1 / 2 : ℝ) ∈ I := by
    rcases hI with rfl | rfl | rfl | rfl <;> constructor <;> norm_num
  have hII : I = I' := by
    ext t
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    constructor
    · intro ht
      have : ((0 : ℂ), t) ∈ Metric.ball (0 : ℂ) 1 ×ˢ I' := hN ▸ ⟨h0, ht⟩
      exact this.2
    · intro ht
      have : ((0 : ℂ), t) ∈ Metric.ball (0 : ℂ) 1 ×ˢ I := hN ▸ ⟨h0, ht⟩
      exact this.2
  subst hII
  exact orientedStrata_cylinderFrames_injective ⟨1 / 2, ht⟩ hS

/-- Example: for `p = 0` the only stratum of dimension 3 of a standard neighbourhood is made of
its points off the axis. -/
theorem IsStandardNeighbourhood.solid_zero {ε : Fin 2 → ℤˣ} (h : IsStandardNeighbourhood 0 ε N 𝒮)
    {W : Submodule ℝ (ℂ × ℝ)} {S : Set (ℂ × ℝ)} {o : Orientation ℝ W (Fin 3)}
    (hs : (⟨3, W, S, o⟩ : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)),
      Set (ℂ × ℝ) × Orientation ℝ W (Fin j)) ∈ 𝒮) :
    S = {x ∈ N | x.1 ≠ 0} := by
  obtain ⟨z, hz, rfl⟩ := (h.solid hs).1
  obtain ⟨I, -, rfl, rfl⟩ := h
  rw [twoDimensionalPart_zero] at hz ⊢
  rw [Complex.isPreconnected_ball_diff_zero.connectedComponentIn hz]
  ext x
  exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hx.1.1, hx.2⟩⟩

/-- Example: for `p = 2` the two sheets of a standard neighbourhood are made of its points over
the positive and over the negative real axis, and its strata of dimension 3 are its two halves,
over the open half discs above and below the real axis. -/
theorem IsStandardNeighbourhood.strata_two {ε : Fin 4 → ℤˣ}
    (h : IsStandardNeighbourhood 2 ε N 𝒮) :
    (∃ s ∈ 𝒮, s.1 = 2 ∧ s.2.2.1 = {x ∈ N | x.1.im = 0 ∧ 0 < x.1.re}) ∧
    (∃ s ∈ 𝒮, s.1 = 2 ∧ s.2.2.1 = {x ∈ N | x.1.im = 0 ∧ x.1.re < 0}) ∧
    (∃ s ∈ 𝒮, s.1 = 3 ∧ s.2.2.1 = {x ∈ N | 0 < x.1.im}) ∧
    (∃ s ∈ 𝒮, s.1 = 3 ∧ s.2.2.1 = {x ∈ N | x.1.im < 0}) ∧
    ∀ {W : Submodule ℝ (ℂ × ℝ)} {S : Set (ℂ × ℝ)} {o : Orientation ℝ W (Fin 3)},
      (⟨3, W, S, o⟩ : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)),
        Set (ℂ × ℝ) × Orientation ℝ W (Fin j)) ∈ 𝒮 →
      S = {x ∈ N | 0 < x.1.im} ∨ S = {x ∈ N | x.1.im < 0} := by
  have hball : ∀ {I : Set ℝ} {x : ℂ × ℝ}, x ∈ Metric.ball (0 : ℂ) 1 ×ˢ I → ‖x.1‖ < 1 :=
    fun hx => by simpa using hx.1
  have hr0 : ray 2 0 = {z : ℂ | z.im = 0 ∧ 0 < z.re ∧ z.re < 1} := by
    ext z
    rw [ray, show direction 2 0 = 1 from direction_zero Nat.two_pos]
    constructor
    · rintro ⟨r, hr0, hr1, rfl⟩
      simpa using ⟨hr0, hr1⟩
    · rintro ⟨him, hre0, hre1⟩
      exact ⟨z.re, hre0, hre1, by rw [mul_one]; exact Complex.ext rfl (by simpa using him)⟩
  have hnorm : ∀ z : ℂ, z.im = 0 → ‖z‖ = |z.re| := fun z him => by
    rw [← Complex.re_add_im z, him]
    simp
  have hup : (Complex.I / 2) ∈ twoDimensionalPart 2 := by
    rw [twoDimensionalPart_two]
    exact ⟨by simp; norm_num, by simp⟩
  have hdown : (-(Complex.I / 2)) ∈ twoDimensionalPart 2 := by
    rw [twoDimensionalPart_two]
    exact ⟨by simp; norm_num, by simp⟩
  have hcu : connectedComponentIn (twoDimensionalPart 2) (Complex.I / 2) =
      {w : ℂ | ‖w‖ < 1 ∧ 0 < w.im} := by
    have h2 := hup
    rw [twoDimensionalPart_two] at h2 ⊢
    exact Complex.connectedComponentIn_ball_im_ne_zero_of_pos h2.1 (by simp)
  have hcd : connectedComponentIn (twoDimensionalPart 2) (-(Complex.I / 2)) =
      {w : ℂ | ‖w‖ < 1 ∧ w.im < 0} := by
    have h2 := hdown
    rw [twoDimensionalPart_two] at h2 ⊢
    exact Complex.connectedComponentIn_ball_im_ne_zero_of_neg h2.1 (by simp)
  refine ⟨⟨_, h.mem_iff.2 (Or.inr (Or.inl ⟨0, rfl⟩)), rfl, ?_⟩,
    ⟨_, h.mem_iff.2 (Or.inr (Or.inl ⟨1, rfl⟩)), rfl, ?_⟩,
    ⟨_, h.mem_iff.2 (Or.inr (Or.inr ⟨_, hup, rfl⟩)), rfl, ?_⟩,
    ⟨_, h.mem_iff.2 (Or.inr (Or.inr ⟨_, hdown, rfl⟩)), rfl, ?_⟩, fun {W S o} hs => ?_⟩
  · obtain ⟨I, -, rfl, rfl⟩ := h
    ext x
    change x ∈ Metric.ball (0 : ℂ) 1 ×ˢ I ∧ x.1 ∈ ray 2 0 ↔ _
    rw [hr0]
    refine ⟨fun hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩, fun hx => ⟨hx.1, hx.2.1, hx.2.2, ?_⟩⟩
    have := hball hx.1
    rw [hnorm _ hx.2.1, abs_of_pos hx.2.2] at this
    exact this
  · obtain ⟨I, -, rfl, rfl⟩ := h
    ext x
    change x ∈ Metric.ball (0 : ℂ) 1 ×ˢ I ∧ x.1 ∈ ray 2 1 ↔ _
    rw [ray_two_one]
    refine ⟨fun hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩, fun hx => ⟨hx.1, hx.2.1, ?_, hx.2.2⟩⟩
    have := hball hx.1
    rw [hnorm _ hx.2.1, abs_of_neg hx.2.2] at this
    linarith
  · obtain ⟨I, -, rfl, rfl⟩ := h
    ext x
    change x ∈ Metric.ball (0 : ℂ) 1 ×ˢ I ∧
      x.1 ∈ connectedComponentIn (twoDimensionalPart 2) (Complex.I / 2) ↔ _
    rw [hcu]
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hball hx.1, hx.2⟩⟩
  · obtain ⟨I, -, rfl, rfl⟩ := h
    ext x
    change x ∈ Metric.ball (0 : ℂ) 1 ×ˢ I ∧
      x.1 ∈ connectedComponentIn (twoDimensionalPart 2) (-(Complex.I / 2)) ↔ _
    rw [hcd]
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hball hx.1, hx.2⟩⟩
  · obtain ⟨z, hz, rfl⟩ := (h.solid hs).1
    obtain ⟨I, -, rfl, rfl⟩ := h
    rw [twoDimensionalPart_two] at hz
    rcases lt_or_gt_of_ne hz.2 with him | him
    · right
      ext x
      change x ∈ Metric.ball (0 : ℂ) 1 ×ˢ I ∧
        x.1 ∈ connectedComponentIn (twoDimensionalPart 2) z ↔ _
      rw [twoDimensionalPart_two, Complex.connectedComponentIn_ball_im_ne_zero_of_neg hz.1 him]
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hball hx.1, hx.2⟩⟩
    · left
      ext x
      change x ∈ Metric.ball (0 : ℂ) 1 ×ˢ I ∧
        x.1 ∈ connectedComponentIn (twoDimensionalPart 2) z ↔ _
      rw [twoDimensionalPart_two, Complex.connectedComponentIn_ball_im_ne_zero_of_pos hz.1 him]
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hball hx.1, hx.2⟩⟩

/-- Example: in the standard neighbourhood of the source, with `p = 3` and the signs
`(+, +, -, -, -)`, the axis points downwards, the strata of dimension 3 have the orientation
opposite to that of `ℝ³`, and there are three sheets. -/
theorem IsStandardNeighbourhood.example_three
    (h : IsStandardNeighbourhood 3 ![1, 1, -1, -1, -1] N 𝒮) :
    (∀ {W : Submodule ℝ (ℂ × ℝ)} {S : Set (ℂ × ℝ)} {o : Orientation ℝ W (Fin 1)},
      (⟨1, W, S, o⟩ : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)),
        Set (ℂ × ℝ) × Orientation ℝ W (Fin j)) ∈ 𝒮 →
      ∃ b : Module.Basis (Fin 1) ℝ W, (∀ i, (b i : ℂ × ℝ) = ![((0 : ℂ), (-1 : ℝ))] i) ∧
        b.orientation = o) ∧
    (∀ {W : Submodule ℝ (ℂ × ℝ)} {S : Set (ℂ × ℝ)} {o : Orientation ℝ W (Fin 3)},
      (⟨3, W, S, o⟩ : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)),
        Set (ℂ × ℝ) × Orientation ℝ W (Fin j)) ∈ 𝒮 →
      ∃ b : Module.Basis (Fin 3) ℝ W,
        (∀ i, (b i : ℂ × ℝ) = ![((-1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] i) ∧
          b.orientation = o) ∧
    {s ∈ 𝒮 | s.1 = 2}.ncard = 3 :=
  ⟨fun hs => (h.axis hs).2.2.2.2 rfl, fun hs => (h.solid hs).2.2.2.2 rfl, h.ncard_sheets⟩

/-- Example: for `p = 4` the sheet through the point `(i/2, 1/2)` is the second one, counted
anticlockwise from the positive real axis: it is oriented by `(i, 0)` followed by `(0, 1)`
exactly when `ε_2 = +`. -/
theorem IsStandardNeighbourhood.sheet_four {ε : Fin 6 → ℤˣ}
    (h : IsStandardNeighbourhood 4 ε N 𝒮)
    {W : Submodule ℝ (ℂ × ℝ)} {S : Set (ℂ × ℝ)} {o : Orientation ℝ W (Fin 2)}
    (hs : (⟨2, W, S, o⟩ : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)),
      Set (ℂ × ℝ) × Orientation ℝ W (Fin j)) ∈ 𝒮)
    (hS : ((Complex.I / 2, (1 / 2 : ℝ)) : ℂ × ℝ) ∈ S) :
    (∃ b : Module.Basis (Fin 2) ℝ W,
      (∀ i, (b i : ℂ × ℝ) = ![(Complex.I, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))] i) ∧
        b.orientation = o) ↔ ε 1 = 1 := by
  obtain ⟨α, rfl, -, h1, -⟩ := h.sheet hs
  obtain rfl : α = 1 := by
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_ray hne) hS.2 half_I_mem_ray_four_one
  rw [direction_four_one] at h1
  exact h1

/-- Property: a standard neighbourhood lies between the products of the open unit disc with
the open and with the closed unit interval. -/
theorem IsStandardNeighbourhood.subset (h : IsStandardNeighbourhood p ε N 𝒮) :
    Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ N ∧ N ⊆ Metric.ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨I, hI, rfl, rfl⟩ := h
  rcases hI with rfl | rfl | rfl | rfl
  · exact ⟨prod_mono Subset.rfl Ioo_subset_Icc_self, Subset.rfl⟩
  · exact ⟨prod_mono Subset.rfl Ioo_subset_Ico_self, prod_mono Subset.rfl Ico_subset_Icc_self⟩
  · exact ⟨prod_mono Subset.rfl Ioo_subset_Ioc_self, prod_mono Subset.rfl Ioc_subset_Icc_self⟩
  · exact ⟨Subset.rfl, prod_mono Subset.rfl Ioo_subset_Icc_self⟩

/-- Example: for given `p` and signs there are standard neighbourhoods of four kinds: with both
end points `(0, 0)` and `(0, 1)` of the axis, with the lower one only, with the upper one only,
and with neither. -/
theorem exists_isStandardNeighbourhood_ends (p : ℕ) (ε : Fin (p + 2) → ℤˣ) :
    (∃ N 𝒮, IsStandardNeighbourhood p ε N 𝒮 ∧ ((0 : ℂ), (0 : ℝ)) ∈ N ∧ ((0 : ℂ), (1 : ℝ)) ∈ N) ∧
    (∃ N 𝒮, IsStandardNeighbourhood p ε N 𝒮 ∧ ((0 : ℂ), (0 : ℝ)) ∈ N ∧ ((0 : ℂ), (1 : ℝ)) ∉ N) ∧
    (∃ N 𝒮, IsStandardNeighbourhood p ε N 𝒮 ∧ ((0 : ℂ), (0 : ℝ)) ∉ N ∧ ((0 : ℂ), (1 : ℝ)) ∈ N) ∧
    ∃ N 𝒮, IsStandardNeighbourhood p ε N 𝒮 ∧ ((0 : ℂ), (0 : ℝ)) ∉ N ∧ ((0 : ℂ), (1 : ℝ)) ∉ N := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  refine ⟨⟨_, _, (isStandardNeighbourhood_cylinder p ε).1, ⟨h0, by simp⟩, ⟨h0, by simp⟩⟩,
    ⟨_, _, (isStandardNeighbourhood_cylinder p ε).2.1, ⟨h0, by simp⟩, fun h => ?_⟩,
    ⟨_, _, (isStandardNeighbourhood_cylinder p ε).2.2.1, fun h => ?_, ⟨h0, by simp⟩⟩,
    ⟨_, _, (isStandardNeighbourhood_cylinder p ε).2.2.2.1, fun h => ?_, fun h => ?_⟩⟩
  · exact lt_irrefl _ h.2.2
  · exact lt_irrefl _ h.2.1
  · exact lt_irrefl _ h.2.1
  · exact lt_irrefl _ h.2.2

/-- Non-example: the product of the open unit disc with `[0, 2]` is not a standard
neighbourhood, whatever the number of sheets, the signs and the strata. -/
theorem not_isStandardNeighbourhood_Icc_zero_two :
    ¬ IsStandardNeighbourhood p ε (Metric.ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 2) 𝒮 := fun h => by
  have h2 : ((0 : ℂ), (2 : ℝ)) ∈ Metric.ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 2 :=
    ⟨Metric.mem_ball_self one_pos, by norm_num, le_rfl⟩
  have := (h.subset.2 h2).2.2
  norm_num at this

/-- Non-example: the product of the closed unit disc with `[0, 1]` is not a standard
neighbourhood, whatever the number of sheets, the signs and the strata. -/
theorem not_isStandardNeighbourhood_closedBall :
    ¬ IsStandardNeighbourhood p ε (Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) 𝒮 := fun h => by
  have h1 : ((1 : ℂ), (0 : ℝ)) ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨by simp, le_rfl, zero_le_one⟩
  have := (h.subset.2 h1).1
  simp at this

/-- Non-example: a standard neighbourhood with one of its strata left out is not a standard
neighbourhood, for any number of sheets and any signs; in particular no set with no strata is
one. -/
theorem IsStandardNeighbourhood.not_diff_singleton (h : IsStandardNeighbourhood p ε N 𝒮)
    {s : Σ (j : ℕ) (W : Submodule ℝ (ℂ × ℝ)), Set (ℂ × ℝ) × Orientation ℝ W (Fin j)}
    (hs : s ∈ 𝒮) {p' : ℕ} {ε' : Fin (p' + 2) → ℤˣ} :
    ¬ IsStandardNeighbourhood p' ε' N (𝒮 \ {s}) ∧ ¬ IsStandardNeighbourhood p' ε' N ∅ := by
  obtain ⟨x, hx⟩ := h.nonempty_of_mem hs
  have hxN := h.existsUnique_mem.1 s hs hx
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · obtain ⟨s', ⟨hs', hxs'⟩, -⟩ := h'.existsUnique_mem.2 x hxN
    exact hs'.2 ((h.existsUnique_mem.2 x hxN).unique ⟨hs'.1, hxs'⟩ ⟨hs, hx⟩)
  · obtain ⟨s', ⟨hs', -⟩, -⟩ := h'.existsUnique_mem.2 x hxN
    exact hs'

/-- Non-example: a standard neighbourhood with the signs `ε` is not one with other signs: the
cylinder over `[0, 1]` with all signs `+` is not a standard neighbourhood with the sign of the
axis changed to `-`. -/
theorem not_isStandardNeighbourhood_update (p : ℕ) :
    ¬ IsStandardNeighbourhood p (Function.update (fun _ => 1) (Fin.last p).castSucc (-1))
      (Metric.ball (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1)
      (orientedStrata (cylinderFrames p (fun _ => 1) (Icc 0 1))) := fun h => by
  have h1 := congrFun ((isStandardNeighbourhood_cylinder p fun _ => 1).1.unique.2 h)
    (Fin.last p).castSucc
  rw [Function.update_self] at h1
  exact absurd h1 (by decide)

end StandardNeighbourhood

end StarLikeDisc
