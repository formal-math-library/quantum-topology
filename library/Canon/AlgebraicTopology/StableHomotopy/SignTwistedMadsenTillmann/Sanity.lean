import Canon.AlgebraicTopology.StableHomotopy.SignTwistedMadsenTillmann
import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmannOrthogonal.Sanity
import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann.Sanity

/-!
# Tests for the Thom spectrum `MTĤ_m^{(σ-1)}`

The `(q + 1)`-st space of `MTĤ_m^{(σ-1)} = Thom(BĤ_m; -ρ̂_m + σ - 1)` is the Thom space of the
bundle `Q_q ⊕ σ` over the space `X_q` of pairs of a point of `BĤ_m` and an orthonormal frame of
`m` vectors of `ℝ^q`. The tests describe

* the disc bundle: its points `(e, A, v, t)` have an orthonormal frame `A`, a vector `v`
  orthogonal to the frame and `|v|² + t² ≤ 1`;
* the points of the spaces: the `0`-th space is a point; the points of the `(q + 1)`-st space
  are the base point and the classes `[e, A, v, t]`; the classes with `|v|² + t² = 1` are the
  base point, and otherwise `[e, A, v, t] = [e', A', v', t']` exactly when
  `(e', A', v', t') = (γ • e, A ρ(γ)⁻¹, v, ε(γ) t)` for an element `γ` of `Ĥ_m`; for `m ≥ 1`
  every point with a representative `(e, A, v, t)` also has one with the opposite coordinate
  `-t`, and points `(e, A, v, t)` and `(e, A', v', -t)` over the same point `e` with `t ≠ 0` do
  not both represent a point other than the base point;
* the structure maps: constant on the `0`-th space, and
  `(t, [e, A, v, t']) ↦ [e, (A; 0), (√(1 - s²) v, s), √(1 - s²) t']` with `s = 2 t - 1` on the
  `(q + 1)`-st space;
* the levels: the `(q + 1)`-st space is a point exactly when `q < m`, and in the `(m + 1)`-st
  space the vectors `v` vanish, so that it is the Thom space of the line bundle `σ`;
* the topology: it is the quotient topology of the disc bundle, the base point is closed, and
  from the level `m + 1` on it is not isolated;
* the tower of orthogonal groups in dimension zero, where `Ĥ₀ = {±1}` and `BĤ₀` is a model of
  the infinite real projective space: the first space is the Thom space of the line bundle `σ`
  over it.
-/

namespace SymmetryType.Stabilization.signTwistedMadsenTillmann.Sanity

open Matrix StiefelThom
open scoped unitInterval

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization) (k q : ℕ)

/-! ### The disc bundle -/

/-- The frame `A` of a point `(p, A, v, t)` of the disc bundle is orthonormal. -/
theorem transpose_frame_mul_frame {P : Type} {q m : ℕ} (y : SignDisc P q m) :
    y.frameᵀ * y.frame = 1 :=
  y.1.1.2.1

/-- The vector `v` of a point `(p, A, v, t)` of the disc bundle is orthogonal to the vectors of
the frame: it lies in the fibre of the complement bundle `Q_q`. -/
theorem transpose_frame_mulVec_vector {P : Type} {q m : ℕ} (y : SignDisc P q m) :
    y.frameᵀ *ᵥ y.vector = 0 :=
  y.1.1.2.2.1 rfl

/-- The vector `(v, t)` of a point `(p, A, v, t)` of the disc bundle has length at most one. -/
theorem sqNorm_le_one {P : Type} {q m : ℕ} (y : SignDisc P q m) :
    y.vector ⬝ᵥ y.vector + y.lineCoord ^ 2 ≤ 1 :=
  y.2

/-! ### The points -/

/-- The `0`-th space is a point: the trivial line is subtracted by the shift of degrees. -/
theorem subsingleton_space_zero : Subsingleton ((T.signTwistedMadsenTillmann k).space 0) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Every point of the `(q + 1)`-st space is the base point or the class `[e, A, v, t]` of a
point of the disc bundle of `Q_q ⊕ σ`. -/
theorem eq_base_or_eq_mk (z : (T.signTwistedMadsenTillmann k).space (q + 1)) :
    z = (T.signTwistedMadsenTillmann k).base (q + 1) ∨
      ∃ y, z = SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) y := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with y | u
    · exact Or.inr ⟨y, rfl⟩
    · exact Or.inl rfl

/-- The class `[e, A, v, t]` is the base point exactly when `|v|² + t² = 1`: the unit sphere
bundle of `Q_q ⊕ σ` is collapsed. -/
theorem mk_eq_base_iff (y : SignDisc (MilnorJoin (T.extendedGroup k)) q (n + k)) :
    SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) y =
        (T.signTwistedMadsenTillmann k).base (q + 1) ↔
      y.vector ⬝ᵥ y.vector + y.lineCoord ^ 2 = 1 := by
  constructor
  · intro h
    rcases Quotient.exact h with e | ⟨γ, e⟩
    · exact e.1
    · exact absurd e (by simp)
  · exact SignSpace.mk_eq_base

/-- Two classes `[e, A, v, t]` and `[e', A', v', t']` are equal exactly when both are the base
point or `(e', A', v', t') = (γ • e, A ρ(γ)⁻¹, v, ε(γ) t)` for an element `γ` of `Ĥ_m` with
`ρ̂_m(γ) = (ε(γ), ρ(γ))`: the extended group acts on the universal bundle, on the frames through
its rotations and on the line through its sign. -/
theorem mk_eq_mk_iff (x y : SignDisc (MilnorJoin (T.extendedGroup k)) q (n + k)) :
    SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) x =
        SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) y ↔
      (SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) x =
            (T.signTwistedMadsenTillmann k).base (q + 1) ∧
          SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) y =
            (T.signTwistedMadsenTillmann k).base (q + 1)) ∨
        ∃ γ : T.extendedGroup k, y.point = γ • x.point ∧
          y.frame = x.frame *
            ((T.extendedHom k γ⁻¹).2 : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) ∧
          y.vector = x.vector ∧
          y.lineCoord = (((T.extendedHom k γ).1 : ℤ) : ℝ) * x.lineCoord := by
  constructor
  · intro h
    rcases Quotient.exact h with e | ⟨γ, e⟩
    · exact Or.inl ⟨SignSpace.mk_eq_base e.1, SignSpace.mk_eq_base e.2⟩
    · have e' : SignDisc.smul (sign (T.extendedRep k)) (rotation (T.extendedRep k)) γ x = y :=
        Sum.inl.inj e
      subst e'
      exact Or.inr ⟨γ, rfl, rfl, rfl, rfl⟩
  · rintro (e | ⟨γ, h1, h2, h3, h4⟩)
    · exact e.1.trans e.2.symm
    · have e' : SignDisc.smul (sign (T.extendedRep k)) (rotation (T.extendedRep k)) γ x = y :=
        Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h1.symm (Prod.ext h2.symm h3.symm)))
          h4.symm)
      exact Quotient.sound (Or.inr ⟨γ, congrArg Sum.inl e'⟩)

/-- For `m ≥ 1` the line `σ` is twisted: the group `Ĥ_m` has elements of sign `-1`, so that
every point with a representative `(e, A, v, t)` also has a representative with the same vector
`v` and the opposite coordinate `-t` of the line. -/
theorem exists_eq_mk_neg (hm : 0 < n + k) (z : (T.signTwistedMadsenTillmann k).space (q + 1))
    (x : SignDisc (MilnorJoin (T.extendedGroup k)) q (n + k))
    (hx : z = SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) x) :
    ∃ y : SignDisc (MilnorJoin (T.extendedGroup k)) q (n + k),
      y.vector = x.vector ∧ y.lineCoord = -x.lineCoord ∧
        z = SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) y := by
  obtain ⟨γ, hγ⟩ := SymmetryType.StabilizationSanity.exists_extendedHom_fst_eq_neg_one T k hm
  refine ⟨SignDisc.smul (sign (T.extendedRep k)) (rotation (T.extendedRep k)) γ x, rfl, ?_,
    hx.trans (Quotient.sound (Or.inr ⟨γ, rfl⟩))⟩
  change (((T.extendedHom k γ).1 : ℤ) : ℝ) * x.lineCoord = -x.lineCoord
  rw [hγ]
  simp

/-- Two points `(e, A, v, t)` and `(e, A', v', -t)` over the same point `e` of the universal
bundle, with `t ≠ 0`, do not both represent a point other than the base point: the group `Ĥ_m`
acts freely on the universal bundle, so that the line `σ` is not folded over any point of
`BĤ_m`. -/
theorem ne_mk_of_neg (z : (T.signTwistedMadsenTillmann k).space (q + 1))
    (hz : z ≠ (T.signTwistedMadsenTillmann k).base (q + 1))
    (x y : SignDisc (MilnorJoin (T.extendedGroup k)) q (n + k))
    (hx : z = SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) x)
    (he : y.point = x.point) (ht : y.lineCoord = -x.lineCoord) (h0 : x.lineCoord ≠ 0) :
    z ≠ SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) y := by
  intro h
  rcases (mk_eq_mk_iff T k q x y).1 (hx.symm.trans h) with e | ⟨γ, h1, -, -, h4⟩
  · exact hz (hx.trans e.1)
  · have hγ : γ = 1 := MilnorJoin.eq_one_of_smul_eq (h1.symm.trans he)
    rw [hγ, map_one, ht] at h4
    have h5 : -x.lineCoord = x.lineCoord := by simpa using h4
    exact h0 (by linarith)

/-! ### The structure maps -/

/-- The structure map out of the `0`-th space, a point, is constant. -/
theorem structMap_zero_eq (p : I × (T.signTwistedMadsenTillmann k).space 0) :
    (T.signTwistedMadsenTillmann k).structMap 0 p = (T.signTwistedMadsenTillmann k).base 1 :=
  rfl

/-- The structure map from the `(q + 1)`-st space is
`(t, [e, A, v, t']) ↦ [e, (A; 0), (√(1 - s²) v, s), √(1 - s²) t']` with `s = 2 t - 1`: the new
coordinate of `ℝ^{q+1}` is the suspension coordinate. -/
theorem structMap_succ_mk (t : I) (y : SignDisc (MilnorJoin (T.extendedGroup k)) q (n + k)) :
    ∃ y' : SignDisc (MilnorJoin (T.extendedGroup k)) (q + 1) (n + k),
      y'.point = y.point ∧ y'.frame = snocRow y.frame ∧
      y'.vector =
        snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * y.vector i) (2 * (t : ℝ) - 1) ∧
      y'.lineCoord = √(1 - (2 * (t : ℝ) - 1) ^ 2) * y.lineCoord ∧
      (T.signTwistedMadsenTillmann k).structMap (q + 1)
          (t, SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) y) =
        SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) y' :=
  ⟨SignDisc.raise t y, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The levels -/

/-- The point `(e, A, 0, t)` of the disc bundle of `Q_q ⊕ σ`: the point of the line `σ` with
coordinate `t` over the pair of a point `e` of the universal bundle and a frame `A`. -/
def linePoint {P : Type} {q m : ℕ} (e : P) (A : Matrix (Fin q ⊕ Fin 0) (Fin m) ℝ)
    (hA : Aᵀ * A = 1) (t : Set.Icc (-1 : ℝ) 1) : SignDisc P q m :=
  ⟨(⟨(e, A, 0), hA, fun _ => Matrix.mulVec_zero _, by simp⟩, t), by
    have h1 := t.2.1
    have h2 := t.2.2
    change (0 : Fin q ⊕ Fin 0 → ℝ) ⬝ᵥ 0 + (t : ℝ) ^ 2 ≤ 1
    rw [dotProduct_zero, zero_add]
    nlinarith⟩

/-- The `(q + 1)`-st space is a point exactly when `q < m`: the bundle `-V + σ - 1` has rank
`-m`, and `ℝ^q` contains a frame of `m` vectors exactly when `m ≤ q`. -/
theorem subsingleton_space_succ_iff :
    Subsingleton ((T.signTwistedMadsenTillmann k).space (q + 1)) ↔ q < n + k := by
  constructor
  · intro h
    by_contra hq
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hq)
    have h0 := (mk_eq_base_iff T k (n + k + j)
      (linePoint (MilnorJoin.vertex 1) (levelFrame (n + k) j)
        (transpose_levelFrame_mul_levelFrame (n + k) j) ⟨0, by norm_num, by norm_num⟩)).1
      (h.elim _ _)
    change (0 : Fin (n + k + j) ⊕ Fin 0 → ℝ) ⬝ᵥ 0 + (0 : ℝ) ^ 2 = 1 at h0
    norm_num at h0
  · intro hq
    refine ⟨fun z z' => ?_⟩
    have key : ∀ w : (T.signTwistedMadsenTillmann k).space (q + 1),
        w = (T.signTwistedMadsenTillmann k).base (q + 1) := by
      intro w
      rcases eq_base_or_eq_mk T k q w with h | ⟨y, -⟩
      · exact h
      · have h := le_card_of_frame (transpose_frame_mul_frame y)
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
        omega
    rw [key z, key z']

/-- At the level `q = m` the vectors `v` vanish, because a frame of `m` vectors spans `ℝᵐ`. -/
theorem vector_eq_zero (y : SignDisc (MilnorJoin (T.extendedGroup k)) (n + k) (n + k)) :
    y.vector = 0 :=
  eq_zero_of_frame_of_card_eq (transpose_frame_mul_frame y)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_zero])
    (transpose_frame_mulVec_vector y)

/-- The `(m + 1)`-st space, the first one that is not a point, is the Thom space of the line
bundle `σ` alone: its points other than the base point are the classes `[e, A, 0, t]`, because
the complement bundle `Q_m` has rank zero. -/
theorem eq_base_or_eq_mk_of_level (z : (T.signTwistedMadsenTillmann k).space (n + k + 1)) :
    z = (T.signTwistedMadsenTillmann k).base (n + k + 1) ∨
      ∃ y : SignDisc (MilnorJoin (T.extendedGroup k)) (n + k) (n + k), y.vector = 0 ∧
        z = SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) y := by
  rcases eq_base_or_eq_mk T k (n + k) z with h | ⟨y, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨y, vector_eq_zero T k y, h⟩

/-! ### The topology -/

/-- The topology is the quotient topology of the disc bundle: a set of points is open exactly
when the points `(e, A, v, t)` of the disc bundle whose classes lie in it form an open set. -/
theorem isOpen_iff (U : Set ((T.signTwistedMadsenTillmann k).space (q + 1))) :
    IsOpen U ↔ IsOpen {y : SignDisc (MilnorJoin (T.extendedGroup k)) q (n + k) |
      SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) y ∈ U} := by
  have hq : Topology.IsQuotientMap (Quotient.mk (signSetoid (sign (T.extendedRep k))
      (rotation (T.extendedRep k)) (MilnorJoin (T.extendedGroup k)) q)) :=
    isQuotientMap_quotient_mk'
  refine hq.isOpen_preimage.symm.trans (isOpen_sum_iff.trans ?_)
  exact and_iff_left (isOpen_discrete _)

/-- The classes `[e, A, v, t]` depend continuously on the point of the disc bundle. -/
theorem continuous_mk :
    Continuous (SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k)) :
      SignDisc (MilnorJoin (T.extendedGroup k)) q (n + k) → _) :=
  continuous_quotient_mk'.comp continuous_inl

/-- The base point is closed. -/
theorem isClosed_singleton_base :
    IsClosed ({(T.signTwistedMadsenTillmann k).base (q + 1)} :
      Set ((T.signTwistedMadsenTillmann k).space (q + 1))) := by
  have hq : Topology.IsQuotientMap (Quotient.mk (signSetoid (sign (T.extendedRep k))
      (rotation (T.extendedRep k)) (MilnorJoin (T.extendedGroup k)) q)) :=
    isQuotientMap_quotient_mk'
  refine hq.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, isClosed_discrete _⟩)
  have h : Sum.inl ⁻¹' (Quotient.mk (signSetoid (sign (T.extendedRep k))
      (rotation (T.extendedRep k)) (MilnorJoin (T.extendedGroup k)) q) ⁻¹'
        {(T.signTwistedMadsenTillmann k).base (q + 1)}) =
      {y : SignDisc (MilnorJoin (T.extendedGroup k)) q (n + k) |
        y.vector ⬝ᵥ y.vector + y.lineCoord ^ 2 = 1} :=
    Set.ext fun y => mk_eq_base_iff T k q y
  refine (congrArg IsClosed h).mpr ?_
  have hval : Continuous fun y : SignDisc (MilnorJoin (T.extendedGroup k)) q (n + k) => y.1 :=
    continuous_subtype_val
  have hv : Continuous fun y : SignDisc (MilnorJoin (T.extendedGroup k)) q (n + k) =>
      y.vector := (continuous_subtype_val.comp hval.fst).snd.snd
  exact isClosed_eq ((hv.dotProduct hv).add (hval.snd.pow 2)) continuous_const

/-- The points `(e, A, 0, t)` of the line `σ` over a pair `(e, A)` depend continuously on
`t`. -/
theorem continuous_linePoint {P : Type} [TopologicalSpace P] {q m : ℕ} (e : P)
    (A : Matrix (Fin q ⊕ Fin 0) (Fin m) ℝ) (hA : Aᵀ * A = 1) :
    Continuous (linePoint e A hA) :=
  Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _

/-- From the level `m + 1` on the base point is not isolated: the points `[e, A, 0, t]` of the
line `σ` over a pair `(e, A)` converge to it for `t → 1`. The topology is that of the Thom space,
not the discrete one. -/
theorem not_isOpen_singleton_base (j : ℕ) :
    ¬ IsOpen ({(T.signTwistedMadsenTillmann k).base (n + k + j + 1)} :
      Set ((T.signTwistedMadsenTillmann k).space (n + k + j + 1))) := by
  intro hU
  have hc : Continuous fun t : Set.Icc (-1 : ℝ) 1 =>
      SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k))
        (linePoint (MilnorJoin.vertex (1 : T.extendedGroup k)) (levelFrame (n + k) j)
          (transpose_levelFrame_mul_levelFrame (n + k) j) t) :=
    (continuous_mk T k (n + k + j)).comp (continuous_linePoint _ _ _)
  have hV := hU.preimage hc
  have h1 : (⟨1, by norm_num, le_rfl⟩ : Set.Icc (-1 : ℝ) 1) ∈ (fun t : Set.Icc (-1 : ℝ) 1 =>
      SignSpace.mk (sign (T.extendedRep k)) (rotation (T.extendedRep k))
        (linePoint (MilnorJoin.vertex (1 : T.extendedGroup k)) (levelFrame (n + k) j)
          (transpose_levelFrame_mul_levelFrame (n + k) j) t)) ⁻¹'
      {(T.signTwistedMadsenTillmann k).base (n + k + j + 1)} := by
    refine (mk_eq_base_iff T k (n + k + j) _).2 ?_
    change (0 : Fin (n + k + j) ⊕ Fin 0 → ℝ) ⬝ᵥ 0 + (1 : ℝ) ^ 2 = 1
    norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV _ h1
  have hmem : (⟨max (1 - δ / 2) 0, by
      constructor
      · exact le_trans (by norm_num) (le_max_right _ _)
      · exact max_le (by linarith) (by norm_num)⟩ : Set.Icc (-1 : ℝ) 1) ∈
      Metric.ball (⟨1, by norm_num, le_rfl⟩ : Set.Icc (-1 : ℝ) 1) δ := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor
    · have := le_max_left (1 - δ / 2) 0
      linarith
    · have : max (1 - δ / 2) 0 < 1 := max_lt (by linarith) (by norm_num)
      linarith
  have h2 := (mk_eq_base_iff T k (n + k + j) _).1 (hball hmem)
  change (0 : Fin (n + k + j) ⊕ Fin 0 → ℝ) ⬝ᵥ 0 + (max (1 - δ / 2) 0 : ℝ) ^ 2 = 1 at h2
  rw [dotProduct_zero, zero_add] at h2
  have h3 : (0 : ℝ) ≤ max (1 - δ / 2) 0 := le_max_right _ _
  have h4 : max (1 - δ / 2) 0 < 1 := max_lt (by linarith) (by norm_num)
  nlinarith

/-! ### The orthogonal groups in dimension zero -/

/-- For the tower of orthogonal groups in dimension zero, where `H₀` is the trivial group, the
sign `Ĥ₀ → {±1}` is a bijection: the extended group is the group `{±1}`, and `BĤ₀` is a model of
the infinite real projective space. -/
theorem full_zero_sign_bijective :
    Function.Bijective fun γ : (Stabilization.full 0).extendedGroup 0 =>
      ((Stabilization.full 0).extendedHom 0 γ).1 := by
  constructor
  · intro γ δ h
    have hA : γ.1.2.2 = δ.1.2.2 := Subtype.ext (Matrix.ext fun i => i.elim0)
    have h2 : γ.1.2 = δ.1.2 := Prod.ext h hA
    have hγ : γ.1.1 = signBlock (0 + 0) γ.1.2 := γ.2
    have hδ : δ.1.1 = signBlock (0 + 0) δ.1.2 := δ.2
    exact Subtype.ext (Prod.ext (hγ.trans ((congrArg _ h2).trans hδ.symm)) h2)
  · intro ε
    exact ⟨⟨(signBlock (0 + 0) (ε, 1), (ε, 1)), rfl⟩, rfl⟩

/-- Over `ℝ⁰` the vector `v` is empty: the square length of `(v, t)` is `t²`. -/
theorem sqNorm_of_zero {P : Type} (x : SignDisc P 0 (0 + 0)) :
    x.vector ⬝ᵥ x.vector + x.lineCoord ^ 2 = x.lineCoord ^ 2 := by
  have hv : x.vector ⬝ᵥ x.vector = 0 := by simp [dotProduct]
  rw [hv, zero_add]

/-- In this example the class `[e, t]` of a point `e` of `EĤ₀` and a number `t` of `[-1, 1]` is
the base point of the first space exactly when `t = ±1`. -/
theorem full_zero_mk_eq_base_iff
    (x : SignDisc (MilnorJoin ((Stabilization.full 0).extendedGroup 0)) 0 (0 + 0)) :
    SignSpace.mk (sign ((Stabilization.full 0).extendedRep 0))
        (rotation ((Stabilization.full 0).extendedRep 0)) x =
      ((Stabilization.full 0).signTwistedMadsenTillmann 0).base (0 + 1) ↔
      x.lineCoord ^ 2 = 1 :=
  (mk_eq_base_iff (Stabilization.full 0) 0 0 x).trans (Eq.congr_left (sqNorm_of_zero x))

/-- In this example the first space is the Thom space of the line bundle `σ` over `BĤ₀`: its
points are the base point and the classes `[e, t]`, and `[e, t] = [e', t']` exactly when both
are the base point or `(e', t') = (γ • e, ε(γ) t)` for an element `γ` of `Ĥ₀ = {±1}`. -/
theorem full_zero_mk_eq_mk_iff
    (x y : SignDisc (MilnorJoin ((Stabilization.full 0).extendedGroup 0)) 0 (0 + 0)) :
    SignSpace.mk (sign ((Stabilization.full 0).extendedRep 0))
        (rotation ((Stabilization.full 0).extendedRep 0)) x =
      SignSpace.mk (sign ((Stabilization.full 0).extendedRep 0))
        (rotation ((Stabilization.full 0).extendedRep 0)) y ↔
      (SignSpace.mk (sign ((Stabilization.full 0).extendedRep 0))
            (rotation ((Stabilization.full 0).extendedRep 0)) x =
          ((Stabilization.full 0).signTwistedMadsenTillmann 0).base (0 + 1) ∧
        SignSpace.mk (sign ((Stabilization.full 0).extendedRep 0))
            (rotation ((Stabilization.full 0).extendedRep 0)) y =
          ((Stabilization.full 0).signTwistedMadsenTillmann 0).base (0 + 1)) ∨
        ∃ γ : (Stabilization.full 0).extendedGroup 0, y.point = γ • x.point ∧
          y.lineCoord = ((((Stabilization.full 0).extendedHom 0 γ).1 : ℤ) : ℝ) * x.lineCoord :=
  (mk_eq_mk_iff (Stabilization.full 0) 0 0 x y).trans
    (or_congr Iff.rfl
      (exists_congr fun _ => ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h => ⟨h.1,
        Matrix.ext fun _ j => Fin.elim0 j,
        funext fun i => Sum.elim (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) i, h.2⟩⟩))

/-- In this example the line bundle `σ` over `BĤ₀` is twisted: every point of the first space
with a representative `(e, t)` also has a representative with the opposite coordinate `-t`. -/
theorem full_zero_exists_eq_mk_neg
    (z : ((Stabilization.full 0).signTwistedMadsenTillmann 0).space (0 + 1))
    (x : SignDisc (MilnorJoin ((Stabilization.full 0).extendedGroup 0)) 0 (0 + 0))
    (hx : z = SignSpace.mk (sign ((Stabilization.full 0).extendedRep 0))
      (rotation ((Stabilization.full 0).extendedRep 0)) x) :
    ∃ y : SignDisc (MilnorJoin ((Stabilization.full 0).extendedGroup 0)) 0 (0 + 0),
      y.lineCoord = -x.lineCoord ∧
        z = SignSpace.mk (sign ((Stabilization.full 0).extendedRep 0))
          (rotation ((Stabilization.full 0).extendedRep 0)) y :=
  ⟨SignDisc.smul (sign ((Stabilization.full 0).extendedRep 0))
      (rotation ((Stabilization.full 0).extendedRep 0))
      ⟨(signBlock (0 + 0) (-1, 1), (-1, 1)), rfl⟩ x,
    (congrArg (· * x.lineCoord) (by norm_num : (((-1 : ℤˣ) : ℤ) : ℝ) = -1)).trans
      (neg_one_mul _),
    hx.trans (Quotient.sound (Or.inr ⟨_, rfl⟩))⟩

end SymmetryType.Stabilization.signTwistedMadsenTillmann.Sanity
