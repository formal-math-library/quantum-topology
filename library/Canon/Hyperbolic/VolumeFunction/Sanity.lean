/-
Tests for the volume function on the space of the finite-volume hyperbolic 3-manifolds up to
isometry.
-/
import Canon.Hyperbolic.VolumeFunction
import Canon.Hyperbolic.GeometricTopology.Sanity
import Canon.Hyperbolic.ManifoldSpace.Sanity

/-!
# Tests for the volume function

The volume function is positive, it gives back the volume of the hyperbolic structure of a
manifold, and isometric manifolds, or manifolds with conjugate groups, have the same volume. Its
arguments are classes up to isometry: manifolds whose groups are conjugate by an isometry of
hyperbolic 3-space are one argument, the manifolds of one argument have conjugate groups, and the
orbit spaces of the congruence subgroup of level `2 + i` of the Picard group and of its conjugate
by a dilation, which is another group, are one argument. It
takes the value `40 Λ(π/4)` at the orbit space of the congruence subgroup of level `2 + i` of the
Picard group and the value `16 Λ(π/4)` at the complement of the Borromean rings, for the
Lobachevsky function `Λ`, so that it is not constant. It is multiplied by the index on passing to
a subgroup of finite index, and it bounds the infimum `Hyperbolic.volume` of the volumes of the
structures on the space of a manifold, with equality for the complement of the Borromean rings.
For the geometric topology of its domain it is lower semicontinuous: the classes of volume more
than `c` form an open set, which for `c = 10` contains the class of the first example and not the
class of the second, and along classes that converge to a class `x` the volumes are eventually
more than any number below the volume of `x`.
-/

namespace Hyperbolic

open scoped ENNReal Topology

open Filter

namespace ManifoldSpace

open FiniteVolumeManifold

/-! ### The volume function -/

/-- The volume function sends the class of a manifold to the volume of its hyperbolic
structure, as a real number. -/
theorem volume_mk (M : FiniteVolumeManifold) :
    volume (mk M) = M.hyperbolicStructure.volume.toReal :=
  rfl

/-- The volume function gives back the volume of the hyperbolic structure of a manifold. -/
theorem ofReal_volume_mk (M : FiniteVolumeManifold) :
    ENNReal.ofReal (volume (mk M)) = M.hyperbolicStructure.volume :=
  ENNReal.ofReal_toReal M.volume_lt_top.ne

/-- The values of the volume function are positive real numbers. -/
theorem volume_pos (x : ManifoldSpace) : 0 < volume x := by
  obtain ⟨M, rfl⟩ := mk_surjective x
  exact ENNReal.toReal_pos M.hyperbolicStructure.volume_pos.ne' M.volume_lt_top.ne

/-- Isometric manifolds have the same volume. -/
theorem volume_mk_eq_of_isometric {M N : FiniteVolumeManifold} (h : M.Isometric N) :
    volume (mk M) = volume (mk N) :=
  congrArg volume ((mk_eq_mk_iff M N).2 h)

/-- Manifolds whose groups are conjugate by an isometry of hyperbolic 3-space have the same
volume. -/
theorem volume_mk_eq_of_Γ_eq_map_conj (M N : FiniteVolumeManifold)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (h : N.hyperbolicStructure.Γ = M.hyperbolicStructure.Γ.map (MulAut.conj g).toMonoidHom) :
    volume (mk M) = volume (mk N) :=
  volume_mk_eq_of_isometric ((isometric_iff_exists_conj M N).2 ⟨g, h⟩)

/-! ### The arguments of the volume function -/

/-- Manifolds whose groups are conjugate by an isometry of hyperbolic 3-space are one point of
`H`, and the volume function takes there the volume of either manifold. -/
theorem mk_eq_mk_and_volume_eq_of_Γ_eq_map_conj (M N : FiniteVolumeManifold)
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (h : N.hyperbolicStructure.Γ = M.hyperbolicStructure.Γ.map (MulAut.conj g).toMonoidHom) :
    (mk M : TopCat.of ManifoldSpace) = mk N ∧
      volume (mk N) = M.hyperbolicStructure.volume.toReal ∧
        volume (mk M) = N.hyperbolicStructure.volume.toReal := by
  have e : mk M = mk N := (mk_eq_mk_iff_exists_conj M N).2 ⟨g, h⟩
  exact ⟨e, by rw [← e, volume_mk], by rw [e, volume_mk]⟩

/-- The manifolds of one class: if `M` and `N` are the same point `x` of `H`, then their groups
are conjugate by an isometry of hyperbolic 3-space, and the volume function takes at `x` the
volume of `M` and the volume of `N`. -/
theorem exists_conj_and_volume_eq_of_mk_eq {M N : FiniteVolumeManifold}
    {x : TopCat.of ManifoldSpace} (hM : mk M = x) (hN : mk N = x) :
    (∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        N.hyperbolicStructure.Γ = M.hyperbolicStructure.Γ.map (MulAut.conj g).toMonoidHom) ∧
      volume x = M.hyperbolicStructure.volume.toReal ∧
        volume x = N.hyperbolicStructure.volume.toReal := by
  refine ⟨(mk_eq_mk_iff_exists_conj M N).1 (hM.trans hN.symm), ?_, ?_⟩
  · rw [← hM, volume_mk]
  · rw [← hN, volume_mk]

/-- The orbit space of the congruence subgroup of level `2 + i` of the Picard group and the
orbit space of the conjugate of that group by the dilation `(z, t) ↦ (z / 2, t / 2)` are
different manifolds, with different groups, and they are one point of `H`, at which the volume
function takes the value `40 Λ(π/4)`. -/
theorem volume_mk_picardConj :
    picardConj.hyperbolicStructure.Γ ≠ picard.hyperbolicStructure.Γ ∧
      (mk picardConj : TopCat.of ManifoldSpace) = mk picard ∧
        volume (mk picardConj) = 40 * lobachevsky (Real.pi / 4) := by
  refine ⟨picardConj_Γ_ne, mk_picardConj, ?_⟩
  rw [volume_mk, volume_picardConj,
    ENNReal.toReal_ofReal (by linarith [forty_mul_lobachevsky_pi_div_four_bounds.1])]

/-! ### Values of the volume function -/

/-- A computed value: a manifold whose group is the congruence subgroup of level `2 + i` of the
Picard group has volume `40 Λ(π/4)`. -/
theorem volume_mk_of_Γ_eq_isomGamma (M : FiniteVolumeManifold)
    (h : M.hyperbolicStructure.Γ = Picard.isomGamma) :
    volume (mk M) = 40 * lobachevsky (Real.pi / 4) := by
  rw [volume_mk, M.hyperbolicStructure.volume_eq_forty_mul_lobachevsky_of_Γ_eq_isomGamma h,
    ENNReal.toReal_ofReal (by linarith [forty_mul_lobachevsky_pi_div_four_bounds.1])]

/-- The volume of the first example is `40 Λ(π/4)`, a number between `18.31` and `18.33`. -/
theorem volume_mk_picard :
    volume (mk picard) = 40 * lobachevsky (Real.pi / 4) ∧
      18.31 < volume (mk picard) ∧ volume (mk picard) < 18.33 := by
  have h := volume_mk_of_Γ_eq_isomGamma picard rfl
  rw [h]
  exact ⟨rfl, forty_mul_lobachevsky_pi_div_four_bounds⟩

/-- A computed value: every complete hyperbolic 3-manifold of finite volume on the complement of
the Borromean rings in the 3-sphere has volume `16 Λ(π/4)`. -/
theorem volume_mk_of_carrier_eq_complement_borromeanRings
    (S : CompleteStructure ↥Knot.borromeanRings.complement) (hS : S.volume < ⊤) :
    volume (mk ⟨↥Knot.borromeanRings.complement, S, hS⟩) =
      16 * lobachevsky (Real.pi / 4) := by
  rw [volume_mk]
  show S.volume.toReal = _
  rw [Knot.volume_eq_of_completeStructure_complement_borromeanRings S,
    ENNReal.toReal_ofReal (by linarith [Borromean.sixteen_mul_lobachevsky_pi_div_four_bounds.1])]

/-- The volume of the second example is `16 Λ(π/4)`, a number between `7.326` and `7.332`. -/
theorem volume_mk_borromean :
    volume (mk borromean) = 16 * lobachevsky (Real.pi / 4) ∧
      7.326 < volume (mk borromean) ∧ volume (mk borromean) < 7.332 := by
  have h : volume (mk borromean) = 16 * lobachevsky (Real.pi / 4) :=
    volume_mk_of_carrier_eq_complement_borromeanRings _ borromean.volume_lt_top
  rw [h]
  exact ⟨rfl, Borromean.sixteen_mul_lobachevsky_pi_div_four_bounds⟩

/-- The volume function is not constant. -/
theorem volume_mk_borromean_lt_volume_mk_picard :
    volume (mk borromean) < volume (mk picard) := by
  linarith [volume_mk_borromean.2.2, volume_mk_picard.2.1]

/-- The volume is multiplicative in finite coverings: if the group of `N` is a subgroup of finite
index `n` of the group of `M`, then the volume of `N` is `n` times the volume of `M`. -/
theorem volume_mk_eq_relIndex_mul (M N : FiniteVolumeManifold)
    (hle : N.hyperbolicStructure.Γ ≤ M.hyperbolicStructure.Γ)
    (hfin : N.hyperbolicStructure.Γ.relIndex M.hyperbolicStructure.Γ ≠ 0) :
    volume (mk N) =
      (N.hyperbolicStructure.Γ.relIndex M.hyperbolicStructure.Γ : ℝ) * volume (mk M) := by
  rw [volume_mk, volume_mk,
    M.hyperbolicStructure.volume_eq_relIndex_mul N.hyperbolicStructure hle hfin,
    ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- The volume of a manifold bounds the hyperbolic volume of its space, the infimum of the
volumes of the complete hyperbolic structures on the space. -/
theorem volume_carrier_le (M : FiniteVolumeManifold) :
    Hyperbolic.volume M.Carrier ≤ ENNReal.ofReal (volume (mk M)) := by
  rw [ofReal_volume_mk]
  exact volume_le M.hyperbolicStructure

/-- For the complement of the Borromean rings the volume function gives the hyperbolic volume of
the space. -/
theorem volume_complement_borromeanRings_eq :
    Hyperbolic.volume ↥Knot.borromeanRings.complement =
      ENNReal.ofReal (volume (mk borromean)) := by
  rw [volume_mk_borromean.1]
  exact Hyperbolic.volume_complement_borromeanRings

/-! ### The volume function and the geometric topology -/

/-- The classes of volume more than `c` form an open set of `H`, for the geometric topology. -/
theorem isOpen_setOf_lt_volume (c : ℝ) : IsOpen {x : TopCat.of ManifoldSpace | c < volume x} := by
  have h : {x : TopCat.of ManifoldSpace | c < volume x} =
      {x : ManifoldSpace | ∃ M : FiniteVolumeManifold,
        mk M = x ∧ ENNReal.ofReal c < M.hyperbolicStructure.volume} := by
    ext x
    obtain ⟨M, rfl⟩ := mk_surjective x
    have hiff : c < volume (mk M) ↔ ENNReal.ofReal c < M.hyperbolicStructure.volume := by
      rw [volume_mk]
      rcases le_or_gt 0 c with hc | hc
      · exact (ENNReal.ofReal_lt_iff_lt_toReal hc M.volume_lt_top.ne).symm
      · rw [ENNReal.ofReal_of_nonpos hc.le]
        exact ⟨fun _ => M.hyperbolicStructure.volume_pos,
          fun _ => hc.trans_le ENNReal.toReal_nonneg⟩
    constructor
    · exact fun hx => ⟨M, rfl, hiff.1 hx⟩
    · rintro ⟨M', hM', hlt⟩
      rw [FiniteVolumeManifold.Isometric.volume_eq ((mk_eq_mk_iff M' M).1 hM')] at hlt
      exact hiff.2 hlt
  rw [h]
  exact isOpen_setOf_lt_hyperbolicStructure_volume (ENNReal.ofReal c)

/-- The volume function is lower semicontinuous for the geometric topology of `H`. -/
theorem lowerSemicontinuous_volume : LowerSemicontinuous volume :=
  lowerSemicontinuous_iff_isOpen_preimage.2 isOpen_setOf_lt_volume

/-- Along classes that converge to a class `x` of `H`, the volumes are eventually more than any
number below the volume of `x`. -/
theorem eventually_lt_volume_of_tendsto {ι : Type*} {l : Filter ι}
    {y : ι → TopCat.of ManifoldSpace} {x : TopCat.of ManifoldSpace} (h : Tendsto y l (𝓝 x))
    {c : ℝ} (hc : c < volume x) : ∀ᶠ i in l, c < volume (y i) :=
  h.eventually_mem ((isOpen_setOf_lt_volume c).mem_nhds hc)

/-- The classes of volume more than `10` form an open set of `H` that contains the class of the
first example and not the class of the second. -/
theorem isOpen_setOf_ten_lt_volume :
    IsOpen {x : TopCat.of ManifoldSpace | 10 < volume x} ∧ 10 < volume (mk picard) ∧
      ¬ 10 < volume (mk borromean) :=
  ⟨isOpen_setOf_lt_volume 10, by linarith [volume_mk_picard.2.1],
    by linarith [volume_mk_borromean.2.2]⟩

end ManifoldSpace

end Hyperbolic
