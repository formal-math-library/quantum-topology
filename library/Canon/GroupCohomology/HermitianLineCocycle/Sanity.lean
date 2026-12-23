/-
Tests for 2-cocycles with values in hermitian lines.
-/
import Canon.GroupCohomology.HermitianLineCocycle
import Canon.Lemmas.GroupCohomology.HermitianLine
import Canon.Lemmas.GroupCohomology.HermitianLineIso
import Canon.Lemmas.GroupCohomology.HermitianLineTensor
import Canon.Lemmas.GroupCohomology.SignCocycle

/-!
# Tests for `groupCohomology.HermitianLineCocycle`

Examples: the 2-cocycle with trivial lines `ℂ` of a 3-cocycle with values in the circle group,
which is the example of the source, and among these the one of the sign cocycle of the group with
two elements, which no frame makes trivial, which is not isomorphic to the trivial one and whose
tensor square is; the 2-cocycle of a frame of any family of hermitian lines and a 3-cocycle with
values in the circle group.  Non-examples: the isometries of trivial lines with the constant value
`-1` on a frame satisfy everything but the cocycle condition, and no 2-cocycle has them.
Properties: every line has a unit vector; the maps `θ` vanish only when one of the four vectors
does, and are determined by their values on a frame; these values have modulus one and form a
3-cocycle with values in the circle group; the 3-cocycles of two frames differ by the coboundary
of a 2-cochain with values in the circle group; every 3-cocycle with values in the circle group is
the 3-cocycle of a frame of some 2-cocycle with values in hermitian lines; two 2-cocycles with
values in hermitian lines are isomorphic if and only if the 3-cocycles of their frames differ by a
coboundary; and the 3-cocycle of a frame of a tensor product is the product of the 3-cocycles of
the factors.  So the isomorphism classes form a group under the tensor product, isomorphic to
the group of classes of 3-cocycles with values in the circle group modulo coboundaries, as in
Proposition 4.4 of the source.
-/

namespace groupCohomology

namespace HermitianLineCocycleSanity

open scoped ComplexConjugate TensorProduct

open HermitianLineCocycle

variable {G : Type*} [Group G]

/-! ### Examples -/

/-- Example, the one of the source. A 3-cocycle `ω` with values in the circle group gives a
2-cocycle with values in hermitian lines: all lines are `ℂ` and the isometry of a triple is the
multiplication by the value of `ω`. -/
theorem ofMulCocycle₃_θ (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω) (x y z : G)
    (a b c d : ℂ) :
    (ofMulCocycle₃ ω hω : HermitianLineCocycle G).θ x y z a b c d =
      ω x y z * a * conj b * c * conj d :=
  rfl

/-- Value. On the frame of the vectors `1`, the 2-cocycle with trivial lines of a 3-cocycle `ω`
takes the values of `ω`. -/
theorem ofMulCocycle₃_frameValue (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω) (x y z : G) :
    (ofMulCocycle₃ ω hω : HermitianLineCocycle G).frameValue (oneFrame ω hω) x y z =
      Circle.toUnits (ω x y z) :=
  frameValue_ofMulCocycle₃ ω hω x y z

/-- Example. The 2-cocycle with trivial lines on the group with two elements of the sign cocycle,
the 3-cocycle with the value `-1` at the triple of generators and `1` elsewhere. -/
noncomputable def signLines : HermitianLineCocycle (Multiplicative (ZMod 2)) :=
  ofMulCocycle₃ signCocycle isMulCocycle₃_signCocycle

/-- Value. The isometries of `signLines` at the triple `(g, g, g)` of generators and at
`(g, 1, g)`: the first is `(a, b, c, d) ↦ -(a * conj b * c * conj d)`, the second
`(a, b, c, d) ↦ a * conj b * c * conj d`. -/
theorem signLines_θ (a b c d : ℂ) :
    (signLines : HermitianLineCocycle (Multiplicative (ZMod 2))).θ (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) a b c d = -(a * conj b * c * conj d) ∧
      (signLines : HermitianLineCocycle (Multiplicative (ZMod 2))).θ (Multiplicative.ofAdd 1) 1
        (Multiplicative.ofAdd 1) a b c d = a * conj b * c * conj d := by
  constructor
  · show quadForm ((signCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) : Circle) : ℂ) a b c d = _
    rw [signCocycle_gen]
    simp
  · show quadForm ((signCocycle (Multiplicative.ofAdd 1) 1 (Multiplicative.ofAdd 1) : Circle) : ℂ)
      a b c d = _
    rw [signCocycle_one_mid]
    simp

/-- Property. No frame makes `signLines` trivial: on every frame the values at the triple
`(g, g, g)` of generators and at `(g, 1, g)` have the product `-1`, while for the coboundary of a
2-cochain this product is `1`. -/
theorem signLines_frameValue_mul
    (k : (signLines : HermitianLineCocycle (Multiplicative (ZMod 2))).Frame) :
    signLines.frameValue k (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 1) *
      signLines.frameValue k (Multiplicative.ofAdd 1) 1 (Multiplicative.ofAdd 1) = -1 := by
  obtain ⟨c, -, hc⟩ := HermitianLineCocycle.exists_frameValue_eq_mul signLines
    (oneFrame signCocycle isMulCocycle₃_signCocycle) k
  rw [hc, hc]
  change (ofMulCocycle₃ signCocycle isMulCocycle₃_signCocycle).frameValue _ _ _ _ * _ *
    ((ofMulCocycle₃ signCocycle isMulCocycle₃_signCocycle).frameValue _ _ _ _ * _) = -1
  rw [frameValue_ofMulCocycle₃, frameValue_ofMulCocycle₃, signCocycle_gen, signCocycle_one_mid,
    mul_mul_mul_comm, ← map_mul, ← map_mul,
    coboundary_mul_of_mul_self c (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) *
      Multiplicative.ofAdd 1 = 1), map_one Circle.toUnits, mul_one, mul_one]
  exact Units.ext (by simp)

/-- Example. Every group has a 2-cocycle with values in hermitian lines, with a frame on which
all its values are `1`. -/
theorem exists_frameValue_eq_one :
    ∃ (τ : HermitianLineCocycle G) (k : τ.Frame), ∀ x y z, τ.frameValue k x y z = 1 :=
  ⟨ofMulCocycle₃ 1 isMulCocycle₃_one, oneFrame 1 isMulCocycle₃_one, fun x y z => by
    rw [frameValue_ofMulCocycle₃]
    simp⟩

/-! ### Non-examples -/

/-- Non-example. The maps `(a, b, c, d) ↦ -(a * conj b * c * conj d)` are isometries of trivial
lines, with the value `-1` on the frame of the vectors `1`, but they violate the cocycle
condition: no 2-cocycle with values in hermitian lines takes the value `-1` everywhere on a
frame. -/
theorem not_exists_frameValue_eq_neg_one :
    ¬ ∃ (τ : HermitianLineCocycle G) (k : τ.Frame), ∀ x y z, τ.frameValue k x y z = -1 := by
  rintro ⟨τ, k, h⟩
  have h1 := τ.isMulCocycle₃_frameValue k 1 1 1 1
  simp only [h] at h1
  have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) h1
  norm_num at h2

/-- Non-example. A map `θ` that vanishes on four non-zero vectors is no isometry: the maps of a
2-cocycle with values in hermitian lines vanish only when one of the four vectors does. -/
theorem θ_eq_zero_iff (τ : HermitianLineCocycle G) (x y z : G) (a : τ.K y z)
    (b : τ.K (x * y) z) (c : τ.K x (y * z)) (d : τ.K x y) :
    τ.θ x y z a b c d = 0 ↔ a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by
  rw [← norm_eq_zero, τ.norm_θ]
  simp only [mul_eq_zero, norm_eq_zero, or_assoc]

/-! ### Properties -/

/-- Property. Every 2-cocycle with values in hermitian lines has a frame: every line has a unit
vector. -/
theorem nonempty_frame (τ : HermitianLineCocycle G) : Nonempty τ.Frame :=
  τ.nonempty_frame

/-- Property. The lines are lines: two vectors of a line, the first not zero, are proportional. -/
theorem exists_eq_smul (τ : HermitianLineCocycle G) (x y : G) (v w : τ.K x y) (hv : v ≠ 0) :
    ∃ c : ℂ, w = c • v := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 (τ.finrank_eq_one x y) w
  exact ⟨c, hc.symm⟩

/-- Property. The maps `θ` are determined by their values on a frame `k`: in the coordinates
`⟪k, ·⟫` of the four lines, `θ x y z` is the multiplication by its value on the frame, linear in
the first and the third coordinate and conjugate-linear in the second and the fourth. -/
theorem θ_eq_frameValue_mul (τ : HermitianLineCocycle G) (k : τ.Frame) (x y z : G)
    (a : τ.K y z) (b : τ.K (x * y) z) (c : τ.K x (y * z)) (d : τ.K x y) :
    τ.θ x y z a b c d = τ.frameValue k x y z * inner ℂ (k.1 y z) a *
      conj (inner ℂ (k.1 (x * y) z) b) * inner ℂ (k.1 x (y * z)) c *
      conj (inner ℂ (k.1 x y) d) :=
  HermitianLineCocycle.θ_eq_frameValue_mul τ k x y z a b c d

/-- Property. The values of a 2-cocycle with values in hermitian lines on a frame have modulus
one. -/
theorem norm_frameValue (τ : HermitianLineCocycle G) (k : τ.Frame) (x y z : G) :
    ‖(τ.frameValue k x y z : ℂ)‖ = 1 :=
  τ.norm_frameValue k x y z

/-- Property, from the proof of Proposition 4.4 of the source. The values
`ω x y z = θ x y z (k y z) (k (x * y) z) (k x (y * z)) (k x y)` of a 2-cocycle with values in
hermitian lines on a frame `k` are a 3-cocycle. -/
theorem isMulCocycle₃_frameValue (τ : HermitianLineCocycle G) (k : τ.Frame) :
    IsMulCocycle₃B (τ.frameValue k) :=
  τ.isMulCocycle₃_frameValue k

/-- Property. The values on a frame are a 3-cocycle with values in the circle group. -/
theorem exists_circle_frameValue (τ : HermitianLineCocycle G) (k : τ.Frame) :
    ∃ ω : G → G → G → Circle, IsMulCocycle₃B ω ∧
      ∀ x y z, τ.frameValue k x y z = Circle.toUnits (ω x y z) :=
  τ.exists_circle_frameValue k

/-- Property, from the proof of Proposition 4.4 of the source. The class of the 3-cocycle does
not depend on the frame: the values on two frames differ by the coboundary of a 2-cochain with
values in the circle group, the phases that carry the first frame to the second. -/
theorem exists_frameValue_eq_mul (τ : HermitianLineCocycle G) (k k' : τ.Frame) :
    ∃ c : G → G → Circle, (∀ x y, k'.1 x y = (c x y : ℂ) • k.1 x y) ∧ ∀ x y z,
      τ.frameValue k' x y z = τ.frameValue k x y z *
        Circle.toUnits (c y z * (c (x * y) z)⁻¹ * c x (y * z) * (c x y)⁻¹) :=
  HermitianLineCocycle.exists_frameValue_eq_mul τ k k'

/-- Property, from the proof of Proposition 4.4 of the source. Every 3-cocycle with values in the
circle group is the 3-cocycle of a frame of a 2-cocycle with values in hermitian lines. -/
theorem exists_frameValue_eq_toUnits (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω) :
    ∃ (τ : HermitianLineCocycle G) (k : τ.Frame),
      ∀ x y z, τ.frameValue k x y z = Circle.toUnits (ω x y z) :=
  ⟨ofMulCocycle₃ ω hω, oneFrame ω hω, frameValue_ofMulCocycle₃ ω hω⟩

/-- Property, Proposition 4.4 of the source in terms of cocycles. Two 2-cocycles with values in
hermitian lines are isomorphic, by isometries of their lines that carry `θ` to `θ`, if and only if
the 3-cocycles of their frames differ by the coboundary of a 2-cochain with values in the circle
group. -/
theorem nonempty_iso_iff (τ τ' : HermitianLineCocycle G) (k : τ.Frame) (k' : τ'.Frame) :
    Nonempty (Iso τ τ') ↔ ∃ c : G → G → Circle, ∀ x y z,
      τ'.frameValue k' x y z = τ.frameValue k x y z *
        Circle.toUnits (c y z * (c (x * y) z)⁻¹ * c x (y * z) * (c x y)⁻¹) :=
  HermitianLineCocycle.nonempty_iso_iff τ τ' k k'

/-- Property. Every 2-cocycle with values in hermitian lines is isomorphic to the 2-cocycle with
trivial lines of a 3-cocycle with values in the circle group. -/
theorem exists_iso_ofMulCocycle₃ (τ : HermitianLineCocycle G) :
    ∃ (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω), Nonempty (Iso τ (ofMulCocycle₃ ω hω)) := by
  obtain ⟨k⟩ := τ.nonempty_frame
  obtain ⟨ω, hω, h⟩ := τ.exists_circle_frameValue k
  refine ⟨ω, hω, (HermitianLineCocycle.nonempty_iso_iff τ _ k (oneFrame ω hω)).2
    ⟨fun _ _ => 1, fun x y z => ?_⟩⟩
  rw [frameValue_ofMulCocycle₃, h]
  simp

/-- Example. The 2-cocycle `signLines` of the group with two elements is not isomorphic to the
2-cocycle with trivial lines of the trivial 3-cocycle. -/
theorem isEmpty_iso_signLines :
    IsEmpty (Iso (signLines : HermitianLineCocycle (Multiplicative (ZMod 2)))
      (ofMulCocycle₃ 1 isMulCocycle₃_one)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨c, hc⟩ := e.exists_frameValue_eq_mul
    (oneFrame signCocycle isMulCocycle₃_signCocycle) (oneFrame 1 isMulCocycle₃_one)
  have h1 := hc (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  have h2 := hc (Multiplicative.ofAdd 1) 1 (Multiplicative.ofAdd 1)
  have h3 := signLines_frameValue_mul (oneFrame signCocycle isMulCocycle₃_signCocycle)
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  have h4 := congrArg₂ (fun a b : ℂˣ => a * b) h1 h2
  beta_reduce at h4
  rw [mul_mul_mul_comm, ← map_mul, coboundary_mul_of_mul_self c hg, map_one Circle.toUnits,
    mul_one, h3, frameValue_ofMulCocycle₃, frameValue_ofMulCocycle₃] at h4
  have h5 := congrArg (fun u : ℂˣ => (u : ℂ)) h4
  norm_num at h5

/-- Example. A frame `e` of any family of hermitian lines `L x y` and a 3-cocycle `ω` with values
in the circle group give a 2-cocycle with values in the lines `L x y`, which takes the values of
`ω` on the frame `e`. -/
theorem ofFrame_frameValue (L : G → G → Type) [∀ x y, NormedAddCommGroup (L x y)]
    [∀ x y, InnerProductSpace ℂ (L x y)] (hL : ∀ x y, Module.finrank ℂ (L x y) = 1)
    (e : ∀ x y, L x y) (he : ∀ x y, ‖e x y‖ = 1) (ω : G → G → G → Circle)
    (hω : IsMulCocycle₃B ω) (x y z : G) :
    (ofFrame L hL e he ω hω : HermitianLineCocycle G).K = L ∧
      (ofFrame L hL e he ω hω).frameValue (ofFrameFrame L hL e he ω hω) x y z =
        Circle.toUnits (ω x y z) :=
  ⟨rfl, frameValue_ofFrame L hL e he ω hω x y z⟩

/-- Value. The tensor product of two 2-cocycles with values in hermitian lines has the tensor
products of their lines, and on pure tensors its maps `θ` are the products of the maps `θ` of
the factors. -/
theorem tensor_θ_tmul (τ τ' : HermitianLineCocycle G) (x y z : G) (a : τ.K y z)
    (a' : τ'.K y z) (b : τ.K (x * y) z) (b' : τ'.K (x * y) z) (c : τ.K x (y * z))
    (c' : τ'.K x (y * z)) (d : τ.K x y) (d' : τ'.K x y) :
    (τ.tensor τ').θ x y z (a ⊗ₜ[ℂ] a') (b ⊗ₜ[ℂ] b') (c ⊗ₜ[ℂ] c') (d ⊗ₜ[ℂ] d') =
      τ.θ x y z a b c d * τ'.θ x y z a' b' c' d' :=
  HermitianLineCocycle.tensor_θ_tmul τ τ' x y z a a' b b' c c' d d'

/-- Property, from Proposition 4.4 of the source: the passage to the class of a 3-cocycle is a
homomorphism. On the tensor product of two frames, the tensor product of two 2-cocycles with
values in hermitian lines takes the products of the values of the factors. -/
theorem frameValue_tensor (τ τ' : HermitianLineCocycle G) (k : τ.Frame) (k' : τ'.Frame)
    (x y z : G) :
    (τ.tensor τ').frameValue (tensorFrame k k') x y z =
      τ.frameValue k x y z * τ'.frameValue k' x y z :=
  HermitianLineCocycle.frameValue_tensor k k' x y z

/-- Example. The class of `signLines` has order two: its tensor square, whose lines are `ℂ ⊗ ℂ`,
is isomorphic to the 2-cocycle with trivial lines of the trivial 3-cocycle, and `signLines` itself
is not. -/
theorem nonempty_iso_tensor_signLines :
    Nonempty (Iso ((signLines : HermitianLineCocycle (Multiplicative (ZMod 2))).tensor signLines)
      (ofMulCocycle₃ 1 isMulCocycle₃_one)) := by
  refine (HermitianLineCocycle.nonempty_iso_iff _ _
    (tensorFrame (oneFrame signCocycle isMulCocycle₃_signCocycle)
      (oneFrame signCocycle isMulCocycle₃_signCocycle)) (oneFrame 1 isMulCocycle₃_one)).2
    ⟨fun _ _ => 1, fun x y z => ?_⟩
  rw [frameValue_ofMulCocycle₃, HermitianLineCocycle.frameValue_tensor,
    frameValue_ofMulCocycle₃, ← map_mul, ← map_mul]
  congr 1
  simp only [Pi.one_apply, signCocycle, ← mul_pow, neg_mul_neg, one_pow, inv_one, mul_one]

end HermitianLineCocycleSanity

end groupCohomology
