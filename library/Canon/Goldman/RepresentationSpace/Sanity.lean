import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.Calculus.MulAbsSelf
import Canon.Lemmas.Checks.CharacterVariety.SimplePoints
import Canon.Lemmas.Checks.CharacterVariety.SmoothQuotient
import Canon.Lemmas.Checks.Goldman.QuotientTopology
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Goldman.LieGroup.FlipGroup
import Canon.Lemmas.Goldman.LieGroup.QuaternionSwitch
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.Goldman.Representation.AffineBranches
import Canon.Lemmas.Goldman.Representation.CommutingPairs
import Canon.Lemmas.Goldman.Representation.CurveLift
import Canon.Lemmas.Goldman.Representation.LineQuotient
import Canon.Lemmas.Goldman.Representation.NonrealQuaternion
import Canon.Lemmas.Goldman.Representation.PermThree
import Canon.Lemmas.Goldman.Representation.RealLine
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Canon.Lemmas.Goldman.Representation.TwistedPair
import Canon.Lemmas.Goldman.Symplectic.Parametrization
import Canon.Lemmas.Goldman.Symplectic.QuotientManifold
import Canon.Lemmas.Goldman.Symplectic.Slice
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Canon.Lemmas.Goldman.Representation.AffineMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Representations as a smooth space: tests

In the units of a normed algebra `Ad g X = g X g⁻¹`, checked on quaternions for the direction;
a deformation by conjugation has the coboundary `X - Ad (φ γ) X` as velocity;
the non-real quaternions have the upper half plane as smooth quotient, by orbits that are spheres;
velocities are translated from the right and obey the cocycle rule; the representations with
minimal infinitesimal centraliser are everything for `ℝˣ`, and among quaternionic ones exclude the
trivial and the abelian and contain `(i, j)`.  The positive representations of `ℤ` in `ℝˣ` give a
smooth parametrisation, smooth points and a smooth quotient; variants of each fail.  A compact
`G ⧸ Z(G)` acting freely acts properly, and so does the general linear group on the pairs of real
matrices of size two without a common eigenvector; the trivial representation is no free point, and
a free action of the permutations of `ℕ` is not proper.

The commuting pairs of quaternions are singular at the trivial representation of `ℤ × ℤ`.  In the
permutations of three points an effective action is not free and one transposition has no quotient,
while the three transpositions together have the point as quotient;
infinitely many free generators leave no open set with a quotient, and a one-to-one map is no
quotient map where conjugation moves points; in the affine group of the line orbits cannot be
separated, and there is no quotient;
in the isometries of the line the reflection fixes what the whole group fixes, less than the centre
of the Lie algebra, and the trivial representation more.  The twisted pairs of commuting quaternions
form a manifold through a point at which not every cocycle is tangent, so it is not a smooth point.
The exponential is a smooth curve; that of `t |t|` is a `C¹` curve that is not smooth, and a family
with kinks accumulating at `0` has no interval common to the whole group.  In the same way the
exponential of `t + t |t|` is a `C¹` chart of the positive representations that is not smooth.

For `m` generators the topology is that of a subspace of `Gᵐ`, and a parametrisation is a smooth
immersion in `Gᵐ` and an embedding with open image in that subspace.  Where two planes of
representations cross, there is none.

A smooth point is one with a parametrisation of the dimension of the cocycles; for surfaces of genus
at least two and a compact connected group these are the representations with minimal infinitesimal
centraliser.  For the quaternions these are the representations with values that do not all commute.
In genus two the representations with minimal infinitesimal centraliser have a smooth quotient of
dimension ten for the quaternions, and none for the real matrices of size two, where orbits cannot
be separated.  A smooth quotient carries the quotient topology and is unique.
-/

noncomputable section

namespace Goldman

namespace RepresentationSpaceSanity

open scoped Manifold ContDiff Quaternion Topology
open Goldman.RealLine hiding pointwise isSmoothQuotient_logGen conj_comp
open Goldman.QuaternionSwitch (genI genJ turn turn_ne_zero)

section Adjoint

variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]

/-- In the units of a normed algebra `Ad g X = g X g⁻¹`. -/
theorem adRepresentation_units (g : Rˣ) (X : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
    @id R (LieGroup.adRepresentation 𝓘(ℝ, R) Rˣ g X) = (g : R) * @id R X * (↑g⁻¹ : R) :=
  Units.mfderiv_conj_apply g (@id R X)

/-- The value `Ad (1 + k) i = j`; the inverse element does not send `i` to `j`. -/
theorem adRepresentation_turn :
    @id ℍ[ℝ] (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (Units.mk0 turn turn_ne_zero) genI) =
        genJ ∧
      @id ℍ[ℝ] (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (Units.mk0 turn turn_ne_zero)⁻¹ genI) ≠
        genJ := by
  have hr : turn.re = 1 ∧ turn.imI = 0 ∧ turn.imJ = 0 ∧ turn.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have h : turn * genI = genJ * turn := by ext <;> simp [hr, hi, hj]
  constructor
  · refine (adRepresentation_units _ _).trans ?_
    show turn * genI * turn⁻¹ = genJ
    rw [h, mul_inv_cancel_right₀ turn_ne_zero]
  · intro he0
    have he1 := (adRepresentation_units _ _).symm.trans he0
    rw [inv_inv] at he1
    have he : turn⁻¹ * genI * turn = genJ := he1
    have h2 : genI * turn = turn * genJ := by
      rw [← he, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ turn_ne_zero, one_mul]
    have h3 := congrArg (fun q : ℍ[ℝ] => q.imJ) h2
    simp [hr, hi, hj] at h3
    norm_num at h3

end Adjoint

section Velocity

variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R] {π : Type*} [Group π]

/-- In the units the velocity is the derivative times the inverse of the value, from the right. -/
theorem velocity_units {c : ℝ → (π →* Rˣ)} {γ : π} {w : R}
    (h : HasDerivAt (fun t => (c t γ : R)) w 0) :
    @id R (velocity 𝓘(ℝ, R) c γ) = w * (↑(c 0 γ)⁻¹ : R) :=
  Units.mfderiv_curve_apply_one (h.mul_const (↑(c 0 γ)⁻¹ : R))

/-- A curve that stands still has velocity zero. -/
theorem velocity_const (φ : π →* Rˣ) (γ : π) :
    @id R (velocity 𝓘(ℝ, R) (fun _ : ℝ => φ) γ) = 0 :=
  (velocity_units (c := fun _ : ℝ => φ) (hasDerivAt_const (0 : ℝ) ((φ γ : Rˣ) : R))).trans
    (zero_mul _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The velocity of a smooth curve is a cocycle for `Ad ∘ φ`. -/
theorem velocity_mul {c : ℝ → (π →* G)} (hc : IsSmoothCurve 𝓘(ℝ, E) c) (a b : π) :
    velocity 𝓘(ℝ, E) c (a * b) = velocity 𝓘(ℝ, E) c a +
      LieGroup.adRepresentation 𝓘(ℝ, E) G (c 0 a) (velocity 𝓘(ℝ, E) c b) := by
  rw [adRepresentation_apply, velocity_eq_rightLogDeriv (a * b) (hc.contMDiffAt (a * b)),
    velocity_eq_rightLogDeriv a (hc.contMDiffAt a), velocity_eq_rightLogDeriv b (hc.contMDiffAt b),
    LieGroup.ChartCalculus.rightLogDeriv_map_mul 𝓘(ℝ, E) hc.contMDiffAt a b]
  rfl

/-- A deformation by conjugation is trivial: its velocity is the coboundary `X - Ad (φ γ) X`
of the velocity `X` of the conjugating curve. -/
theorem velocity_conj {g : ℝ → G} (hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g 0) (h0 : g 0 = 1)
    {X : GroupLieAlgebra 𝓘(ℝ, E) G}
    (hX : @id E (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g 0 (1 : ℝ)) = X) (φ : π →* G) (γ : π) :
    velocity 𝓘(ℝ, E) (fun t => (MulAut.conj (g t)).toMonoidHom.comp φ) γ =
      X - LieGroup.adRepresentation 𝓘(ℝ, E) G (φ γ) X := by
  have hX' : LieGroup.ChartCalculus.rightLogDeriv 𝓘(ℝ, E) g 0 1 = @id E X := by
    have h := DFunLike.congr_fun (LieGroup.ChartCalculus.mfderiv_mul_inv_eq_rightLogDeriv 𝓘(ℝ, E)
      hg) (1 : ℝ)
    rw [show (fun q => g q * (g 0)⁻¹) = g from funext fun q => by rw [h0, inv_one, mul_one]] at h
    exact h.symm.trans hX
  rw [velocity_eq_rightLogDeriv γ ((hg.mul contMDiffAt_const).mul hg.inv),
    rightLogDeriv_conjHom (ρ := fun _ => φ) hg (fun _ => contMDiffAt_const) γ (1 : ℝ),
    adRepresentation_apply, hX']
  simp [h0]
  rfl

end Velocity

/-- The curve `t ↦ (gen ↦ (1 + k) exp t)` has velocity `1` at the generator: the base value is
divided out. -/
theorem velocity_scaled_turn :
    @id ℍ[ℝ] (velocity 𝓘(ℝ, ℍ[ℝ])
      (fun t : ℝ => ofGen (Units.mk0 (Real.exp t • turn)
        (smul_ne_zero (Real.exp_ne_zero t) turn_ne_zero))) gen) = 1 := by
  refine (velocity_units (w := turn) ?_).trans ?_
  · simp only [ofGen_gen, Units.val_mk0]
    simpa using ((Real.hasDerivAt_exp 0).smul_const turn)
  · rw [ofGen_gen]
    simp [mul_inv_cancel₀ turn_ne_zero]

theorem turn_add_smul_ne_zero (t : ℝ) : turn + t • genI ≠ 0 := fun h => by
  have hr : turn.re = 1 ∧ genI.re = 0 := ⟨rfl, rfl⟩
  simpa [hr] using congrArg (fun q : ℍ[ℝ] => q.re) h

/-- The curve `t ↦ (gen ↦ (1 + k) + t i)` has velocity `i (1 + k)⁻¹` at the generator, which is
not `(1 + k)⁻¹ i`: the base value is divided out from the right. -/
theorem velocity_turn_add :
    @id ℍ[ℝ] (velocity 𝓘(ℝ, ℍ[ℝ])
      (fun t : ℝ => ofGen (Units.mk0 (turn + t • genI) (turn_add_smul_ne_zero t))) gen) =
      genI * turn⁻¹ := by
  refine (velocity_units (w := genI) ?_).trans ?_
  · simp only [ofGen_gen, Units.val_mk0]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const genI).const_add turn
  · rw [ofGen_gen]
    simp

section Topology

variable {π G : Type*} [Group π] [Group G] [TopologicalSpace G]

/-- A map into the representations is continuous exactly when each of its values is. -/
theorem continuous_iff_apply {X : Type*} [TopologicalSpace X] (f : X → (π →* G)) :
    Continuous[inferInstance, homTopology π G] f ↔ ∀ γ, Continuous fun x => f x γ := by
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

/-- A representation of `ℤ` is its value at the generator, topologically. -/
theorem isHomeomorph_eval_gen [IsTopologicalGroup G] :
    @IsHomeomorph _ _ (homTopology (Multiplicative ℤ) G) _
      fun φ : Multiplicative ℤ →* G => φ gen := by
  let _ := homTopology (Multiplicative ℤ) G
  have h1 : Continuous fun φ : Multiplicative ℤ →* G => φ gen :=
    (continuous_apply gen).comp continuous_induced_dom
  have h2 : Continuous fun a : G => ofGen a := (continuous_iff_apply _).2 fun γ => by
    simp only [ofGen, zpowersHom_apply]
    exact continuous_zpow _
  exact (Homeomorph.mk ⟨fun φ : Multiplicative ℤ →* G => φ gen, fun a : G => ofGen a,
    ofGen_apply_gen, ofGen_gen⟩ h1 h2).isHomeomorph

/-- On a generated group the topology is induced by the values on the generators. -/
theorem isEmbedding_values [IsTopologicalGroup G] {ι : Type*} {s : ι → π}
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    @Topology.IsEmbedding _ _ (homTopology π G) _ fun (φ : π →* G) i => φ (s i) :=
  MonoidHom.isEmbedding_generators hs

end Topology

section Centralizer

/-- In `ℝˣ` every representation has minimal infinitesimal centraliser. -/
theorem minimalInfinitesimalCentralizer_real :
    minimalInfinitesimalCentralizer 𝓘(ℝ, ℝ) ℝˣ (Multiplicative ℤ) = Set.univ := by
  have h : ∀ (a : ℝˣ) X, LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ a X = X := fun a X => by
    refine (adRepresentation_units (R := ℝ) a X).trans ?_
    rw [mul_comm ((a : ℝˣ) : ℝ), mul_assoc, Units.mul_inv, mul_one]
    rfl
  exact Set.eq_univ_of_forall fun φ X => iff_of_true (fun γ => h (φ γ) X) fun a => h a X

/-- The unit `i`. -/
abbrev unitI : ℍ[ℝ]ˣ :=
  Units.mk0 genI fun h => by simpa [genI] using congrArg QuaternionAlgebra.imI h

/-- The unit `j`. -/
abbrev unitJ : ℍ[ℝ]ˣ :=
  Units.mk0 genJ fun h => by simpa [genJ] using congrArg QuaternionAlgebra.imJ h

/-- The quaternion `i` in the Lie algebra. -/
def lieI : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ := genI

/-- A non-real quaternion is moved by some `Ad g`. -/
theorem adRepresentation_unitJ_lieI_ne :
    LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ unitJ lieI ≠ lieI := by
  intro h0
  have h : genJ * genI * genJ⁻¹ = genI :=
    (adRepresentation_units unitJ lieI).symm.trans (congrArg (@id ℍ[ℝ]) h0)
  have hJ : genJ ≠ 0 := fun h => by simpa [genJ] using congrArg QuaternionAlgebra.imJ h
  have h' : genJ * genI = genI * genJ := by
    conv_rhs => rw [← h, inv_mul_cancel_right₀ hJ]
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have h3 := congrArg QuaternionAlgebra.imK h'
  simp [hi, hj] at h3
  norm_num at h3

/-- The trivial and the abelian representation `gen ↦ i` have larger centralisers. -/
theorem notMem_minimalInfinitesimalCentralizer :
    (1 : Multiplicative ℤ →* ℍ[ℝ]ˣ) ∉
        minimalInfinitesimalCentralizer 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (Multiplicative ℤ) ∧
      ofGen unitI ∉ minimalInfinitesimalCentralizer 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (Multiplicative ℤ) := by
  have key : ∀ φ : Multiplicative ℤ →* ℍ[ℝ]ˣ,
      (∀ γ, (φ γ : ℍ[ℝ]) * genI = genI * (φ γ : ℍ[ℝ])) →
        φ ∉ minimalInfinitesimalCentralizer 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (Multiplicative ℤ) := by
    intro φ hφ hm
    exact adRepresentation_unitJ_lieI_ne ((hm lieI).1 (fun γ =>
      (adRepresentation_units (φ γ) lieI).trans (by
        show (φ γ : ℍ[ℝ]) * genI * _ = genI
        rw [hφ γ, Units.mul_inv_cancel_right])) unitJ)
  refine ⟨key 1 (fun γ => by simp), key _ fun γ => ?_⟩
  simp only [ofGen, zpowersHom_apply]
  exact (Commute.units_zpow_left (u := unitI) (a := genI) (Commute.refl genI) _).eq

/-- The free group on two letters sent to `i` and `j` has minimal infinitesimal centraliser. -/
theorem mem_minimalInfinitesimalCentralizer :
    FreeGroup.lift ![unitI, unitJ] ∈
      minimalInfinitesimalCentralizer 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (FreeGroup (Fin 2)) := by
  intro X
  set x : ℍ[ℝ] := @id ℍ[ℝ] X with hx
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨fun h g => ?_, fun h γ => h _⟩
  have e : ∀ (g : Fin 2), ((![unitI, unitJ] g : ℍ[ℝ]ˣ) : ℍ[ℝ]) * x =
      x * ((![unitI, unitJ] g : ℍ[ℝ]ˣ) : ℍ[ℝ]) := fun g => by
    have h0 : LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (![unitI, unitJ] g) X = X := by
      simpa using h (FreeGroup.of g)
    exact (Units.mul_inv_eq_iff_eq_mul _).1
      ((adRepresentation_units (![unitI, unitJ] g) X).symm.trans (congrArg (@id ℍ[ℝ]) h0))
  have e0 : genI * x = x * genI := e 0
  have e1 : genJ * x = x * genJ := e 1
  have c1 := congrArg QuaternionAlgebra.imK e0
  have c2 := congrArg QuaternionAlgebra.imJ e0
  have c3 := congrArg QuaternionAlgebra.imK e1
  simp [hi, hj] at c1 c2 c3
  have hreal : x = (x.re : ℍ[ℝ]) := by ext <;> simp <;> linarith
  refine (adRepresentation_units g X).trans ?_
  show (g : ℍ[ℝ]) * x * (↑g⁻¹ : ℍ[ℝ]) = x
  rw [hreal, ← Quaternion.coe_commutes, Units.mul_inv_cancel_right]

/-- In the isometries of the line the Lie algebra is its own centre, but the whole group, like the
reflection alone, fixes only `0`: the representation by the reflection is minimal. -/
theorem reflection_mem_minimalInfinitesimalCentralizer :
    ofGen FlipGroup.reflection ∈ minimalInfinitesimalCentralizer
      ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, FlipGroup.E₀)) FlipGroup.Flip (Multiplicative ℤ) := by
  intro X
  refine ⟨fun h g => ?_, fun h γ => h _⟩
  have h1 := h gen
  rw [ofGen_gen] at h1
  rw [FlipGroup.eq_smul_basisVector X] at h1 ⊢
  rw [map_smul] at h1 ⊢
  have h0 : (@id (ℝ × FlipGroup.E₀) X).1 = 0 := by
    by_contra hc
    exact FlipGroup.mfderiv_conj_reflection_ne (smul_right_injective _ hc h1)
  rw [h0, zero_smul, zero_smul]

/-- In the isometries of the line the trivial representation fixes the whole Lie algebra, more
than the group does. -/
theorem one_notMem_minimalInfinitesimalCentralizer :
    (1 : Multiplicative ℤ →* FlipGroup.Flip) ∉ minimalInfinitesimalCentralizer
      ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, FlipGroup.E₀)) FlipGroup.Flip (Multiplicative ℤ) := fun h =>
  FlipGroup.mfderiv_conj_reflection_ne ((h FlipGroup.basisVector).1
    (fun γ => by rw [MonoidHom.one_apply, map_one]; rfl) FlipGroup.reflection)

end Centralizer


section Parametrization

open TopologicalSpace

/-- The exponential is a smooth parametrisation of the positive representations of `ℤ`. -/
theorem isLocalParametrization_posParam : IsLocalParametrization 𝓘(ℝ, ℝ) posParam :=
  ⟨isEmbedding_posParam, range_posParam ▸ isOpen_positiveReps, contMDiff_posParam,
    immersion_posParam⟩

/-- With `m` generators a parametrisation is a smooth immersion in `Gᵐ` and an embedding with
open image in the space of the values that representations take at the generators. -/
theorem isLocalParametrization_iff_generators {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(𝕜, E) ∞ G] {π : Type*} [Group π] {m n : ℕ} {s : Fin m → π}
    (hs : Subgroup.closure (Set.range s) = ⊤) {V : Opens (EuclideanSpace 𝕜 (Fin n))}
    {ψ : V → (π →* G)} {f : V → Fin m → G} (hf : ∀ x i, f x i = ψ x (s i)) :
    IsLocalParametrization 𝓘(𝕜, E) ψ ↔
      (∀ i, ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞ fun x => f x i) ∧
      (∀ x v, (∀ i, mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) (fun y => f y i) x v = 0) →
        v = 0) ∧
      Topology.IsEmbedding f ∧
      ∃ U, IsOpen U ∧ Set.range f = U ∩ Set.range fun (φ : π →* G) i => φ (s i) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(𝕜, E) ∞
  let _ := homTopology π G
  obtain rfl : f = fun x i => ψ x (s i) := funext fun x => funext (hf x)
  have he := isEmbedding_values (G := G) hs
  constructor
  · intro h
    refine ⟨fun i => h.contMDiff (s i), fun x v hv => h.immersion x v
      (MonoidHom.mfderiv_eq_zero_of_generators hs (fun i => h.contMDiff (s i)) hv),
      he.comp h.isEmbedding, ?_⟩
    obtain ⟨U, hU, hr⟩ := he.isOpen_iff.1 h.isOpen_range
    refine ⟨U, hU, ?_⟩
    rw [← Set.image_preimage_eq_inter_range, hr, ← Set.range_comp]
    rfl
  · rintro ⟨h1, h2, h3, U, hU, hr⟩
    refine ⟨he.of_comp_iff.1 h3, ?_, MonoidHom.contMDiff_of_generators hs h1,
      fun x v hv => h2 x v fun i => hv (s i)⟩
    refine he.isOpen_iff.2 ⟨U, hU, Set.ext fun φ => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨x, hx⟩ := hr.symm.subset ⟨h, φ, rfl⟩
      exact ⟨x, he.injective hx⟩
    · rintro ⟨x, rfl⟩
      exact (hr.subset ⟨x, rfl⟩).1

open PoissonLie.Examples FoxHomology in
/-- The representations of `⟨a, s | s a s⁻¹ = a²⟩` by affine motions fill two planes that cross in a
line, and no parametrisation reaches the crossing. -/
theorem notMem_crossing {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : V → (BaumslagSolitarGroup →* Aff)} (h : IsLocalParametrization 𝓘(ℝ, ℝ × ℝ) ψ) (x : V)
    (b : ℝ) : ¬ (ψ x (PresentedGroup.of 0) = 1 ∧
      ψ x (PresentedGroup.of 1) = (Real.log 2, b)) := by
  rintro ⟨h0, h1⟩
  let _ := homTopology BaumslagSolitarGroup Aff
  let f : EuclideanSpace ℝ (Fin n) → ℝ × ℝ × ℝ := fun z => AffineBranches.coords (extendParam ψ z)
  have hfx : f x.1 = (0, Real.log 2, b) := by
    simp only [f, extendParam_coe, AffineBranches.coords, h0, h1]
    rfl
  have hv : ∀ i : Fin 2, ContDiffAt ℝ ∞
      (fun z => (show ℝ × ℝ from extendParam ψ z (PresentedGroup.of i))) x.1 := fun i =>
    contMDiffAt_iff_contDiffAt.1 (h.contMDiffAt_extendParam (PresentedGroup.of i) x)
  have hf : ContDiffAt ℝ ∞ f x.1 := (hv 0).snd.prodMk (hv 1)
  refine AffineBranches.false_of_covering hf ((injective_iff_map_eq_zero _).2 fun v hv =>
    h.immersion x v (MonoidHom.mfderiv_eq_zero_of_generators (PresentedGroup.closure_range_of _)
      (fun i => h.contMDiff _) fun i => ?_)) hfx
    (Filter.Eventually.of_forall fun z => AffineBranches.range_coords ▸ ⟨_, rfl⟩) fun W hW => ?_
  · have hg : HasFDerivAt (AffineBranches.motions i ∘ f) _ x.1 :=
      (AffineBranches.motions i).hasFDerivAt.comp x.1
        (hf.differentiableAt (by simp)).hasFDerivAt
    have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I'' := 𝓘(ℝ, ℝ × ℝ)) x
      (g := AffineBranches.motions i ∘ f) (f := (Subtype.val : V → _))
      (mdifferentiableAt_iff_differentiableAt.2 hg.differentiableAt)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv, hg.fderiv] at h2
    have h3 : (fun y : V => ψ y (PresentedGroup.of i)) =
        (AffineBranches.motions i ∘ f) ∘ (Subtype.val : V → _) := funext fun y => by
      simp only [Function.comp_apply, f, extendParam_coe]
      exact AffineBranches.apply_of _ i
    change @id (ℝ × ℝ) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ × ℝ)
      (fun y : V => ψ y (PresentedGroup.of i)) x v) = 0
    rw [h3]
    exact h2.trans ((congrArg (AffineBranches.motions i) hv).trans (map_zero _))
  · have hW' : ψ '' (Subtype.val ⁻¹' W) ∈ 𝓝 (ψ x) :=
      (h.isEmbedding.toIsInducing.isOpenMap h.isOpen_range).image_mem_nhds
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hW)
    have h2 := Filter.image_mem_map (m := AffineBranches.coords) hW'
    rw [AffineBranches.isEmbedding_coords.map_nhds_eq, AffineBranches.range_coords] at h2
    simp only [f, extendParam_coe]
    refine Filter.mem_of_superset h2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y.1, hy, by simp only [extendParam_coe]⟩

/-- A smooth change of parameters, such as the restriction to a smaller open set, leads from one
parametrisation to another. -/
theorem isLocalParametrization_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G]
    [Group G] {π : Type*} [Group π] {n : ℕ} {V W : Opens (EuclideanSpace 𝕜 (Fin n))}
    {ψ : V → (π →* G)} (hψ : IsLocalParametrization 𝓘(𝕜, E) ψ) {j : W → V}
    (hj : Topology.IsOpenEmbedding j)
    (hs : ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) ∞ j)
    (hd : ∀ y, Function.Injective
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) j y)) :
    IsLocalParametrization 𝓘(𝕜, E) (ψ ∘ j) := by
  let _ := homTopology π G
  refine ⟨hψ.isEmbedding.comp hj.isEmbedding,
    ((Topology.IsOpenEmbedding.mk hψ.isEmbedding hψ.isOpen_range).comp hj).isOpen_range,
    fun γ => (hψ.contMDiff γ).comp hs, fun y v hv => ?_⟩
  refine (injective_iff_map_eq_zero _).1 (hd y) v (hψ.immersion (j y) _ fun γ => ?_)
  exact (mfderiv_comp_apply y ((hψ.contMDiff γ).mdifferentiable (by simp) _)
    (hs.mdifferentiable (by simp) y) v).symm.trans (hv γ)

/-- A constant map from a point is no parametrisation: its image is not open. -/
theorem not_isLocalParametrization_point :
    ¬ IsLocalParametrization 𝓘(ℝ, ℝ) fun _ : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) =>
      (1 : Multiplicative ℤ →* ℝˣ) := fun h => by
  refine not_isOpen_singleton_rep 1 ?_
  have h1 := h.isOpen_range
  rwa [show Set.range (fun _ : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) =>
    (1 : Multiplicative ℤ →* ℝˣ)) = {1} from @Set.range_const _ _ ⟨⟨0, trivial⟩⟩ _] at h1

/-- Winding the line around the circle is no parametrisation: it is not injective. -/
theorem not_isLocalParametrization_winding :
    ¬ IsLocalParametrization (𝓡 1) fun x : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) =>
      zpowersHom Circle (Circle.exp (x.1 0)) := fun h => by
  let a : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) := ⟨0, trivial⟩
  let b : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) :=
    ⟨EuclideanSpace.single 0 (2 * Real.pi), trivial⟩
  let _ := homTopology (Multiplicative ℤ) Circle
  have hab : a = b := h.isEmbedding.injective (by simp [a, b, Circle.exp_two_pi])
  have h0 := congrArg (fun x : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) => x.1 0) hab
  simp [a, b, Real.pi_ne_zero] at h0

/-- Positive representations of `ℤ` are smooth points. -/
theorem isSmoothPoint_positive {φ : Multiplicative ℤ →* ℝˣ} (h : φ ∈ positiveReps) :
    IsSmoothPoint 𝓘(ℝ, ℝ) φ := by
  obtain ⟨x, rfl⟩ : φ ∈ Set.range posParam := range_posParam ▸ h
  refine ⟨1, line₁, posParam, isLocalParametrization_posParam, x, rfl, fun u hu => ?_⟩
  exact exists_mfderiv_posParam x u fun a b => (hu a b).trans <| congrArg (u a + ·) <|
    (adRepresentation_units (R := ℝ) (posParam x a) (u b)).trans (by
      rw [mul_comm ((posParam x a : ℝˣ) : ℝ), mul_assoc, Units.mul_inv, mul_one]
      rfl)

/-- The exponential of a cube has a critical point, so is no parametrisation. -/
theorem not_isLocalParametrization_cube :
    ¬ IsLocalParametrization 𝓘(ℝ, ℝ) fun x : line₁ => ofGen (expUnit ((x.1 0) ^ 3)) := by
  intro h
  let x₀ : line₁ := ⟨0, trivial⟩
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hv : v = 0 := h.immersion x₀ v fun γ => by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ a : ℝˣ, ofGen a γ = a ^ k := ⟨γ.toAdd, fun a => by simp⟩
    rw [show (fun y : line₁ => ofGen (expUnit ((y.1 0) ^ 3)) γ) =
      (fun s : ℝ => expUnit ((k : ℝ) * s ^ 3)) ∘ fun y : line₁ => y.1 0 from
      funext fun y => (hk _).trans (expUnit_mul _ k).symm]
    have hg : HasDerivAt (fun s : ℝ => (k : ℝ) * s ^ 3) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (k : ℝ)
    have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x₀
      (g := fun s : ℝ => expUnit ((k : ℝ) * s ^ 3)) (f := fun y : line₁ => y.1 0)
      ((contMDiff_expUnit.comp (by fun_prop : ContDiff ℝ ∞
        fun s : ℝ => (k : ℝ) * s ^ 3).contMDiff).mdifferentiable (by simp) _)
      (contMDiff_coord.mdifferentiable (by simp) x₀) v
    refine h2.trans ?_
    have h3 := mfderiv_comp (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) (x₀.1 0)
      (g := expUnit) (f := fun s : ℝ => (k : ℝ) * s ^ 3)
      (contMDiff_expUnit.mdifferentiable (by simp) _)
      hg.differentiableAt.mdifferentiableAt
    rw [show (fun s : ℝ => expUnit ((k : ℝ) * s ^ 3)) = expUnit ∘ fun s : ℝ => (k : ℝ) * s ^ 3 from
      rfl, h3, mfderiv_eq_fderiv, show x₀.1 0 = 0 from rfl, hg.hasFDerivAt.fderiv]
    rw [ContinuousLinearMap.toSpanSingleton_zero]
    exact map_zero (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) expUnit ((k : ℝ) * (0 : ℝ) ^ 3))
  simpa [v] using congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) hv

/-- The exponential of `t + t |t|` is a homeomorphism onto the positive representations with
non-zero derivative, but it is only `C¹`, so no parametrisation. -/
theorem not_isLocalParametrization_mul_abs :
    ¬ IsLocalParametrization 𝓘(ℝ, ℝ) fun x : line₁ =>
      ofGen (expUnit (x.1 0 + x.1 0 * |x.1 0|)) := fun h => by
  have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞ fun x : line₁ =>
      x.1 0 + x.1 0 * |x.1 0| :=
    (contMDiff_logUnit.comp (h.contMDiff gen)).congr fun x =>
      ((congrArg logUnit (ofGen_gen _)).trans (logUnit_expUnit _)).symm
  have h2 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 1) => z 0 + z 0 * |z 0| :=
    contMDiff_iff_contDiff.1 fun z => (contMDiffAt_subtype_iff (U := line₁) (x := ⟨z, trivial⟩)
      (f := fun z : EuclideanSpace ℝ (Fin 1) => z 0 + z 0 * |z 0|)).1 (h1 _)
  have h3 : ContDiff ℝ ∞ fun t : ℝ => t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    contDiff_id.smul contDiff_const
  have h4 : ContDiff ℝ ∞ fun t : ℝ => t + t * |t| := by
    simpa [Function.comp_def] using h2.comp h3
  refine not_contDiff_two_mul_abs_self ?_
  simpa using (h4.sub contDiff_id).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)

/-- A smooth change of the parameter gives a parametrisation. -/
theorem isLocalParametrization_expUnit (e : ℝ ≃ₜ ℝ) (he : ContDiff ℝ ∞ e)
    (hd : ∀ t, deriv e t ≠ 0) :
    IsLocalParametrization 𝓘(ℝ, ℝ) fun x : line₁ => ofGen (expUnit (e (x.1 0))) := by
  let s (e : ℝ ≃ₜ ℝ) (x : line₁) : line₁ := ⟨EuclideanSpace.single 0 (e (x.1 0)), trivial⟩
  have hs : Function.LeftInverse (s e.symm) (s e) ∧ Function.RightInverse (s e.symm) (s e) :=
    ⟨fun x => Subtype.ext (PiLp.ext fun i => by simp [s, Subsingleton.elim i 0]),
      fun x => Subtype.ext (PiLp.ext fun i => by simp [s, Subsingleton.elim i 0])⟩
  have hc : ∀ e, Continuous (s e) := fun e =>
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ((continuous_single 0).comp
      (e.continuous.comp contMDiff_coord.continuous))) _
  have hψ : (fun x : line₁ => ofGen (expUnit (e (x.1 0)))) = posParam ∘ s e :=
    funext fun x => by simp [s, posParam]
  refine ⟨?_, ?_, fun γ => ?_, fun x v h => ?_⟩
  · rw [hψ]
    let _ := homTopology (Multiplicative ℤ) ℝˣ
    exact isEmbedding_posParam.comp (hs.1.isEmbedding (hc e.symm) (hc e))
  · rw [hψ, hs.2.surjective.range_comp, range_posParam]
    exact isOpen_positiveReps
  · simp only [ofGen, zpowersHom_apply, ← expUnit_mul]
    exact contMDiff_expUnit.comp (((contDiff_const.mul he).contMDiff).comp contMDiff_coord)
  · have h1 := h gen
    rw [show (fun y : line₁ => ofGen (expUnit (e (y.1 0))) gen) = fun y => expUnit (e (y.1 0)) from
      funext fun y => ofGen_gen _] at h1
    have h2 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℝ)) x (g := logUnit)
      (f := fun y : line₁ => expUnit (e (y.1 0)))
      (contMDiff_logUnit.mdifferentiable (by simp) _)
      ((contMDiff_expUnit.comp (he.contMDiff.comp contMDiff_coord)).mdifferentiable (by simp) x) v
    have h3 := h2.trans ((congrArg _ h1).trans (map_zero _))
    rw [show (logUnit ∘ fun y : line₁ => expUnit (e (y.1 0))) = e ∘ fun y : line₁ => y.1 0 from
      funext fun y => logUnit_expUnit _, mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ)) x
        (he.contMDiff.mdifferentiable (by simp) _) (contMDiff_coord.mdifferentiable (by simp) x),
      mfderiv_eq_fderiv] at h3
    have h4 : @id (EuclideanSpace ℝ (Fin 1)) v 0 * deriv e (x.1 0) = 0 := by
      rw [← mfderiv_coord x v]
      exact (fderiv_eq_smul_deriv (𝕜 := ℝ) (F := ℝ) (f := e) (x := x.1 0) _).symm.trans h3
    exact PiLp.ext fun i => by
      rw [Subsingleton.elim i 0]
      exact (mul_eq_zero.1 h4).resolve_right (hd _)

/-- Smooth means `C^∞`, not analytic: the exponential of `x + exp (-1 / x)`, continued by `x`, is a
parametrisation. -/
theorem isLocalParametrization_flat : IsLocalParametrization 𝓘(ℝ, ℝ)
    fun x : line₁ => ofGen (expUnit (x.1 0 + expNegInvGlue (x.1 0))) := by
  have hc : ContDiff ℝ ∞ fun t => t + expNegInvGlue t := contDiff_id.add expNegInvGlue.contDiff
  have hs : Function.Surjective fun t => t + expNegInvGlue t := hc.continuous.surjective
    (Filter.tendsto_atTop_mono (fun t => le_add_of_nonneg_right (expNegInvGlue.nonneg t))
      Filter.tendsto_id)
    (Filter.tendsto_id.congr' ((Filter.eventually_le_atBot 0).mono fun t ht => by
      simp [expNegInvGlue.zero_of_nonpos ht]))
  refine isLocalParametrization_expUnit (StrictMono.orderIsoOfSurjective _
    (strictMono_id.add_monotone expNegInvGlue.monotone) hs).toHomeomorph hc fun t => ?_
  have h := ((hasDerivAt_id t).add
    ((expNegInvGlue.contDiff.differentiable one_ne_zero) t).hasDerivAt).deriv
  exact h.trans_ne (add_pos_of_pos_of_nonneg one_pos expNegInvGlue.monotone.deriv_nonneg).ne'

/-- For infinitely many free generators no representation in `ℝˣ` is a smooth point. -/
theorem not_isSmoothPoint_infinite (φ : FreeGroup ℕ →* ℝˣ) : ¬ IsSmoothPoint 𝓘(ℝ, ℝ) φ := by
  classical
  let _ := homTopology (FreeGroup ℕ) ℝˣ
  rintro ⟨n, V, ψ, hψ, x, rfl, -⟩
  have : LocallyCompactSpace V := V.2.locallyCompactSpace
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have hKc : IsCompact (ψ '' K) := hK.image hψ.isEmbedding.continuous
  have hnhds : ψ '' K ∈ 𝓝 (ψ x) :=
    (hψ.isEmbedding.toIsInducing.isOpenMap hψ.isOpen_range).image_mem_nhds hxK
  rw [nhds_induced, Filter.mem_comap] at hnhds
  obtain ⟨T, hT, hTK⟩ := hnhds
  rw [nhds_pi, Filter.mem_pi] at hT
  obtain ⟨F, hF, t, ht, hsub⟩ := hT
  have hwords : ∃ S : Finset ℕ, ∀ γ ∈ F, ∀ φ φ' : FreeGroup ℕ →* ℝˣ,
      (∀ i ∈ S, φ (FreeGroup.of i) = φ' (FreeGroup.of i)) → φ γ = φ' γ := by
    have h1 : ∀ γ : FreeGroup ℕ, ∃ S : Finset ℕ, ∀ φ φ' : FreeGroup ℕ →* ℝˣ,
        (∀ i ∈ S, φ (FreeGroup.of i) = φ' (FreeGroup.of i)) → φ γ = φ' γ := by
      intro γ
      induction γ using FreeGroup.induction_on with
      | C1 => exact ⟨∅, fun φ φ' _ => by simp⟩
      | of i => exact ⟨{i}, fun φ φ' h => h i (by simp)⟩
      | inv_of i _ => exact ⟨{i}, fun φ φ' h => by rw [map_inv, map_inv, h i (by simp)]⟩
      | mul a b ha hb =>
        obtain ⟨A, hA⟩ := ha
        obtain ⟨B, hB⟩ := hb
        exact ⟨A ∪ B, fun φ φ' h => by
          rw [map_mul, map_mul, hA φ φ' fun i hi => h i (Finset.mem_union_left _ hi),
            hB φ φ' fun i hi => h i (Finset.mem_union_right _ hi)]⟩
    choose S hS using h1
    exact ⟨hF.toFinset.biUnion S, fun γ hγ φ φ' h => hS γ φ φ' fun i hi =>
      h i (Finset.mem_biUnion.2 ⟨γ, hF.mem_toFinset.2 hγ, hi⟩)⟩
  obtain ⟨S, hS⟩ := hwords
  obtain ⟨i₀, hi₀⟩ := Infinite.exists_notMem_finset S
  have hall : (Set.univ : Set ℝˣ) ⊆ (fun φ => φ (FreeGroup.of i₀)) '' (ψ '' K) := by
    intro a _
    refine ⟨FreeGroup.lift (Function.update (fun i => ψ x (FreeGroup.of i)) i₀ a),
      hTK (hsub ?_), ?_⟩
    · intro γ hγ
      have : FreeGroup.lift (Function.update (fun i => ψ x (FreeGroup.of i)) i₀ a) γ = ψ x γ :=
        hS γ hγ _ _ fun i hi => by
          rw [FreeGroup.lift_apply_of, Function.update_of_ne (fun h : i = i₀ => hi₀ (h ▸ hi))]
      show FreeGroup.lift (Function.update (fun i => ψ x (FreeGroup.of i)) i₀ a) γ ∈ t γ
      rw [this]
      exact mem_of_mem_nhds (ht γ)
    · simp
  have hc : IsCompact (Units.val '' (Set.univ : Set ℝˣ)) :=
    (((hKc.image ((continuous_apply (FreeGroup.of i₀)).comp
      continuous_induced_dom))).of_isClosed_subset
      isClosed_univ hall).image Units.continuous_val
  obtain ⟨C, hC⟩ := hc.bddAbove
  have h4 := hC ⟨expUnit C, trivial, rfl⟩
  simp only [expUnit, Units.val_mk0] at h4
  linarith [Real.add_one_le_exp C]

/-- The exponential curve of representations is continuous for pointwise convergence. -/
theorem continuous_expCurve :
    Continuous[inferInstance, homTopology (Multiplicative ℤ) ℝˣ]
      fun t : ℝ => ofGen (expUnit t) :=
  (continuous_iff_apply _).2 fun γ => by
    simp only [ofGen, zpowersHom_apply]
    exact (continuous_zpow _).comp contMDiff_expUnit.continuous

/-- The exponential is a smooth curve of representations. -/
theorem isSmoothCurve_expCurve : IsSmoothCurve 𝓘(ℝ, ℝ) fun t : ℝ => ofGen (expUnit t) :=
  IsSmoothCurve.of_contMDiff fun γ => by
    simp only [ofGen, zpowersHom_apply, ← expUnit_mul]
    exact contMDiff_expUnit.comp (contDiff_const.mul contDiff_id).contMDiff

/-- The exponential of `exp (-1 / t)`, continued by `0`, is a smooth curve that is not analytic. -/
theorem isSmoothCurve_flat :
    IsSmoothCurve 𝓘(ℝ, ℝ) fun t : ℝ => ofGen (expUnit (expNegInvGlue t)) :=
  IsSmoothCurve.of_contMDiff fun γ => by
    simp only [ofGen, zpowersHom_apply, ← expUnit_mul]
    exact contMDiff_expUnit.comp (contDiff_const.mul expNegInvGlue.contDiff).contMDiff

/-- Only the parameters near `0` count: the exponential of `|t - 1|` is smooth as a curve, though
not at the parameter `1`. -/
theorem isSmoothCurve_abs_sub_one :
    IsSmoothCurve 𝓘(ℝ, ℝ) (fun t : ℝ => ofGen (expUnit |t - 1|)) ∧
      ¬ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => ofGen (expUnit |t - 1|) gen := by
  refine ⟨⟨Set.Iio 1, Iio_mem_nhds one_pos, fun γ => ?_⟩, fun h => ?_⟩
  · simp only [ofGen, zpowersHom_apply, ← expUnit_mul]
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => expUnit ((γ.toAdd : ℝ) * ((1 : ℝ) - t)) :=
      contMDiff_expUnit.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff
    refine h1.contMDiffOn.congr fun t ht => ?_
    show expUnit ((γ.toAdd : ℝ) * |t - 1|) = _
    rw [abs_of_neg (sub_neg.2 ht), neg_sub]
  · have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => |t - 1| :=
      (contMDiff_logUnit.comp h).congr fun t =>
        ((congrArg logUnit (ofGen_gen _)).trans (logUnit_expUnit |t - 1|)).symm
    have h3 : DifferentiableAt ℝ (fun t : ℝ => |t - 1|) (0 + 1) :=
      (contMDiff_iff_contDiff.1 h2).differentiable (by simp) _
    exact not_differentiableAt_abs_zero (by
      simpa [Function.comp_def] using h3.comp (0 : ℝ) (differentiableAt_id.add_const 1))

/-- The non-zero complex number `exp w` as a unit. -/
def expComplex (w : ℂ) : ℂˣ := Units.mk0 (Complex.exp w) (Complex.exp_ne_zero w)

/-- Over `ℂ` a curve that is holomorphic near `0` is smooth, though it is singular at `1`: the
value at the generator is `exp (1 - z)⁻¹`. -/
theorem isSmoothCurve_pole :
    IsSmoothCurve 𝓘(ℂ, ℂ) fun z : ℂ => ofGen (expComplex (1 - z)⁻¹) := by
  refine ⟨{1}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds zero_ne_one, fun γ z hz => ?_⟩
  have hexp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ expComplex :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val Complex.contDiff_exp.contMDiff
  have hpow : ∀ w : ℂ, expComplex w ^ γ.toAdd = expComplex ((γ.toAdd : ℂ) * w) := fun w =>
    Units.ext (by simp [expComplex, Units.val_zpow_eq_zpow_val, Complex.exp_int_mul])
  simp only [ofGen, zpowersHom_apply, hpow]
  exact (hexp.contMDiffAt.comp z (contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).inv
    (sub_ne_zero.2 (Ne.symm hz)))).contMDiffAt).contMDiffWithinAt

/-- The exponential of `|t|` is a continuous curve that is not smooth. -/
theorem not_isSmoothCurve_abs :
    ¬ IsSmoothCurve 𝓘(ℝ, ℝ) fun t : ℝ => ofGen (expUnit |t|) := fun h => by
  have h1 := contMDiff_logUnit.contMDiffAt.comp 0 (h.contMDiffAt gen)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => |t|) 0 := h1.congr_of_eventuallyEq
    (.of_forall fun t => ((congrArg logUnit (ofGen_gen _)).trans (logUnit_expUnit |t|)).symm)
  exact not_differentiableAt_abs_zero
    ((contMDiffAt_iff_contDiffAt.1 h2).differentiableAt (by simp))

/-- The exponential of `t |t|` is a `C¹` curve that is not smooth. -/
theorem not_isSmoothCurve_mul_abs :
    ¬ IsSmoothCurve 𝓘(ℝ, ℝ) fun t : ℝ => ofGen (expUnit (t * |t|)) := fun h => by
  have h1 := contMDiff_logUnit.contMDiffAt.comp 0 (h.contMDiffAt gen)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => t * |t|) 0 := h1.congr_of_eventuallyEq
    (.of_forall fun t =>
      ((congrArg logUnit (ofGen_gen _)).trans (logUnit_expUnit (t * |t|))).symm)
  refine not_contDiff_two_mul_abs_self (contDiff_iff_contDiffAt.2 fun x => ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · exact (contMDiffAt_iff_contDiffAt.1 h2).of_le (WithTop.coe_le_coe.2 le_top)
  · exact contDiffAt_id.mul ((contDiffAt_norm ℝ hx).congr_of_eventuallyEq
      (.of_forall fun y => (Real.norm_eq_abs y).symm))

/-- One interval serves the whole group: for a free group on `ℕ` the exponentials of
`|t - (n + 1)⁻¹|` at the generators are each smooth near `0`, but make no smooth curve. -/
theorem not_isSmoothCurve_accumulating :
    ¬ IsSmoothCurve 𝓘(ℝ, ℝ) fun t : ℝ =>
      FreeGroup.lift fun n : ℕ => expUnit |t - ((n : ℝ) + 1)⁻¹| := fun ⟨s, hs, h⟩ => by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt : ((n : ℝ) + 1)⁻¹ < ε := inv_lt_of_inv_lt₀ hε (hn.trans (lt_add_one _))
  set a : ℝ := ((n : ℝ) + 1)⁻¹ with hadef
  have has : s ∈ 𝓝 a := Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
    (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (inv_pos.2 ha)]; exact hlt)) hball
  have h1 := contMDiff_logUnit.contMDiffAt.comp a ((h (FreeGroup.of n)).contMDiffAt has)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => |t - a|) a := h1.congr_of_eventuallyEq
    (.of_forall fun t => ((congrArg logUnit (FreeGroup.lift_apply_of)).trans
      (logUnit_expUnit |t - a|)).symm)
  have h3 : DifferentiableAt ℝ (fun t : ℝ => |t - a|) (0 + a) := by
    rw [zero_add]
    exact (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt (by simp)
  exact not_differentiableAt_abs_zero (by
    simpa [Function.comp_def] using h3.comp (0 : ℝ) (differentiableAt_id.add_const a))

/-- The twisted pairs of quaternions have a smooth parametrisation through the base
representation, but not every cocycle is tangent to it: the base is no smooth point. -/
theorem not_isSmoothPoint_twisted :
    IsLocalParametrization 𝓘(ℝ, ℍ[ℝ]) TwistedPair.param ∧
      TwistedPair.base ∈ Set.range TwistedPair.param ∧
      ¬ IsSmoothPoint 𝓘(ℝ, ℍ[ℝ]) TwistedPair.base := by
  refine ⟨⟨TwistedPair.isEmbedding_param, TwistedPair.isOpen_range_param,
    TwistedPair.contMDiff_param, TwistedPair.immersion_param⟩,
    TwistedPair.base_mem_range_param, ?_⟩
  rintro ⟨n, V, ψ, hψ, x, hx, htan⟩
  obtain ⟨v, hv⟩ := htan TwistedPair.cocycle fun a b => by
    refine (TwistedPair.cocycle_mul a b).trans (congrArg (TwistedPair.cocycle a + ·) ?_)
    refine Eq.trans ?_ (adRepresentation_units (TwistedPair.base a) (TwistedPair.cocycle b)).symm
    rw [Units.val_inv_eq_inv_val]
    rfl
  let val : TwistedPair.Twist → V → ℍ[ℝ] := fun γ y => (ψ y γ : ℍ[ℝ]ˣ)
  let f : TwistedPair.Twist → EuclideanSpace ℝ (Fin n) → ℍ[ℝ] := fun γ =>
    Function.extend Subtype.val (val γ) 0
  have hf : ∀ γ, ∀ y : V, f γ y = val γ y := fun γ y =>
    Subtype.val_injective.extend_apply _ _ y
  have hd : ∀ γ, DifferentiableAt ℝ (f γ) x := fun γ => by
    refine mdifferentiableAt_iff_differentiableAt.1 (ContMDiffAt.mdifferentiableAt (n := ∞) ?_
      (by simp))
    refine contMDiffAt_subtype_iff.1 ?_
    simp only [hf]
    exact Units.contMDiff_val.contMDiffAt.comp x (hψ.contMDiff γ x)
  have hd' : ∀ γ, fderiv ℝ (f γ) x v =
      @id ℍ[ℝ] (TwistedPair.cocycle γ) * (TwistedPair.base γ : ℍ[ℝ]ˣ) := fun γ => by
    have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℍ[ℝ])) x (g := (Units.val : ℍ[ℝ]ˣ → ℍ[ℝ]))
      (f := fun y : V => ψ y γ * (TwistedPair.base γ)⁻¹)
      (Units.contMDiff_val.mdifferentiable one_ne_zero _)
      (((hψ.contMDiff γ).mul contMDiff_const).mdifferentiable (n := ∞) (by simp) x) v
    have hg : DifferentiableAt ℝ (fun z => f γ z * (↑(TwistedPair.base γ)⁻¹ : ℍ[ℝ])) x :=
      (hd γ).mul_const _
    have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I'' := 𝓘(ℝ, ℍ[ℝ])) x
      (g := fun z => f γ z * (↑(TwistedPair.base γ)⁻¹ : ℍ[ℝ])) (f := (Subtype.val : V → _))
      hg.mdifferentiableAt ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv,
      show (fun z => f γ z * (↑(TwistedPair.base γ)⁻¹ : ℍ[ℝ])) ∘ (Subtype.val : V → _) =
        Units.val ∘ fun y : V => ψ y γ * (TwistedPair.base γ)⁻¹ from
        funext fun y => by simp [hf, val], h1, fderiv_mul_const' (hd γ)] at h2
    have h3 : @id ℍ[ℝ] (TwistedPair.cocycle γ) =
        fderiv ℝ (f γ) x v * (↑(TwistedPair.base γ)⁻¹ : ℍ[ℝ]) :=
      (hv γ).trans ((CommutingPairs.mfderiv_val_apply (R := ℍ[ℝ])
        (ψ x γ * (TwistedPair.base γ)⁻¹) _).symm.trans
        h2)
    rw [h3, Units.inv_mul_cancel_right]
  have hev : ∀ᶠ y in 𝓝 x.1, f TwistedPair.genA y * f TwistedPair.genT y =
      f TwistedPair.genT y * f TwistedPair.genA y := by
    have h0 : (f TwistedPair.genT x).re ≠ 0 := by
      rw [hf, show val TwistedPair.genT x =
        ((TwistedPair.base TwistedPair.genT : ℍ[ℝ]ˣ) : ℍ[ℝ]) from
        congrArg (fun φ : TwistedPair.Twist →* ℍ[ℝ]ˣ => ((φ TwistedPair.genT : ℍ[ℝ]ˣ) : ℍ[ℝ])) hx]
      simp [TwistedPair.base, TwistedPair.pair, show turn.re = 1 from rfl]
    filter_upwards [V.isOpen.mem_nhds x.2,
      (Quaternion.continuous_re.continuousAt.comp (hd _).continuousAt).eventually_ne h0]
      with y hy hre
    rw [hf _ ⟨y, hy⟩, hf _ ⟨y, hy⟩]
    exact TwistedPair.commute_apply (φ := ψ ⟨y, hy⟩)
      (by simpa [Function.comp_def, hf _ ⟨y, hy⟩, val] using hre)
  have hA : TwistedPair.base TwistedPair.genA = 1 := by simp [TwistedPair.base, TwistedPair.pair]
  have hT : ((TwistedPair.base TwistedPair.genT : ℍ[ℝ]ˣ) : ℍ[ℝ]) = turn := by
    simp [TwistedPair.base, TwistedPair.pair]
  have h4 := DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev) v
  rw [fderiv_fun_mul' (hd _) (hd _), fderiv_fun_mul' (hd _) (hd _)] at h4
  simp only [add_apply, smul_apply, smul_eq_mul, op_smul_eq_mul, hd', hf, val, hx, hA, hT,
    Units.val_one, mul_one, one_mul, TwistedPair.cocycle_genA, id_eq] at h4
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hr : turn.re = 1 ∧ turn.imI = 0 ∧ turn.imJ = 0 ∧ turn.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have h5 := congrArg QuaternionAlgebra.imJ h4
  simp [hi, hr] at h5
  linarith

/-- The integer powers are smooth in a Lie group. -/
theorem contMDiff_zpow_units (k : ℤ) :
    ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞ fun a : ℍ[ℝ]ˣ => a ^ k := by
  cases k with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact contMDiff_pow m
  | negSucc m =>
    simp only [zpow_negSucc]
    exact (contMDiff_pow (m + 1)).inv

/-- The non-zero quaternions in real coordinates. -/
def quaternionDomain : Opens (EuclideanSpace ℝ (Fin 4)) := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- The unit with the given non-zero coordinates. -/
def quaternionUnit (z : quaternionDomain) : ℍ[ℝ]ˣ :=
  Units.mk0 (Quaternion.linearIsometryEquivTuple.symm z.1) fun h =>
    z.2 (Set.mem_singleton_iff.2
      (Quaternion.linearIsometryEquivTuple.symm.injective (h.trans (map_zero _).symm)))

theorem surjective_quaternionUnit : Function.Surjective quaternionUnit := fun a => by
  refine ⟨⟨Quaternion.linearIsometryEquivTuple (a : ℍ[ℝ]), fun h => a.ne_zero ?_⟩, ?_⟩
  · exact Quaternion.linearIsometryEquivTuple.injective
      ((Set.mem_singleton_iff.1 h).trans (map_zero _).symm)
  · exact Units.ext (Quaternion.linearIsometryEquivTuple.symm_apply_apply _)

/-- The representations of `ℤ` in `ℍˣ` in the coordinates of their value at the generator. -/
theorem isLocalParametrization_quaternion :
    IsLocalParametrization 𝓘(ℝ, ℍ[ℝ]) fun z : quaternionDomain => ofGen (quaternionUnit z) := by
  let e := Quaternion.linearIsometryEquivTuple.symm
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℍ[ℝ]) ∞ quaternionUnit :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      (e.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_subtype_val)
  have hu : Topology.IsEmbedding quaternionUnit :=
    Topology.IsEmbedding.of_comp hsm.continuous Units.continuous_val
      (e.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  refine ⟨?_, ?_, fun γ => ?_, fun x v hv => ?_⟩
  · let _ := homTopology (Multiplicative ℤ) ℍ[ℝ]ˣ
    refine (isHomeomorph_eval_gen (G := ℍ[ℝ]ˣ)).isEmbedding.of_comp_iff.1 ?_
    rw [show (fun φ : Multiplicative ℤ →* ℍ[ℝ]ˣ => φ gen) ∘
      (fun z : quaternionDomain => ofGen (quaternionUnit z)) = quaternionUnit from
      funext fun z => ofGen_gen _]
    exact hu
  · rw [Function.Surjective.range_eq fun φ => ?_]
    · exact @isOpen_univ _ (homTopology _ _)
    obtain ⟨z, hz⟩ := surjective_quaternionUnit (φ gen)
    exact ⟨z, (congrArg ofGen hz).trans (ofGen_apply_gen φ)⟩
  · simp only [ofGen, zpowersHom_apply]
    exact (contMDiff_zpow_units _).comp hsm
  · have h1 : @id ℍ[ℝ] (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℍ[ℝ]) quaternionUnit x v) = 0 :=
      (congrArg (fun f => @id ℍ[ℝ] (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℍ[ℝ]) f x v))
        (funext fun y : quaternionDomain => (ofGen_gen (quaternionUnit y)).symm)).trans (hv gen)
    have h2 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℍ[ℝ])) x (g := (Units.val : ℍ[ℝ]ˣ → ℍ[ℝ]))
      (f := quaternionUnit) (Units.contMDiff_val.mdifferentiable one_ne_zero _)
      (hsm.mdifferentiable (by simp) x) v
    have h3 := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (I'' := 𝓘(ℝ, ℍ[ℝ])) x
      (g := e) (f := (Subtype.val : quaternionDomain → _))
      e.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv,
      (show HasFDerivAt (⇑e) (e.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]) x.1
        from e.toContinuousLinearEquiv.hasFDerivAt).fderiv] at h3
    rw [show (e ∘ (Subtype.val : quaternionDomain → _)) = Units.val ∘ quaternionUnit from rfl,
      h2] at h3
    have h4 : e v = 0 :=
      (h3.symm.trans ((congrArg _ h1).trans (map_zero _)) :)
    exact e.injective (h4.trans (map_zero e).symm)

/-- Two maps that obey the cocycle rule at `φ` on `ℤ` are equal when they agree at the
generator. -/
theorem cocycle_eq_of_gen {φ : Multiplicative ℤ →* ℍ[ℝ]ˣ}
    {u w : Multiplicative ℤ → GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ}
    (hu : ∀ a b, u (a * b) = u a + LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ a) (u b))
    (hw : ∀ a b, w (a * b) = w a + LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ a) (w b))
    (h : u gen = w gen) : u = w := by
  have h1 : u 1 = w 1 := by
    have e1 := hu 1 1
    have e2 := hw 1 1
    simp only [mul_one, map_one, Module.End.one_apply, left_eq_add] at e1 e2
    rw [e1, e2]
  let S : Subgroup (Multiplicative ℤ) :=
    { carrier := {γ | u γ = w γ}
      one_mem' := h1
      mul_mem' := fun {a b} (ha : u a = w a) (hb : u b = w b) => by
        show u (a * b) = w (a * b)
        rw [hu, hw, ha, hb]
      inv_mem' := fun {a} (ha : u a = w a) => by
        have e1 := hu a a⁻¹
        have e2 := hw a a⁻¹
        rw [mul_inv_cancel] at e1 e2
        rw [h1, e2, ha] at e1
        show u a⁻¹ = w a⁻¹
        exact ((LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ).apply_bijective _).1
          (add_left_cancel e1).symm }
  refine funext fun γ => (Subgroup.zpowers_le.2 (show gen ∈ S from h)) ⟨γ.toAdd, ?_⟩
  show gen ^ γ.toAdd = γ
  rw [← ofAdd_zsmul]
  simp

/-- Every representation of `ℤ` in the quaternion units is a smooth point, whatever the adjoint
action on the cocycles: the value at the generator can move in every direction. -/
theorem isSmoothPoint_quaternion (φ : Multiplicative ℤ →* ℍ[ℝ]ˣ) :
    IsSmoothPoint 𝓘(ℝ, ℍ[ℝ]) φ := by
  let e := Quaternion.linearIsometryEquivTuple.symm
  obtain ⟨x, hx⟩ := surjective_quaternionUnit (φ gen)
  have hψx : ofGen (quaternionUnit x) = φ := (congrArg ofGen hx).trans (ofGen_apply_gen φ)
  refine ⟨4, quaternionDomain, _, isLocalParametrization_quaternion, x, hψx, fun u hu => ?_⟩
  refine ⟨e.symm (@id ℍ[ℝ] (u gen) * (φ gen : ℍ[ℝ])), ?_⟩
  obtain ⟨c, hc, hc0, hcv⟩ := isLocalParametrization_quaternion.exists_isSmoothCurve x
    (e.symm (@id ℍ[ℝ] (u gen) * (φ gen : ℍ[ℝ]))) (@isOpen_univ _ (homTopology _ _)) trivial
  have hc0' : (c 0).1 = φ := hc0.trans hψx
  have hw : ∀ a b, velocity 𝓘(ℝ, ℍ[ℝ]) (fun t => (c t).1) (a * b) =
      velocity 𝓘(ℝ, ℍ[ℝ]) (fun t => (c t).1) a + LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ a)
        (velocity 𝓘(ℝ, ℍ[ℝ]) (fun t => (c t).1) b) := fun a b => by
    rw [← hc0']
    exact velocity_mul hc a b
  have hgen : velocity 𝓘(ℝ, ℍ[ℝ]) (fun t => (c t).1) gen = u gen := by
    refine (hcv gen).trans ?_
    refine (congrArg (fun f => @id ℍ[ℝ] (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℍ[ℝ]) f x
        (e.symm (@id ℍ[ℝ] (u gen) * (φ gen : ℍ[ℝ])))))
      (funext fun y : quaternionDomain => show ofGen (quaternionUnit y) gen *
        (ofGen (quaternionUnit x) gen)⁻¹ = quaternionUnit y * (φ gen)⁻¹ by
          rw [ofGen_gen, ofGen_gen, hx])).trans ?_
    show @id ℍ[ℝ] (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℍ[ℝ])
      (fun y => quaternionUnit y * (φ gen)⁻¹) x _) = @id ℍ[ℝ] (u gen)
    have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun y => quaternionUnit y * (φ gen)⁻¹) :=
      (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
        (e.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_subtype_val)).mul
        contMDiff_const
    have h2 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℍ[ℝ])) x (g := (Units.val : ℍ[ℝ]ˣ → ℍ[ℝ]))
      (f := fun y => quaternionUnit y * (φ gen)⁻¹)
      (Units.contMDiff_val.mdifferentiable one_ne_zero _) (hsm.mdifferentiable (by simp) x)
      (e.symm (@id ℍ[ℝ] (u gen) * (φ gen : ℍ[ℝ])))
    have hd : DifferentiableAt ℝ (fun z => e z * (↑(φ gen)⁻¹ : ℍ[ℝ])) x.1 :=
      e.toContinuousLinearEquiv.differentiableAt.mul_const _
    have h3 := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (I'' := 𝓘(ℝ, ℍ[ℝ])) x
      (g := fun z => e z * (↑(φ gen)⁻¹ : ℍ[ℝ])) (f := (Subtype.val : quaternionDomain → _))
      hd.mdifferentiableAt ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (e.symm (@id ℍ[ℝ] (u gen) * (φ gen : ℍ[ℝ])))
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv,
      ((show HasFDerivAt (⇑e) (e.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]) x.1
        from e.toContinuousLinearEquiv.hasFDerivAt).mul_const' (↑(φ gen)⁻¹ : ℍ[ℝ])).fderiv] at h3
    rw [show (fun z => e z * (↑(φ gen)⁻¹ : ℍ[ℝ])) ∘ (Subtype.val : quaternionDomain → _) =
      Units.val ∘ fun y => quaternionUnit y * (φ gen)⁻¹ from rfl, h2] at h3
    refine ((CommutingPairs.mfderiv_val_apply (R := ℍ[ℝ]) _ _).symm.trans h3).trans ?_
    show e (e.symm (@id ℍ[ℝ] (u gen) * (φ gen : ℍ[ℝ]))) * (↑(φ gen)⁻¹ : ℍ[ℝ]) = _
    rw [e.apply_symm_apply, Units.mul_inv_cancel_right]
  intro γ
  rw [← congrFun (cocycle_eq_of_gen hw hu hgen) γ, hcv γ, hψx]

/-- The representation of the group of genus two with values `i`, `j` at `a₁`, `a₂` and `1` at
`b₁`, `b₂`. -/
def genusTwoPair : SurfaceGroup 2 →* ℍ[ℝ]ˣ :=
  PresentedGroup.toGroup (f := Sum.elim ![unitI, unitJ] fun _ => 1) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, SurfaceGroup.relator, map_list_prod]
    refine List.prod_eq_one fun a ha => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    simp [commutatorElement_def]

/-- The representation `(i, 1, j, 1)` of genus two is irreducible: its infinitesimal centraliser is
that of the centre. -/
theorem genusTwoPair_mem_minimal :
    genusTwoPair ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (SurfaceGroup 2) := by
  intro X
  refine ⟨fun h g => (mem_minimalInfinitesimalCentralizer X).1 (fun γ => ?_) g, fun h γ => h _⟩
  induction γ using FreeGroup.induction_on with
  | C1 => rw [map_one, map_one]; rfl
  | of i =>
    have h0 := h (PresentedGroup.of (Sum.inl i))
    simpa [genusTwoPair] using h0
  | inv_of i hi =>
    rw [map_inv]
    conv_lhs => rw [← hi]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  | mul a b ha hb => rw [map_mul, map_mul, Module.End.mul_apply, hb, ha]

/-- The form `(a, b) ↦ Re (a b)` on the quaternions. -/
def reMul : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ ℍ[ℝ] ℍ[ℝ] ℝ) (LinearMap.toContinuousLinearMap (E := ℍ[ℝ])
    { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })).comp
      (ContinuousLinearMap.mul ℝ ℍ[ℝ])

theorem reMul_apply (a b : ℍ[ℝ]) : reMul a b = (a * b).re := rfl

theorem reMul_comm (a b : ℍ[ℝ]) : reMul a b = reMul b a := by
  simp only [reMul_apply, Quaternion.re_mul]
  ring

open LieGroup.ChartCalculus

theorem chartAd_units (k : ℍ[ℝ]ˣ) (a : ℍ[ℝ]) :
    chartAd 𝓘(ℝ, ℍ[ℝ]) k a = (k : ℍ[ℝ]) * a * (↑k⁻¹ : ℍ[ℝ]) :=
  (adRepresentation_apply (𝕜 := ℝ) (E := ℍ[ℝ]) k a).symm.trans
    (adRepresentation_units (R := ℍ[ℝ]) k a)

theorem reMul_chartAd (k : ℍ[ℝ]ˣ) (a b : ℍ[ℝ]) :
    reMul (chartAd 𝓘(ℝ, ℍ[ℝ]) k a) (chartAd 𝓘(ℝ, ℍ[ℝ]) k b) = reMul a b := by
  rw [chartAd_units, chartAd_units]
  refine Eq.trans ?_ ((reMul_comm (k : ℍ[ℝ]) (a * b * (↑k⁻¹ : ℍ[ℝ]))).trans
    (congrArg QuaternionAlgebra.re (Units.inv_mul_cancel_right (a * b) k)))
  rw [reMul_apply, reMul_apply]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem eq_zero_of_reMul {a : ℍ[ℝ]} (ha : ∀ b, reMul a b = 0) : a = 0 := by
  have h1 := ha (star a)
  rw [reMul_apply, Quaternion.self_mul_star, Quaternion.re_coe] at h1
  exact Quaternion.normSq_eq_zero.1 h1

/-- The space of representations of the group of genus two is smooth at an irreducible one: the
relation cuts out the cocycles and every cocycle is tangent. -/
theorem isSmoothPoint_genusTwoPair : IsSmoothPoint 𝓘(ℝ, ℍ[ℝ]) genusTwoPair :=
  isSmoothPoint_of_mem_minimal (MulEquiv.refl (SurfaceGroup 2)) reMul reMul_chartAd reMul_comm
    (fun _ => eq_zero_of_reMul) genusTwoPair_mem_minimal

end Parametrization

section SimplePoint

open LieGroup LieGroup.ChartCalculus TopologicalSpace groupCohomology Module

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [TopologicalSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π]

/-- The cocycles of a finitely generated group have finite dimension. -/
theorem finite_cocycles [FiniteDimensional ℝ E] [Group.FG π] (φ : π →* G) :
    Module.Finite ℝ (cocycles₁ (Rep.of ((adRepresentation 𝓘(ℝ, E) G).comp φ))) := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 (inferInstance : Group.FG π)
  have := hfin.to_subtype
  let Φ : cocycles₁ (Rep.of ((adRepresentation 𝓘(ℝ, E) G).comp φ)) →ₗ[ℝ] (S → E) :=
    (LinearMap.funLeft ℝ E (Subtype.val : S → π)).comp (Submodule.subtype _)
  refine Module.Finite.of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun u hu => ?_)
  have h : ∀ x y, u (x * y) = (adRepresentation 𝓘(ℝ, E) G) (φ x) (u y) + u x :=
    (mem_cocycles₁_iff _).1 u.2
  let K : Subgroup π :=
    { carrier := {γ | u γ = 0}
      one_mem' := cocycles₁_map_one u
      mul_mem' := fun {x y} (hx : u x = 0) (hy : u y = 0) => by
        show u (x * y) = 0
        rw [h, hx, hy, map_zero, add_zero]
      inv_mem' := fun {x} (hx : u x = 0) => by
        have h1 := h x⁻¹ x
        rw [inv_mul_cancel, cocycles₁_map_one, hx, map_zero, zero_add] at h1
        exact h1.symm }
  refine cocycles₁_ext fun γ => (?_ : ⊤ ≤ K) (Subgroup.mem_top γ)
  rw [← hS, Subgroup.closure_le]
  exact fun x hx => congrFun hu ⟨x, hx⟩

/-- The tangent vectors of a parametrisation as cocycles. -/
def tangentCocycle {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))} {ψ : V → (π →* G)}
    (hψ : IsLocalParametrization 𝓘(ℝ, E) ψ) (x : V) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      cocycles₁ (Rep.of ((adRepresentation 𝓘(ℝ, E) G).comp (ψ x))) where
  toFun v := ⟨paramVariation (E := E) ψ x v, (mem_cocycles₁_iff _).2 fun a b => by
    rw [hψ.paramVariation_mul, add_comm]
    exact congrArg (· + _) (adRepresentation_apply (ψ x a) _).symm⟩
  map_add' v w := Subtype.ext (funext fun γ => map_add _ v w)
  map_smul' r w := Subtype.ext (funext fun γ => map_smul _ r w)

theorem injective_tangentCocycle {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : V → (π →* G)} (hψ : IsLocalParametrization 𝓘(ℝ, E) ψ) (x : V) :
    Function.Injective (tangentCocycle hψ x) :=
  (injective_iff_map_eq_zero _).2 fun v hv =>
    hψ.eq_zero_of_paramVariation x v fun γ => congrFun (congrArg Subtype.val hv) γ

theorem tangentCocycle_apply {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : V → (π →* G)} (hψ : IsLocalParametrization 𝓘(ℝ, E) ψ) (x : V)
    (v : EuclideanSpace ℝ (Fin n)) (γ : π) :
    tangentCocycle hψ x v γ = show E from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E)
      (fun y => ψ y γ * (ψ x γ)⁻¹) x v := by
  have h := hψ.contMDiffAt_extendParam γ x
  have hg : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞
      (fun z => extendParam ψ z γ * (extendParam ψ x γ)⁻¹) x := h.mul contMDiffAt_const
  have h1 := DFunLike.congr_fun (mfderiv_mul_inv_eq_rightLogDeriv 𝓘(ℝ, E) h) v
  have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I'' := 𝓘(ℝ, E)) x
    (hg.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
  rw [mfderiv_opens_val] at h2
  exact (h1.symm.trans h2.symm).trans (congrArg (fun f : V → G =>
    @id E (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) f x v))
      (funext fun y => by simp only [Function.comp_apply, extendParam_coe]))

/-- A representation is a simple point exactly when a parametrisation passes through it whose
dimension is that of the Zariski tangent space. -/
theorem isSmoothPoint_iff_finrank [FiniteDimensional ℝ E] [Group.FG π] (φ : π →* G) :
    IsSmoothPoint 𝓘(ℝ, E) φ ↔ ∃ (n : ℕ) (V : Opens (EuclideanSpace ℝ (Fin n)))
      (ψ : V → (π →* G)), IsLocalParametrization 𝓘(ℝ, E) ψ ∧ φ ∈ Set.range ψ ∧
        n = finrank ℝ (cocycles₁ (Rep.of ((adRepresentation 𝓘(ℝ, E) G).comp φ))) := by
  have := finite_cocycles (E := E) φ
  constructor
  · rintro ⟨n, V, ψ, hψ, x, rfl, hx⟩
    refine ⟨n, V, ψ, hψ, ⟨x, rfl⟩, ?_⟩
    have hs : Function.Surjective (tangentCocycle hψ x) := fun u => by
      obtain ⟨v, hv⟩ := hx u fun a b => ((mem_cocycles₁_iff _).1 u.2 a b).trans (add_comm _ _)
      exact ⟨v, cocycles₁_ext fun γ => (tangentCocycle_apply hψ x v γ).trans (hv γ).symm⟩
    simpa using (LinearEquiv.ofBijective _ ⟨injective_tangentCocycle hψ x, hs⟩).finrank_eq
  · rintro ⟨n, V, ψ, hψ, ⟨x, rfl⟩, hn⟩
    refine ⟨n, V, ψ, hψ, x, rfl, fun u hu => ?_⟩
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa using hn)).1 (injective_tangentCocycle hψ x)
      ⟨u, (mem_cocycles₁_iff _).2 fun a b => (hu a b).trans (add_comm _ _)⟩
    exact ⟨v, fun γ => (congrArg (fun w => w.1 γ) hv).symm.trans (tangentCocycle_apply hψ x v γ)⟩

/-- **Simple points.** For a closed surface of genus at least two and a compact connected group the
simple points are the representations whose infinitesimal centraliser is the centre. -/
theorem isSmoothPoint_iff_mem_minimal [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G]
    [ConnectedSpace G] {g : ℕ} (hg : 2 ≤ g) (e : π ≃* SurfaceGroup g) (φ : π →* G) :
    IsSmoothPoint 𝓘(ℝ, E) φ ↔ φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π :=
  Checks.isSmoothPoint_iff_mem_minimalInfinitesimalCentralizer hg e φ

end SimplePoint

section Singular

open TopologicalSpace Filter Goldman.CommutingPairs

/-- The group `ℤ × ℤ`, the fundamental group of the torus. -/
abbrev TorusGroup : Type := Multiplicative (ℤ × ℤ)

/-- The first generator of `ℤ × ℤ`. -/
abbrev genA : TorusGroup := Multiplicative.ofAdd (1, 0)

/-- The second generator of `ℤ × ℤ`. -/
abbrev genB : TorusGroup := Multiplicative.ofAdd (0, 1)

theorem torusGroup_eq (γ : TorusGroup) : γ = genA ^ γ.toAdd.1 * genB ^ γ.toAdd.2 := by
  apply Multiplicative.toAdd.injective
  ext <;> simp

/-- The representation of `ℤ × ℤ` with two commuting units as values at the generators. -/
def pairRep (a b : ℍ[ℝ]ˣ) (h : Commute a b) : TorusGroup →* ℍ[ℝ]ˣ where
  toFun γ := a ^ γ.toAdd.1 * b ^ γ.toAdd.2
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    exact (((h.zpow_zpow _ _).symm).mul_mul_mul_comm _ _).symm

open Classical in
/-- The representation with a pair of quaternions as values, trivial where there is none. -/
def repOfPair (z : ℍ[ℝ] × ℍ[ℝ]) : TorusGroup →* ℍ[ℝ]ˣ :=
  if h : z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 * z.2 = z.2 * z.1 then
    pairRep (Units.mk0 z.1 h.1) (Units.mk0 z.2 h.2.1) (Units.ext h.2.2)
  else 1

theorem eventually_pair :
    ∀ᶠ z in 𝓝[commutingPairs] ((1 : ℍ[ℝ]), (1 : ℍ[ℝ])),
      z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 * z.2 = z.2 * z.1 := by
  filter_upwards [nhdsWithin_le_nhds ((isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const) |>.mem_nhds
      (show ((1 : ℍ[ℝ]), (1 : ℍ[ℝ])) ∈ {z : ℍ[ℝ] × ℍ[ℝ] | z.1 ≠ 0} ∩ {z | z.2 ≠ 0} from
        ⟨one_ne_zero, one_ne_zero⟩)), self_mem_nhdsWithin] with z hz hc
  exact ⟨hz.1, hz.2, hc⟩

theorem tendsto_repOfPair :
    Tendsto repOfPair (𝓝[commutingPairs] ((1 : ℍ[ℝ]), (1 : ℍ[ℝ])))
      (@nhds _ (homTopology TorusGroup ℍ[ℝ]ˣ) 1) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  intro γ
  rw [Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff]
  have h1 : Tendsto (fun z : ℍ[ℝ] × ℍ[ℝ] => z.1 ^ γ.toAdd.1 * z.2 ^ γ.toAdd.2)
      (𝓝[commutingPairs] ((1 : ℍ[ℝ]), (1 : ℍ[ℝ]))) (𝓝 1) := by
    have h : ContinuousAt (fun z : ℍ[ℝ] × ℍ[ℝ] => z.1 ^ γ.toAdd.1 * z.2 ^ γ.toAdd.2)
        ((1 : ℍ[ℝ]), (1 : ℍ[ℝ])) :=
      (continuousAt_fst.zpow₀ _ (Or.inl one_ne_zero)).mul
        (continuousAt_snd.zpow₀ _ (Or.inl one_ne_zero))
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  refine Tendsto.congr' ?_ (by simpa using h1)
  filter_upwards [eventually_pair] with z hz
  simp [repOfPair, dif_pos hz, pairRep, Units.val_zpow_eq_zpow_val]

/-- The representations of `ℤ × ℤ` in the quaternions are commuting pairs, and their space is
singular at the trivial one. -/
theorem not_isSmoothPoint_trivial : ¬ IsSmoothPoint 𝓘(ℝ, ℍ[ℝ]) (1 : TorusGroup →* ℍ[ℝ]ˣ) := by
  classical
  rintro ⟨n, V, ψ, hψ, x₀, hx₀, -⟩
  let _ := homTopology TorusGroup ℍ[ℝ]ˣ
  let G : TorusGroup → EuclideanSpace ℝ (Fin n) → ℍ[ℝ] := fun γ x =>
    if h : x ∈ V then (ψ ⟨x, h⟩ γ : ℍ[ℝ]) else 1
  have hG : ∀ γ (x : V), G γ x.1 = (ψ x γ : ℍ[ℝ]) := fun γ x => dif_pos x.2
  have hsmooth : ∀ γ, ContDiffAt ℝ ∞ (G γ) x₀.1 := fun γ => by
    refine contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 ?_)
    rw [show (fun x : V => G γ x.1) = Units.val ∘ fun x : V => ψ x γ from funext (hG γ)]
    exact (Units.contMDiff_val.comp (hψ.contMDiff γ)).contMDiffAt
  have hdiff : ∀ γ, HasFDerivAt (G γ) (fderiv ℝ (G γ) x₀.1) x₀.1 := fun γ =>
    ((hsmooth γ).differentiableAt (by simp)).hasFDerivAt
  have hprod : ∀ a b v, fderiv ℝ (G (a * b)) x₀.1 v =
      G a x₀.1 * fderiv ℝ (G b) x₀.1 v + fderiv ℝ (G a) x₀.1 v * G b x₀.1 := fun a b v => by
    have he : G (a * b) = fun x => G a x * G b x := funext fun x => by
      by_cases h : x ∈ V <;> simp [G, h]
    rw [he, (show HasFDerivAt (fun x => G a x * G b x) _ x₀.1 from (hdiff a).mul' (hdiff b)).fderiv]
    simp
  have hone : G 1 = fun _ => 1 := funext fun x => by by_cases h : x ∈ V <;> simp [G, h]
  have hinj : Function.Injective (fderiv ℝ (fun x => (G genA x, G genB x)) x₀.1) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hψ.immersion x₀ v fun γ => ?_
    rw [((hdiff genA).prodMk (hdiff genB)).fderiv] at hv
    let K : Subgroup TorusGroup :=
      { carrier := {γ | fderiv ℝ (G γ) x₀.1 v = 0}
        one_mem' := by simp [hone]
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          simp [hprod, ha, hb]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          have h := hprod a a⁻¹ v
          rw [mul_inv_cancel, hone, ha, zero_mul, add_zero, hG] at h
          simpa using h.symm }
    have hγ : γ ∈ K := by
      rw [torusGroup_eq γ]
      exact K.mul_mem (K.zpow_mem (congrArg Prod.fst hv) _) (K.zpow_mem (congrArg Prod.snd hv) _)
    have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℍ[ℝ])) x₀ (g := (Units.val : ℍ[ℝ]ˣ → ℍ[ℝ]))
      (f := fun x : V => ψ x γ) (Units.contMDiff_val.mdifferentiable one_ne_zero _)
      ((hψ.contMDiff γ).mdifferentiable (by simp) x₀) v
    have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (I'' := 𝓘(ℝ, ℍ[ℝ])) x₀
      (g := G γ) (f := (Subtype.val : V → _))
      (mdifferentiableAt_iff_differentiableAt.2 (hdiff γ).differentiableAt)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv,
      show G γ ∘ (Subtype.val : V → _) = Units.val ∘ fun x : V => ψ x γ from funext (hG γ),
      h1] at h2
    exact (mfderiv_val_apply (R := ℍ[ℝ]) (ψ x₀ γ) _).symm.trans (h2.trans hγ)
  refine false_of_covering ((hsmooth genA).prodMk (hsmooth genB)) hinj
    (Prod.ext (by simp [hG, hx₀]) (by simp [hG, hx₀]))
    (Eventually.of_forall fun x => ?_) fun W hW => ?_
  · by_cases h : x ∈ V
    · show G genA x * G genB x = G genB x * G genA x
      simp [G, h, ← Units.val_mul, ← map_mul, mul_comm]
    · simp [commutingPairs, G, h]
  · have hW' : ψ '' (Subtype.val ⁻¹' W) ∈ 𝓝 (1 : TorusGroup →* ℍ[ℝ]ˣ) := by
      rw [← hx₀]
      exact (hψ.isEmbedding.toIsInducing.isOpenMap hψ.isOpen_range).image_mem_nhds
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hW)
    rw [show (G genA x₀.1, G genB x₀.1) = ((1 : ℍ[ℝ]), (1 : ℍ[ℝ])) from
      Prod.ext (by simp [hG, hx₀]) (by simp [hG, hx₀])]
    filter_upwards [tendsto_repOfPair.eventually hW', eventually_pair] with z hz hz'
    obtain ⟨x, hx, hxz⟩ := hz
    refine ⟨x.1, hx, ?_⟩
    simp [hG, hxz, repOfPair, dif_pos hz', pairRep]

end Singular

section Quotient

open TopologicalSpace

theorem conj_comp_real {π : Type*} [Group π] (g : ℝˣ) (φ : π →* ℝˣ) :
    (MulAut.conj g).toMonoidHom.comp φ = φ :=
  MonoidHom.ext fun γ => by simp

/-- The positive representations of `ℤ` have the line as smooth quotient. -/
theorem isSmoothQuotient_logGen : IsSmoothQuotient 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) positiveReps logGen :=
  RealLine.isSmoothQuotient_logGen

open NonrealQuaternion in
/-- The representations of `ℤ` by quaternions that are not real have the upper half plane as smooth
quotient, by the real part and the squared norm of the imaginary part: the orbits are spheres and
the projection is a submersion of a four-dimensional space onto a plane. -/
theorem isSmoothQuotient_nonreal :
    IsSmoothQuotient 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) nonreal invariants :=
  ⟨isOpen_nonreal, fun g _ h => NonrealQuaternion.conj_mem g h,
    fun φ _ => isSmoothPoint_quaternion φ, surjective_invariants, invariants_eq_iff,
    fun _ _ ψ hψ => ⟨contMDiff_invariants hψ.contMDiff fun x => (ψ x).2, fun x =>
      mfderiv_invariants_surjective hψ.contMDiff hψ.isEmbedding hψ.isOpen_range hψ.immersion
        (fun x => (ψ x).2) x⟩⟩

/-- The cube of the logarithm separates the points but is no submersion. -/
theorem not_isSmoothQuotient_cube :
    ¬ IsSmoothQuotient 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) positiveReps fun φ => logGen φ ^ 3 := by
  intro h
  let ψ : line₁ → positiveReps := fun x => ⟨posParam x, range_posParam ▸ ⟨x, rfl⟩⟩
  let x₀ : line₁ := ⟨0, trivial⟩
  obtain ⟨v, hv⟩ := (h.submersion 1 line₁ ψ isLocalParametrization_posParam).2 x₀
    (show TangentSpace 𝓘(ℝ, ℝ) _ from (1 : ℝ))
  have hf : ((fun φ => logGen φ ^ 3) ∘ ψ) = (fun s : ℝ => s ^ 3) ∘ fun y : line₁ => y.1 0 :=
    funext fun y => by simp [ψ, logGen, posParam, logUnit_expUnit]
  rw [hf, mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ)) x₀ (by fun_prop : DifferentiableAt ℝ
    (fun s : ℝ => s ^ 3) (x₀.1 0)).mdifferentiableAt
    (contMDiff_coord.mdifferentiable (by simp) x₀)] at hv
  rw [mfderiv_eq_fderiv, show x₀.1 0 = 0 from rfl,
    (hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt.fderiv] at hv
  simp at hv
  exact one_ne_zero (α := ℝ) hv.symm

/-- A single representation has no smooth quotient, as it is not an open set. -/
theorem not_isSmoothQuotient_point :
    ¬ IsSmoothQuotient 𝓘(ℝ, ℝ) (𝓡 0) ({1} : Set (Multiplicative ℤ →* ℝˣ))
      fun _ => (0 : EuclideanSpace ℝ (Fin 0)) :=
  fun h => not_isOpen_singleton_rep 1 h.isOpen

/-- A quotient map takes conjugate representations to one point. -/
theorem apply_conj {π G : Type*} [Group π] [TopologicalSpace G] [ChartedSpace ℝ G] [Group G]
    [LieGroup 𝓘(ℝ, ℝ) ∞ G]
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M] [IsManifold 𝓘(ℝ, ℝ) ∞ M] [T2Space M]
    {U : Set (π →* G)} {p : U → M}
    (h : IsSmoothQuotient 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) U p) (g : G) (φ : U) :
    p ⟨(MulAut.conj g).toMonoidHom.comp φ.1, h.conj_mem g φ.1 φ.2⟩ = p φ :=
  ((h.eq_iff φ ⟨_, h.conj_mem g φ.1 φ.2⟩).2 ⟨g, rfl⟩).symm

/-- A single transposition is an open set of representations of `ℤ` in the discrete permutations
of three points, but conjugation moves it: it has no smooth quotient. -/
theorem not_isSmoothQuotient_transposition :
    letI := PermThree.discreteTop
    letI := PermThree.pointCharts
    haveI := PermThree.lieGroup_point
    ¬ IsSmoothQuotient 𝓘(ℝ, PermThree.E₀) 𝓘(ℝ, PermThree.E₀) {PermThree.transposition}
      fun _ => (0 : PermThree.E₀) := by
  intro h
  let _ := PermThree.discreteTop
  let _ := PermThree.pointCharts
  have := PermThree.lieGroup_point
  have h1 := DFunLike.congr_fun
    (Set.mem_singleton_iff.1 (h.conj_mem (Equiv.swap 1 2) _ rfl)) gen
  simp [PermThree.transposition, gen] at h1
  exact absurd h1 (by decide)

/-- The three representations of `ℤ` by a transposition of three points, which conjugation permutes
transitively, have the point as smooth quotient. -/
theorem isSmoothQuotient_transpositions :
    letI := PermThree.discreteTop
    letI := PermThree.pointCharts
    haveI := PermThree.lieGroup_point
    IsSmoothQuotient 𝓘(ℝ, PermThree.E₀) 𝓘(ℝ, PermThree.E₀)
      {φ : Multiplicative ℤ →* PermThree.S₃ | Equiv.Perm.sign (φ gen) = -1}
      fun _ => (0 : PermThree.E₀) := by
  let _ := PermThree.discreteTop
  let _ := PermThree.pointCharts
  have := PermThree.lieGroup_point
  let _ := homTopology (Multiplicative ℤ) PermThree.S₃
  have hd : DiscreteTopology (Multiplicative ℤ →* PermThree.S₃) := PermThree.discreteTopology_reps
  have hsub : Subsingleton PermThree.E₀ := inferInstance
  refine ⟨isOpen_discrete _, fun g φ hφ => ?_, fun φ _ => ?_,
    fun x => ⟨⟨PermThree.transposition, ?_⟩, Subsingleton.elim _ _⟩,
    fun φ φ' => ⟨fun _ => ?_, fun _ => rfl⟩,
    fun n V ψ _ => ⟨contMDiff_const, fun x y => ⟨0, Subsingleton.elim (α := PermThree.E₀) _ _⟩⟩⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simpa [h] using hφ
  · refine ⟨0, ⊤, fun _ => φ,
      ⟨Topology.IsEmbedding.of_subsingleton _, isOpen_discrete _, fun γ => contMDiff_const,
        fun x v _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
      ⟨0, trivial⟩, rfl, fun u _ => ⟨0, fun γ => Subsingleton.elim (α := PermThree.E₀) _ _⟩⟩
  · simp [PermThree.transposition, ofGen, gen]
  · obtain ⟨g, hg⟩ : ∃ g : PermThree.S₃, g * φ.1 gen * g⁻¹ = φ'.1 gen :=
      (by decide : ∀ a b : PermThree.S₃, Equiv.Perm.sign a = -1 → Equiv.Perm.sign b = -1 →
        ∃ g : PermThree.S₃, g * a * g⁻¹ = b) _ _ φ.2 φ'.2
    refine ⟨g, ?_⟩
    rw [← ofGen_apply_gen ((MulAut.conj g).toMonoidHom.comp φ.1), ← ofGen_apply_gen φ'.1]
    exact congrArg ofGen hg

/-- A quotient map is onto: a constant map of the transpositions of three points, which are
conjugate, to a discrete manifold with more than one point is none. -/
theorem not_isSmoothQuotient_const :
    letI := PermThree.discreteTop
    letI := PermThree.pointCharts
    haveI := PermThree.lieGroup_point
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace PermThree.E₀ M]
      [IsManifold 𝓘(ℝ, PermThree.E₀) ∞ M] [T2Space M] [Nontrivial M] (x : M),
      ¬ IsSmoothQuotient 𝓘(ℝ, PermThree.E₀) 𝓘(ℝ, PermThree.E₀)
        {φ : Multiplicative ℤ →* PermThree.S₃ | Equiv.Perm.sign (φ gen) = -1} fun _ => x := by
  intro M _ _ _ _ _ x h
  let _ := PermThree.discreteTop
  let _ := PermThree.pointCharts
  have := PermThree.lieGroup_point
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨φ, hφ⟩ := h.surjective y
  exact hy hφ.symm

/-- In discrete permutations no representation of infinitely many free generators is a smooth
point, so their space has no smooth quotient. -/
theorem not_isSmoothQuotient_infinite :
    letI := PermThree.discreteTop
    letI := PermThree.pointCharts
    haveI := PermThree.lieGroup_point
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace PermThree.E₀ M]
      [IsManifold 𝓘(ℝ, PermThree.E₀) ∞ M] [T2Space M]
      (p : ↥(Set.univ : Set (FreeGroup ℕ →* PermThree.S₃)) → M),
      ¬ IsSmoothQuotient 𝓘(ℝ, PermThree.E₀) 𝓘(ℝ, PermThree.E₀) Set.univ p := by
  intro M _ _ _ _ p h
  let _ := PermThree.discreteTop
  let _ := PermThree.pointCharts
  have := PermThree.lieGroup_point
  obtain ⟨n, V, ψ, hψ, hr⟩ := h.isSmoothPoint 1 (Set.mem_univ _)
  obtain ⟨x, hx, -⟩ := hr
  have hn : Subsingleton (EuclideanSpace ℝ (Fin n)) := subsingleton_of_forall_eq 0 fun v =>
    hψ.immersion x v fun γ => Subsingleton.elim (α := PermThree.E₀) _ _
  have hV : ∀ y : V, y = x := fun y => Subtype.ext (Subsingleton.elim _ _)
  have ho := hψ.isOpen_range
  rw [show Set.range ψ = {ψ x} from Set.eq_singleton_iff_unique_mem.2
    ⟨⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; rw [hV y]⟩] at ho
  exact PermThree.not_isOpen_singleton_free _ ho

/-- Conjugate representations have one image: where conjugation moves points a one-to-one map is
no quotient. -/
theorem not_isSmoothQuotient_injective :
    letI := PermThree.discreteTop
    letI := PermThree.pointCharts
    haveI := PermThree.lieGroup_point
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace PermThree.E₀ M]
      [IsManifold 𝓘(ℝ, PermThree.E₀) ∞ M] [T2Space M]
      (p : ↥(Set.univ : Set (Multiplicative ℤ →* PermThree.S₃)) → M), Function.Injective p →
      ¬ IsSmoothQuotient 𝓘(ℝ, PermThree.E₀) 𝓘(ℝ, PermThree.E₀) Set.univ p := by
  intro M _ _ _ _ p hp h
  let _ := PermThree.discreteTop
  let _ := PermThree.pointCharts
  have := PermThree.lieGroup_point
  have h1 := hp ((h.eq_iff ⟨PermThree.transposition, trivial⟩
    ⟨_, h.conj_mem (Equiv.swap 1 2) _ trivial⟩).2 ⟨_, rfl⟩)
  have h2 := DFunLike.congr_fun (congrArg Subtype.val h1) gen
  simp [PermThree.transposition, gen] at h2
  exact absurd h2 (by decide)

open AffineMaps in
/-- In the affine group of the line the non-trivial representations of `ℤ` have no smooth quotient:
for `s ≠ 0` the maps `t ↦ e ^ s * t ± 1` are conjugate, so a continuous map to a Hausdorff space
that is constant on the orbits identifies the translations by `1` and `-1`, which are not
conjugate. -/
theorem not_isSmoothQuotient_affine {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (J : ModelWithCorners ℝ EM HM) {M : Type*}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [T2Space M]
    (p : nontrivialReps → M) : ¬ IsSmoothQuotient 𝓘(ℝ, ℝ × ℝ) J nontrivialReps p := by
  intro h
  let ψ : puncturedPlane → nontrivialReps := fun x => ⟨pairParam x, range_pairParam ▸ ⟨x, rfl⟩⟩
  have hc : Continuous (p ∘ ψ) :=
    (h.submersion 2 puncturedPlane ψ isLocalParametrization_pairParam).1.continuous
  let v : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun b s => WithLp.toLp 2 ![s, b]
  have hv : ∀ {b : ℝ}, b ≠ 0 → ∀ s, v b s ∈ puncturedPlane := fun hb s h0 =>
    hb (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h0)
  let f : ∀ b : ℝ, b ≠ 0 → ℝ → M := fun b hb s => (p ∘ ψ) ⟨v b s, hv hb s⟩
  have hf : ∀ b hb, Continuous (f b hb) := fun b hb => hc.comp <| Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      exacts [continuous_id, continuous_const])) _
  have h1 : (-1 : ℝ) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have e : f 1 one_ne_zero = f (-1) h1 := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (hf 1 one_ne_zero) (hf (-1) h1)
      fun s hs => ?_
    obtain ⟨g, hg⟩ := exists_conj hs
    refine (h.eq_iff _ _).2 ⟨g, MonoidHom.ext_mint ?_⟩
    exact (congrArg (fun a => g * a * g⁻¹) (pairParam_gen _)).trans
      (hg.trans (pairParam_gen ⟨v (-1) s, hv h1 s⟩).symm)
  obtain ⟨g, hg⟩ := (h.eq_iff _ _).1 (congrFun e 0)
  refine not_conj g (Eq.trans ?_ ((DFunLike.congr_fun hg gen).trans (pairParam_gen _)))
  exact (congrArg (fun a => g * a * g⁻¹) (pairParam_gen ⟨v 1 0, hv one_ne_zero 0⟩)).symm

/-- The projection to a smooth quotient is continuous. -/
theorem continuous_of_isSmoothQuotient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {π : Type} [Group π] {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} {M : Type*}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [T2Space M]
    {U : Set (π →* G)} {p : U → M} (h : IsSmoothQuotient 𝓘(ℝ, E) J U p) :
    letI := homTopology π G
    Continuous p := by
  let _ := homTopology π G
  refine continuous_iff_continuousAt.2 fun φ => ?_
  obtain ⟨n, V, ρ, hρ, x, hx, -⟩ := h.isSmoothPoint φ.1 φ.2
  obtain ⟨V', ψ, y, hψ, hy⟩ := hρ.exists_restrict h.isOpen x (hx.symm ▸ φ.2)
  obtain rfl : ψ y = φ := Subtype.ext (hy.trans hx)
  have hemb : Topology.IsOpenEmbedding ψ :=
    Topology.IsOpenEmbedding.of_comp ψ h.isOpen.isOpenEmbedding_subtypeVal
      ⟨hψ.isEmbedding, hψ.isOpen_range⟩
  exact hemb.continuousAt_iff.1 (h.submersion n V' ψ hψ).1.continuous.continuousAt

section Unique

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type} [TopologicalSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {U : Set (π →* G)}
  {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M] [T2Space M] {p : U → M}

/-- A smooth quotient carries the quotient topology. -/
theorem isOpenQuotientMap_of_isSmoothQuotient
    (hp : IsSmoothQuotient 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) U p) :
    letI := homTopology π G
    IsOpenQuotientMap p :=
  Checks.SmoothQuotient.isOpenQuotientMap hp

/-- The smooth structure of the quotient is unique: two smooth quotients of the same set are
diffeomorphic by exactly one map compatible with the projections. -/
theorem existsUnique_diffeomorph {d' : ℕ} {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin d')) M'] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d')) ∞ M']
    [T2Space M'] {p' : U → M'}
    (hp : IsSmoothQuotient 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) U p)
    (hp' : IsSmoothQuotient 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d')) U p') :
    ∃! Φ : M ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, EuclideanSpace ℝ (Fin d'))⟯ M',
      ∀ φ, Φ (p φ) = p' φ :=
  Checks.existsUnique_diffeomorph_of_isSmoothQuotient hp hp'

/-- For a closed surface of genus at least two and a compact connected group the stabilisers of the
points above a smooth quotient are as small as they can be: discrete modulo the centre. -/
theorem subset_minimal_of_isSmoothQuotient [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G]
    [ConnectedSpace G] {g : ℕ} (hg : 2 ≤ g) (e : π ≃* SurfaceGroup g)
    (hp : IsSmoothQuotient 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) U p) :
    U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π :=
  fun φ hφ => (isSmoothPoint_iff_mem_minimal hg e φ).1 (hp.isSmoothPoint φ hφ)

end Unique

end Quotient

section Proper

/-- The conjugation action modulo the centre is continuous. -/
theorem continuous_conjModCenter {π G : Type*} [Group π] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Set (π →* G)}
    (h : ∀ (q : G ⧸ Subgroup.center G), ∀ φ ∈ U, conjModCenter q φ ∈ U) :
    letI := homTopology π G
    Continuous fun x : (G ⧸ Subgroup.center G) × U =>
      (⟨conjModCenter x.1 x.2.1, h x.1 x.2.1 x.2.2⟩ : U) := by
  let _ := homTopology π G
  refine continuous_induced_rng.2 ?_
  show Continuous fun x : (G ⧸ Subgroup.center G) × U => conjModCenter x.1 x.2.1
  refine (QuotientGroup.isOpenQuotientMap_mk.prodMap
    IsOpenQuotientMap.id).isQuotientMap.continuous_iff.2 ?_
  refine (continuous_iff_apply _).2 fun γ => ?_
  show Continuous fun z : G × U => z.1 * z.2.1 γ * z.1⁻¹
  have hv : Continuous fun z : G × U => (z.2.1 : π → G) :=
    (continuous_induced_dom (f := fun φ : π →* G => (φ : π → G))).comp
      ((continuous_subtype_val (p := fun φ => φ ∈ U)).comp continuous_snd)
  exact (continuous_fst.mul
    ((continuous_apply (A := fun _ : π => G) γ).comp hv)).mul continuous_fst.inv

/-- A free action of a compact `G ⧸ Z(G)` is proper. -/
theorem actsFreelyProperly_of_compact {π G : Type*} [Group π] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace (G ⧸ Subgroup.center G)]
    {U : Set (π →* G)} (hinv : ∀ g : G, ∀ φ ∈ U, (MulAut.conj g).toMonoidHom.comp φ ∈ U)
    (hfree : ∀ g : G, ∀ φ ∈ U, (MulAut.conj g).toMonoidHom.comp φ = φ → g ∈ Subgroup.center G) :
    ActsFreelyProperlyModCenter U := by
  have h : ∀ (q : G ⧸ Subgroup.center G), ∀ φ ∈ U, conjModCenter q φ ∈ U := fun q φ hφ => by
    induction q using QuotientGroup.induction_on with | H g => exact hinv g φ hφ
  refine ⟨h, hfree, ?_⟩
  let _ := homTopology π G
  have : T2Space (π →* G) :=
    Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, DFunLike.coe_injective⟩
  exact isProperMap_of_comp_of_t2 (g := Prod.snd)
    ((continuous_conjModCenter h).prodMk continuous_snd) continuous_snd
    isProperMap_snd_of_compactSpace

/-- On the positive representations in `ℝˣ` the trivial action is free and proper. -/
theorem actsFreelyProperly_positive : ActsFreelyProperlyModCenter positiveReps := by
  have : Subsingleton (ℝˣ ⧸ Subgroup.center ℝˣ) := QuotientGroup.subsingleton_iff.2
    (Subgroup.eq_top_iff' _ |>.2 fun a => Subgroup.mem_center_iff.2 fun b => mul_comm b a)
  exact actsFreelyProperly_of_compact (fun g φ h => by rwa [conj_comp_real])
    fun g φ _ _ => Subgroup.mem_center_iff.2 fun b => mul_comm b g

/-- The representations of the free group on two letters in `ℍˣ` with non-commuting values at
the letters. -/
def noncommutingPairs : Set (FreeGroup (Fin 2) →* ℍ[ℝ]ˣ) :=
  {φ | φ (FreeGroup.of 0) * φ (FreeGroup.of 1) ≠ φ (FreeGroup.of 1) * φ (FreeGroup.of 0)}

theorem compactSpace_quotient_center : CompactSpace (ℍ[ℝ]ˣ ⧸ Subgroup.center ℍ[ℝ]ˣ) := by
  have : ProperSpace ℍ[ℝ] := FiniteDimensional.proper_rclike ℝ ℍ[ℝ]
  have hne : ∀ q : Metric.sphere (0 : ℍ[ℝ]) 1, (q : ℍ[ℝ]) ≠ 0 := fun q =>
    ne_zero_of_mem_unit_sphere q
  let f : Metric.sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]ˣ ⧸ Subgroup.center ℍ[ℝ]ˣ := fun q =>
    QuotientGroup.mk (Units.mk0 (q : ℍ[ℝ]) (hne q))
  have hf : Continuous f := continuous_quotient_mk'.comp
    (Units.isOpenEmbedding_val.toIsInducing.continuous_iff.2 continuous_subtype_val)
  have : CompactSpace (Metric.sphere (0 : ℍ[ℝ]) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  refine ⟨?_⟩
  rw [← Set.range_eq_univ.2 (show Function.Surjective f from fun c => ?_)]
  · exact isCompact_range hf
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  have ha : ‖(a : ℍ[ℝ])‖ ≠ 0 := norm_ne_zero_iff.2 a.ne_zero
  refine ⟨⟨‖(a : ℍ[ℝ])‖⁻¹ • (a : ℍ[ℝ]), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha]⟩, ?_⟩
  refine QuotientGroup.eq.2 (Subgroup.mem_center_iff.2 fun b => Units.ext ?_)
  have h : (‖(a : ℍ[ℝ])‖⁻¹ • (a : ℍ[ℝ]))⁻¹ * (a : ℍ[ℝ]) = ((‖(a : ℍ[ℝ])‖ : ℝ) : ℍ[ℝ]) := by
    refine (inv_mul_eq_iff_eq_mul₀ (smul_ne_zero (inv_ne_zero ha) a.ne_zero)).2 ?_
    rw [smul_mul_assoc, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, smul_smul,
      inv_mul_cancel₀ ha, one_smul]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, h]
  exact (Quaternion.coe_commutes _ _).symm

/-- Two quaternions that commute with a non-real one commute with each other. -/
theorem commute_of_commute_nonreal {a b c : ℍ[ℝ]} (ha : a ≠ (a.re : ℍ[ℝ])) (hb : Commute a b)
    (hc : Commute a c) : Commute b c := by
  have hb1 := congrArg QuaternionAlgebra.imI hb.eq
  have hb2 := congrArg QuaternionAlgebra.imJ hb.eq
  have hb3 := congrArg QuaternionAlgebra.imK hb.eq
  have hc1 := congrArg QuaternionAlgebra.imI hc.eq
  have hc2 := congrArg QuaternionAlgebra.imJ hc.eq
  have hc3 := congrArg QuaternionAlgebra.imK hc.eq
  simp at hb1 hb2 hb3 hc1 hc2 hc3
  have h0 : a.imI ≠ 0 ∨ a.imJ ≠ 0 ∨ a.imK ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact ha (by ext <;> simp [h.1, h.2.1, h.2.2])
  show b * c = c * b
  rcases h0 with h | h | h <;> ext <;> simp <;>
    refine mul_left_cancel₀ h ?_ <;> grind

/-- The units of the quaternions act freely and properly modulo the real ones on the
non-commuting pairs; this contains `(i, j)`, and `i` is not central. -/
theorem actsFreelyProperly_noncommuting :
    ActsFreelyProperlyModCenter noncommutingPairs ∧
      FreeGroup.lift ![unitI, unitJ] ∈ noncommutingPairs ∧
        unitI ∉ Subgroup.center ℍ[ℝ]ˣ := by
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hij : unitI * unitJ ≠ unitJ * unitI := fun h => by
    have h2 := congrArg (fun u : ℍ[ℝ]ˣ => (u : ℍ[ℝ]).imK) h
    simp [hi, hj] at h2
    norm_num at h2
  refine ⟨?_, by simpa [noncommutingPairs] using hij,
    fun h => hij (Subgroup.mem_center_iff.1 h unitJ).symm⟩
  have := compactSpace_quotient_center
  refine actsFreelyProperly_of_compact (fun g φ hφ h => hφ ?_) fun g φ hφ hfix => ?_
  · simpa using h
  have hc : ∀ i, Commute ((g : ℍ[ℝ]ˣ) : ℍ[ℝ]) (φ (FreeGroup.of i) : ℍ[ℝ]ˣ) := fun i => by
    have h := DFunLike.congr_fun hfix (FreeGroup.of i)
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h
    show ((g : ℍ[ℝ]ˣ) : ℍ[ℝ]) * (φ (FreeGroup.of i) : ℍ[ℝ]ˣ) = _
    rw [← Units.val_mul, h, Units.val_mul]
  refine Subgroup.mem_center_iff.2 fun b => Units.ext ?_
  suffices hg : ((g : ℍ[ℝ]ˣ) : ℍ[ℝ]) = (((g : ℍ[ℝ]ˣ) : ℍ[ℝ]).re : ℍ[ℝ]) by
    rw [Units.val_mul, Units.val_mul, hg]
    exact (Quaternion.coe_commutes _ _).symm
  by_contra hne
  exact hφ (Units.ext (commute_of_commute_nonreal hne (hc 0) (hc 1)))

/-- The trivial representation in the quaternions is no free point. -/
theorem not_actsFreelyProperly_trivial :
    ¬ ActsFreelyProperlyModCenter ({1} : Set (Multiplicative ℤ →* ℍ[ℝ]ˣ)) := fun ⟨_, h, _⟩ => by
  have h1 := Subgroup.mem_center_iff.1
    (h unitI 1 rfl (MonoidHom.ext fun γ => by simp)) unitJ
  have h2 := congrArg (fun u : ℍ[ℝ]ˣ => (u : ℍ[ℝ]).imK) h1
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  simp [hi, hj] at h2
  norm_num at h2

/-- The adjacent transpositions as a representation of the free group on `ℕ`. -/
def transpositions : FreeGroup ℕ →* Equiv.Perm ℕ :=
  FreeGroup.lift fun n => Equiv.swap n (n + 1)

theorem transpositions_mem : transpositions ∈ freeReps := by
  intro g hg
  have hn : ∀ n, Equiv.swap (g n) (g (n + 1)) = Equiv.swap n (n + 1) := fun n => by
    rw [Equiv.swap_apply_apply]
    simpa [transpositions] using DFunLike.congr_fun hg (FreeGroup.of n)
  have hset : ∀ n, (g n = n ∧ g (n + 1) = n + 1) ∨ (g n = n + 1 ∧ g (n + 1) = n) := by
    intro n
    have h1 := Equiv.congr_fun (hn n) (g n)
    rw [Equiv.swap_apply_left] at h1
    have hne : g n ≠ g (n + 1) := g.injective.ne (by omega)
    rcases eq_or_ne (g n) n with h | h
    · left; refine ⟨h, ?_⟩; rw [h, Equiv.swap_apply_left] at h1; exact h1
    rcases eq_or_ne (g n) (n + 1) with h' | h'
    · right; refine ⟨h', ?_⟩; rw [h', Equiv.swap_apply_right] at h1; exact h1
    · rw [Equiv.swap_apply_of_ne_of_ne h h'] at h1; exact absurd h1.symm hne
  have hfix : ∀ n, g n = n := fun n => by
    rcases hset n with h | h <;> rcases hset (n + 1) with h' | h' <;> omega
  rw [show g = 1 from Equiv.ext hfix]
  exact Subgroup.one_mem _

/-- A free action need not be proper: permutations of `ℕ` with the discrete topology. -/
theorem not_actsFreelyProperly_perm :
    letI : TopologicalSpace (Equiv.Perm ℕ) := ⊥
    ¬ ActsFreelyProperlyModCenter freeReps := by
  rintro ⟨h, hfree, hp⟩
  let _ : TopologicalSpace (Equiv.Perm ℕ) := ⊥
  let _ := homTopology (FreeGroup ℕ) (Equiv.Perm ℕ)
  have : DiscreteTopology (Equiv.Perm ℕ) := ⟨rfl⟩
  have : T2Space (FreeGroup ℕ →* Equiv.Perm ℕ) :=
    Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, DFunLike.coe_injective⟩
  let g : ℕ → Equiv.Perm ℕ := fun k => Equiv.swap (k + 1) (k + 2)
  let φ : freeReps := ⟨transpositions, transpositions_mem⟩
  let A : Set (Equiv.Perm ℕ ⧸ Subgroup.center (Equiv.Perm ℕ)) :=
    Set.range fun k => QuotientGroup.mk (g k)
  have hA : IsClosed A := ⟨isOpen_coinduced.2 (isOpen_discrete _)⟩
  have himg := hp.isClosedMap (A ×ˢ {φ}) (hA.prod isClosed_singleton)
  have hlim : Filter.Tendsto (fun k =>
      (⟨conjModCenter (QuotientGroup.mk (g k)) φ.1, h _ _ φ.2⟩ : freeReps)) Filter.atTop (𝓝 φ) := by
    rw [tendsto_subtype_rng, nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
    intro γ
    refine tendsto_nhds_of_eventually_eq ?_
    show ∀ᶠ k in Filter.atTop, g k * transpositions γ * (g k)⁻¹ = transpositions γ
    induction γ using FreeGroup.induction_on with
    | C1 => exact Filter.Eventually.of_forall fun k => by simp
    | of i =>
      filter_upwards [Filter.eventually_gt_atTop i] with k hk
      rw [transpositions, FreeGroup.lift_apply_of, ← Equiv.swap_apply_apply,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    | inv_of i hi =>
      filter_upwards [hi] with k hk
      rw [map_inv]
      conv_rhs => rw [← hk]
      group
    | mul a b ha hb =>
      filter_upwards [ha, hb] with k hk hk'
      conv_rhs => rw [map_mul, ← hk, ← hk']
      rw [map_mul]
      group
  have hmem := himg.mem_of_tendsto (hlim.prodMk_nhds tendsto_const_nhds)
    (Filter.Eventually.of_forall fun k => ⟨(QuotientGroup.mk (g k), φ), ⟨⟨k, rfl⟩, rfl⟩, rfl⟩)
  obtain ⟨⟨q, φ'⟩, ⟨⟨k, rfl⟩, rfl⟩, hq⟩ := hmem
  have hc := hfree (g k) φ.1 φ.2 (congrArg Subtype.val (congrArg Prod.fst hq))
  have h2 := Equiv.congr_fun (Subgroup.mem_center_iff.1 hc (Equiv.swap k (k + 1))) k
  simp [g, Equiv.swap_apply_def] at h2

/-- An effective action need not be free: on all representations of `ℤ` in the permutations of
three points the trivial one is fixed. -/
theorem not_actsFreelyProperly_effective :
    letI := PermThree.discreteTop
    ¬ ActsFreelyProperlyModCenter (Set.univ : Set (Multiplicative ℤ →* PermThree.S₃)) :=
  fun ⟨_, h, _⟩ => PermThree.swap_notMem_center
    (h _ 1 (Set.mem_univ _) (MonoidHom.ext fun γ => by simp))

end Proper

section Noncompact

open Matrix

/-- **Schur's lemma.** A non-zero map from a pair of matrices of size two without a common
eigenvector over `ℂ` to another pair is invertible. -/
theorem det_ne_zero_of_intertwines {A B A' B' h : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : (A * B - B * A).det ≠ 0) (h0 : h ≠ 0) (hA : h * A = A' * h) (hB : h * B = B' * h) :
    h.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 hd
  have key : ∀ w, h *ᵥ w = 0 → ∃ t : ℝ, w = t • v := by
    intro w hw
    have e : v 0 * w 1 = v 1 * w 0 := by
      by_contra he
      refine h0 (ext fun i j => ?_)
      have h1 := congrFun hv0 i
      have h2 := congrFun hw i
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h1 h2
      refine (mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 he)
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · linear_combination w 1 * h1 - v 1 * h2
      · linear_combination v 0 * h2 - w 0 * h1
    have e' : ∀ i j, v i * w j = v j * w i := Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2 ⟨rfl, e⟩, Fin.forall_fin_two.2 ⟨e.symm, rfl⟩⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    refine ⟨w i / v i, funext fun j => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e', mul_comm]
  obtain ⟨s, hs⟩ := key (A *ᵥ v) (by rw [mulVec_mulVec, hA, ← mulVec_mulVec, hv0, mulVec_zero])
  obtain ⟨t, ht⟩ := key (B *ᵥ v) (by rw [mulVec_mulVec, hB, ← mulVec_mulVec, hv0, mulVec_zero])
  refine hAB (exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩)
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hs, ht, mulVec_smul, mulVec_smul, hs, ht,
    smul_comm, sub_self]

/-- Only the scalar matrices commute with both matrices of such a pair. -/
theorem eq_scalar_of_commute {A B h : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : (A * B - B * A).det ≠ 0) (hA : h * A = A * h) (hB : h * B = B * h) :
    h = h 0 0 • 1 := by
  have e : ∀ {C : Matrix (Fin 2) (Fin 2) ℝ}, h * C = C * h → h 0 1 * C 1 0 = C 0 1 * h 1 0 ∧
      h 0 1 * (C 1 1 - C 0 0) = C 0 1 * (h 1 1 - h 0 0) ∧
      h 1 0 * (C 1 1 - C 0 0) = C 1 0 * (h 1 1 - h 0 0) := fun {C} hC => by
    have h1 := congrFun (congrFun hC 0) 0
    have h2 := congrFun (congrFun hC 0) 1
    have h3 := congrFun (congrFun hC 1) 0
    simp only [mul_apply, Fin.sum_univ_two] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨a1, a2, a3⟩ := e hA
  obtain ⟨b1, b2, b3⟩ := e hB
  by_contra hs
  refine hAB ?_
  suffices h0 : A * B - B * A = 0 by simp [h0]
  have hc : h 0 1 ≠ 0 ∨ h 1 0 ≠ 0 ∨ h 1 1 - h 0 0 ≠ 0 := by
    by_contra! hc
    exact hs (by ext i j; fin_cases i <;> fin_cases j <;> simp [hc.1, hc.2.1, sub_eq_zero.1 hc.2.2])
  rcases hc with hc | hc | hc <;> ext i j <;> refine mul_left_cancel₀ hc ?_ <;>
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> grind

open scoped Matrix.Norms.Operator in
/-- The lines of matrices meet a compact set that does not contain `0`. -/
theorem exists_isCompact_scaled : ∃ K : Set (Matrix (Fin 2) (Fin 2) ℝ), IsCompact K ∧ 0 ∉ K ∧
    ∀ A ≠ 0, ∃ t : ℝ, t ≠ 0 ∧ t • A ∈ K := by
  have : ProperSpace (Matrix (Fin 2) (Fin 2) ℝ) := FiniteDimensional.proper_rclike ℝ _
  refine ⟨Metric.sphere 0 1, isCompact_sphere _ _, by simp, fun A hA =>
    ⟨‖A‖⁻¹, inv_ne_zero (norm_ne_zero_iff.2 hA), ?_⟩⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hA)]

open scoped Matrix.Norms.Operator in
theorem isEmbedding_val_GL :
    Topology.IsEmbedding (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  Units.isOpenEmbedding_val.isEmbedding

/-- The general linear group of the plane is not compact modulo its centre. -/
theorem not_compactSpace_quotient_center :
    ¬ CompactSpace (GL (Fin 2) ℝ ⧸ Subgroup.center (GL (Fin 2) ℝ)) := fun _ => by
  let u : ℝ → GL (Fin 2) ℝ := fun t =>
    GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by simp [det_fin_two])
  let f : GL (Fin 2) ℝ ⧸ Subgroup.center (GL (Fin 2) ℝ) → ℝ := fun q =>
    (conjModCenter q (RealLine.ofGen (u 1)) RealLine.gen).1 0 1
  have hf : Continuous f := by
    refine QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 ?_
    show Continuous fun g : GL (Fin 2) ℝ => (g * _ * g⁻¹).1 0 1
    exact (Units.continuous_val.comp (by fun_prop)).matrix_elem 0 1
  obtain ⟨t, ht⟩ := (isCompact_range hf).bddAbove
  have h1 : |t| + 1 ≠ 0 := by positivity
  let g : GL (Fin 2) ℝ :=
    GeneralLinearGroup.mkOfDetNeZero !![|t| + 1, 0; 0, 1] (by simpa [det_fin_two] using h1)
  have e : g * u 1 * g⁻¹ = u (|t| + 1) := mul_inv_eq_iff_eq_mul.2 <| Units.ext <| by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, u, GeneralLinearGroup.mkOfDetNeZero, mul_apply, Fin.sum_univ_two]
  have h2 : (g * RealLine.ofGen (u 1) RealLine.gen * g⁻¹).1 0 1 ≤ t := ht ⟨QuotientGroup.mk g, rfl⟩
  rw [RealLine.ofGen_gen, e] at h2
  exact absurd h2 (by simpa [u, GeneralLinearGroup.mkOfDetNeZero] using
    (le_abs_self t).trans_lt (lt_add_one _))

/-- On the pairs of real matrices of size two without a common eigenvector over `ℂ` the general
linear group, which is not compact modulo its centre, acts freely and properly. -/
theorem actsFreelyProperly_irreducible :
    ActsFreelyProperlyModCenter {φ : FreeGroup (Fin 2) →* GL (Fin 2) ℝ |
      ((φ (FreeGroup.of 0)).1 * (φ (FreeGroup.of 1)).1 -
        (φ (FreeGroup.of 1)).1 * (φ (FreeGroup.of 0)).1).det ≠ 0} := by
  set U : Set (FreeGroup (Fin 2) →* GL (Fin 2) ℝ) := {φ |
    ((φ (FreeGroup.of 0)).1 * (φ (FreeGroup.of 1)).1 -
      (φ (FreeGroup.of 1)).1 * (φ (FreeGroup.of 0)).1).det ≠ 0}
  have hinv : ∀ (q : GL (Fin 2) ℝ ⧸ Subgroup.center (GL (Fin 2) ℝ)), ∀ φ ∈ U,
      conjModCenter q φ ∈ U := fun q φ hφ => by
    induction q using QuotientGroup.induction_on with | H g =>
    have e : ∀ a b : GL (Fin 2) ℝ,
        (g * a * g⁻¹).1 * (g * b * g⁻¹).1 = g.1 * (a.1 * b.1) * (g⁻¹).1 := fun a b => by
      simp only [← Units.val_mul]
      congr 1
      group
    show ((g * φ (FreeGroup.of 0) * g⁻¹).1 * (g * φ (FreeGroup.of 1) * g⁻¹).1 -
      (g * φ (FreeGroup.of 1) * g⁻¹).1 * (g * φ (FreeGroup.of 0) * g⁻¹).1).det ≠ 0
    rw [e, e, ← sub_mul, ← mul_sub, det_mul, det_mul, mul_right_comm, ← det_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, det_one, one_mul]
    exact hφ
  refine ⟨hinv, fun g φ hφ hg => ?_, ?_⟩
  · have e : ∀ γ, g.1 * (φ γ).1 = (φ γ).1 * g.1 := fun γ =>
      congrArg Units.val (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun hg γ))
    refine Subgroup.mem_center_iff.2 fun k => Units.ext ?_
    rw [Units.val_mul, Units.val_mul, eq_scalar_of_commute hφ (e _) (e _)]
    simp
  let _ := homTopology (FreeGroup (Fin 2)) (GL (Fin 2) ℝ)
  refine isProperMap_iff_ultrafilter.2
    ⟨(continuous_conjModCenter hinv).prodMk continuous_snd, fun 𝒰 y hy => ?_⟩
  obtain ⟨K, hK, hK0, hs⟩ := exists_isCompact_scaled
  have hN : ∀ q : GL (Fin 2) ℝ ⧸ Subgroup.center (GL (Fin 2) ℝ), ∃ g : GL (Fin 2) ℝ,
      QuotientGroup.mk g = q ∧ g.1 ∈ K := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨t, ht, h⟩ := hs g.1 g.ne_zero
    refine ⟨g * GeneralLinearGroup.scalar (Fin 2) (Units.mk0 t ht), QuotientGroup.mk_mul_of_mem g
      (Subgroup.mem_center_iff.2 fun k => (GeneralLinearGroup.scalar_commute _ k).symm), ?_⟩
    simpa [← smul_eq_mul_diagonal] using h
  choose N hN hNK using hN
  have hconj : ∀ q (φ : FreeGroup (Fin 2) →* GL (Fin 2) ℝ) γ,
      conjModCenter q φ γ = N q * φ γ * (N q)⁻¹ := fun q φ γ => by
    conv_lhs => rw [← hN q]
    rfl
  let m : (GL (Fin 2) ℝ ⧸ Subgroup.center (GL (Fin 2) ℝ)) × U → GL (Fin 2) ℝ := fun x => N x.1
  obtain ⟨h, hh, hlim⟩ := hK.ultrafilter_le_nhds (𝒰.map (Units.val ∘ m))
    (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun x => hNK x.1)))
  have hval : ∀ γ, Continuous fun φ : U => (φ.1 γ).1 := fun γ =>
    Units.continuous_val.comp (((continuous_apply (A := fun _ => GL (Fin 2) ℝ) γ).comp
      continuous_induced_dom).comp continuous_subtype_val)
  have hγ : ∀ γ, h * (y.2.1 γ).1 = (y.1.1 γ).1 * h := fun γ =>
    tendsto_nhds_unique
      (Filter.Tendsto.mul hlim (((hval γ).tendsto _).comp (continuous_snd.tendsto _ |>.comp hy)))
      ((Filter.Tendsto.mul (((hval γ).tendsto _).comp (continuous_fst.tendsto _ |>.comp hy))
        hlim).congr fun x => by
          simp only [Function.comp_apply, hconj, m]
          rw [← Units.val_mul, inv_mul_cancel_right, Units.val_mul])
  have hd := det_ne_zero_of_intertwines y.2.2 (fun h0 => hK0 (h0 ▸ hh)) (hγ _) (hγ _)
  let k : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero h hd
  refine ⟨(QuotientGroup.mk k, y.2), Prod.ext (Subtype.ext (MonoidHom.ext fun γ =>
    mul_inv_eq_iff_eq_mul.2 (Units.ext (hγ γ)))) rfl, ?_⟩
  rw [nhds_prod_eq, Filter.le_prod]
  refine ⟨?_, continuous_snd.tendsto _ |>.comp hy⟩
  refine (((QuotientGroup.continuous_mk.tendsto k).comp
    ((isEmbedding_val_GL.tendsto_nhds_iff (f := m)).2 hlim))).congr fun x => hN x.1

end Noncompact

section Irreducible

open LieGroup.ChartCalculus

/-- A quaternion that commutes with every unit is real. -/
theorem mem_invariants_quaternion (X : ℍ[ℝ]) :
    X ∈ Representation.invariants (chartAdRep (G := ℍ[ℝ]ˣ) 𝓘(ℝ, ℍ[ℝ])) ↔ X = (X.re : ℍ[ℝ]) := by
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  rw [Representation.mem_invariants]
  constructor
  · intro h
    have e : ∀ g : ℍ[ℝ]ˣ, (g : ℍ[ℝ]) * X = X * (g : ℍ[ℝ]) := fun g =>
      (Units.mul_inv_eq_iff_eq_mul _).1 ((chartAd_units g X).symm.trans (h g))
    have c1 := congrArg QuaternionAlgebra.imK (e unitI)
    have c2 := congrArg QuaternionAlgebra.imJ (e unitI)
    have c3 := congrArg QuaternionAlgebra.imK (e unitJ)
    simp [hi, hj] at c1 c2 c3
    ext <;> simp <;> linarith
  · intro h g
    refine (chartAd_units g X).trans ?_
    rw [h, ← Quaternion.coe_commutes, Units.mul_inv_cancel_right]

/-- A quaternionic representation has minimal infinitesimal centraliser exactly when its values do
not all commute. -/
theorem mem_minimal_iff_not_commute {π : Type*} [Group π] (φ : π →* ℍ[ℝ]ˣ) :
    φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ π ↔
      ∃ a b, ¬ Commute (φ a) (φ b) := by
  have e : ∀ (g : ℍ[ℝ]ˣ) (X : ℍ[ℝ]), LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ g X = X ↔
      Commute (g : ℍ[ℝ]) X := fun g X => by
    rw [commute_iff_eq, ← Units.mul_inv_eq_iff_eq_mul]
    exact Eq.congr_left (adRepresentation_units g X)
  have hreal : ∀ X : ℍ[ℝ], (∀ g : ℍ[ℝ]ˣ, Commute (g : ℍ[ℝ]) X) → X = (X.re : ℍ[ℝ]) := fun X h =>
    (mem_invariants_quaternion X).1 fun g => (chartAd_units g X).trans
      ((Units.mul_inv_eq_iff_eq_mul _).2 (h g))
  constructor
  · intro h
    by_contra! hc
    by_cases hr : ∃ a, (φ a : ℍ[ℝ]) ≠ ((φ a : ℍ[ℝ]).re : ℍ[ℝ])
    · obtain ⟨a, ha⟩ := hr
      exact ha (hreal _ fun g => (e g _).1 ((h (φ a : ℍ[ℝ])).1
        (fun γ => (e _ _).2 (congrArg Units.val (hc γ a))) g))
    · push Not at hr
      refine adRepresentation_unitJ_lieI_ne ((h lieI).1 (fun γ => (e _ _).2 ?_) unitJ)
      rw [hr γ]
      exact Quaternion.coe_commutes _ _
  · rintro ⟨a, b, hab⟩ X
    refine ⟨fun h g => (e g X).2 ?_, fun h γ => h _⟩
    by_contra hX
    refine hab (Units.ext (commute_of_commute_nonreal (a := X) (fun hr => hX ?_)
      ((e _ X).1 (h a)).symm ((e _ X).1 (h b)).symm))
    rw [hr]
    exact (Quaternion.coe_commutes _ _).symm

theorem finrank_invariants_quaternion :
    Module.finrank ℝ (Representation.invariants (chartAdRep (G := ℍ[ℝ]ˣ) 𝓘(ℝ, ℍ[ℝ]))) = 1 := by
  refine finrank_eq_one_iff_of_nonzero' ⟨(1 : ℍ[ℝ]), (mem_invariants_quaternion 1).2 (by simp)⟩
    (fun h => one_ne_zero (congrArg Subtype.val h)) |>.2 fun w => ⟨(w.1 : ℍ[ℝ]).re, Subtype.ext ?_⟩
  refine Eq.trans ?_ ((mem_invariants_quaternion w.1).1 w.2).symm
  show (w.1 : ℍ[ℝ]).re • (1 : ℍ[ℝ]) = _
  rw [← Quaternion.coe_mul_eq_smul, mul_one]

/-- **The space of irreducible representations.** The irreducible representations of the group of
genus two in the units of the quaternions have a smooth quotient, of dimension
`(2g - 2) dim G + 2 dim ζ(G) = 10`. -/
theorem exists_isSmoothQuotient_genusTwo :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 10)) M)
      (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 10)) ∞ M)
      (p : minimalInfinitesimalCentralizer 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (SurfaceGroup 2) → M),
      IsSmoothQuotient 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, EuclideanSpace ℝ (Fin 10))
        (minimalInfinitesimalCentralizer 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (SurfaceGroup 2)) p := by
  have := compactSpace_quotient_center
  have hfree : ∀ g : ℍ[ℝ]ˣ,
      ∀ φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (SurfaceGroup 2),
        (MulAut.conj g).toMonoidHom.comp φ = φ → g ∈ Subgroup.center ℍ[ℝ]ˣ := fun g φ hφ hg => by
    have e : ∀ k : ℍ[ℝ]ˣ, k * g = g * k ↔
        LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ k (g : ℍ[ℝ]) = (g : ℍ[ℝ]) := fun k => by
      rw [Units.ext_iff, Units.val_mul, Units.val_mul, ← Units.mul_inv_eq_iff_eq_mul]
      exact Eq.congr_left (adRepresentation_units k (g : ℍ[ℝ])).symm
    refine Subgroup.mem_center_iff.2 fun k => (e k).2 ((hφ (g : ℍ[ℝ])).1 (fun γ => ?_) k)
    exact (e (φ γ)).1 (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun hg γ)).symm
  refine exists_isSmoothQuotient_of_dim _
    (isOpen_minimalInfinitesimalCentralizer (MulEquiv.refl _) reMul reMul_chartAd reMul_comm
      fun _ => eq_zero_of_reMul) (fun k _ => conj_mem_minimal k)
    (actsFreelyProperly_of_compact (fun k _ => conj_mem_minimal k) hfree) (MulEquiv.refl _)
    reMul reMul_chartAd reMul_comm (fun _ => eq_zero_of_reMul) (invariants_chartAdRep_le_center _)
    minimalInfinitesimalCentralizer_eq.subset ?_
  rw [finrank_invariants_quaternion, Quaternion.finrank_eq_four]

end Irreducible

section Hausdorff

open Matrix
open scoped Matrix.Norms.Operator

/-- The representation of the group of genus two with `a₁, b₂ ↦ A` and `b₁, a₂ ↦ D`. -/
def crossedPair {G : Type*} [Group G] (A D : G) : SurfaceGroup 2 →* G :=
  PresentedGroup.toGroup (f := Sum.elim ![A, D] ![D, A]) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, SurfaceGroup.relator, map_list_prod]
    simp [List.ofFn_succ, commutatorElement_def, mul_assoc]

/-- The diagonal matrix with entries `2` and `1 / 2`. -/
def stretch : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 2⁻¹] (by simp [det_fin_two])

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- The pairs with `b₁ ↦ diag (2, 1 / 2)` and a value at `a₁` that is not diagonal have minimal
infinitesimal centraliser. -/
theorem crossedPair_mem_minimal {A : GL (Fin 2) ℝ} (hA : A.1 0 1 ≠ 0 ∨ A.1 1 0 ≠ 0) :
    crossedPair A stretch ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (GL (Fin 2) ℝ) (SurfaceGroup 2) := by
  intro X
  refine ⟨fun h g => ?_, fun h γ => h _⟩
  have e : ∀ g : GL (Fin 2) ℝ, LieGroup.adRepresentation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (GL (Fin 2) ℝ) g X = X ↔ g.1 * @id (Matrix (Fin 2) (Fin 2) ℝ) X =
        @id (Matrix (Fin 2) (Fin 2) ℝ) X * g.1 := fun g => by
    rw [← Units.mul_inv_eq_iff_eq_mul]
    exact Eq.congr_left (adRepresentation_units g X)
  set x := @id (Matrix (Fin 2) (Fin 2) ℝ) X with hx
  have e1 := (e _).1 (h (PresentedGroup.of (Sum.inl 0)))
  have e2 := (e _).1 (h (PresentedGroup.of (Sum.inl 1)))
  simp only [crossedPair, PresentedGroup.toGroup.of, Sum.elim_inl, cons_val_zero, cons_val_one]
    at e1 e2
  have d1 := congrFun (congrFun e2 0) 1
  have d2 := congrFun (congrFun e2 1) 0
  simp [stretch, GeneralLinearGroup.mkOfDetNeZero, mul_apply, Fin.sum_univ_two] at d1 d2
  have h01 : x 0 1 = 0 := by linarith
  have h10 : x 1 0 = 0 := by linarith
  have a1 := congrFun (congrFun e1 0) 1
  have a2 := congrFun (congrFun e1 1) 0
  simp only [mul_apply, Fin.sum_univ_two, h01, h10, mul_zero, zero_mul, zero_add, add_zero]
    at a1 a2
  have h11 : x 1 1 = x 0 0 := by
    rcases hA with hA | hA
    · exact mul_left_cancel₀ hA (a1.trans (mul_comm _ _))
    · exact (mul_left_cancel₀ hA (a2.trans (mul_comm _ _))).symm
  refine (e g).2 ?_
  rw [show x = x 0 0 • 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]]
  simp

/-- The matrix with rows `(1, s)` and `(t, 1 + s * t)`, of determinant one. -/
def mixed (s t : ℝ) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, s; t, 1 + s * t] (by simp [det_fin_two])

theorem continuous_mixed : Continuous fun z : ℝ × ℝ => mixed z.1 z.2 := by
  refine Units.isOpenEmbedding_val.continuous_iff.2 (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [mixed, GeneralLinearGroup.mkOfDetNeZero] <;> fun_prop

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- **Goldman's example.** In genus two not all representations with minimal infinitesimal
centraliser can be kept: with `b₁, a₂ ↦ diag (2, 1 / 2)` and a unipotent value at `a₁` and `b₂` the
orbits of the upper and of the lower triangular pair cannot be separated, so there is no Hausdorff
quotient. -/
theorem not_isSmoothQuotient_minimal {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (J : ModelWithCorners ℝ EM HM) {M : Type*}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [T2Space M]
    (p : minimalInfinitesimalCentralizer 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ)
      (SurfaceGroup 2) → M) :
    ¬ IsSmoothQuotient 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) J
      (minimalInfinitesimalCentralizer 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ)
        (SurfaceGroup 2)) p := by
  intro h
  let _ := homTopology (SurfaceGroup 2) (GL (Fin 2) ℝ)
  have hp := continuous_of_isSmoothQuotient h
  have : IsTopologicalGroup (GL (Fin 2) ℝ) :=
    topologicalGroup_of_lieGroup 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞
  -- the two families of representations
  have hc : ∀ f : ℝ → GL (Fin 2) ℝ, Continuous f → Continuous fun s => crossedPair (f s) stretch :=
    fun f hf => (isEmbedding_values (PresentedGroup.closure_range_of _)).continuous_iff.2 <|
      continuous_pi fun i => by
        rcases i with i | i <;> fin_cases i <;> simp [crossedPair] <;> fun_prop
  have h1 : ∀ s, crossedPair (mixed s 1) stretch ∈ minimalInfinitesimalCentralizer
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ) (SurfaceGroup 2) := fun s =>
    crossedPair_mem_minimal (Or.inr (by simp [mixed, GeneralLinearGroup.mkOfDetNeZero]))
  have h2 : ∀ s, crossedPair (mixed 1 s) stretch ∈ minimalInfinitesimalCentralizer
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (GL (Fin 2) ℝ) (SurfaceGroup 2) := fun s =>
    crossedPair_mem_minimal (Or.inl (by simp [mixed, GeneralLinearGroup.mkOfDetNeZero]))
  have e : (fun s => p ⟨_, h1 s⟩) = fun s => p ⟨_, h2 s⟩ := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ))
      (hp.comp ((hc (fun s => mixed s 1) ?_).subtype_mk h1))
      (hp.comp ((hc (fun s => mixed 1 s) ?_).subtype_mk h2)) fun s hs => ?_
    · exact continuous_mixed.comp (continuous_id.prodMk continuous_const)
    · exact continuous_mixed.comp (continuous_const.prodMk continuous_id)
    refine (h.eq_iff _ _).2 ⟨GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, s]
      (by simpa [det_fin_two] using hs), PresentedGroup.ext fun i => ?_⟩
    refine mul_inv_eq_iff_eq_mul.2 (Units.ext ?_)
    rcases i with i | i <;> fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
      simp [crossedPair, mixed, stretch, GeneralLinearGroup.mkOfDetNeZero, mul_apply,
        Fin.sum_univ_two, mul_comm]
  obtain ⟨g, hg⟩ := (h.eq_iff _ _).1 (congrFun e 0)
  have e1 := congrArg Units.val (mul_inv_eq_iff_eq_mul.1
    (DFunLike.congr_fun hg (PresentedGroup.of (Sum.inl 0))))
  have e2 := congrArg Units.val (mul_inv_eq_iff_eq_mul.1
    (DFunLike.congr_fun hg (PresentedGroup.of (Sum.inl 1))))
  have d1 := congrFun (congrFun e1 0) 1
  have d2 := congrFun (congrFun e2 0) 1
  have d3 := congrFun (congrFun e2 1) 0
  simp [crossedPair, mixed, stretch, GeneralLinearGroup.mkOfDetNeZero, mul_apply,
    Fin.sum_univ_two] at d1 d2 d3
  refine g.det_ne_zero ?_
  rw [det_fin_two, d1, show g.1 0 1 = 0 by linarith]
  simp

end Hausdorff

end RepresentationSpaceSanity

end Goldman

end
