/-
Tests for irreducible connections.
-/
import Canon.Gauge.Irreducible
import Canon.Gauge.TwistedCohomology
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.Gauge.Irreducible
import Canon.Lemmas.Gauge.IrreducibleSum
import Canon.Lemmas.Gauge.StabilizerComponents
import Canon.Lemmas.Gauge.PlaneConnection
import Canon.Gauge.Irreducible.Witnesses.MaurerCartanStabilizer
import Canon.InstantonFloer.Closed.Connection.Sanity
import Canon.Lemmas.Gauge.VectorSpace
import Canon.Lemmas.SU2Rep.Coordinates
import Canon.Lemmas.Topology.SumComponentCount
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Gauge.Connection.IsIrreducible`

In a complete algebra the locally constant gauge transformations with central values fix every
connection, so that only one implication of the definition has to be checked.  On a connected
manifold a connection is irreducible exactly when its stabiliser is the set of the constant gauge
transformations with a central value; for `SU(2)`, exactly when the stabiliser is the set of the
two constants `1` and `-1`, and exactly when the cohomology `H^0(M, d_A)` vanishes.  For a
commutative group the trivial connection on a connected manifold is irreducible.  For a group with
two elements that do not commute the trivial connection is not irreducible, and neither is a
connection `X dt` on the line.  On the empty manifold every connection is irreducible.

On a manifold that is not connected the stabiliser of every connection contains gauge
transformations that are not constant.  A connection on a disjoint union is irreducible exactly
when it is so on each part.  The stabiliser of an irreducible `SU(2)`-connection on a manifold
with `n` connected components has `2 ^ n` elements, the choices of a sign on each component: two
elements on a connected manifold, four on the disjoint union of two planes with the connection
`(x i + x² j) dy` on each, where they are written out.  The union of this connection on one plane
and the trivial connection on another is not irreducible.  For `SU(2)` the vanishing of
`H^0(M, d_A)` is equivalent to irreducibility on every manifold, connected or not: on two planes
it vanishes for the first of these two connections and not for the second.

Irreducibility depends only on the gauge equivalence class.  On closed three-manifolds: the flat
connections `J dx₁` on the three-sphere and `θ J dx₀` on the flat torus are not irreducible, and
the connection `(cos (2π x₁) J + sin (2π x₁) K) dx₂` on the flat torus is irreducible.  The flat
connection induced by the form `x⁻¹ dx` of the unit quaternions is irreducible on the Poincaré
homology sphere and is not irreducible on the real projective three-space.

On a connected three-manifold with an oriented frame, for the group of unit quaternions,
irreducibility agrees with `InstantonFloer.Closed.IsIrreducible` of the components of the
connection in the frame.
-/

namespace Gauge.IrreducibleSanity

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Matrix.Norms.L2Operator Quaternion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-! ### The empty manifold, connected manifolds and commutative groups -/

/-- On the empty manifold every connection is irreducible. -/
theorem isIrreducible_of_isEmpty [IsEmpty M] (A : Connection I M G) : A.IsIrreducible :=
  fun _ => ⟨fun _ => ⟨IsLocallyConstant.of_constant _ fun x => isEmptyElim x,
    fun x => isEmptyElim x⟩, fun _ x => isEmptyElim x⟩

/-- On a connected manifold a connection is irreducible exactly when its stabiliser is the set
of the constant gauge transformations with a value in the centre of `G`: a gauge transformation
fixes it if and only if it is such a constant. -/
theorem isIrreducible_iff_exists_const [PreconnectedSpace M] (A : Connection I M G) :
    A.IsIrreducible ↔ ∀ g : GaugeTransformation I M G, g.Carries A A ↔
      ∃ c ∈ G, (∀ h ∈ G, c * h = h * c) ∧ ∀ x : M, g x = c :=
  Connection.isIrreducible_iff_exists_const A

/-- For a commutative group the trivial connection on a connected manifold is irreducible: a
gauge transformation fixing it is constant. -/
theorem isIrreducible_trivial_of_commute [PreconnectedSpace M]
    (hG : ∀ a ∈ G, ∀ b ∈ G, a * b = b * a) : (Connection.trivial I M G).IsIrreducible := by
  rw [Connection.isIrreducible_iff_exists_const]
  intro g
  constructor
  · intro hg
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
    · exact ⟨1, one_mem G, fun h _ => by rw [one_mul, mul_one], fun x => (hM.false x).elim⟩
    · refine ⟨g x₀, g.mem' x₀, fun h hh => hG _ (g.mem' x₀) h hh, fun x => ?_⟩
      refine GaugeTransformation.eq_of_carries_self_of_commute g _ hg (fun y v => ?_) x x₀
      change g y * (0 : 𝔸) = 0 * g y
      rw [mul_zero, zero_mul]
  · rintro ⟨c, _, _, hgc⟩
    rw [GaugeTransformation.carries_self_iff g _ g.isUnit']
    intro x v
    rw [g.mfderiv_eq_zero_of_forall_eq hgc x]
    change (0 : 𝔸) = g x * 0 - 0 * g x
    rw [mul_zero, zero_mul, sub_self]

/-- The trivial connection on the real line for the multiplicative group of all real numbers is
irreducible: the gauge transformations fixing it are the constants, and the group is
commutative.  Constants other than `1` fix it. -/
theorem isIrreducible_trivial_real :
    (Connection.trivial 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)).IsIrreducible :=
  isIrreducible_trivial_of_commute fun a _ b _ => mul_comm a b

/-- The trivial connection on the real line for the group generated by the matrix `diag(i, -i)`
is irreducible: the group is commutative, although its elements do not commute with all
matrices. -/
theorem isIrreducible_trivial_powers :
    (Connection.trivial 𝓘(ℝ, ℝ) ℝ (Submonoid.powers (SU2Rep.su2Mat 1 0 0))).IsIrreducible := by
  refine isIrreducible_trivial_of_commute ?_
  rintro a ⟨m, rfl⟩ b ⟨n, rfl⟩
  exact (Commute.pow_pow (Commute.refl (SU2Rep.su2Mat 1 0 0)) m n).eq

/-- In a complete algebra a connection is irreducible as soon as every gauge transformation
fixing it is locally constant with central values: the other implication of the definition
always holds there, the centre of `G` acting trivially on the connections. -/
theorem isIrreducible_iff_forall_carries [CompleteSpace 𝔸] (A : Connection I M G) :
    A.IsIrreducible ↔ ∀ g : GaugeTransformation I M G, g.Carries A A →
      IsLocallyConstant g.toFun ∧ ∀ x : M, ∀ h ∈ G, g x * h = h * g x :=
  Connection.isIrreducible_iff A

/-! ### Connections that are not irreducible -/

/-- A connection whose form takes only values commuting with an invertible element `a` of `G`,
with inverse in `G`, that is not central in `G` is not irreducible, on a non-empty manifold: the
constant gauge transformation `a` fixes it. -/
theorem not_isIrreducible_of_commute [Nonempty M] (A : Connection I M G) {a b : 𝔸} (ha : a ∈ G)
    (hb : b ∈ G) (hab : a * b ≠ b * a) (hu : IsUnit a) (hinv : Ring.inverse a ∈ G)
    (hA : ∀ (x : M) (v : TangentSpace I x), a * A x ![v] = A x ![v] * a) : ¬ A.IsIrreducible := by
  intro h
  obtain ⟨x⟩ : Nonempty M := inferInstance
  exact hab (((h (GaugeTransformation.const I M a ha hu hinv)).mp
    ((GaugeTransformation.const_carries_self_iff a ha hu hinv A).mpr hA)).2 x b hb)

/-- The trivial connection is not irreducible when two invertible elements of the group do not
commute, on a non-empty manifold. -/
theorem not_isIrreducible_trivial [Nonempty M] {a b : 𝔸} (ha : a ∈ G) (hb : b ∈ G)
    (hab : a * b ≠ b * a) (hu : IsUnit a) (hinv : Ring.inverse a ∈ G) :
    ¬ (Connection.trivial I M G).IsIrreducible :=
  not_isIrreducible_of_commute _ ha hb hab hu hinv fun x v => by
    change a * (0 : 𝔸) = 0 * a
    rw [mul_zero, zero_mul]

/-- The trivial `SU(2)`-connection on the real line is not irreducible. -/
theorem not_isIrreducible_trivial_su2 :
    ¬ (Connection.trivial 𝓘(ℝ, ℝ) ℝ (Matrix.specialUnitaryGroup (Fin 2) ℂ)).IsIrreducible :=
  not_isIrreducible_trivial SU2Rep.diagI.2 SU2Rep.rotJ.2 SU2Rep.diagI_mul_rotJ_ne
    (isUnit_of_mem_specialUnitaryGroup SU2Rep.diagI.2)
    (isUnit_and_inverse_mem_specialUnitaryGroup SU2Rep.diagI.2).2

/-- The `SU(2)`-connection `X dt` on the real line, with `X` the matrix of `su(2)` with
coordinates `(1, 0, 0)`, is not irreducible: it is fixed by the constant gauge transformation
`X`, which lies in `SU(2)` and is not central. -/
theorem not_isIrreducible_line_su2 :
    ¬ (Connection.line (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) (SU2Rep.su2Mat 1 0 0)
      (su2Mat_mem_lieAlgebra 1 0 0)).IsIrreducible := by
  have h1 : SU2Rep.su2Mat 1 0 0 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    su2Mat_mem_specialUnitaryGroup (by norm_num)
  have h2 : SU2Rep.su2Mat 0 1 0 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    su2Mat_mem_specialUnitaryGroup (by norm_num)
  refine not_isIrreducible_of_commute _ h1 h2 ?_ (isUnit_of_mem_specialUnitaryGroup h1)
    (isUnit_and_inverse_mem_specialUnitaryGroup h1).2 ?_
  · intro h
    have := (SU2Rep.su2Mat_commute_iff 1 0 0 0 1 0).mp h
    norm_num at this
  · intro t v
    have key : ∀ w : ℝ, SU2Rep.su2Mat 1 0 0 * (w • SU2Rep.su2Mat 1 0 0) =
        (w • SU2Rep.su2Mat 1 0 0) * SU2Rep.su2Mat 1 0 0 := fun w => by
      rw [mul_smul_comm, smul_mul_assoc]
    exact key v


/-- The `SU(2)`-connection `(x i + x² j) dy` on the plane is irreducible. -/
theorem isIrreducible_planeConnection : planeConnection.IsIrreducible :=
  (Connection.isIrreducible_su2_iff_subsingleton _).mpr
    subsingleton_twistedCohomology_zero_planeConnection

/-! ### Manifolds that are not connected -/

/-- On a manifold with an open and closed subset `U` that is neither empty nor the whole
manifold, the stabiliser of every connection contains a gauge transformation that is not
constant, when `-1` lies in `G` and the algebra is not zero: the gauge transformation equal to
`1` on `U` and to `-1` elsewhere. -/
theorem exists_carries_not_const_of_isClopen [Nontrivial 𝔸] {U : Set M} (hU : IsClopen U)
    (hU1 : U.Nonempty) (hU2 : Uᶜ.Nonempty) (hG : (-1 : 𝔸) ∈ G) (A : Connection I M G) :
    ∃ g : GaugeTransformation I M G, g.Carries A A ∧ ¬ ∃ c : 𝔸, ∀ x : M, g x = c := by
  classical
  have hloc : ∀ x : M, (fun y : M => if y ∈ U then (1 : 𝔸) else -1) =ᶠ[nhds x]
      fun _ => if x ∈ U then (1 : 𝔸) else -1 := by
    intro x
    by_cases hx : x ∈ U
    · filter_upwards [hU.isOpen.mem_nhds hx] with y hy
      rw [if_pos hy, if_pos hx]
    · filter_upwards [hU.compl.isOpen.mem_nhds hx] with y hy
      rw [if_neg hy, if_neg hx]
  have hunit : ∀ x : M, IsUnit (if x ∈ U then (1 : 𝔸) else -1) := fun x => by
    split_ifs
    · exact isUnit_one
    · exact isUnit_one.neg
  have hneg : Ring.inverse (-1 : 𝔸) = -1 := by
    have h := Ring.inverse_unit (-1 : 𝔸ˣ)
    simpa using h
  have hinv : ∀ x : M, Ring.inverse (if x ∈ U then (1 : 𝔸) else -1) =
      if x ∈ U then (1 : 𝔸) else -1 := fun x => by
    split_ifs
    · exact Ring.inverse_one 𝔸
    · exact hneg
  have hmem : ∀ x : M, (if x ∈ U then (1 : 𝔸) else -1) ∈ G := fun x => by
    split_ifs
    · exact one_mem G
    · exact hG
  let g : GaugeTransformation I M G :=
    { toFun := fun y => if y ∈ U then (1 : 𝔸) else -1
      smooth' := fun x =>
        (contMDiffAt_const (c := if x ∈ U then (1 : 𝔸) else -1)).congr_of_eventuallyEq (hloc x)
      mem' := hmem
      isUnit' := hunit
      inverse_mem' := fun x => by
        rw [hinv x]
        exact hmem x }
  have hg : g.Carries A A := by
    rw [GaugeTransformation.carries_self_iff g A hunit]
    intro x v
    have h0 : mfderiv I 𝓘(ℝ, 𝔸) g x = 0 := by
      have h1 : mfderiv I 𝓘(ℝ, 𝔸) g x =
          mfderiv I 𝓘(ℝ, 𝔸) (fun _ : M => if x ∈ U then (1 : 𝔸) else -1) x :=
        (hloc x).mfderiv_eq
      rw [h1]
      exact mfderiv_const
    rw [h0]
    change (0 : 𝔸) = (if x ∈ U then (1 : 𝔸) else -1) * A x ![v] -
      A x ![v] * (if x ∈ U then (1 : 𝔸) else -1)
    split_ifs
    · rw [one_mul, mul_one, sub_self]
    · rw [neg_one_mul, mul_neg_one, sub_self]
  refine ⟨g, hg, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨x, hx⟩ := hU1
  obtain ⟨y, hy⟩ := hU2
  have h1 : (1 : 𝔸) = c := by
    have h := hc x
    change (if x ∈ U then (1 : 𝔸) else -1) = c at h
    rwa [if_pos hx] at h
  have h2 : (-1 : 𝔸) = c := by
    have h := hc y
    change (if y ∈ U then (1 : 𝔸) else -1) = c at h
    rwa [if_neg hy] at h
  have h12 : (1 : 𝔸) = -1 := h1.trans h2.symm
  have h3 : (2 : ℝ) • (1 : 𝔸) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h12]
    exact add_neg_cancel 1
  rcases smul_eq_zero.mp h3 with h | h
  · norm_num at h
  · exact one_ne_zero h

/-- A connection on a disjoint union of two manifolds is irreducible exactly when its restrictions
to the two parts are irreducible. -/
theorem isIrreducible_sum_iff (A : Connection I M G) (A' : Connection I M' G) :
    (A.sum A').IsIrreducible ↔ A.IsIrreducible ∧ A'.IsIrreducible :=
  Connection.isIrreducible_sum_iff A A'

/-- On the disjoint union of two lines the trivial connection for the multiplicative group of all
real numbers is irreducible, as on each line: the group is commutative, and the gauge
transformations fixing it are the maps that are constant on each line. -/
theorem isIrreducible_trivial_real_sum :
    (Connection.trivial 𝓘(ℝ, ℝ) (ℝ ⊕ ℝ) (⊤ : Submonoid ℝ)).IsIrreducible := by
  have h : Connection.trivial 𝓘(ℝ, ℝ) (ℝ ⊕ ℝ) (⊤ : Submonoid ℝ) =
      (Connection.trivial 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)).sum
        (Connection.trivial 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) :=
    Connection.ext_apply fun x v => by
      rcases x with x | x <;> rfl
  rw [h, isIrreducible_sum_iff]
  exact ⟨isIrreducible_trivial_real, isIrreducible_trivial_real⟩

/-- On the disjoint union of two lines the gauge transformation equal to `1` on the first line
and to `-1` on the second fixes the trivial connection: the stabiliser of this irreducible
connection is larger than the set of the constants. -/
theorem exists_carries_trivial_real_sum :
    ∃ g : GaugeTransformation 𝓘(ℝ, ℝ) (ℝ ⊕ ℝ) (⊤ : Submonoid ℝ),
      g.Carries (Connection.trivial 𝓘(ℝ, ℝ) (ℝ ⊕ ℝ) (⊤ : Submonoid ℝ))
        (Connection.trivial 𝓘(ℝ, ℝ) (ℝ ⊕ ℝ) (⊤ : Submonoid ℝ)) ∧
      g (Sum.inl 0) = 1 ∧ g (Sum.inr 0) = -1 := by
  have hone : IsLocallyConstant (fun _ : ℝ => (1 : ℝ)) := IsLocallyConstant.const _
  have hneg : IsLocallyConstant (fun _ : ℝ => (-1 : ℝ)) := IsLocallyConstant.const _
  let g : GaugeTransformation 𝓘(ℝ, ℝ) (ℝ ⊕ ℝ) (⊤ : Submonoid ℝ) :=
    (GaugeTransformation.const 𝓘(ℝ, ℝ) ℝ (1 : ℝ) (Submonoid.mem_top _) isUnit_one
      (Submonoid.mem_top _)).sum
    (GaugeTransformation.const 𝓘(ℝ, ℝ) ℝ (-1 : ℝ) (Submonoid.mem_top _) isUnit_one.neg
      (Submonoid.mem_top _))
  refine ⟨g, (isIrreducible_trivial_real_sum g).mpr ⟨?_, fun x b _ => mul_comm _ _⟩, rfl, rfl⟩
  exact (isLocallyConstant_sum_iff _).mpr ⟨hone, hneg⟩

/-- The connection on the disjoint union of two planes that is `(x i + x² j) dy` on each plane
is irreducible, on a manifold that is not connected. -/
theorem isIrreducible_sum_planeConnection : (planeConnection.sum planeConnection).IsIrreducible :=
  (isIrreducible_sum_iff _ _).mpr ⟨isIrreducible_planeConnection, isIrreducible_planeConnection⟩

/-- The disjoint union of two planes is not connected. -/
theorem not_preconnectedSpace_sum_plane : ¬ PreconnectedSpace ((ℝ × ℝ) ⊕ (ℝ × ℝ)) := by
  intro h
  have h1 := isClopen_range_inl (X := ℝ × ℝ) (Y := ℝ × ℝ)
  rcases isClopen_iff.mp h1 with h2 | h2
  · have : (Sum.inl (0 : ℝ × ℝ) : (ℝ × ℝ) ⊕ (ℝ × ℝ)) ∈ Set.range Sum.inl := ⟨0, rfl⟩
    rw [h2] at this
    exact this
  · have : (Sum.inr (0 : ℝ × ℝ) : (ℝ × ℝ) ⊕ (ℝ × ℝ)) ∈ Set.range Sum.inl := by
      rw [h2]
      exact Set.mem_univ _
    obtain ⟨x, hx⟩ := this
    exact absurd hx (by simp)

/-- The union of the connection `(x i + x² j) dy` on one plane and of the trivial connection on
another plane is not irreducible: its restriction to the second plane is not. -/
theorem not_isIrreducible_sum_trivial :
    ¬ (planeConnection.sum (Connection.trivial 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ))).IsIrreducible := fun h =>
  not_isIrreducible_trivial SU2Rep.diagI.2 SU2Rep.rotJ.2 SU2Rep.diagI_mul_rotJ_ne
    (isUnit_of_mem_specialUnitaryGroup SU2Rep.diagI.2)
    (isUnit_and_inverse_mem_specialUnitaryGroup SU2Rep.diagI.2).2
    ((isIrreducible_sum_iff _ _).mp h).2

/-! ### Gauge equivalence -/

/-- Irreducibility depends only on the gauge equivalence class, when `G` is a group: if `h`
carries `A` to `A'`, conjugation by `h` exchanges the gauge transformations fixing `A` and those
fixing `A'`, and it fixes those with central values. -/
theorem isIrreducible_iff_of_gaugeEquivalent [CompleteSpace 𝔸]
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G) {A A' : Connection I M G}
    (hAA' : GaugeEquivalent A A') : A.IsIrreducible ↔ A'.IsIrreducible := by
  obtain ⟨h, hc⟩ := hAA'
  have h1 : ∀ x, h x * Ring.inverse (h x) = 1 := fun x =>
    Ring.mul_inverse_cancel _ (hG _ (h.mem' x)).1
  have h2 : ∀ x, Ring.inverse (h x) * h x = 1 := fun x =>
    Ring.inverse_mul_cancel _ (hG _ (h.mem' x)).1
  rw [Connection.isIrreducible_iff, Connection.isIrreducible_iff]
  constructor
  · intro hA k hk
    obtain ⟨g, hg, hgx⟩ := GaugeTransformation.exists_carries_self_of_carries hG h hc k hk
    obtain ⟨hloc, hcen⟩ := hA g hg
    have hkg : ∀ x, k x = g x := fun x => by
      have e : h x * k x * Ring.inverse (h x) = g x := (hgx x).symm
      have e1 : h x * k x = h x * g x := by
        have := congrArg (fun X => X * h x) e
        simp only [mul_assoc, h2, mul_one] at this
        rw [this]
        exact hcen x _ (h.mem' x)
      have := congrArg (fun X => Ring.inverse (h x) * X) e1
      simpa only [← mul_assoc, h2, one_mul] using this
    have hfun : k.toFun = g.toFun := funext hkg
    refine ⟨hfun ▸ hloc, fun x b hb => ?_⟩
    rw [hkg x]
    exact hcen x b hb
  · intro hA' k hk
    obtain ⟨g, hg, hgx⟩ := GaugeTransformation.exists_carries_self_of_carries' hG h hc k hk
    obtain ⟨hloc, hcen⟩ := hA' g hg
    have hkg : ∀ x, k x = g x := fun x => by
      have e : Ring.inverse (h x) * k x * h x = g x := (hgx x).symm
      have e1 : k x * h x = g x * h x := by
        have := congrArg (fun X => h x * X) e
        simp only [← mul_assoc, h1, one_mul] at this
        rw [this]
        exact (hcen x _ (h.mem' x)).symm
      have := congrArg (fun X => X * Ring.inverse (h x)) e1
      simpa only [mul_assoc, h1, mul_one] using this
    have hfun : k.toFun = g.toFun := funext hkg
    refine ⟨hfun ▸ hloc, fun x b hb => ?_⟩
    rw [hkg x]
    exact hcen x b hb

/-- For `SU(n)`, gauge equivalent connections are irreducible together. -/
theorem isIrreducible_iff_of_gaugeEquivalent_specialUnitaryGroup {n : ℕ}
    {A A' : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)} (hAA' : GaugeEquivalent A A') :
    A.IsIrreducible ↔ A'.IsIrreducible :=
  isIrreducible_iff_of_gaugeEquivalent
    (fun _ ha => isUnit_and_inverse_mem_specialUnitaryGroup ha) hAA'

/-! ### The group `SU(2)` -/

/-- An `SU(2)`-connection is irreducible exactly when every gauge transformation fixing it takes
only the values `1` and `-1`; such a gauge transformation is locally constant. -/
theorem isIrreducible_su2_iff (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    A.IsIrreducible ↔
      ∀ g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ), g.Carries A A →
        ∀ x : M, g x = 1 ∨ g x = -1 :=
  (Connection.isIrreducible_su2_iff_forall_commute A).trans
    (forall₃_congr fun g _ x => forall_commute_specialUnitaryGroup_iff (g.mem' x))

/-- On a connected manifold an `SU(2)`-connection is irreducible exactly when the only gauge
transformations fixing it are the two constants `1` and `-1`. -/
theorem isIrreducible_su2_iff_const [PreconnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    A.IsIrreducible ↔
      ∀ g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ), g.Carries A A →
        (∀ x : M, g x = 1) ∨ (∀ x : M, g x = -1) := by
  rw [Connection.isIrreducible_iff_forall_exists_const]
  refine forall₂_congr fun g _ => ⟨?_, ?_⟩
  · rintro ⟨c, hcG, hcen, hgc⟩
    rcases (forall_commute_specialUnitaryGroup_iff hcG).mp hcen with rfl | rfl
    · exact Or.inl hgc
    · exact Or.inr hgc
  · rintro (h | h)
    · exact ⟨1, one_mem _, fun b _ => by rw [one_mul, mul_one], h⟩
    · exact ⟨-1, neg_one_mem_specialUnitaryGroup_two,
        fun b _ => by rw [neg_one_mul, mul_neg_one], h⟩

/-- The constant gauge transformation `-1` fixes every `SU(2)`-connection: the gauge
transformations fixing a connection always include the centre of the group. -/
theorem carries_const_neg_one (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    (GaugeTransformation.const I M (-1 : Matrix (Fin 2) (Fin 2) ℂ)
      neg_one_mem_specialUnitaryGroup_two
      (isUnit_and_inverse_mem_specialUnitaryGroup neg_one_mem_specialUnitaryGroup_two).1
      (isUnit_and_inverse_mem_specialUnitaryGroup neg_one_mem_specialUnitaryGroup_two).2).Carries
      A A :=
  (GaugeTransformation.const_carries_self_iff _ _ _ _ A).mpr fun x v => by
      rw [neg_one_mul, mul_neg_one]

/-- The centre `{1, -1}` of `SU(2)` acts trivially on the connections through the constant gauge
transformations, and on a connected manifold an `SU(2)`-connection is irreducible exactly when
its stabiliser, the set of the gauge transformations fixing it, consists of these two constants
only. -/
theorem isIrreducible_su2_iff_stabilizer_eq [PreconnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    A.IsIrreducible ↔
      {g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) | g.Carries A A} =
        {GaugeTransformation.const I M 1 (one_mem _)
            (isUnit_and_inverse_mem_specialUnitaryGroup (one_mem _)).1
            (isUnit_and_inverse_mem_specialUnitaryGroup (one_mem _)).2,
          GaugeTransformation.const I M (-1) neg_one_mem_specialUnitaryGroup_two
            (isUnit_and_inverse_mem_specialUnitaryGroup neg_one_mem_specialUnitaryGroup_two).1
            (isUnit_and_inverse_mem_specialUnitaryGroup
              neg_one_mem_specialUnitaryGroup_two).2} := by
  have hone : (GaugeTransformation.const I M (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (one_mem (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (isUnit_and_inverse_mem_specialUnitaryGroup (one_mem _)).1
      (isUnit_and_inverse_mem_specialUnitaryGroup (one_mem _)).2).Carries A A :=
    (GaugeTransformation.const_carries_self_iff _ _ _ _ A).mpr fun x v => by
      rw [one_mul, mul_one]
  rw [isIrreducible_su2_iff_const]
  constructor
  · intro h
    ext g
    constructor
    · intro hg
      rcases h g hg with h1 | h1
      · exact Or.inl (GaugeTransformation.ext_apply h1)
      · exact Or.inr (GaugeTransformation.ext_apply h1)
    · rintro (rfl | rfl)
      · exact hone
      · exact carries_const_neg_one A
  · intro h g hg
    have hmem : g ∈ {g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) |
        g.Carries A A} := hg
    rw [h] at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl fun _ => rfl
    · exact Or.inr fun _ => rfl

/-- On a connected manifold the gauge transformations fixing an irreducible `SU(2)`-connection
are the two constants `1` and `-1`. -/
theorem carries_iff_of_isIrreducible_su2 [PreconnectedSpace M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (hA : A.IsIrreducible)
    (g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    g.Carries A A ↔ (∀ x : M, g x = 1) ∨ (∀ x : M, g x = -1) := by
  refine ⟨(isIrreducible_su2_iff_const A).mp hA g, ?_⟩
  rintro (h | h)
  · exact g.carries_self_of_forall_eq A (fun b _ => by rw [one_mul, mul_one]) h
  · exact g.carries_self_of_forall_eq A (fun b _ => by rw [neg_one_mul, mul_neg_one]) h

/-- The stabiliser of an irreducible `SU(2)`-connection on a manifold with `n` connected
components has `2 ^ n` elements: a gauge transformation fixing the connection is `1` or `-1` on
each component, and every choice of signs occurs. -/
theorem card_stabilizer_of_isIrreducible [LocallyConnectedSpace M]
    [Finite (ConnectedComponents M)]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (hA : A.IsIrreducible) :
    Nat.card {g : GaugeTransformation I M (Matrix.specialUnitaryGroup (Fin 2) ℂ) //
      g.Carries A A} = 2 ^ Nat.card (ConnectedComponents M) :=
  A.card_stabilizer_of_isIrreducible hA

/-- The stabiliser of the irreducible `SU(2)`-connection `(x i + x² j) dy` on the plane has two
elements. -/
theorem card_stabilizer_planeConnection :
    Nat.card {g : GaugeTransformation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) // g.Carries planeConnection planeConnection} = 2 := by
  have h1 : Nat.card (ConnectedComponents (ℝ × ℝ)) = 1 := card_connectedComponents_eq_one
  have : Finite (ConnectedComponents (ℝ × ℝ)) := Nat.finite_of_card_ne_zero (by rw [h1]; norm_num)
  rw [card_stabilizer_of_isIrreducible planeConnection isIrreducible_planeConnection, h1, pow_one]

/-- The gauge transformations fixing the connection that is `(x i + x² j) dy` on each of two
planes are the four maps that are constant equal to `1` or to `-1` on each plane. -/
theorem carries_sum_planeConnection_iff
    (g : GaugeTransformation 𝓘(ℝ, ℝ × ℝ) ((ℝ × ℝ) ⊕ (ℝ × ℝ))
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    g.Carries (planeConnection.sum planeConnection) (planeConnection.sum planeConnection) ↔
      ((∀ p : ℝ × ℝ, g (Sum.inl p) = 1) ∨ (∀ p : ℝ × ℝ, g (Sum.inl p) = -1)) ∧
        ((∀ p : ℝ × ℝ, g (Sum.inr p) = 1) ∨ (∀ p : ℝ × ℝ, g (Sum.inr p) = -1)) := by
  rw [GaugeTransformation.carries_sum_iff,
    carries_iff_of_isIrreducible_su2 _ isIrreducible_planeConnection,
    carries_iff_of_isIrreducible_su2 _ isIrreducible_planeConnection]
  rfl

/-- The stabiliser of the connection that is `(x i + x² j) dy` on each of two planes has four
elements: it is `(±1)²`, the manifold having two connected components. -/
theorem card_stabilizer_sum_planeConnection :
    Nat.card {g : GaugeTransformation 𝓘(ℝ, ℝ × ℝ) ((ℝ × ℝ) ⊕ (ℝ × ℝ))
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) //
        g.Carries (planeConnection.sum planeConnection)
          (planeConnection.sum planeConnection)} = 4 := by
  have h2 : Nat.card (ConnectedComponents ((ℝ × ℝ) ⊕ (ℝ × ℝ))) = 2 :=
    card_connectedComponents_sum_eq_two
  have : Finite (ConnectedComponents ((ℝ × ℝ) ⊕ (ℝ × ℝ))) :=
    Nat.finite_of_card_ne_zero (by rw [h2]; norm_num)
  have : LocallyConnectedSpace ((ℝ × ℝ) ⊕ (ℝ × ℝ)) := ChartedSpace.locallyConnectedSpace (ℝ × ℝ) _
  rw [card_stabilizer_of_isIrreducible _ isIrreducible_sum_planeConnection, h2]
  norm_num

/-- An `SU(2)`-connection `A` is irreducible exactly when `H^0(M, d_A) = 0`, on a connected
manifold or not. -/
theorem isIrreducible_iff_subsingleton_twistedCohomology_zero
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    A.IsIrreducible ↔ Subsingleton (A.twistedCohomology 0) :=
  Connection.isIrreducible_su2_iff_subsingleton A

/-- For an irreducible `SU(2)`-connection, `h^0 = 0`. -/
theorem finrank_twistedCohomology_zero_of_isIrreducible
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (hA : A.IsIrreducible) :
    Module.finrank ℝ (A.twistedCohomology 0) = 0 := by
  have := (isIrreducible_iff_subsingleton_twistedCohomology_zero A).mp hA
  exact Module.finrank_zero_of_subsingleton

/-- On the disjoint union of two planes, the cohomology of degree zero of the connection that is
`(x i + x² j) dy` on each plane vanishes. -/
theorem subsingleton_twistedCohomology_zero_sum_planeConnection :
    Subsingleton ((planeConnection.sum planeConnection).twistedCohomology 0) :=
  (isIrreducible_iff_subsingleton_twistedCohomology_zero _).mp isIrreducible_sum_planeConnection

/-- On the disjoint union of two planes, the cohomology of degree zero of the connection that is
`(x i + x² j) dy` on one plane and trivial on the other does not vanish. -/
theorem not_subsingleton_twistedCohomology_zero_sum_trivial :
    ¬ Subsingleton ((planeConnection.sum
      (Connection.trivial 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ))).twistedCohomology 0) := fun h =>
  not_isIrreducible_sum_trivial ((isIrreducible_iff_subsingleton_twistedCohomology_zero _).mpr h)


/-! ### Examples with explicit matrices -/

/-- There is an irreducible `SU(2)`-connection on the plane: the connection `(x X + x² Y) dy`,
with `X` the diagonal matrix of entries `i`, `-i` and `Y` the rotation matrix of rows `0, 1` and
`-1, 0`. -/
theorem exists_isIrreducible_plane :
    ∃ A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ p v : ℝ × ℝ, A p ![v] =
        v.2 • (p.1 • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          (p.1 * p.1) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ))) ∧ A.IsIrreducible := by
  refine ⟨planeConnection, fun p v => ?_, isIrreducible_planeConnection⟩
  rw [← su2Mat_one_zero_zero, ← su2Mat_zero_one_zero]
  rfl

/-- Every `SU(2)`-connection on the real line of the form `X dt`, with `X` the diagonal matrix of
entries `i`, `-i`, fails to be irreducible. -/
theorem not_isIrreducible_line_explicit
    (A : Connection 𝓘(ℝ, ℝ) ℝ (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ t v : ℝ, A t ![v] = v • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :
    ¬ A.IsIrreducible := by
  have hAeq : A = Connection.line (SU2Rep.su2Mat 1 0 0) (su2Mat_mem_lieAlgebra 1 0 0) :=
    Connection.ext_apply fun t v => (hA t v).trans (by
      rw [← su2Mat_one_zero_zero]
      rfl)
  rw [hAeq]
  exact not_isIrreducible_line_su2

/-- There is an `SU(2)`-connection on the real line of the form `X dt`, with `X` the diagonal
matrix of entries `i`, `-i`, and it is not irreducible. -/
theorem exists_not_isIrreducible_line :
    ∃ A : Connection 𝓘(ℝ, ℝ) ℝ (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ t v : ℝ, A t ![v] =
        v • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) ∧ ¬ A.IsIrreducible := by
  refine ⟨Connection.line (SU2Rep.su2Mat 1 0 0) (su2Mat_mem_lieAlgebra 1 0 0), fun t v => ?_,
    not_isIrreducible_line_su2⟩
  rw [← su2Mat_one_zero_zero]
  rfl

/-! ### Closed three-manifolds -/

/-- An `SU(2)`-connection on a non-empty manifold all of whose values are real multiples of the
diagonal matrix `J` of entries `i`, `-i` is not irreducible: the constant gauge transformation
`J` fixes it. -/
theorem not_isIrreducible_of_forall_smul [Nonempty M]
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : M) (v : TangentSpace I x), ∃ c : ℝ,
      A x ![v] = c • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :
    ¬ A.IsIrreducible :=
  not_isIrreducible_of_commute A SU2Rep.diagI.2 SU2Rep.rotJ.2 SU2Rep.diagI_mul_rotJ_ne
    (isUnit_of_mem_specialUnitaryGroup SU2Rep.diagI.2)
    (isUnit_and_inverse_mem_specialUnitaryGroup SU2Rep.diagI.2).2 fun x v => by
      obtain ⟨c, hc⟩ := hA x v
      rw [hc, SU2Rep.coe_diagI, mul_smul_comm, smul_mul_assoc]

open Metric in
/-- On the unit sphere of `ℝ⁴`, a closed three-manifold, the flat `SU(2)`-connection `J dx₁` is
not irreducible; here `J` is the diagonal matrix of entries `i`, `-i`, and the value of `dx₁` on
a tangent vector is the coordinate of index `1` of its image in `ℝ⁴`. -/
theorem not_isIrreducible_sphere
    (A : Connection (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ x v, A x ![v] = mvfderiv (𝓡 3) (Subtype.val :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
      (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)) :
    ¬ A.IsIrreducible := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  exact not_isIrreducible_of_forall_smul A fun x v => ⟨_, hA x v⟩

open Manifold in
/-- On the flat torus of dimension three, a closed three-manifold, the flat `SU(2)`-connection
`θ J dx₀` is not irreducible, for every real number `θ`; here `J` is the diagonal matrix of
entries `i`, `-i`. -/
theorem not_isIrreducible_flatTorus (θ : ℝ)
    (A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] =
      v 0 • (θ • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))) :
    ¬ A.IsIrreducible := by
  have : Nonempty (FlatTorus 3) := ⟨FlatTorus.proj 0⟩
  exact not_isIrreducible_of_forall_smul A fun q v => ⟨_, (hA q v).trans (smul_smul _ _ _)⟩

open Manifold in
/-- There is an irreducible `SU(2)`-connection on a closed three-manifold: on the flat torus of
dimension three, the connection `(cos (2π x₁) J + sin (2π x₁) K) dx₂`, with `J` the diagonal
matrix of entries `i`, `-i` and `K` the rotation matrix of rows `0, 1` and `-1, 0`. -/
theorem exists_isIrreducible_flatTorus :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ z v : EuclideanSpace ℝ (Fin 3), A (FlatTorus.proj z) ![v] =
        v 2 • (Real.cos (2 * Real.pi * z 1) •
            (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
          Real.sin (2 * Real.pi * z 1) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      A.IsIrreducible := by
  obtain ⟨A, hA⟩ := exists_connection_torus_twist
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  refine ⟨A, ?_, (isIrreducible_iff_subsingleton_twistedCohomology_zero A).mpr ?_⟩
  · rw [← su2Mat_one_zero_zero, ← su2Mat_zero_one_zero]
    exact hA
  · have hs : Subsingleton A.parallelFunctions :=
      ⟨fun f g => Subtype.ext ((A.eq_zero_of_mem_parallelFunctions_torus hA f.2).trans
        (A.eq_zero_of_mem_parallelFunctions_torus hA g.2).symm)⟩
    exact A.twistedCohomologyZeroEquiv.injective.subsingleton

/-! ### Quotients of the three-sphere of unit quaternions -/

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

open Metric Manifold3 Quaternion in
/-- On the Poincaré homology sphere, the orbit space of the three-sphere of unit quaternions
under left multiplication by the binary icosahedral group, the `SU(2)`-connection whose
pull-back to the sphere is the form `x⁻¹ dx` is flat and irreducible: its holonomy is the
inclusion of the binary icosahedral group in `SU(2)`. -/
theorem isFlat_and_isIrreducible_poincareSphere
    (A : Connection (𝓡 3) (SphereQuotient binaryIcosahedral)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      A (SphereQuotient.mk binaryIcosahedral x)
          ![mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk binaryIcosahedral) x v] =
        toMatrix (star (x : ℍ[ℝ]) *
          mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) :
    A.IsFlat ∧ A.IsIrreducible := by
  rw [MaurerCartan.eq_quotientForm_of_pullback _ A hA]
  exact ⟨MaurerCartan.isFlat_quotientForm _,
    MaurerCartan.isIrreducible_quotientForm_binaryIcosahedral⟩

/-- There is an irreducible flat `SU(2)`-connection on a closed three-manifold: on the Poincaré
homology sphere. -/
theorem exists_isFlat_isIrreducible_poincareSphere :
    ∃ A : Connection (𝓡 3) Manifold3.PoincareSphere (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ A.IsIrreducible :=
  ⟨MaurerCartan.quotientForm Quaternion.binaryIcosahedral, MaurerCartan.isFlat_quotientForm _,
    MaurerCartan.isIrreducible_quotientForm_binaryIcosahedral⟩

open Metric Manifold3 Quaternion in
/-- On the real projective three-space, the orbit space of the three-sphere of unit quaternions
under the group `{1, -1}`, the `SU(2)`-connection whose pull-back to the sphere is the form
`x⁻¹ dx` is flat and not irreducible: its holonomy takes its values in the centre of `SU(2)`. -/
theorem isFlat_and_not_isIrreducible_projectiveSpace
    (A : Connection (𝓡 3) (SphereQuotient signSubgroup) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x),
      A (SphereQuotient.mk signSubgroup x)
          ![mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk signSubgroup) x v] =
        toMatrix (star (x : ℍ[ℝ]) *
          mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v)) :
    A.IsFlat ∧ ¬ A.IsIrreducible := by
  rw [MaurerCartan.eq_quotientForm_of_pullback _ A hA]
  exact ⟨MaurerCartan.isFlat_quotientForm _,
    MaurerCartan.not_isIrreducible_quotientForm_signSubgroup⟩

/-! ### Connections in an oriented frame -/

open scoped Manifold Quaternion in
/-- On a connected three-manifold with an oriented frame `e`, a connection of the trivial bundle
of the unit quaternions is irreducible exactly when its components in `e` are irreducible in the
sense of `InstantonFloer.Closed.IsIrreducible`, the stabiliser being the constants `1` and
`-1`. -/
theorem isIrreducible_iff_closed {M : Type*} [TopologicalSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (e : InstantonFloer.Closed.OrientedFrame o)
    (A : Connection (𝓡 3) M (Submonoid.unitSphere ℍ[ℝ])) :
    A.IsIrreducible ↔
      InstantonFloer.Closed.IsIrreducible e fun a x => A x ![e.toFun a x] :=
  (InstantonFloer.Closed.isIrreducible_components_iff e A).symm

end Gauge.IrreducibleSanity
