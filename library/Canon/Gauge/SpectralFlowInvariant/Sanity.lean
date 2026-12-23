/-
Tests for the spectral flow invariant of a flat connection.
-/
import Canon.Gauge.SpectralFlowInvariant
import Canon.Gauge.SpectralFlow.Sanity
import Canon.Lemmas.Gauge.ReidemeisterTorsion.InnerProduct

/-!
# Tests for the spectral flow invariant of a flat connection

The invariant `I_A` belongs to a flat connection of a compact group on a closed three-manifold,
with an inner product on the Lie algebra of the group that is invariant under the adjoint
action.  For such a connection it is the class of `Gauge.IsSpectralFlow`; a connection that is
not flat has none, and a connection of a group that is not compact, or of a compact set of
matrices that is not a group, has none.  It is a number: a flat connection has at most one.  It
is computed from the integer that the operators along the path `t ↦ t • A` give and from the
multiplicity of the eigenvalue zero at `A`, and it is minus that multiplicity for the trivial
connection.

The inner product is a bilinear form on the algebra of matrices, read on the Lie algebra: two
forms that agree there give the same invariants, every invariant inner product gives the same
invariant, and a form that is not positive definite there, or that conjugation by the group does
not preserve, gives none.  For `SU(2)` the invariant inner products are the positive multiples
of `-Re tr (X Y)`, and for the circle group `U(1)` they are the forms that are positive at `i`.

Values on closed flat three-manifolds, for `SU(2)`: on the three-torus the flat connection
`diag(i, -i) dx₀` has the invariant zero and the trivial connection four; on the half-turn
manifold `diag(i, -i) dx₀` has the invariant four and the trivial connection two; on the
Hantzsche–Wendt manifold the trivial connection has five.

For the circle group `U(1)` on the three-torus the flat connection `i dx₀` has the invariant
four, and the connection `i sin (2π x₁) dx₀`, which is not flat, has a spectral flow modulo
eight and no invariant.  The group of positive reals, the additive group of the reals through
the exponential, is not compact: on the three-torus its flat connection `dx₀ ⊗ 1` has a spectral
flow modulo eight and no invariant.  The numbers `0` and `1` form a compact set of reals that is
closed under products and is not a group: its trivial connection has no invariant.

On the real line every connection is flat, and the straight path from the trivial connection to
the connection `dx ⊗ 1` of the positive reals consists of the connections `t dx ⊗ 1`.
-/

namespace Gauge.SpectralFlowInvariantSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Manifold Module
open IsSpectralFlow (oddSignatureOperator)
open IsSpectralFlowInvariant (IsInvariantInnerProduct)

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {κ : LinearMap.BilinForm ℝ 𝔸}

/-- **Link.** For a compact group `G`, a set of matrices that is compact, closed under products
and holds an inverse of each of its elements, an invariant inner product `κ` on its Lie algebra
and a flat connection on a closed three-manifold, the invariant is the spectral flow modulo
eight of `Gauge.IsSpectralFlow`. -/
theorem isSpectralFlowInvariant_iff_isSpectralFlow {A : Connection (𝓡 3) M G}
    (hG : ∀ x ∈ G, ∃ y ∈ G, x * y = 1 ∧ y * x = 1) (hc : IsCompact (G : Set 𝔸))
    (hκ : IsInvariantInnerProduct G κ) (hA : A.IsFlat) (i : ZMod 8) :
    IsSpectralFlowInvariant g o κ A i ↔ IsSpectralFlow g o A i :=
  ⟨fun h => h.2.2.2, fun h => ⟨⟨hG, hc⟩, hκ, hA, h⟩⟩

/-- A connection with an invariant is flat. -/
theorem IsSpectralFlowInvariant.isFlat {A : Connection (𝓡 3) M G} {i : ZMod 8}
    (h : IsSpectralFlowInvariant g o κ A i) : A.IsFlat :=
  h.2.2.1

/-- A connection that is not flat has no invariant. -/
theorem not_isSpectralFlowInvariant_of_not_isFlat {A : Connection (𝓡 3) M G} (hA : ¬ A.IsFlat)
    (i : ZMod 8) : ¬ IsSpectralFlowInvariant g o κ A i :=
  fun h => hA h.2.2.1

/-- **The group is a compact group.** If a connection of `G` has an invariant, then `G` is
compact and is a group: the inverse of each of its elements lies in it, so that its elements
are invertible matrices. -/
theorem IsSpectralFlowInvariant.isCompact_and_exists_inv {A : Connection (𝓡 3) M G} {i : ZMod 8}
    (h : IsSpectralFlowInvariant g o κ A i) :
    IsCompact (G : Set 𝔸) ∧ (∀ x ∈ G, IsUnit x) ∧ ∀ x ∈ G, ∃ y ∈ G, x * y = 1 ∧ y * x = 1 :=
  ⟨h.1.2, fun x hx => by
    obtain ⟨y, -, hxy, hyx⟩ := h.1.1 x hx
    exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩, h.1.1⟩

/-- A connection of a group that is not compact has no invariant. -/
theorem not_isSpectralFlowInvariant_of_not_isCompact {A : Connection (𝓡 3) M G}
    (hc : ¬ IsCompact (G : Set 𝔸)) (i : ZMod 8) : ¬ IsSpectralFlowInvariant g o κ A i :=
  fun h => hc h.1.2

/-- **The inner product.** If a connection of `G` has an invariant for the form `κ`, then on
the Lie algebra of `G` the form is symmetric and positive definite, and conjugation by an
element `a` of `G`, whose inverse is `b`, preserves it. -/
theorem IsSpectralFlowInvariant.form_comm_and_pos_and_conj {A : Connection (𝓡 3) M G}
    {i : ZMod 8} (h : IsSpectralFlowInvariant g o κ A i) :
    (∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, κ X Y = κ Y X) ∧
      (∀ X ∈ lieAlgebra G, X ≠ 0 → 0 < κ X X) ∧
      ∀ a ∈ G, ∀ b : 𝔸, a * b = 1 → ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G,
        κ (a * X * b) (a * Y * b) = κ X Y := by
  obtain ⟨⟨hG, -⟩, ⟨hsymm, hpos, hinv⟩, -, -⟩ := h
  refine ⟨fun X hX Y hY => hsymm X (Submodule.subset_span hX) Y (Submodule.subset_span hY),
    fun X hX h0 => hpos X (Submodule.subset_span hX) h0, fun a ha b hab X hX Y hY => ?_⟩
  obtain ⟨y, hy, hay, hya⟩ := hG a ha
  have hb : b = y := by
    calc b = y * a * b := by rw [hya, one_mul]
      _ = y := by rw [mul_assoc, hab, mul_one]
  subst hb
  exact hinv a ha b hy hay hya X (Submodule.subset_span hX) Y (Submodule.subset_span hY)

omit [FiniteDimensional ℝ 𝔸] in
/-- Two bilinear forms that agree on a set agree on its real span. -/
theorem form_eq_on_span {κ' : LinearMap.BilinForm ℝ 𝔸} {s : Set 𝔸}
    (h : ∀ X ∈ s, ∀ Y ∈ s, κ X Y = κ' X Y) :
    ∀ X ∈ Submodule.span ℝ s, ∀ Y ∈ Submodule.span ℝ s, κ X Y = κ' X Y := by
  have h1 : ∀ Y ∈ s, ∀ X ∈ Submodule.span ℝ s, κ X Y = κ' X Y := fun Y hY X hX => by
    refine Submodule.span_induction (p := fun X _ => κ X Y = κ' X Y) (fun X hX => h X hX Y hY)
      ?_ ?_ ?_ hX
    · simp
    · intro X X' _ _ e e'
      simp [e, e']
    · intro c X _ e
      simp [e]
  intro X hX Y hY
  refine Submodule.span_induction (p := fun Y _ => κ X Y = κ' X Y) (fun Y hY => h1 Y hY X hX)
    ?_ ?_ ?_ hY
  · simp
  · intro Y Y' _ _ e e'
    simp [e, e']
  · intro c Y _ e
    simp [e]

/-- **Only the values on the Lie algebra count.** Two forms that agree on the Lie algebra of
`G` give the same invariants: the form is read on the Lie algebra, and its values on the other
elements of the algebra `𝔸` play no role. -/
theorem isSpectralFlowInvariant_congr_form {κ' : LinearMap.BilinForm ℝ 𝔸}
    {A : Connection (𝓡 3) M G}
    (hκ : ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, κ X Y = κ' X Y) (i : ZMod 8) :
    IsSpectralFlowInvariant g o κ A i ↔ IsSpectralFlowInvariant g o κ' A i := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have key : ∀ {κ κ' : LinearMap.BilinForm ℝ 𝔸},
      (∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, κ X Y = κ' X Y) →
      IsInvariantInnerProduct G κ → IsInvariantInnerProduct G κ' := fun {κ κ'} hκ h => by
    have hs := form_eq_on_span hκ
    refine ⟨fun X hX Y hY => ?_, fun X hX h0 => ?_, fun a ha b hb hab hba X hX Y hY => ?_⟩
    · rw [← hs X hX Y hY, ← hs Y hY X hX]
      exact h.1 X hX Y hY
    · rw [← hs X hX X hX]
      exact h.2.1 X hX h0
    · have hc : ∀ Z ∈ Submodule.span ℝ (lieAlgebra G),
          a * Z * b ∈ Submodule.span ℝ (lieAlgebra G) := fun Z hZ =>
        units_conj_mem_span_lieAlgebra ⟨a, b, hab, hba⟩ ha hb hZ
      rw [← hs _ (hc X hX) _ (hc Y hY), ← hs X hX Y hY]
      exact h.2.2 a ha b hb hab hba X hX Y hY
  exact ⟨fun h => ⟨h.1, key hκ h.2.1, h.2.2⟩,
    fun h => ⟨h.1, key (fun X hX Y hY => (hκ X hX Y hY).symm) h.2.1, h.2.2⟩⟩

/-- **The invariant does not depend on the inner product.** If a connection has the invariant
`i` for one invariant inner product, it has the invariant `i` for every invariant inner product
on the Lie algebra of the group. -/
theorem IsSpectralFlowInvariant.of_isInvariantInnerProduct {κ' : LinearMap.BilinForm ℝ 𝔸}
    {A : Connection (𝓡 3) M G} {i : ZMod 8} (h : IsSpectralFlowInvariant g o κ A i)
    (hκ' : IsInvariantInnerProduct G κ') : IsSpectralFlowInvariant g o κ' A i :=
  ⟨h.1, hκ', h.2.2⟩

/-- **Rescaling the inner product.** A positive multiple of the form gives the same
invariants. -/
theorem isSpectralFlowInvariant_smul_form_iff {A : Connection (𝓡 3) M G} {c : ℝ} (hc : 0 < c)
    (i : ZMod 8) :
    IsSpectralFlowInvariant g o (c • κ) A i ↔ IsSpectralFlowInvariant g o κ A i := by
  have key : ∀ {c : ℝ} {κ : LinearMap.BilinForm ℝ 𝔸}, 0 < c → IsInvariantInnerProduct G κ →
      IsInvariantInnerProduct G (c • κ) := fun {c κ} hc hκ =>
    ⟨fun X hX Y hY => by simp only [LinearMap.smul_apply, hκ.1 X hX Y hY],
      fun X hX h0 => by
        simp only [LinearMap.smul_apply, smul_eq_mul]
        exact mul_pos hc (hκ.2.1 X hX h0),
      fun a ha b hb hab hba X hX Y hY => by
        simp only [LinearMap.smul_apply, hκ.2.2 a ha b hb hab hba X hX Y hY]⟩
  refine ⟨fun h => ⟨h.1, ?_, h.2.2⟩, fun h => ⟨h.1, key hc h.2.1, h.2.2⟩⟩
  have h1 := key (inv_pos.2 hc) h.2.1
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h1

/-- **The zero form.** If the Lie algebra of `G` is not zero, no connection has an invariant
for the zero form: an inner product is positive definite. -/
theorem not_isSpectralFlowInvariant_zero_form {A : Connection (𝓡 3) M G} {X : 𝔸}
    (hX : X ∈ lieAlgebra G) (h0 : X ≠ 0) (i : ZMod 8) :
    ¬ IsSpectralFlowInvariant g o (0 : LinearMap.BilinForm ℝ 𝔸) A i := fun h =>
  lt_irrefl (0 : ℝ) (by simpa using h.2.1.2.1 X (Submodule.subset_span hX) h0)

/-- **The negative of an inner product.** If a connection has an invariant for the form `κ` and
the Lie algebra of `G` is not zero, no connection has an invariant for `-κ`. -/
theorem IsSpectralFlowInvariant.not_neg_form {A A' : Connection (𝓡 3) M G} {i : ZMod 8}
    (h : IsSpectralFlowInvariant g o κ A i) {X : 𝔸} (hX : X ∈ lieAlgebra G) (h0 : X ≠ 0)
    (j : ZMod 8) : ¬ IsSpectralFlowInvariant g o (-κ) A' j := fun h' => by
  have h1 := h.2.1.2.1 X (Submodule.subset_span hX) h0
  have h2 := h'.2.1.2.1 X (Submodule.subset_span hX) h0
  simp only [LinearMap.neg_apply] at h2
  linarith

/-- **The invariant is a number.** For a given metric and orientation a flat connection has at
most one invariant, whatever the invariant inner products. -/
theorem IsSpectralFlowInvariant.unique {κ' : LinearMap.BilinForm ℝ 𝔸} {A : Connection (𝓡 3) M G}
    {i j : ZMod 8} (hi : IsSpectralFlowInvariant g o κ A i)
    (hj : IsSpectralFlowInvariant g o κ' A j) : i = j :=
  hi.2.2.2.unique hj.2.2.2

/-- **The integer and the class.** If the operators `L_t` along the path `t ↦ t • A` of a flat
connection `A` of a compact group have the spectral flow `n`, the invariant of `A` is the class
of `n` less the multiplicity of the eigenvalue zero of the operator of `A`, and no other class:
an eigenvalue zero counts as negative at `A`. -/
theorem isSpectralFlowInvariant_iff_of_isSpectralFlow {A : Connection (𝓡 3) M G}
    (hG : ∀ x ∈ G, ∃ y ∈ G, x * y = 1 ∧ y * x = 1) (hc : IsCompact (G : Set 𝔸))
    (hκ : IsInvariantInnerProduct G κ) (hA : A.IsFlat) {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t : ℝ => oddSignatureOperator (t • A) g o) 0 1 n)
    (i : ZMod 8) :
    IsSpectralFlowInvariant g o κ A i ↔
      i = (n : ZMod 8) - (SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} : ZMod 8) :=
  (isSpectralFlowInvariant_iff_isSpectralFlow hG hc hκ hA i).trans
    (isSpectralFlow_iff_of_isSpectralFlow h i)

/-- **No eigenvalue zero at `A`.** If zero is not an eigenvalue of the operator of the flat
connection `A` of a compact group, as when the cohomology of `d_A` vanishes in degrees zero and
one, the invariant is the class of the spectral flow of the operators along the path, and the
rule for an eigenvalue zero at `A` plays no role. -/
theorem isSpectralFlowInvariant_iff_of_eigenspace_zero_eq_bot {A : Connection (𝓡 3) M G}
    (hG : ∀ x ∈ G, ∃ y ∈ G, x * y = 1 ∧ y * x = 1) (hc : IsCompact (G : Set 𝔸))
    (hκ : IsInvariantInnerProduct G κ) (hA : A.IsFlat)
    (h0 : SpectralFlow.eigenspace (oddSignatureOperator A g o) 0 = ⊥) (i : ZMod 8) :
    IsSpectralFlowInvariant g o κ A i ↔ ∃ n : ℤ, SpectralFlow.IsSpectralFlow
      (fun t : ℝ => oddSignatureOperator (t • A) g o) 0 1 n ∧ (n : ZMod 8) = i :=
  (isSpectralFlowInvariant_iff_isSpectralFlow hG hc hκ hA i).trans
    (isSpectralFlow_iff_of_eigenspace_zero_eq_bot h0 i)

/-- **The trivial connection.** The trivial connection is flat, nothing flows along its constant
path, and its invariant, if there is one, is minus the multiplicity of the eigenvalue zero of
its operator: an eigenvalue zero counts as non-negative at the start of the path and as negative
at its end. -/
theorem IsSpectralFlowInvariant.eq_neg_eigenCount_trivial {i : ZMod 8}
    (h : IsSpectralFlowInvariant g o κ (Connection.trivial (𝓡 3) M G) i) :
    i = -(SpectralFlow.eigenCount
      (oddSignatureOperator (Connection.trivial (𝓡 3) M G) g o) {0} : ZMod 8) :=
  h.2.2.2.eq_neg_eigenCount_trivial

/-- **Reversing the orientation.** If `i` is the invariant of the flat connection `A`, then for
the reversed orientation the invariant is `-i`, less the multiplicities of the eigenvalue zero
of the operators of `A` and of the trivial connection. -/
theorem IsSpectralFlowInvariant.neg_orientation {A : Connection (𝓡 3) M G} {i : ZMod 8}
    (h : IsSpectralFlowInvariant g o κ A i) :
    IsSpectralFlowInvariant g (-o) κ A
      (-i - (SpectralFlow.eigenCount (oddSignatureOperator A g o) {0} : ZMod 8) -
        (SpectralFlow.eigenCount
          (oddSignatureOperator (Connection.trivial (𝓡 3) M G) g o) {0} : ZMod 8)) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.neg_orientation⟩

/-- **Constant gauge transformations.** If a gauge transformation that is constant on `M`
carries the connection `A` to the connection `A'`, the two connections are both flat or both
not, and they have the same invariant, for every metric, orientation and inner product. -/
theorem IsSpectralFlowInvariant.iff_of_carries_of_const [CompleteSpace 𝔸]
    {A A' : Connection (𝓡 3) M G} (γ : GaugeTransformation (𝓡 3) M G)
    (hγ : ∀ x y : M, γ x = γ y) (hc : γ.Carries A A') (i : ZMod 8) :
    IsSpectralFlowInvariant g o κ A' i ↔ IsSpectralFlowInvariant g o κ A i :=
  and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (GaugeEquivalenceSanity.isFlat_iff_of_gaugeEquivalent ⟨γ, hc⟩).symm
      (IsSpectralFlow.iff_of_carries_of_const γ hγ hc i)))

end General

/-! ### The invariant inner products of groups of unitary matrices -/

section InnerProduct

/-- **Link.** For a group of unitary matrices the invariant inner products of this definition
are those of `Gauge.IsReidemeisterTorsion`, for which the inverse of a matrix of the group is
its conjugate transpose. -/
theorem isInvariantInnerProduct_iff_of_le_unitaryGroup {n : ℕ}
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hinv : ∀ x ∈ G, ∃ y ∈ G, x * y = 1 ∧ y * x = 1)
    (B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    IsInvariantInnerProduct G B ↔ IsReidemeisterTorsion.IsInvariantInnerProduct G B := by
  have hstar : ∀ a ∈ G, ∀ b : Matrix (Fin n) (Fin n) ℂ, a * b = 1 → b = star a :=
    fun a ha b hab => by
      have h1 : star a * a = 1 := Matrix.mem_unitaryGroup_iff'.1 (hG ha)
      calc b = star a * a * b := by rw [h1, one_mul]
        _ = star a := by rw [mul_assoc, hab, mul_one]
  constructor
  · rintro ⟨hs, hp, hi⟩
    refine ⟨hs, hp, fun a ha X hX Y hY => ?_⟩
    obtain ⟨y, hy, hay, hya⟩ := hinv a ha
    rw [← hstar a ha y hay]
    exact hi a ha y hy hay hya X hX Y hY
  · rintro ⟨hs, hp, hi⟩
    refine ⟨hs, hp, fun a ha b _ hab _ X hX Y hY => ?_⟩
    rw [hstar a ha b hab]
    exact hi a ha X hX Y hY

/-- **The trace form.** For a group of unitary matrices the form `-Re tr (X Y)` is an invariant
inner product on the Lie algebra, which consists of skew-Hermitian matrices. -/
theorem isInvariantInnerProduct_of_forall_eq_neg_trace {n : ℕ}
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hinv : ∀ x ∈ G, ∃ y ∈ G, x * y = 1 ∧ y * x = 1)
    {κ : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hκ : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, κ X Y = -(X * Y).trace.re) :
    IsInvariantInnerProduct G κ := by
  have h : κ = IsReidemeisterTorsion.traceForm n :=
    LinearMap.ext₂ fun X Y => (hκ X Y).trans (IsReidemeisterTorsion.traceForm_apply X Y).symm
  rw [h]
  exact (isInvariantInnerProduct_iff_of_le_unitaryGroup hG hinv _).2
    (isInvariantInnerProduct_traceForm hG)

/-- The group `SU(n)` is a group: it holds an inverse of each of its matrices. -/
theorem exists_inv_mem_specialUnitaryGroup {n : ℕ} :
    ∀ x ∈ Matrix.specialUnitaryGroup (Fin n) ℂ,
      ∃ y ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, x * y = 1 ∧ y * x = 1 := fun x hx =>
  ⟨((⟨x, hx⟩ : Matrix.specialUnitaryGroup (Fin n) ℂ)⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ),
    Subtype.coe_prop _,
    congrArg Subtype.val (mul_inv_cancel (⟨x, hx⟩ : Matrix.specialUnitaryGroup (Fin n) ℂ)),
    congrArg Subtype.val (inv_mul_cancel (⟨x, hx⟩ : Matrix.specialUnitaryGroup (Fin n) ℂ))⟩

/-- **The invariant inner products of `SU(2)`.** A form is an invariant inner product on the
Lie algebra of `SU(2)` exactly when it is there a positive multiple of `-Re tr (X Y)`. -/
theorem isInvariantInnerProduct_specialUnitaryGroup_two_iff
    (κ : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) :
    IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) κ ↔
      ∃ c : ℝ, 0 < c ∧ ∀ X ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ),
        ∀ Y ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ),
          κ X Y = -(c * (X * Y).trace.re) := by
  have hspan : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) ↔
        X ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := fun X =>
    Set.ext_iff.1 (coe_span_lieAlgebra_specialUnitaryGroup (Fin 2)) X
  rw [isInvariantInnerProduct_iff_of_le_unitaryGroup (specialUnitaryGroup_le_unitaryGroup 2)
    exists_inv_mem_specialUnitaryGroup]
  constructor
  · intro h
    obtain ⟨c, hc, hB⟩ := exists_pos_forall_eq_mul_traceForm h
    refine ⟨c, hc, fun X hX Y hY => ?_⟩
    rw [hB X ((hspan X).2 hX) Y ((hspan Y).2 hY), IsReidemeisterTorsion.traceForm_apply]
    ring
  · rintro ⟨c, hc, hB⟩
    refine IsReidemeisterTorsion.IsInvariantInnerProduct.congr
      (specialUnitaryGroup_le_unitaryGroup 2) (isCompact_specialUnitaryGroup 2)
      (fun X hX Y hY => ?_)
      ((isInvariantInnerProduct_traceForm (specialUnitaryGroup_le_unitaryGroup 2)).smul hc)
    rw [hB X ((hspan X).1 hX) Y ((hspan Y).1 hY)]
    simp only [LinearMap.smul_apply, smul_eq_mul, IsReidemeisterTorsion.traceForm_apply]
    ring

end InnerProduct

/-! ### Values on closed flat three-manifolds -/

section Values

variable {κ : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}

/-- **The three-torus.** For the compact group `SU(2)` on the flat three-torus, a closed oriented
Riemannian three-manifold, and every invariant inner product, the invariant of the flat
connection `diag(i, -i) dx₀` is zero and no other class: the operators along the path
`t ↦ t diag(i, -i) dx₀` have the spectral flow `-4`, and the eigenvalue zero has the
multiplicity four at the end of the path. -/
theorem isSpectralFlowInvariant_coordinateConnection_diag_iff
    (hκ : IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) κ) (i : ZMod 8) :
    IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3) κ
      (coordinateConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup) i ↔ i = 0 :=
  (isSpectralFlowInvariant_iff_isSpectralFlow exists_inv_mem_specialUnitaryGroup
    (isCompact_specialUnitaryGroup 2) hκ (isFlat_coordinateConnection _ _) i).trans
    (isSpectralFlow_coordinateConnection_diag_iff i)

/-- **The trivial connection on the three-torus, and the inner products of `SU(2)`.** For
`SU(2)` on the flat three-torus the trivial connection has an invariant for the form `κ` exactly
when `κ` is, on the Lie algebra, a positive multiple of `-Re tr (X Y)`; the invariant is then
four, the class of `-12`, and no other class: the eigenvalue zero of its operator has the
multiplicity `4 · 3`. -/
theorem isSpectralFlowInvariant_trivial_flatTorus_iff
    (κ : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (i : ZMod 8) :
    IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3) κ
      (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)) i ↔
      (∃ c : ℝ, 0 < c ∧ ∀ X ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ),
        ∀ Y ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ),
          κ X Y = -(c * (X * Y).trace.re)) ∧ i = 4 :=
  ⟨fun h => ⟨(isInvariantInnerProduct_specialUnitaryGroup_two_iff κ).1 h.2.1,
      h.2.2.2.unique isSpectralFlow_trivial_flatTorus_specialUnitaryGroup⟩,
    fun h => ⟨⟨exists_inv_mem_specialUnitaryGroup, isCompact_specialUnitaryGroup 2⟩,
      (isInvariantInnerProduct_specialUnitaryGroup_two_iff κ).2 h.1,
      ConnectionSanity.isFlat_trivial,
      h.2 ▸ isSpectralFlow_trivial_flatTorus_specialUnitaryGroup⟩⟩

/-- **Reading modulo eight.** On the flat three-torus the `SU(2)`-connection
`2π diag(i, -i) dx₀` is flat and gauge equivalent to the trivial connection, through a gauge
transformation that is not constant, and it has the invariant of the trivial connection, four
and no other class: along its path eigenvalues cross zero, the flow being `-4 + 0 + 4` in three
pieces, and the eigenvalue zero has the multiplicity twelve at its end, as for the trivial
connection. -/
theorem isSpectralFlowInvariant_coordinateConnection_two_pi_diag_iff
    (hκ : IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) κ) (i : ZMod 8) :
    GaugeEquivalent
      (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (coordinateConnection
        ((2 * Real.pi) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (2 * Real.pi))) ∧
    (IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3) κ
      (coordinateConnection
        ((2 * Real.pi) • (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ))
        (smul_mem_lieAlgebra diag_mem_lieAlgebra_specialUnitaryGroup (2 * Real.pi))) i ↔
      i = 4) :=
  ⟨gaugeEquivalent_trivial_coordinateConnection_two_pi_diag,
    (isSpectralFlowInvariant_iff_isSpectralFlow exists_inv_mem_specialUnitaryGroup
      (isCompact_specialUnitaryGroup 2) hκ (isFlat_coordinateConnection _ _) i).trans
      (isSpectralFlow_coordinateConnection_two_pi_diag_iff i)⟩

/-- **The half-turn manifold.** For `SU(2)` on the half-turn manifold with its flat metric, the
quotient of the three-torus by the screw motion `(x, y, z) ↦ (x + 1/2, -y, -z)`, and every
invariant inner product, the invariant of the flat connection `diag(i, -i) dx₀` is four, the
class of `-2 - 2`, and no other class. -/
theorem isSpectralFlowInvariant_halfTurnConnection_diag_iff
    (hκ : IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) κ) (i : ZMod 8) :
    IsSpectralFlowInvariant HalfTurn.metric HalfTurn.orientation κ
      (halfTurnConnection (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
        diag_mem_lieAlgebra_specialUnitaryGroup) i ↔ i = 4 :=
  (isSpectralFlowInvariant_iff_isSpectralFlow exists_inv_mem_specialUnitaryGroup
    (isCompact_specialUnitaryGroup 2) hκ (isFlat_halfTurnConnection _ _) i).trans
    (isSpectralFlow_halfTurnConnection_diag_iff i)

/-- **A class which is not its own negative.** For `SU(2)` on the half-turn manifold the
invariant of the trivial connection is two, the class of `-6`, and no other class; in particular
it is not six: the value depends on the sign with which the crossings and the eigenvalue zero
are counted. -/
theorem isSpectralFlowInvariant_trivial_halfTurn_iff
    (hκ : IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) κ) (i : ZMod 8) :
    IsSpectralFlowInvariant HalfTurn.metric HalfTurn.orientation κ
      (Connection.trivial (𝓡 3) HalfTurn (Matrix.specialUnitaryGroup (Fin 2) ℂ)) i ↔ i = 2 :=
  (isSpectralFlowInvariant_iff_isSpectralFlow exists_inv_mem_specialUnitaryGroup
    (isCompact_specialUnitaryGroup 2) hκ ConnectionSanity.isFlat_trivial i).trans
    ⟨fun h => h.unique isSpectralFlow_trivial_halfTurn,
      fun h => h ▸ isSpectralFlow_trivial_halfTurn⟩

/-- **The Hantzsche–Wendt manifold.** On this closed flat three-manifold, which has no harmonic
one-forms, the invariant of the trivial `SU(2)`-connection is five, the class of `-3`, and no
other class: the kernel of its operator is `H⁰ ⊕ H¹` of the trivial connection, of dimension
`3 + 0`. -/
theorem isSpectralFlowInvariant_trivial_hantzscheWendt_iff
    (hκ : IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) κ) (i : ZMod 8) :
    IsSpectralFlowInvariant HantzscheWendt.metric HantzscheWendt.orientation κ
      (Connection.trivial (𝓡 3) HantzscheWendt (Matrix.specialUnitaryGroup (Fin 2) ℂ)) i ↔
      i = 5 :=
  (isSpectralFlowInvariant_iff_isSpectralFlow exists_inv_mem_specialUnitaryGroup
    (isCompact_specialUnitaryGroup 2) hκ ConnectionSanity.isFlat_trivial i).trans
    (isSpectralFlow_trivial_hantzscheWendt_iff i)

/-- **Flow, multiplicities and invariant.** There is a closed three-manifold with a Riemannian
metric, an orientation and a flat `SU(2)`-connection `A` for which the operators along the path
`t ↦ t • A` have the spectral flow `-2`, the eigenvalue zero has the multiplicity two for the
operator of `A` and six for that of the trivial connection, and, for the inner product
`-Re tr (X Y)`, the invariant of `A` is four, the class of `-2 - 2`, and that of the trivial
connection is two, the class of `0 - 6`, and no other classes: not six, the class of `-2` and
of `2 + 6 - 2`, and not zero. -/
theorem exists_isFlat_isSpectralFlowInvariant_four_of_count :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x))
      (o : Manifold.Orientation (𝓡 3) M)
      (κ : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
      (A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      (∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, κ X Y = -(X * Y).trace.re) ∧
      A.IsFlat ∧
      SpectralFlow.IsSpectralFlow
        (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • A) g o) 0 1 (-2) ∧
      SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator A g o) {0} = 2 ∧
      SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator
        (Connection.trivial (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) g o) {0} = 6 ∧
      (∀ i : ZMod 8, IsSpectralFlowInvariant g o κ A i ↔ i = 4) ∧
      ∀ i : ZMod 8, IsSpectralFlowInvariant g o κ
        (Connection.trivial (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) i ↔ i = 2 := by
  have hκ : IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (IsReidemeisterTorsion.traceForm 2) :=
    isInvariantInnerProduct_of_forall_eq_neg_trace (specialUnitaryGroup_le_unitaryGroup 2)
      exists_inv_mem_specialUnitaryGroup IsReidemeisterTorsion.traceForm_apply
  refine ⟨HalfTurn, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    HalfTurn.metric, HalfTurn.orientation, IsReidemeisterTorsion.traceForm 2,
    halfTurnConnection _ diag_mem_lieAlgebra_specialUnitaryGroup,
    IsReidemeisterTorsion.traceForm_apply,
    isFlat_halfTurnConnection _ _, ?_, eigenCount_zero_halfTurn_diag,
    eigenCount_zero_trivial_halfTurn, isSpectralFlowInvariant_halfTurnConnection_diag_iff hκ,
    isSpectralFlowInvariant_trivial_halfTurn_iff hκ⟩
  simp only [smul_halfTurnConnection]
  exact IsSpectralFlow.oddSignatureOperator_isSpectralFlow_halfTurn

/-- **A form that is not positive definite.** For `SU(2)` on the flat three-torus the trivial
connection is flat and has the spectral flow four modulo eight.  The zero form is symmetric and
invariant under conjugation, but it is not an inner product: for it the trivial connection has
no invariant. -/
theorem not_isSpectralFlowInvariant_zero_form_trivial_flatTorus :
    (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)).IsFlat ∧
      IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
        (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)) 4 ∧
      ∀ i : ZMod 8, ¬ IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3)
        (0 : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
        (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)) i := by
  refine ⟨ConnectionSanity.isFlat_trivial, isSpectralFlow_trivial_flatTorus_specialUnitaryGroup,
    fun i => not_isSpectralFlowInvariant_zero_form (su2Mat_mem_lieAlgebra 1 0 0) (fun h => ?_) i⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [SU2Rep.su2Mat] at h00

/-- **An inner product that is not invariant.** On the Lie algebra of `SU(2)` the form
`-Re tr (X Y) + Re X₀₁ · Re Y₀₁` is symmetric and positive definite, but conjugation by the
matrices of `SU(2)` does not preserve it: the matrix `(1 + k) / √2` carries `diag(i, -i)`, of
square length two, to a matrix of square length three.  For this form the trivial connection
on the flat three-torus, which is flat and has the spectral flow four modulo eight, has no
invariant. -/
theorem exists_form_not_isSpectralFlowInvariant_trivial_flatTorus :
    ∃ κ : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
        κ X Y = -(X * Y).trace.re + (X 0 1).re * (Y 0 1).re) ∧
      (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)).IsFlat ∧
      IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
        (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)) 4 ∧
      ∀ i : ZMod 8, ¬ IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3) κ
        (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)) i := by
  have he : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (Complex.reLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (1 : Fin 2)) X = (X 0 1).re :=
    fun X => rfl
  have hκ : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      (IsReidemeisterTorsion.traceForm 2 + (LinearMap.mul ℝ ℝ).compl₁₂
        (Complex.reLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (1 : Fin 2))
        (Complex.reLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (1 : Fin 2))) X Y =
      -(X * Y).trace.re + (X 0 1).re * (Y 0 1).re := fun X Y => by
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      IsReidemeisterTorsion.traceForm_apply, he]
  refine ⟨_, hκ, ConnectionSanity.isFlat_trivial,
    isSpectralFlow_trivial_flatTorus_specialUnitaryGroup, fun i h => ?_⟩
  have h' : IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3)
      (IsReidemeisterTorsion.traceForm 2 + (LinearMap.mul ℝ ℝ).compl₁₂
        (Complex.reLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (1 : Fin 2))
        (Complex.reLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (1 : Fin 2)))
      (Connection.trivial (𝓡 3) (FlatTorus 3) (Matrix.specialUnitaryGroup (Fin 2) ℂ)) i := h
  obtain ⟨-, -, hinv⟩ := IsSpectralFlowInvariant.form_comm_and_pos_and_conj h'
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have ha : (Real.sqrt 2)⁻¹ • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + SU2Rep.su2Mat 0 0 1) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    smul_one_add_su2Mat_mem_specialUnitaryGroup (by linarith)
  have h1 := hinv _ ha (star _)
    (Matrix.mem_unitaryGroup_iff.1 (specialUnitaryGroup_le_unitaryGroup 2 ha))
    _ (su2Mat_mem_lieAlgebra 1 0 0) _ (su2Mat_mem_lieAlgebra 1 0 0)
  rw [smul_one_add_su2Mat_zero_zero_one_conj hs, hκ, hκ, ← IsReidemeisterTorsion.traceForm_apply,
    ← IsReidemeisterTorsion.traceForm_apply, traceForm_two_su2Mat, traceForm_two_su2Mat] at h1
  norm_num [SU2Rep.su2Mat] at h1

end Values

/-! ### The circle group, a connection that is not flat, and sets of matrices that are not
compact groups -/

section Abelian

/-- The Lie algebra of the circle group `U(1)`, the complex numbers of norm one, consists of the
purely imaginary numbers. -/
theorem mem_lieAlgebra_unitSphere_iff (X : ℂ) :
    X ∈ lieAlgebra (Submonoid.unitSphere ℂ) ↔ X.re = 0 := by
  have key : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Submonoid.unitSphere ℂ ↔ t * X.re = 0 :=
    fun t => by
      rw [← Complex.exp_eq_exp_ℂ]
      change Complex.exp (t • X) ∈ Metric.sphere (0 : ℂ) 1 ↔ _
      rw [mem_sphere_zero_iff_norm, Complex.norm_exp, Real.exp_eq_one_iff, Complex.smul_re,
        smul_eq_mul]
  exact ⟨fun h => by simpa using (key 1).1 (h 1), fun h t => (key t).2 (by rw [h, mul_zero])⟩

/-- The number `i` lies in the Lie algebra of the circle group. -/
theorem I_mem_lieAlgebra_unitSphere : Complex.I ∈ lieAlgebra (Submonoid.unitSphere ℂ) :=
  (mem_lieAlgebra_unitSphere_iff _).2 Complex.I_re


/-- The Lie algebra of the circle group is the real line through `i`. -/
theorem span_lieAlgebra_unitSphere :
    Submodule.span ℝ (lieAlgebra (Submonoid.unitSphere ℂ)) = ℝ ∙ Complex.I := by
  refine le_antisymm (Submodule.span_le.2 fun X hX => ?_)
    (Submodule.span_mono (Set.singleton_subset_iff.2 I_mem_lieAlgebra_unitSphere))
  refine Submodule.mem_span_singleton.2 ⟨X.im, ?_⟩
  apply Complex.ext <;> simp [(mem_lieAlgebra_unitSphere_iff X).1 hX]

/-- The Lie algebra of the circle group has dimension one. -/
theorem finrank_span_lieAlgebra_unitSphere :
    finrank ℝ (Submodule.span ℝ (lieAlgebra (Submonoid.unitSphere ℂ))) = 1 := by
  rw [span_lieAlgebra_unitSphere, finrank_span_singleton Complex.I_ne_zero]

/-- The circle group `U(1)` is a compact group: it holds the inverse of each of its elements and
is compact. -/
theorem exists_inv_mem_unitSphere_and_isCompact :
    (∀ x ∈ Submonoid.unitSphere ℂ, ∃ y ∈ Submonoid.unitSphere ℂ, x * y = 1 ∧ y * x = 1) ∧
      IsCompact (Submonoid.unitSphere ℂ : Set ℂ) := by
  refine ⟨fun x hx => ?_, isCompact_sphere (0 : ℂ) 1⟩
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx1
  exact ⟨x⁻¹, mem_sphere_zero_iff_norm.2 (by rw [norm_inv, hx1, inv_one]),
    mul_inv_cancel₀ hx0, inv_mul_cancel₀ hx0⟩

/-- **The invariant inner products of the circle group.** The Lie algebra of `U(1)` is the line
through `i`, and conjugation is trivial: a form is an invariant inner product on it exactly when
its value at `i` is positive. -/
theorem isInvariantInnerProduct_unitSphere_iff (κ : LinearMap.BilinForm ℝ ℂ) :
    IsInvariantInnerProduct (Submonoid.unitSphere ℂ) κ ↔ 0 < κ Complex.I Complex.I := by
  constructor
  · intro h
    exact h.2.1 Complex.I (Submodule.subset_span I_mem_lieAlgebra_unitSphere) Complex.I_ne_zero
  · intro h
    rw [IsInvariantInnerProduct, span_lieAlgebra_unitSphere]
    refine ⟨fun X hX Y hY => ?_, fun X hX h0 => ?_, fun a _ b _ hab _ X _ Y _ => ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hX
      obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.1 hY
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    · obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hX
      have hx : x ≠ 0 := fun hx => h0 (by rw [hx, zero_smul])
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.2 hx) h
    · rw [mul_right_comm a X b, mul_right_comm a Y b, hab, one_mul, one_mul]

/-- **The circle group.** For the compact abelian group `U(1)` of the complex numbers of norm
one, on the flat three-torus, the flat connection `i dx₀` has an invariant for the form `κ`
exactly when `κ (i, i)` is positive, which makes `κ` an inner product on the Lie algebra; the
invariant is then four, the class of `-4`, and no other class: the bracket vanishes, the
operators along the path are all equal and nothing flows, and the eigenvalue zero has the
multiplicity `4 · 1` at the end. -/
theorem isSpectralFlowInvariant_coordinateConnection_unitSphere_iff
    (κ : LinearMap.BilinForm ℝ ℂ) (i : ZMod 8) :
    IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3) κ
      (coordinateConnection (G := Submonoid.unitSphere ℂ) Complex.I
        I_mem_lieAlgebra_unitSphere) i ↔ 0 < κ Complex.I Complex.I ∧ i = 4 := by
  have h4 : (-((4 * 1 : ℕ) : ZMod 8)) = 4 := by decide
  have hflow := isSpectralFlow_flatTorus_iff_of_commutative
    (coordinateConnection (G := Submonoid.unitSphere ℂ) Complex.I I_mem_lieAlgebra_unitSphere) i
  rw [finrank_span_lieAlgebra_unitSphere, h4] at hflow
  exact ⟨fun h => ⟨(isInvariantInnerProduct_unitSphere_iff κ).1 h.2.1, hflow.1 h.2.2.2⟩,
    fun h => ⟨exists_inv_mem_unitSphere_and_isCompact,
      (isInvariantInnerProduct_unitSphere_iff κ).2 h.1, isFlat_coordinateConnection _ _,
      hflow.2 h.2⟩⟩


/-- On the flat three-torus the one-form `i sin (2π x₁) dx₀` is a connection of the circle
group which is not flat: its curvature is its exterior derivative,
`2π i cos (2π x₁) dx₁ ∧ dx₀`. -/
theorem exists_connection_unitSphere_not_isFlat :
    ∃ B : Connection (𝓡 3) (FlatTorus 3) (Submonoid.unitSphere ℂ),
      (∀ z v : EuclideanSpace ℝ (Fin 3),
        B (FlatTorus.proj z) ![v] = (v 0 * Real.sin (2 * Real.pi * z 1)) • Complex.I) ∧
      ¬ B.IsFlat := by
  have h1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => z 1) := by
    fun_prop
  have ha : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) =>
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (Real.sin (2 * Real.pi * z 1) • Complex.I)) :=
    contDiff_const.smulRight
      ((Real.contDiff_sin.comp (contDiff_const.mul h1)).smul contDiff_const)
  have hper : ∀ z z' : EuclideanSpace ℝ (Fin 3), FlatTorus.proj z = FlatTorus.proj z' →
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (Real.sin (2 * Real.pi * z 1) • Complex.I) =
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (Real.sin (2 * Real.pi * z' 1) • Complex.I) := fun z z' h => by
    obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.mp h 1
    have hz : 2 * Real.pi * z' 1 = 2 * Real.pi * z 1 + n * (2 * Real.pi) := by
      linear_combination (2 * Real.pi) * hn
    rw [hz, Real.sin_add_int_mul_two_pi]
  have hmem : ∀ z v : EuclideanSpace ℝ (Fin 3),
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (Real.sin (2 * Real.pi * z 1) • Complex.I) v ∈ lieAlgebra (Submonoid.unitSphere ℂ) :=
    fun z v => (mem_lieAlgebra_unitSphere_iff _).2 (by
      rw [ContinuousLinearMap.smulRight_apply, Complex.smul_re, Complex.smul_re, Complex.I_re,
        smul_eq_mul, smul_eq_mul, mul_zero, mul_zero])
  have hval : ∀ z v : EuclideanSpace ℝ (Fin 3),
      Connection.ofPeriodic _ ha hper hmem (FlatTorus.proj z) ![v] =
        (v 0 * Real.sin (2 * Real.pi * z 1)) • Complex.I := fun z v =>
    (Connection.ofPeriodic_apply _ ha hper hmem z v).trans (by simp [mul_smul])
  refine ⟨Connection.ofPeriodic _ ha hper hmem, hval, fun hflat => ?_⟩
  set B : Connection (𝓡 3) (FlatTorus 3) (Submonoid.unitSphere ℂ) :=
    Connection.ofPeriodic _ ha hper hmem
  have hcurv : Manifold.extDeriv (𝓡 3) B.toFun (FlatTorus.proj 0)
      ![EuclideanSpace.single (1 : Fin 3) (1 : ℝ), EuclideanSpace.single (0 : Fin 3) (1 : ℝ)] =
      0 := by
    have h0 := (ConnectionSanity.isFlat_iff_forall_apply B).1 hflat (FlatTorus.proj 0)
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hc := ConnectionSanity.curvature_apply B (FlatTorus.proj 0)
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    rw [mul_comm, sub_self, add_zero] at hc
    exact hc.symm.trans h0
  have hpull : (Manifold.extDeriv (𝓡 3) B.toFun (FlatTorus.proj 0) :
      EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℂ) =
      _root_.extDeriv (FlatTorus.pullback B.toFun) 0 :=
    congrFun (FlatTorus.pullback_extDeriv B.toFun) 0
  have hform : FlatTorus.pullback B.toFun = fun z : EuclideanSpace ℝ (Fin 3) =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℂ (0 : Fin 1)
        ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (Real.sin (2 * Real.pi * z 1) • Complex.I)) := by
    funext z
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = ![w 0] := by
      funext j
      fin_cases j
      rfl
    rw [hw]
    exact (hval z (w 0)).trans (by simp [mul_smul])
  have hdiff : DifferentiableAt ℝ (FlatTorus.pullback B.toFun) 0 := by
    rw [hform]
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ) (0 : Fin 1)).contDiff.comp ha).differentiable
        (by simp) 0
  have hd := extDeriv_one_form_apply hdiff (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hf0 : (fun y : EuclideanSpace ℝ (Fin 3) => FlatTorus.pullback B.toFun y
      ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ)]) =
      fun y => Real.sin (2 * Real.pi * y 1) • Complex.I := by
    funext y
    exact (hval y _).trans (by simp)
  have hf1 : (fun y : EuclideanSpace ℝ (Fin 3) => FlatTorus.pullback B.toFun y
      ![EuclideanSpace.single (1 : Fin 3) (1 : ℝ)]) = fun _ => 0 := by
    funext y
    exact (hval y _).trans (by simp)
  have hderiv : fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => Real.sin (2 * Real.pi * y 1) • Complex.I) 0
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = (2 * Real.pi) • Complex.I := by
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => 2 * Real.pi * y 1)
        ((2 * Real.pi) • (EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 :=
      ((EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).const_mul (2 * Real.pi)
    have hsin := (Real.hasDerivAt_sin
      (2 * Real.pi * (0 : EuclideanSpace ℝ (Fin 3)) 1)).comp_hasFDerivAt
        (0 : EuclideanSpace ℝ (Fin 3)) hlin
    have hsin' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => Real.sin (2 * Real.pi * y 1))
        (Real.cos (2 * Real.pi * (0 : EuclideanSpace ℝ (Fin 3)) 1) • (2 * Real.pi) •
          (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 := hsin
    rw [(hsin'.smul_const Complex.I).fderiv]
    simp
  rw [hf0, hf1, hderiv] at hd
  have hzero : _root_.extDeriv (FlatTorus.pullback B.toFun) 0
      ![EuclideanSpace.single (1 : Fin 3) (1 : ℝ), EuclideanSpace.single (0 : Fin 3) (1 : ℝ)] =
      0 := by
    rw [← hpull]
    exact hcurv
  rw [hzero] at hd
  simp [Real.pi_ne_zero] at hd

/-- **A connection that is not flat.** On the flat three-torus the connection
`i sin (2π x₁) dx₀` of the circle group is not flat.  The operators along its path have a
spectral flow, and the class of `Gauge.IsSpectralFlow` is four as for every connection of this
group, but the connection has no spectral flow invariant, for any form: the invariant belongs
to flat connections only. -/
theorem exists_isSpectralFlow_not_isSpectralFlowInvariant :
    ∃ B : Connection (𝓡 3) (FlatTorus 3) (Submonoid.unitSphere ℂ),
      (∀ z v : EuclideanSpace ℝ (Fin 3),
        B (FlatTorus.proj z) ![v] = (v 0 * Real.sin (2 * Real.pi * z 1)) • Complex.I) ∧
      ¬ B.IsFlat ∧
      IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3) B 4 ∧
      ∀ (κ : LinearMap.BilinForm ℝ ℂ) (i : ZMod 8),
        ¬ IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3) κ B i := by
  obtain ⟨B, hB, hflat⟩ := exists_connection_unitSphere_not_isFlat
  refine ⟨B, hB, hflat, ?_, fun κ i => not_isSpectralFlowInvariant_of_not_isFlat hflat i⟩
  refine (isSpectralFlow_flatTorus_iff_of_commutative B 4).mpr ?_
  have h4 : (4 : ZMod 8) = -((4 * 1 : ℕ) : ZMod 8) := by decide
  rw [finrank_span_lieAlgebra_unitSphere]
  exact h4

/-- Every real number lies in the Lie algebra of the group of positive reals under
multiplication, which the exponential identifies with the additive group of the reals. -/
theorem mem_lieAlgebra_pos (X : ℝ) : X ∈ lieAlgebra (Submonoid.pos ℝ) := fun t => by
  rw [← Real.exp_eq_exp_ℝ]
  exact Real.exp_pos _


/-- **A group that is not compact.** The positive reals under multiplication, the additive
group of the reals through the exponential, form a group that is not compact.  On the flat
three-torus its connection `dx₀ ⊗ 1` is flat and has a spectral flow modulo eight, the class
four of `Gauge.IsSpectralFlow`, but it has no spectral flow invariant, for any form: the
invariant belongs to compact groups only. -/
theorem exists_connection_pos_isFlat_not_isSpectralFlowInvariant :
    ∃ A : Connection (𝓡 3) (FlatTorus 3) (Submonoid.pos ℝ),
      (∀ (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)), A q ![v] = v 0) ∧ A.IsFlat ∧
      IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3) A 4 ∧
      ∀ (κ : LinearMap.BilinForm ℝ ℝ) (i : ZMod 8),
        ¬ IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3) κ A i := by
  refine ⟨coordinateConnection (G := Submonoid.pos ℝ) (1 : ℝ) (mem_lieAlgebra_pos 1),
    fun q v => (coordinateConnection_apply _ _ q v).trans (by simp),
    isFlat_coordinateConnection _ _, ?_, fun κ i =>
    not_isSpectralFlowInvariant_of_not_isCompact (fun hc => ?_) i⟩
  · refine (isSpectralFlow_flatTorus_iff_of_commutative _ 4).mpr ?_
    have h1 : lieAlgebra (Submonoid.pos ℝ) = Set.univ := Set.eq_univ_of_forall mem_lieAlgebra_pos
    have h4 : (4 : ZMod 8) = -((4 * 1 : ℕ) : ZMod 8) := by decide
    rw [h1, Submodule.span_univ, finrank_top, Module.finrank_self]
    exact h4
  · exact not_bddAbove_Ioi (0 : ℝ) hc.bddAbove

/-- **A compact set of matrices that is not a group.** The numbers `0` and `1` form a compact
set of reals that is closed under products; it is not a group, since `0` has no inverse.  On the
flat three-torus its trivial connection is flat and has a spectral flow modulo eight, the class
zero of `Gauge.IsSpectralFlow`, but it has no spectral flow invariant, for any form. -/
theorem exists_submonoid_zero_one_not_isSpectralFlowInvariant :
    ∃ G : Submonoid ℝ, (G : Set ℝ) = {0, 1} ∧ IsCompact (G : Set ℝ) ∧
      (Connection.trivial (𝓡 3) (FlatTorus 3) G).IsFlat ∧
      IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
        (Connection.trivial (𝓡 3) (FlatTorus 3) G) 0 ∧
      ∀ (κ : LinearMap.BilinForm ℝ ℝ) (i : ZMod 8),
        ¬ IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3) κ
          (Connection.trivial (𝓡 3) (FlatTorus 3) G) i := by
  let G : Submonoid ℝ :=
    { carrier := {0, 1}
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      one_mem' := by simp }
  have h0 : (0 : ℝ) ∈ G := Or.inl rfl
  have hlie : lieAlgebra G = {0} := by
    ext X
    refine ⟨fun hX => ?_, fun hX => ?_⟩
    · have h1 := hX 1
      rw [one_smul, ← Real.exp_eq_exp_ℝ] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 (Real.exp_ne_zero X)
      · exact Real.exp_eq_one_iff X |>.1 h1
    · rw [Set.mem_singleton_iff.1 hX]
      intro t
      rw [smul_zero, NormedSpace.exp_zero]
      exact G.one_mem
  refine ⟨G, rfl, (Set.toFinite ({0, 1} : Set ℝ)).isCompact, ConnectionSanity.isFlat_trivial,
    ?_, fun κ i h => ?_⟩
  · have h := isSpectralFlow_trivial_flatTorus G
    rw [hlie, Submodule.span_singleton_eq_bot.2 rfl, finrank_bot] at h
    simpa using h
  · obtain ⟨y, -, hy, -⟩ := h.1.1 0 h0
    rw [zero_mul] at hy
    exact zero_ne_one hy

/-- **A form that is not symmetric.** The torus `U(1) × U(1)` of the pairs of complex numbers
of norm one is a compact abelian group, and conjugation is trivial.  The form
`Re (z̄₁ w₁) + Re (z̄₂ w₂) + Im z₁ Im w₂ - Im z₂ Im w₁` is positive definite and not symmetric
on its Lie algebra, the pairs of purely imaginary numbers.  On the flat three-torus the trivial
connection of this group is flat and has a spectral flow modulo eight, but for this form it has
no invariant. -/
theorem exists_form_not_isSpectralFlowInvariant_of_not_symm :
    ∃ κ : LinearMap.BilinForm ℝ (ℂ × ℂ),
      (∀ z w : ℂ × ℂ, κ z w = z.1.re * w.1.re + z.1.im * w.1.im + z.2.re * w.2.re +
        z.2.im * w.2.im + (z.1.im * w.2.im - z.2.im * w.1.im)) ∧
      (Connection.trivial (𝓡 3) (FlatTorus 3)
        ((Submonoid.unitSphere ℂ).prod (Submonoid.unitSphere ℂ))).IsFlat ∧
      (∃ j : ZMod 8, IsSpectralFlow (FlatTorus.metric 3) (FlatTorus.orientation 3)
        (Connection.trivial (𝓡 3) (FlatTorus 3)
          ((Submonoid.unitSphere ℂ).prod (Submonoid.unitSphere ℂ))) j) ∧
      ∀ i : ZMod 8, ¬ IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3) κ
        (Connection.trivial (𝓡 3) (FlatTorus 3)
          ((Submonoid.unitSphere ℂ).prod (Submonoid.unitSphere ℂ))) i := by
  let κ : LinearMap.BilinForm ℝ (ℂ × ℂ) :=
    LinearMap.mk₂ ℝ (fun z w => z.1.re * w.1.re + z.1.im * w.1.im + z.2.re * w.2.re +
      z.2.im * w.2.im + (z.1.im * w.2.im - z.2.im * w.1.im))
      (fun z z' w => by
        simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]
        ring)
      (fun c z w => by
        simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul, smul_eq_mul]
        ring)
      (fun z w w' => by
        simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]
        ring)
      (fun c z w => by
        simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul, smul_eq_mul]
        ring)
  have hmem : ∀ z : ℂ × ℂ, z.1 ∈ lieAlgebra (Submonoid.unitSphere ℂ) →
      z.2 ∈ lieAlgebra (Submonoid.unitSphere ℂ) →
      z ∈ lieAlgebra ((Submonoid.unitSphere ℂ).prod (Submonoid.unitSphere ℂ)) :=
    fun z h1 h2 t => by
      refine Submonoid.mem_prod.2 ⟨?_, ?_⟩
      · rw [Prod.fst_exp]
        exact h1 t
      · rw [Prod.snd_exp]
        exact h2 t
  have h0 : (0 : ℂ) ∈ lieAlgebra (Submonoid.unitSphere ℂ) :=
    (mem_lieAlgebra_unitSphere_iff 0).2 rfl
  refine ⟨κ, fun z w => rfl, ConnectionSanity.isFlat_trivial,
    ⟨_, isSpectralFlow_trivial_flatTorus _⟩, fun i h => ?_⟩
  have h' : IsSpectralFlowInvariant (FlatTorus.metric 3) (FlatTorus.orientation 3) κ
      (Connection.trivial (𝓡 3) (FlatTorus 3)
        ((Submonoid.unitSphere ℂ).prod (Submonoid.unitSphere ℂ))) i := h
  have h1 := (IsSpectralFlowInvariant.form_comm_and_pos_and_conj h').1 (Complex.I, 0)
    (hmem _ I_mem_lieAlgebra_unitSphere h0) (0, Complex.I)
    (hmem _ h0 I_mem_lieAlgebra_unitSphere)
  have h2 : κ (Complex.I, 0) (0, Complex.I) = 1 := by
    simp [κ]
  have h3 : κ (0, Complex.I) (Complex.I, 0) = -1 := by
    simp [κ]
  rw [h2, h3] at h1
  norm_num at h1

/-- On the real line every connection is flat: a two-form on a space of dimension one is
zero. -/
theorem isFlat_line {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
    (A : Connection 𝓘(ℝ, ℝ) ℝ G) : A.IsFlat := fun x => by
  ext
  exact (A.curvature x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

/-- **The real line.** For the group of positive reals, the additive group of the reals through
the exponential, the one-form `dx ⊗ 1` on the real line is a flat connection `A`, and the
straight path of the definition from the trivial connection to `A` consists of the flat
connections `t dx ⊗ 1`.  The real line is not a closed three-manifold and this group is not
compact, so the connection `A` has no spectral flow invariant. -/
theorem exists_connection_line_smul_isFlat :
    ∃ A : Connection 𝓘(ℝ, ℝ) ℝ (Submonoid.pos ℝ),
      (∀ t x v : ℝ, (t • A) x ![v] = t * v) ∧ (∀ t : ℝ, (t • A).IsFlat) ∧
      (0 : ℝ) • A = Connection.trivial 𝓘(ℝ, ℝ) ℝ (Submonoid.pos ℝ) ∧ (1 : ℝ) • A = A :=
  ⟨⟨fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
      (ContinuousLinearMap.id ℝ ℝ),
    (Manifold.isSmoothForm_self_iff (E := ℝ) (V := ℝ) (k := 1) _).mpr contDiff_const,
    fun _ _ => mem_lieAlgebra_pos _⟩, fun _ _ _ => rfl, fun _ => isFlat_line _,
    Connection.zero_smul _, Connection.one_smul _⟩

end Abelian

end Gauge.SpectralFlowInvariantSanity