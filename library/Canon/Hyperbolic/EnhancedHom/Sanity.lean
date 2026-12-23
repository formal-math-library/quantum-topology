/-
Tests for enhanced homomorphisms.
-/
import Canon.Hyperbolic.EnhancedHom
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.Hyperbolic.SphereCusp
import Canon.Lemmas.Hyperbolic.SpherePeripheral
import Canon.Lemmas.Surface.PuncturedDisc

/-!
# Tests for `Hyperbolic.EnhancedHom`

The action on the sphere at infinity is the Möbius action: translations move the finite points
and fix `∞`, the inversion exchanges `0` and `∞`.  Peripheral subgroups are stable under
conjugation, are commutative and do not exist in a compact space; the whole fundamental group
of the sphere with three punctures is not one of them.  On that sphere the wide definition gives
the source's notion back: every peripheral subgroup is the whole stabiliser of a cusp for the deck
action, so none is trivial, none lies properly inside another, and none has a hyperbolic element.

On the sphere with three punctures the two cusps `∞` and `0` give two peripheral subgroups.  For
the holonomy of the complete hyperbolic structure every enhancement puts them at `∞` and `0`, so
that no enhancement is constant.  The homomorphism to `{1, z ↦ -z}` that reads the parity of half
the upper right entry has at least three enhancements: the constant ones at `0` and at `∞`, and
one that separates the two cusps; none of them takes the value `1` at the cusp `∞`.  For the
trivial homomorphism every enhancement takes one value on each class of conjugate subgroups.
A homomorphism to the four quarter turns `z ↦ I ^ k z` has an enhancement whose values on the
conjugates of one cusp turn with the conjugating element.
-/

noncomputable section

namespace Hyperbolic

open Matrix Topology OnePoint
open scoped MatrixGroups

namespace EnhancedHomSanity

open Pleated Surface

open FareySet.Modular (sanov mem_sanov)

universe u

variable {S : Type u} [TopologicalSpace S] {x₀ : S}

/-! ### The action at infinity -/

/-- The image of `∞` under the class of a matrix. -/
theorem pslBoundary_mk_infty (g : SL(2, ℂ)) :
    pslBoundary (QuotientGroup.mk g) ∞ =
      if g.1 1 0 = 0 then ∞ else ((g.1 0 0 / g.1 1 0 : ℂ) : OnePoint ℂ) :=
  OnePoint.smul_infty_eq_ite _

/-- The image of a finite point under the class of a matrix. -/
theorem pslBoundary_mk_coe (g : SL(2, ℂ)) (z : ℂ) :
    pslBoundary (QuotientGroup.mk g) (z : OnePoint ℂ) = if g.1 1 0 * z + g.1 1 1 = 0 then ∞ else
      (((g.1 0 0 * z + g.1 0 1) / (g.1 1 0 * z + g.1 1 1) : ℂ) : OnePoint ℂ) :=
  OnePoint.smul_some_eq_ite

/-- An upper triangular matrix fixes `∞`. -/
theorem pslBoundary_infty {g : SL(2, ℂ)} (h : g.1 1 0 = 0) :
    pslBoundary (QuotientGroup.mk g) ∞ = ∞ :=
  (pslBoundary_mk_infty g).trans (if_pos h)

/-- An upper triangular matrix moves a finite point `z` to `(a z + b) / d`. -/
theorem pslBoundary_coe {g : SL(2, ℂ)} (h : g.1 1 0 = 0) (hd : g.1 1 1 ≠ 0) (z : ℂ) :
    pslBoundary (QuotientGroup.mk g) (z : OnePoint ℂ) =
      (((g.1 0 0 * z + g.1 0 1) / g.1 1 1 : ℂ) : OnePoint ℂ) := by
  rw [pslBoundary_mk_coe]
  simp [h, hd]

/-- The translation `z ↦ z + a`. -/
def translationBy (a : ℂ) : SL(2, ℂ) := ⟨!![1, a; 0, 1], by simp⟩

/-- Value: the class of the translation by `a` moves `z` to `z + a` and fixes `∞`. -/
theorem pslBoundary_translationBy (a z : ℂ) :
    pslBoundary (QuotientGroup.mk (translationBy a)) (z : OnePoint ℂ) = ((z + a : ℂ) : OnePoint ℂ) ∧
      pslBoundary (QuotientGroup.mk (translationBy a)) ∞ = ∞ := by
  refine ⟨?_, pslBoundary_infty (by simp [translationBy])⟩
  rw [pslBoundary_coe (by simp [translationBy]) (by simp [translationBy])]
  simp [translationBy]

/-- Value: the class of the inversion sends `0` to `∞` and `∞` to `0`. -/
theorem pslBoundary_inversion :
    let w : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by simp⟩
    pslBoundary (QuotientGroup.mk w) ((0 : ℂ) : OnePoint ℂ) = ∞ ∧
      pslBoundary (QuotientGroup.mk w) ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  intro w
  constructor
  · rw [pslBoundary_mk_coe]
    simp [w]
  · rw [pslBoundary_mk_infty]
    simp [w]

/-! ### Peripheral subgroups and enhancements -/

/-- Property: the conjugates of a peripheral subgroup are peripheral. -/
theorem isPeripheralSubgroup_conj {π : Subgroup (FundamentalGroup S x₀)}
    (h : IsPeripheralSubgroup x₀ π) (γ : FundamentalGroup S x₀) :
    IsPeripheralSubgroup x₀ (π.map (MulAut.conj γ).toMonoidHom) := by
  obtain ⟨f, hf, a, p, rfl⟩ := h
  induction γ using Quotient.inductionOn with
  | h l =>
    exact ⟨f, hf, a, p.trans l, (FundamentalGroup.peripheralSubgroup_trans_loop _ a p l).symm⟩

/-- Non-example: a compact space has no peripheral subgroup. -/
theorem not_isPeripheralSubgroup_of_compactSpace (S : Type) [TopologicalSpace S] [CompactSpace S]
    (x₀ : S) (π : Subgroup (FundamentalGroup S x₀)) : ¬ IsPeripheralSubgroup x₀ π := by
  rintro ⟨f, hf, -⟩
  exact PuncturedDisc.not_compactSpace hf.compactSpace

/-- Property: a peripheral subgroup is commutative, as the punctured disc is a retract of the
punctured plane. -/
theorem mul_comm_of_isPeripheralSubgroup {π : Subgroup (FundamentalGroup S x₀)}
    (h : IsPeripheralSubgroup x₀ π) {c c' : FundamentalGroup S x₀} (hc : c ∈ π) (hc' : c' ∈ π) :
    c * c' = c' * c := by
  obtain ⟨f, hf, a, γ, rfl⟩ := h
  let D := ↥(Metric.closedBall (0 : ℂ) 1 \ {0})
  have hmax : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => lt_max_of_lt_left one_pos
  let g : C({z : ℂ // z ≠ 0}, D) :=
    ⟨fun z => ⟨z.1 / (max 1 ‖z.1‖ : ℝ), by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hmax _).le,
        div_le_one (hmax _)]
      exact le_max_right _ _, by
      simpa [div_eq_zero_iff, (hmax z.1).ne'] using z.2⟩,
      (continuous_subtype_val.div (by fun_prop) fun z => by
        exact_mod_cast (hmax z.1).ne').subtype_mk _⟩
  have hm : Continuous fun t : {z : ℂ // z ≠ 0} × {z : ℂ // z ≠ 0} × {z : ℂ // z ≠ 0} =>
      (⟨t.1.1 / t.2.1.1 * t.2.2.1,
        mul_ne_zero (div_ne_zero t.1.2 t.2.1.2) t.2.2.2⟩ : {z : ℂ // z ≠ 0}) :=
    (((continuous_subtype_val.comp continuous_fst).div
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) fun t => t.2.1.2).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _
  have hD : ∀ (w : D) (p q : FundamentalGroup D w), p * q = q * p := fun w =>
    FundamentalGroup.mul_comm_of_leftInverse ⟨fun z => ⟨z.1, z.2.2⟩, by fun_prop⟩ g
      (fun z => Subtype.ext (by
        show z.1 / ((max 1 ‖z.1‖ : ℝ) : ℂ) = z.1
        rw [max_eq_left (mem_closedBall_zero_iff.1 z.2.1), Complex.ofReal_one, div_one]))
      (FundamentalGroup.mul_comm_of_malcev
        (fun a b c : {z : ℂ // z ≠ 0} =>
          ⟨a.1 / b.1 * c.1, mul_ne_zero (div_ne_zero a.2 b.2) c.2⟩) hm
        (fun a b => Subtype.ext (div_mul_cancel₀ _ b.2))
        (fun a b => Subtype.ext (by
          show a.1 / a.1 * b.1 = b.1
          rw [div_self a.2, one_mul])) _)
  have hR := FundamentalGroup.mul_comm_of_homeomorph hf.isEmbedding.toHomeomorph.symm hD
  obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hc
  obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hc'
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, ← map_mul, hR _ p q]

/-- Property: when the image of a peripheral subgroup fixes at most one point, all enhancements
of the homomorphism give it the same point. -/
theorem point_eq_of_unique_fixed (e e' : EnhancedHom x₀) (h : e.toHom = e'.toHom)
    (π : {π : Subgroup (FundamentalGroup S x₀) // IsPeripheralSubgroup x₀ π})
    (hu : ∀ z z', (∀ γ ∈ π.1, pslBoundary (e.toHom γ) z = z) →
      (∀ γ ∈ π.1, pslBoundary (e.toHom γ) z' = z') → z = z') :
    e.point π = e'.point π :=
  hu _ _ (e.smul_point π) fun γ hγ => by rw [h]; exact e'.smul_point π γ hγ

/-! ### The sphere with three punctures -/

/-- The fundamental group of the sphere with three punctures. -/
abbrev SphereGroup : Type :=
  FundamentalGroup (IdealRealization sphereSide) (sphereProj UpperHalfPlane.I)

/-- Example: the subgroup of the cusp at `∞` is peripheral. -/
theorem isPeripheralSubgroup_cuspSubgroup :
    IsPeripheralSubgroup (sphereProj UpperHalfPlane.I) cuspSubgroup :=
  ⟨cuspDisc, isClosedEmbedding_cuspDisc, _, _, rfl⟩

/-- Example: the subgroup of the cusp at `0` is peripheral. -/
theorem isPeripheralSubgroup_cuspZeroSubgroup :
    IsPeripheralSubgroup (sphereProj UpperHalfPlane.I) cuspZeroSubgroup :=
  ⟨cuspZeroDisc, isClosedEmbedding_cuspZeroDisc, _, _, rfl⟩

/-- The peripheral subgroup of the cusp at `∞`. -/
def atInfty : {π : Subgroup SphereGroup // IsPeripheralSubgroup (sphereProj UpperHalfPlane.I) π} :=
  ⟨cuspSubgroup, isPeripheralSubgroup_cuspSubgroup⟩

/-- The peripheral subgroup of the cusp at `0`. -/
def atZero : {π : Subgroup SphereGroup // IsPeripheralSubgroup (sphereProj UpperHalfPlane.I) π} :=
  ⟨cuspZeroSubgroup, isPeripheralSubgroup_cuspZeroSubgroup⟩

/-- The holonomy of the complete structure, in `PSL(2, ℂ)`. -/
def geometricHom : SphereGroup →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp sphereHolonomy

/-- Value: every enhancement of the holonomy of the complete structure puts the cusp at `∞` at
the point `∞`. -/
theorem point_atInfty_of_geometric (e : EnhancedHom (sphereProj UpperHalfPlane.I))
    (he : e.toHom = geometricHom) : e.point atInfty = ∞ := by
  obtain ⟨c, hc, hv⟩ := exists_mem_cuspSubgroup
  have h := e.smul_point atInfty c hc
  rw [he, show geometricHom c = QuotientGroup.mk (sphereHolonomy c) from rfl] at h
  cases hp : e.point atInfty with
  | infty => rfl
  | coe z =>
    rw [hp, pslBoundary_coe (by simp [hv]) (by simp [hv])] at h
    simp [hv] at h

/-- Value: every enhancement of the holonomy of the complete structure puts the cusp at `0` at
the point `0`. -/
theorem point_atZero_of_geometric (e : EnhancedHom (sphereProj UpperHalfPlane.I))
    (he : e.toHom = geometricHom) : e.point atZero = ((0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨c, hc, hv⟩ := exists_mem_cuspZeroSubgroup
  have h := e.smul_point atZero c hc
  rw [he, show geometricHom c = QuotientGroup.mk (sphereHolonomy c) from rfl] at h
  cases hp : e.point atZero with
  | infty =>
    rw [hp, pslBoundary_mk_infty] at h
    simp [hv] at h
  | coe z =>
    rw [hp, pslBoundary_mk_coe, hv] at h
    by_cases hz : -(2 * z) + 1 = 0
    · simp [hz] at h
    · simp [hz] at h
      rw [div_eq_iff (by simpa using hz)] at h
      have : z * z = 0 := by linear_combination (1 / 2 : ℂ) * h
      simp at this
      rw [this]

/-- Property: no enhancement of the holonomy of the complete structure is constant. -/
theorem not_constant_of_geometric (e : EnhancedHom (sphereProj UpperHalfPlane.I))
    (he : e.toHom = geometricHom) : e.point atInfty ≠ e.point atZero := by
  rw [point_atInfty_of_geometric e he, point_atZero_of_geometric e he]
  exact OnePoint.infty_ne_coe _

/-! ### A homomorphism to `{1, z ↦ -z}` -/

/-- The matrix of `z ↦ -z`. -/
def halfTurn : SL(2, ℂ) := ⟨!![Complex.I, 0; 0, -Complex.I], by simp⟩

/-- The class of `z ↦ -z` is an involution. -/
theorem halfTurn_mul_self :
    (QuotientGroup.mk halfTurn * QuotientGroup.mk halfTurn :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = 1 := by
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨-1, by simp, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfTurn, Matrix.mul_apply]

/-- The parity of half the upper right entry of a matrix of the level two group, as a
homomorphism to `{1, z ↦ -z}`. -/
def parity : sanov →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ where
  toFun g := if (4 : ℤ) ∣ (g : SL(2, ℤ)) 0 1 then 1 else QuotientGroup.mk halfTurn
  map_one' := by simp
  map_mul' g g' := by
    obtain ⟨⟨k, hk⟩, ⟨b, hb⟩, -, -⟩ := mem_sanov.1 g.2
    obtain ⟨-, ⟨b', hb'⟩, -, ⟨l, hl⟩⟩ := mem_sanov.1 g'.2
    have e : ((g * g' : sanov) : SL(2, ℤ)) 0 1 =
        (g : SL(2, ℤ)) 0 0 * (g' : SL(2, ℤ)) 0 1 + (g : SL(2, ℤ)) 0 1 * (g' : SL(2, ℤ)) 1 1 := by
      simp [Matrix.mul_apply]
    have e' : ((g * g' : sanov) : SL(2, ℤ)) 0 1 = 2 * (b + b') + 4 * (2 * k * b' + 2 * b * l) := by
      rw [e, hb, hb', show (g : SL(2, ℤ)) 0 0 = 4 * k + 1 by linarith,
        show (g' : SL(2, ℤ)) 1 1 = 4 * l + 1 by linarith]
      ring
    rw [hb, hb', e']
    rcases Int.even_or_odd' b with ⟨p, rfl | rfl⟩ <;>
      rcases Int.even_or_odd' b' with ⟨q, rfl | rfl⟩ <;> split_ifs <;>
      first
      | omega
      | simp [halfTurn_mul_self]

/-- The matrix of the level two group of an element of the fundamental group. -/
def sphereDeck : SphereGroup →* sanov :=
  ((MulEquiv.inv' sanov).symm.toMonoidHom).comp
    (isQuotientCoveringMap_sphereProjFun.fundamentalGroupToMulOpposite
      (⟨UpperHalfPlane.I, rfl⟩ : sphereProjFun ⁻¹' {sphereProj UpperHalfPlane.I}))

/-- The parity, on the fundamental group. -/
def parityHom : SphereGroup →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  parity.comp sphereDeck

/-- The upper right entry of the holonomy is that of the matrix of the level two group. -/
theorem sphereDeck_apply (c : SphereGroup) :
    (sphereHolonomy c).1 0 1 = (((sphereDeck c : SL(2, ℤ)) 0 1 : ℤ) : ℂ) :=
  rfl

/-- Both `0` and `∞` are fixed by the image of the parity. -/
theorem parityHom_fix (c : SphereGroup) :
    pslBoundary (parityHom c) ∞ = ∞ ∧
      pslBoundary (parityHom c) ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  have h : parityHom c = 1 ∨ parityHom c = QuotientGroup.mk halfTurn := by
    by_cases h4 : (4 : ℤ) ∣ (sphereDeck c : SL(2, ℤ)) 0 1
    · exact .inl (if_pos h4)
    · exact .inr (if_neg h4)
  rcases h with h | h <;> rw [h]
  · simp
  · exact ⟨pslBoundary_infty (by simp [halfTurn]),
      (pslBoundary_coe (by simp [halfTurn]) (by simp [halfTurn]) 0).trans (by simp [halfTurn])⟩

open Classical in
/-- Example: an enhancement of the parity that is not constant: `0` where the peripheral
subgroup has trivial image and `∞` elsewhere. -/
def parityEnhanced : EnhancedHom (sphereProj UpperHalfPlane.I) where
  toHom := parityHom
  point π := if ∀ γ ∈ π.1, parityHom γ = 1 then ((0 : ℂ) : OnePoint ℂ) else ∞
  smul_point π γ _ := by
    split_ifs
    · exact (parityHom_fix γ).2
    · exact (parityHom_fix γ).1
  point_conj π π' γ h := by
    have key : (∀ c ∈ π'.1, parityHom c = 1) ↔ ∀ c ∈ π.1, parityHom c = 1 := by
      rw [h]
      simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        MulAut.conj_apply, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, map_mul,
        map_inv]
      exact forall₂_congr fun c _ => by rw [mul_inv_eq_one, mul_eq_left]
    by_cases hπ : ∀ c ∈ π.1, parityHom c = 1
    · rw [if_pos hπ, if_pos (key.2 hπ)]
      exact (parityHom_fix γ).2.symm
    · rw [if_neg hπ, if_neg (mt key.1 hπ)]
      exact (parityHom_fix γ).1.symm

/-- An element of the cusp at `∞` whose parity is `z ↦ -z`. -/
theorem exists_parityHom_halfTurn :
    ∃ c ∈ cuspSubgroup, parityHom c = QuotientGroup.mk halfTurn := by
  obtain ⟨c, hc, hv⟩ := exists_mem_cuspSubgroup
  refine ⟨c, hc, if_neg ?_⟩
  have h : (((sphereDeck c : SL(2, ℤ)) 0 1 : ℤ) : ℂ) = ((2 : ℤ) : ℂ) := by
    rw [← sphereDeck_apply, hv]
    simp
  rw [Int.cast_injective h]
  decide

/-- The class of `z ↦ -z` is not trivial: it moves `1`. -/
theorem halfTurn_apply_one :
    pslBoundary (QuotientGroup.mk halfTurn) ((1 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := by
  rw [pslBoundary_coe (by simp [halfTurn]) (by simp [halfTurn])]
  simp [halfTurn]
  norm_num

/-- Value: the enhancement of the parity puts the cusp at `∞` at `∞` and the cusp at `0` at
`0`. -/
theorem parityEnhanced_point :
    parityEnhanced.point atInfty = ∞ ∧ parityEnhanced.point atZero = ((0 : ℂ) : OnePoint ℂ) := by
  refine ⟨if_neg fun h => ?_, if_pos fun c hc => ?_⟩
  · obtain ⟨c, hc, hv⟩ := exists_parityHom_halfTurn
    exact halfTurn_apply_one (by rw [← hv, h c hc, map_one]; rfl)
  · obtain ⟨n, hn⟩ := sphereHolonomy_of_mem_cuspZeroSubgroup hc
    refine if_pos ?_
    have h : (((sphereDeck c : SL(2, ℤ)) 0 1 : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by
      rw [← sphereDeck_apply, hn]
      simp
    rw [Int.cast_injective h]
    exact dvd_zero 4

/-- Example: the constant families at `0` and at `∞` enhance the parity. -/
theorem exists_constant_parity (z : OnePoint ℂ) (hz : z = ∞ ∨ z = ((0 : ℂ) : OnePoint ℂ)) :
    ∃ e : EnhancedHom (sphereProj UpperHalfPlane.I), e.toHom = parityHom ∧ ∀ π, e.point π = z :=
  have hfix : ∀ c, pslBoundary (parityHom c) z = z := fun c => by
    rcases hz with rfl | rfl
    exacts [(parityHom_fix c).1, (parityHom_fix c).2]
  ⟨⟨parityHom, fun _ => z, fun _ γ _ => hfix γ, fun _ _ γ _ => (hfix γ).symm⟩, rfl, fun _ => rfl⟩

/-- Non-example: no enhancement of the parity gives the point `1` to the cusp at `∞`, for its
image moves `1`. -/
theorem point_ne_one_of_parity (e : EnhancedHom (sphereProj UpperHalfPlane.I))
    (he : e.toHom = parityHom) : e.point atInfty ≠ ((1 : ℂ) : OnePoint ℂ) := by
  intro h1
  obtain ⟨c, hc, hv⟩ := exists_parityHom_halfTurn
  have h := e.smul_point atInfty c hc
  rw [he, hv, h1] at h
  exact halfTurn_apply_one h

/-! ### The trivial homomorphism -/

/-- An element of the fundamental group with holonomy `z ↦ z / (2 z + 1)`. -/
theorem exists_lowerElement : ∃ c : SphereGroup, (sphereHolonomy c).1 = !![1, 0; 2, 1] := by
  obtain ⟨c, hc⟩ := exists_sphereHolonomy_eq ⟨parabolicZero, parabolicZero_mem⟩
  exact ⟨c, by rw [hc]; exact map_parabolicZero⟩

/-- Non-example: the fundamental group of the sphere with three punctures is not one of its
peripheral subgroups: it contains elements that do not commute. -/
theorem not_isPeripheralSubgroup_top :
    ¬ IsPeripheralSubgroup (sphereProj UpperHalfPlane.I) (⊤ : Subgroup SphereGroup) := by
  intro h
  obtain ⟨c, -, hv⟩ := exists_mem_cuspSubgroup
  obtain ⟨d, hd⟩ := exists_lowerElement
  have e := congrArg (fun x => (sphereHolonomy x).1 0 0)
    (mul_comm_of_isPeripheralSubgroup h (Subgroup.mem_top c) (Subgroup.mem_top d))
  simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, hv, hd] at e
  simp [Matrix.mul_apply] at e

/-- Value, giving back the source's notion: on the sphere with three punctures every peripheral
subgroup is the stabiliser of a cusp `g⁻¹ ∞`, the whole of it. -/
theorem exists_cuspStabiliser_of_isPeripheralSubgroup {π : Subgroup SphereGroup}
    (h : IsPeripheralSubgroup (sphereProj UpperHalfPlane.I) π) :
    ∃ g : SL(2, ℤ), ∀ c, c ∈ π ↔
      ∃ ε : sanov, Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (ε : SL(2, ℤ)) =
        sphereHolonomy c ∧ (g * (ε : SL(2, ℤ)) * g⁻¹) 1 0 = 0 := by
  have hcomm := fun (c c' : SphereGroup) (hc : c ∈ π) (hc' : c' ∈ π) =>
    mul_comm_of_isPeripheralSubgroup h hc hc'
  obtain ⟨f, hf, a, γ, rfl⟩ := h
  exact exists_cuspStabiliser_of_closedDisc hf a γ fun c hc c' hc' => hcomm c c' hc hc'

/-- The matrix of an element in the holonomy of the sphere is unique. -/
theorem eq_of_map_eq {γ γ' : SL(2, ℤ)} (h : Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) γ =
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) γ') : γ = γ' := by
  ext i j
  exact Int.cast_injective (α := ℂ) (congrArg (fun m : SL(2, ℂ) => m i j) h)

/-- The parabolic element of a cusp is upper triangular in the coordinate of that cusp. -/
theorem parabolic_lowerLeft {g : SL(2, ℤ)} {δ : sanov}
    (hδ : (δ : SL(2, ℤ)) = g⁻¹ * FareySet.Modular.translation * g ∨
      (δ : SL(2, ℤ)) = -(g⁻¹ * FareySet.Modular.translation * g)) :
    (g * (δ : SL(2, ℤ)) * g⁻¹) 1 0 = 0 := by
  rcases hδ with e | e <;> rw [e]
  · rw [show g * (g⁻¹ * FareySet.Modular.translation * g) * g⁻¹ =
      FareySet.Modular.translation by group]
    rfl
  · rw [mul_neg, neg_mul, show g * (g⁻¹ * FareySet.Modular.translation * g) * g⁻¹ =
      FareySet.Modular.translation by group]
    rfl

/-- Non-example: the trivial subgroup is not peripheral on the sphere with three punctures. -/
theorem not_isPeripheralSubgroup_bot :
    ¬ IsPeripheralSubgroup (sphereProj UpperHalfPlane.I) (⊥ : Subgroup SphereGroup) := by
  intro h
  obtain ⟨g, hg⟩ := exists_cuspStabiliser_of_isPeripheralSubgroup h
  obtain ⟨δ, hδ⟩ := exists_parabolic g
  obtain ⟨c, hc⟩ := exists_sphereHolonomy_eq δ
  have h1 : c = 1 := Subgroup.mem_bot.1 ((hg c).2 ⟨δ, hc.symm, parabolic_lowerLeft hδ⟩)
  rw [h1, map_one] at hc
  have h2 : (δ : SL(2, ℤ)) = 1 := eq_of_map_eq (hc.symm.trans (map_one _).symm)
  have h3 : FareySet.Modular.translation = g * (δ : SL(2, ℤ)) * g⁻¹ ∨
      FareySet.Modular.translation = -(g * (δ : SL(2, ℤ)) * g⁻¹) := by
    rcases hδ with e | e <;> rw [e]
    · exact Or.inl (by group)
    · exact Or.inr (by rw [mul_neg, neg_mul, neg_neg]; group)
  rw [h2, mul_one, mul_inv_cancel] at h3
  rcases h3 with e | e <;>
    simpa [FareySet.Modular.translation] using congrArg (fun m : SL(2, ℤ) => m 0 1) e

/-- Property: a peripheral subgroup of the sphere with three punctures lies in no other one; in
particular no proper subgroup of the subgroup of a cusp is peripheral. -/
theorem isPeripheralSubgroup_eq_of_le {π π' : Subgroup SphereGroup}
    (h : IsPeripheralSubgroup (sphereProj UpperHalfPlane.I) π)
    (h' : IsPeripheralSubgroup (sphereProj UpperHalfPlane.I) π') (hle : π ≤ π') : π = π' := by
  refine le_antisymm hle fun c hc => ?_
  obtain ⟨g, hg⟩ := exists_cuspStabiliser_of_isPeripheralSubgroup h
  obtain ⟨g', hg'⟩ := exists_cuspStabiliser_of_isPeripheralSubgroup h'
  obtain ⟨ε, hε, hε0⟩ := (hg' c).1 hc
  refine (hg c).2 ⟨ε, hε, ?_⟩
  obtain ⟨δ, hδ⟩ := exists_parabolic g
  obtain ⟨d, hd⟩ := exists_sphereHolonomy_eq δ
  obtain ⟨δ', hδ', hδ0⟩ := (hg' d).1 (hle ((hg d).2 ⟨δ, hd.symm, parabolic_lowerLeft hδ⟩))
  obtain rfl : δ' = δ := Subtype.ext (eq_of_map_eq (hδ'.trans hd))
  set k : SL(2, ℤ) := g' * g⁻¹ with hk
  have h0 : (k * FareySet.Modular.translation * k⁻¹) 1 0 = 0 := by
    have e1 : k * FareySet.Modular.translation * k⁻¹ =
        g' * (g⁻¹ * FareySet.Modular.translation * g) * g'⁻¹ := by
      rw [hk]
      group
    rw [e1]
    rcases hδ with e | e <;> rw [e] at hδ0
    · exact hδ0
    · simpa [mul_neg, neg_mul] using hδ0
  have hk0 : k 1 0 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h0
    simp [FareySet.Modular.translation, Matrix.mul_apply, Fin.sum_univ_two] at h0
    nlinarith [h0]
  have e2 : g * (ε : SL(2, ℤ)) * g⁻¹ = k⁻¹ * (g' * (ε : SL(2, ℤ)) * g'⁻¹) * k := by
    rw [hk]
    group
  rw [e2]
  generalize g' * (ε : SL(2, ℤ)) * g'⁻¹ = M at hε0
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hk0, hε0]

/-- Non-example: a peripheral subgroup of the sphere with three punctures contains only elements
of trace `±2`, so no element with a hyperbolic holonomy. -/
theorem trace_of_isPeripheralSubgroup {π : Subgroup SphereGroup}
    (h : IsPeripheralSubgroup (sphereProj UpperHalfPlane.I) π) {c : SphereGroup} (hc : c ∈ π) :
    (sphereHolonomy c).1.trace = 2 ∨ (sphereHolonomy c).1.trace = -2 := by
  obtain ⟨g, hg⟩ := exists_cuspStabiliser_of_isPeripheralSubgroup h
  obtain ⟨ε, hε, h0⟩ := (hg c).1 hc
  have ht : (g * (ε : SL(2, ℤ)) * g⁻¹).1.trace = (ε : SL(2, ℤ)).1.trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  have hdet := (g * (ε : SL(2, ℤ)) * g⁻¹).det_coe
  rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hdet
  rw [← hε, show (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (ε : SL(2, ℤ))).1.trace =
      ((ε : SL(2, ℤ)).1.trace : ℂ) by simp [Matrix.trace_fin_two], ← ht, Matrix.trace_fin_two]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with e | e
  · left
    rw [e, one_mul] at hdet
    rw [e, hdet]
    norm_num
  · right
    rw [e] at hdet
    rw [e, show (g * (ε : SL(2, ℤ)) * g⁻¹) 1 1 = -1 by linarith]
    norm_num

/-- The element conjugating the cusp at `∞`. -/
def lowerElement : SphereGroup := exists_lowerElement.choose

/-- A conjugate of the cusp at `∞`. -/
def atInftyConj :
    {π : Subgroup SphereGroup // IsPeripheralSubgroup (sphereProj UpperHalfPlane.I) π} :=
  ⟨cuspSubgroup.map (MulAut.conj lowerElement).toMonoidHom,
    isPeripheralSubgroup_conj isPeripheralSubgroup_cuspSubgroup lowerElement⟩

/-- The conjugate is another subgroup: peripheral subgroups are not only defined up to
conjugation. -/
theorem atInftyConj_ne : atInftyConj.1 ≠ atInfty.1 := by
  intro h
  obtain ⟨c, hc, hv⟩ := exists_mem_cuspSubgroup
  have hmem : MulAut.conj lowerElement c ∈ cuspSubgroup :=
    (congrArg (fun K : Subgroup SphereGroup => MulAut.conj lowerElement c ∈ K) h).mp
      (Subgroup.mem_map_of_mem _ hc)
  obtain ⟨n, hn⟩ := sphereHolonomy_of_mem_cuspSubgroup hmem
  have h1 := congrFun (congrFun hn 1) 0
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hv,
    show (sphereHolonomy lowerElement).1 = !![1, 0; 2, 1] from exists_lowerElement.choose_spec]
    at h1
  norm_num [Matrix.mul_apply, Matrix.adjugate_fin_two] at h1

/-- Property: an enhancement of the trivial homomorphism gives the same point to conjugate
peripheral subgroups. -/
theorem point_atInftyConj_of_trivial (e : EnhancedHom (sphereProj UpperHalfPlane.I))
    (he : e.toHom = 1) : e.point atInftyConj = e.point atInfty := by
  rw [e.point_conj atInfty atInftyConj lowerElement rfl, he]
  simp

/-! ### A homomorphism with an image of order four -/

/-- The matrix of the quarter turn `z ↦ I z` of the sphere. -/
def quarterTurn : SL(2, ℂ) :=
  ⟨!![Complex.exp ((Real.pi / 4 : ℝ) * Complex.I), 0;
      0, Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I))], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero]⟩

/-- The class of the quarter turn. -/
def quarterClass : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ := QuotientGroup.mk quarterTurn

/-- The class of the quarter turn has order dividing four. -/
theorem quarterClass_zpow_four : quarterClass ^ (4 : ℤ) = 1 := by
  rw [quarterClass, zpow_ofNat, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨-1, by simp, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_pow, show quarterTurn.1 = Matrix.diagonal
      ![Complex.exp ((Real.pi / 4 : ℝ) * Complex.I),
        Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I))] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [quarterTurn], Matrix.diagonal_pow]
  have e : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ^ 4 = -1 := by
    rw [← Complex.exp_nat_mul, show ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) * Complex.I) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  push_cast at e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.exp_neg, inv_pow, e]

/-- Half the lower left entry of a matrix of the level two group, modulo four, as a homomorphism
to the group of the quarter turns. -/
def quarter : sanov →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ where
  toFun g := quarterClass ^ ((g : SL(2, ℤ)) 1 0 / 2)
  map_one' := by simp
  map_mul' g g' := by
    obtain ⟨-, -, ⟨c, hc⟩, ⟨l, hl⟩⟩ := mem_sanov.1 g.2
    obtain ⟨⟨k, hk⟩, -, ⟨c', hc'⟩, -⟩ := mem_sanov.1 g'.2
    have e : ((g * g' : sanov) : SL(2, ℤ)) 1 0 =
        (g : SL(2, ℤ)) 1 0 * (g' : SL(2, ℤ)) 0 0 + (g : SL(2, ℤ)) 1 1 * (g' : SL(2, ℤ)) 1 0 := by
      simp [Matrix.mul_apply]
    rw [hc, hc', show (g : SL(2, ℤ)) 1 1 = 4 * l + 1 by linarith,
      show (g' : SL(2, ℤ)) 0 0 = 4 * k + 1 by linarith] at e
    rw [e, hc, hc', show 2 * c * (4 * k + 1) + (4 * l + 1) * (2 * c') =
      2 * (c + c' + 4 * (c * k + l * c')) by ring]
    simp only [Int.mul_ediv_cancel_left _ (two_ne_zero' ℤ)]
    rw [_root_.zpow_add, _root_.zpow_mul, quarterClass_zpow_four, _root_.one_zpow, mul_one,
      _root_.zpow_add]

/-- The homomorphism by quarter turns, on the fundamental group. -/
def quarterHom : SphereGroup →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  quarter.comp sphereDeck

/-- The lower left entry of the holonomy is that of the matrix of the level two group. -/
theorem sphereDeck_apply_lower (c : SphereGroup) :
    (sphereHolonomy c).1 1 0 = (((sphereDeck c : SL(2, ℤ)) 1 0 : ℤ) : ℂ) :=
  rfl

/-- An element whose holonomy has lower left entry `0` has trivial image. -/
theorem quarterHom_eq_one {c : SphereGroup} (h : (sphereHolonomy c).1 1 0 = 0) :
    quarterHom c = 1 := by
  rw [sphereDeck_apply_lower, Int.cast_eq_zero] at h
  show quarterClass ^ ((sphereDeck c : SL(2, ℤ)) 1 0 / 2) = 1
  rw [h, Int.zero_ediv, zpow_zero]

/-- The image of the cusp at `∞` is trivial. -/
theorem quarterHom_of_mem_cuspSubgroup {c : SphereGroup} (hc : c ∈ cuspSubgroup) :
    quarterHom c = 1 := by
  obtain ⟨n, hn⟩ := sphereHolonomy_of_mem_cuspSubgroup hc
  exact quarterHom_eq_one (by rw [hn]; simp)

/-- An element that normalises the subgroup of the cusp at `∞` has trivial image. -/
theorem quarterHom_of_normalise {δ : SphereGroup}
    (h : cuspSubgroup.map (MulAut.conj δ).toMonoidHom = cuspSubgroup) : quarterHom δ = 1 := by
  obtain ⟨c, hc, hv⟩ := exists_mem_cuspSubgroup
  have hmem : MulAut.conj δ c ∈ cuspSubgroup :=
    (congrArg (fun K : Subgroup SphereGroup => MulAut.conj δ c ∈ K) h).mp
      (Subgroup.mem_map_of_mem _ hc)
  obtain ⟨n, hn⟩ := sphereHolonomy_of_mem_cuspSubgroup hmem
  refine quarterHom_eq_one ?_
  have h1 := congrFun (congrFun hn 1) 0
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hv] at h1
  simp [Matrix.mul_apply, Matrix.adjugate_fin_two] at h1
  have h2 : (sphereHolonomy δ).1 1 0 * (sphereHolonomy δ).1 1 0 = 0 := by
    linear_combination (-1 / 2 : ℂ) * h1
  simpa using h2

/-- The quarter turns fix `∞`. -/
theorem quarterHom_fix (c : SphereGroup) : pslBoundary (quarterHom c) ∞ = ∞ := by
  have hq : pslBoundary (QuotientGroup.mk quarterTurn) ∞ = ∞ :=
    pslBoundary_infty (by simp [quarterTurn])
  show pslBoundary (quarterClass ^ ((sphereDeck c : SL(2, ℤ)) 1 0 / 2)) ∞ = ∞
  rw [map_zpow]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hq _

/-- The conjugation by a product is the composite of the conjugations. -/
theorem map_conj_mul (K : Subgroup SphereGroup) (γ γ' : SphereGroup) :
    K.map (MulAut.conj (γ * γ')).toMonoidHom =
      (K.map (MulAut.conj γ').toMonoidHom).map (MulAut.conj γ).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  refine MonoidHom.ext fun x => ?_
  show γ * γ' * x * (γ * γ')⁻¹ = γ * (γ' * x * γ'⁻¹) * γ⁻¹
  group

/-- The conjugation by `1` changes nothing. -/
theorem map_conj_one (K : Subgroup SphereGroup) :
    K.map (MulAut.conj 1).toMonoidHom = K := by
  rw [map_one]
  exact Subgroup.map_id K

open Classical in
/-- Example: an enhancement of the homomorphism by quarter turns that moves with the
conjugations: the conjugate of the cusp at `∞` by `γ` gets the image of `1` under `γ`, every other
peripheral subgroup gets `∞`. -/
def quarterEnhanced : EnhancedHom (sphereProj UpperHalfPlane.I) where
  toHom := quarterHom
  point π := if h : ∃ γ, π.1 = cuspSubgroup.map (MulAut.conj γ).toMonoidHom then
    pslBoundary (quarterHom h.choose) ((1 : ℂ) : OnePoint ℂ) else ∞
  smul_point π c hc := by
    split_ifs with h
    · have hπ : c ∈ cuspSubgroup.map (MulAut.conj h.choose).toMonoidHom := h.choose_spec ▸ hc
      obtain ⟨d, hd, rfl⟩ := hπ
      show pslBoundary (quarterHom (h.choose * d * h.choose⁻¹)) _ = _
      rw [map_mul quarterHom, map_mul quarterHom, quarterHom_of_mem_cuspSubgroup hd, mul_one,
        map_inv quarterHom, mul_inv_cancel, map_one]
      rfl
    · exact quarterHom_fix c
  point_conj π π' γ hγ := by
    by_cases h : ∃ g, π.1 = cuspSubgroup.map (MulAut.conj g).toMonoidHom
    · have h' : ∃ g, π'.1 = cuspSubgroup.map (MulAut.conj g).toMonoidHom :=
        ⟨γ * h.choose, by rw [map_conj_mul, ← h.choose_spec, hγ]⟩
      rw [dif_pos h, dif_pos h']
      have key : ∀ g g' : SphereGroup, π.1 = cuspSubgroup.map (MulAut.conj g).toMonoidHom →
          π'.1 = cuspSubgroup.map (MulAut.conj g').toMonoidHom →
          quarterHom (g'⁻¹ * (γ * g)) = 1 := by
        intro g g' hg hg'
        refine quarterHom_of_normalise ?_
        rw [map_conj_mul, map_conj_mul, ← hg, ← hγ, hg', ← map_conj_mul, inv_mul_cancel,
          map_conj_one]
      have hN := key _ _ h.choose_spec h'.choose_spec
      rw [map_mul, map_inv, inv_mul_eq_one, map_mul] at hN
      rw [hN, map_mul]
      rfl
    · have h' : ¬ ∃ g, π'.1 = cuspSubgroup.map (MulAut.conj g).toMonoidHom := by
        rintro ⟨g, hg⟩
        refine h ⟨γ⁻¹ * g, ?_⟩
        rw [map_conj_mul, ← hg, hγ, ← map_conj_mul, inv_mul_cancel, map_conj_one]
      rw [dif_neg h, dif_neg h']
      exact (quarterHom_fix γ).symm

/-- Value: equivariance goes by the image of `γ`, not by its inverse: an enhancement puts the
cusp at `∞` at `1` and its conjugate at `I`, for a homomorphism that sends the conjugating element
to `z ↦ I z`. -/
theorem exists_point_atInftyConj_eq_I :
    ∃ e : EnhancedHom (sphereProj UpperHalfPlane.I),
      (∀ c : SphereGroup, (sphereHolonomy c).1 = !![1, 0; 2, 1] →
        ∀ z : ℂ, pslBoundary (e.toHom c) (z : OnePoint ℂ) = ((Complex.I * z : ℂ) : OnePoint ℂ)) ∧
      e.point atInfty = ((1 : ℂ) : OnePoint ℂ) ∧
      e.point atInftyConj = ((Complex.I : ℂ) : OnePoint ℂ) := by
  have hturn : ∀ c : SphereGroup, (sphereHolonomy c).1 = !![1, 0; 2, 1] →
      ∀ z : ℂ, pslBoundary (quarterHom c) (z : OnePoint ℂ) =
        ((Complex.I * z : ℂ) : OnePoint ℂ) := by
    intro c hc z
    have h : (((sphereDeck c : SL(2, ℤ)) 1 0 : ℤ) : ℂ) = ((2 : ℤ) : ℂ) := by
      rw [← sphereDeck_apply_lower, hc]
      simp
    show pslBoundary (quarterClass ^ ((sphereDeck c : SL(2, ℤ)) 1 0 / 2)) _ = _
    rw [Int.cast_injective h, show (2 : ℤ) / 2 = 1 from rfl, zpow_one, quarterClass,
      pslBoundary_coe (by simp [quarterTurn]) (Complex.exp_ne_zero _)]
    congr 1
    show (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * z + 0) /
      Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I)) = Complex.I * z
    rw [add_zero, mul_div_right_comm, ← Complex.exp_sub, sub_neg_eq_add,
      show ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + (Real.pi / 4 : ℝ) * Complex.I =
        Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have h0 : quarterEnhanced.point atInfty = ((1 : ℂ) : OnePoint ℂ) := by
    have h : ∃ g, atInfty.1 = cuspSubgroup.map (MulAut.conj g).toMonoidHom :=
      ⟨1, (map_conj_one _).symm⟩
    simp only [quarterEnhanced]
    rw [dif_pos h, quarterHom_of_normalise h.choose_spec.symm, map_one]
    rfl
  refine ⟨quarterEnhanced, hturn, h0, ?_⟩
  rw [quarterEnhanced.point_conj atInfty atInftyConj lowerElement rfl, h0]
  exact (hturn lowerElement exists_lowerElement.choose_spec 1).trans (by rw [mul_one])

end EnhancedHomSanity

end Hyperbolic

end
