/-
Tests for `Canon.CGP.QuadraticLinking`.
-/
import Canon.CGP.QuadraticLinking
import Canon.EulerStructure.Opposite.Sanity
import Canon.EulerStructure.Smooth.Sanity
import Canon.Lemmas.CGP.QuadraticLinking
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.EulerStructure.SphereCharge
import Canon.Lemmas.EulerStructure.ZeroSurgeryCharge
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.SingularCohomology.One

/-!
# Tests for the quadratic correction function `ψ_σ` on surgery presentations

The discriminant function:

* values on knots, lens spaces, projective space and a link with two components;
* `φ(β + β') = φ(β) + φ(β') - βᵀ B β'` and `φ(β) - φ(-β) = cᵀ β`;
* additivity for block sums, invariance under changes of basis, and, modulo the integers,
  independence of the lifts of the coordinates and of the Chern vector modulo `2 B ℤⁿ`;
* with `β = α / 2` and `c = -s` it is the right-hand side of formula (27).

The parts of `ψ_σ`:

* the division by two is the bijection sending the class of `z` to that of `z / 2`;
* the cap product is, over the integers, that of `AlgebraicTopology.capChain`, and is dual to the
  cup product; every class of a closed oriented 3-manifold has a dual, and halving commutes with
  duality;
* in a presentation the meridians have linking number `1` with the components, so that the
  conjugate tubes, whose meridians run the other way, present nothing;
* in a presentation `B β` is integral, so that the lifts do not matter, and every such `β` occurs.

The function `ψ_σ`:

* it has at most one value, computed by formula (27) in every presentation;
* it is quadratic, with the polar form `-(1/4) αᵀ B α'`, it vanishes at `0`, and
  `ψ_σ(ω) - ψ_σ(-ω) = -(1/2) αᵀ s`;
* its manifolds are closed and connected, so that there is no value on Euclidean space;
* on the 3-sphere `0` is its one value;
* on `S¹ × S²`, on projective space and on the lens space with first homology `ℤ/3`, all three
  surgeries on the unknot with a structure presented by the charge `-1`, it can only be `1/4`,
  `-1/4` and `2/3` at given classes, so that neither `0` nor the opposite value is one.
-/

namespace CGP

universe u

open scoped Manifold ContDiff
open AlgebraicTopology Metric Opposite Simplicial CategoryTheory

namespace IsQuadraticLinkingValue

section Discriminant

variable {ι : Type*} [Fintype ι]

/-- Value. The discriminant function vanishes at `0`. -/
theorem discriminantFunction_zero (B : Matrix ι ι ℤ) (c : ι → ℤ) :
    discriminantFunction B c 0 = 0 := by
  simp [discriminantFunction]

/-- Value. For a knot with framing `p` and the Chern number `c` it is `-(1/2) (p b² - c b)`. -/
theorem discriminantFunction_fin_one (p c : ℤ) (b : ℂ) :
    discriminantFunction (Matrix.of fun _ _ : Fin 1 => p) (fun _ => c) (fun _ => b) =
      -(1 / 2) * ((p : ℂ) * b ^ 2 - (c : ℂ) * b) := by
  simp [discriminantFunction]
  ring

/-- Example. A lens space, presented by a knot with framing `p ≠ 0`: the class with the coordinate
`k / p` and the Chern number `c` give `-k (k - c) / (2p)`. -/
theorem discriminantFunction_lens {p : ℤ} (hp : p ≠ 0) (k c : ℤ) :
    discriminantFunction (Matrix.of fun _ _ : Fin 1 => p) (fun _ => c)
        (fun _ => (k : ℂ) / (p : ℂ)) =
      -((k : ℂ) * ((k : ℂ) - (c : ℂ))) / (2 * (p : ℂ)) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [discriminantFunction_fin_one]
  field_simp

/-- Example. Projective space, the knot with framing `2`, and its class of coordinate `1/2`: the
Chern number `0` gives `-1/4`. -/
theorem discriminantFunction_projectiveSpace_zero :
    discriminantFunction (Matrix.of fun _ _ : Fin 1 => (2 : ℤ)) (fun _ => 0) (fun _ => 1 / 2) =
      -(1 / 4) := by
  rw [discriminantFunction_fin_one]
  norm_num

/-- Example. For the same class the Chern number `2` gives `1/4`. -/
theorem discriminantFunction_projectiveSpace_two :
    discriminantFunction (Matrix.of fun _ _ : Fin 1 => (2 : ℤ)) (fun _ => 2) (fun _ => 1 / 2) =
      1 / 4 := by
  rw [discriminantFunction_fin_one]
  norm_num

/-- The values `-1/4` and `1/4` differ modulo the integers: the function separates the two
complex spin structures of projective space. -/
theorem coe_neg_quarter_ne_coe_quarter :
    ((-(1 / 4) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ≠
      ((1 / 4 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  intro h
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, mul_one] at hk
  have h2 : ((2 * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [hk]
    norm_num
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega

/-- Example. Two components of framing `2` with linking number `1`, the coordinates `(2/3, -1/3)`,
which the matrix carries to `(1, 0)`, and the Chern vector `0` give `-1/3`. -/
theorem discriminantFunction_two_components :
    discriminantFunction !![2, 1; 1, 2] ![0, 0] ![2 / 3, -(1 / 3)] = -(1 / 3) := by
  simp [discriminantFunction, Fin.sum_univ_two]
  norm_num

/-- Value. With halved coordinates and the opposite Chern vector it is the right-hand side of
formula (27), `-(1/8) αᵀ B α - (1/4) αᵀ s`. -/
theorem discriminantFunction_div_two (B : Matrix ι ι ℤ) (α : ι → ℂ) (s : ι → ℤ) :
    discriminantFunction B (-s) (fun j => α j / 2) =
      -(1 / 8) * ∑ j, ∑ i, α j * (B j i : ℂ) * α i - 1 / 4 * ∑ j, α j * (s j : ℂ) := by
  have h1 : ∑ j, ∑ i, α j / 2 * (B j i : ℂ) * (α i / 2) =
      1 / 4 * ∑ j, ∑ i, α j * (B j i : ℂ) * α i := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ j, (((-s) j : ℤ) : ℂ) * (α j / 2) = -(1 / 2) * ∑ j, α j * (s j : ℂ) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  simp only [discriminantFunction, h1, h2]
  ring

/-- Property. For a symmetric matrix the polar form is `-βᵀ B β'`, on the group of a surgery the
negative of the linking pairing. -/
theorem discriminantFunction_add {B : Matrix ι ι ℤ} (hB : B.IsSymm) (c : ι → ℤ) (β β' : ι → ℂ) :
    discriminantFunction B c (β + β') = discriminantFunction B c β + discriminantFunction B c β' -
      ∑ j, ∑ i, β j * (B j i : ℂ) * β' i := by
  have hsymm : ∑ j, ∑ i, β' j * (B j i : ℂ) * β i = ∑ j, ∑ i, β j * (B j i : ℂ) * β' i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hB.apply j i]
    ring
  have h1 : ∑ j, ∑ i, (β + β') j * (B j i : ℂ) * (β + β') i =
      ∑ j, ∑ i, β j * (B j i : ℂ) * β i + ∑ j, ∑ i, β j * (B j i : ℂ) * β' i +
        ∑ j, ∑ i, β' j * (B j i : ℂ) * β i + ∑ j, ∑ i, β' j * (B j i : ℂ) * β' i := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  unfold discriminantFunction
  rw [h1, hsymm]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Property. The defect `φ(β) - φ(-β)` is `cᵀ β`, the value of the Chern class. -/
theorem discriminantFunction_sub_neg (B : Matrix ι ι ℤ) (c : ι → ℤ) (β : ι → ℂ) :
    discriminantFunction B c β - discriminantFunction B c (-β) = ∑ j, (c j : ℂ) * β j := by
  simp [discriminantFunction, Finset.sum_neg_distrib]
  ring

/-- Property. It is invariant under a change of basis of the lattice, as for handle slides. -/
theorem discriminantFunction_transpose_mul_mul (B P : Matrix ι ι ℤ) (β : ι → ℂ) (c : ι → ℤ) :
    discriminantFunction (P.transpose * B * P) (P.transpose.mulVec c) β =
      discriminantFunction B c ((P.map (Int.cast : ℤ → ℂ)).mulVec β) := by
  have h : ∀ (A : Matrix ι ι ℤ) (d : ι → ℤ) (γ : ι → ℂ), discriminantFunction A d γ =
      -(1 / 2) * (γ ⬝ᵥ (A.map (Int.cast : ℤ → ℂ)).mulVec γ - γ ⬝ᵥ fun j => (d j : ℂ)) := by
    intro A d γ
    simp only [discriminantFunction, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : (fun j => ((P.transpose.mulVec c j : ℤ) : ℂ)) =
      (P.map (Int.cast : ℤ → ℂ)).transpose.mulVec fun j => (c j : ℂ) := by
    funext j
    simp [Matrix.mulVec, dotProduct]
  have h2 : (P.transpose * B * P).map (Int.cast : ℤ → ℂ) =
      (P.map (Int.cast : ℤ → ℂ)).transpose * B.map (Int.cast : ℤ → ℂ) *
        P.map (Int.cast : ℤ → ℂ) := by
    rw [Matrix.map_mul_intCast, Matrix.map_mul_intCast, Matrix.transpose_map]
  rw [h, h, h1, h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.dotProduct_mulVec β, Matrix.vecMul_transpose]

/-- Property. It is additive for block sums, as for split links. -/
theorem discriminantFunction_fromBlocks {κ : Type*} [Fintype κ] (B : Matrix ι ι ℤ)
    (B' : Matrix κ κ ℤ) (β : ι → ℂ) (β' : κ → ℂ) (c : ι → ℤ) (c' : κ → ℤ) :
    discriminantFunction (Matrix.fromBlocks B 0 0 B') (Sum.elim c c') (Sum.elim β β') =
      discriminantFunction B c β + discriminantFunction B' c' β' := by
  simp [discriminantFunction, Fintype.sum_sum_type]
  ring

/-- The integer `mᵀ B m + mᵀ c` is even for a symmetric matrix `B` and a characteristic vector
`c`, one congruent to the diagonal of `B` modulo `2`. -/
theorem even_sum_mul_mul_add {B : Matrix ι ι ℤ} (hB : B.IsSymm) {c : ι → ℤ}
    (hc : ∀ j, Even (c j - B j j)) (m : ι → ℤ) :
    Even (∑ j, ∑ i, m j * B j i * m i + ∑ j, m j * c j) := by
  classical
  rw [even_iff_two_dvd]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  push_cast
  have hsq : ∀ x : ZMod 2, x * x = x := by decide
  have hdiag : ∀ j, ((c j : ℤ) : ZMod 2) = (B j j : ZMod 2) := fun j => by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (c j - B j j) 2).2
      (by exact_mod_cast even_iff_two_dvd.1 (hc j))
    push_cast at h
    exact sub_eq_zero.1 h
  have hoff : ∑ j, ∑ i, (if i = j then 0 else
      (m j : ZMod 2) * (B j i : ZMod 2) * (m i : ZMod 2)) = 0 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp h => ?_)
      (fun p _ => Finset.mem_univ _) (fun p _ => Prod.swap_swap p)
    · obtain ⟨j, i⟩ := p
      simp only [Prod.swap_prod_mk]
      by_cases hij : i = j
      · simp [hij]
      · rw [if_neg hij, if_neg (Ne.symm hij), hB.apply j i]
        have : (m j : ZMod 2) * (B j i : ZMod 2) * (m i : ZMod 2) =
            (m i : ZMod 2) * (B j i : ZMod 2) * (m j : ZMod 2) := by ring
        rw [this]
        exact CharTwo.add_self_eq_zero _
    · obtain ⟨j, i⟩ := p
      apply hp
      have : i = j := (Prod.ext_iff.1 h).1
      simp [this]
  have hsplit : ∑ j, ∑ i, (m j : ZMod 2) * (B j i : ZMod 2) * (m i : ZMod 2) =
      ∑ j, (m j : ZMod 2) * (B j j : ZMod 2) := by
    have : ∀ j, ∑ i, (m j : ZMod 2) * (B j i : ZMod 2) * (m i : ZMod 2) =
        (m j : ZMod 2) * (B j j : ZMod 2) + ∑ i, (if i = j then 0 else
          (m j : ZMod 2) * (B j i : ZMod 2) * (m i : ZMod 2)) := fun j => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · rw [mul_right_comm, hsq]
      · rw [← Finset.add_sum_erase Finset.univ (fun i => if i = j then 0 else
          (m j : ZMod 2) * (B j i : ZMod 2) * (m i : ZMod 2)) (Finset.mem_univ j)]
        simp only [if_true, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (Finset.ne_of_mem_erase hi)]
    simp only [this, Finset.sum_add_distrib, hoff, add_zero]
  rw [hsplit]
  simp only [hdiag, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => CharTwo.add_self_eq_zero _

/-- Property. An integral vector, the coordinates of `0`, gives an integer when the Chern vector
is characteristic. -/
theorem coe_discriminantFunction_intCast {B : Matrix ι ι ℤ} (hB : B.IsSymm) {c : ι → ℤ}
    (hc : ∀ j, Even (c j - B j j)) (m : ι → ℤ) :
    ((discriminantFunction B c (fun j => (m j : ℂ)) : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = 0 := by
  obtain ⟨K, hK⟩ := even_sum_mul_mul_add hB hc m
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  refine ⟨∑ j, m j * c j - K, ?_⟩
  have hK' : (∑ j, ∑ i, (m j : ℂ) * (B j i : ℂ) * (m i : ℂ)) + ∑ j, (m j : ℂ) * (c j : ℂ) =
      (K : ℂ) + K := by exact_mod_cast hK
  rw [zsmul_eq_mul, mul_one]
  simp only [discriminantFunction, mul_comm (c _ : ℂ)]
  push_cast
  linear_combination (1 / 2 : ℂ) * hK'

/-- Property. Modulo the integers it does not depend on the lifts: if `B` is symmetric, `c`
characteristic and `B β` integral, then `β` and `β + m` give the same value for integral `m`. -/
theorem coe_discriminantFunction_add_intCast {B : Matrix ι ι ℤ} (hB : B.IsSymm) {c : ι → ℤ}
    (hc : ∀ j, Even (c j - B j j)) {β : ι → ℂ}
    (hβ : ∀ j, ∃ N : ℤ, ∑ i, (B j i : ℂ) * β i = N) (m : ι → ℤ) :
    ((discriminantFunction B c (β + fun j => (m j : ℂ)) : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = (discriminantFunction B c β : ℂ) := by
  choose N hN using hβ
  have h1 : ∑ j, ∑ i, β j * (B j i : ℂ) * (m i : ℂ) = ((∑ i, m i * N i : ℤ) : ℂ) := by
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hN i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB.apply i j]
    ring
  rw [discriminantFunction_add hB, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add,
    coe_discriminantFunction_intCast hB hc, add_zero, h1, sub_eq_self, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨_, by rw [zsmul_eq_mul, mul_one]⟩

/-- Property. Modulo the integers it does not depend on the extension of the complex spin
structure to the 4-manifold: `c` and `c + 2 B x` give the same value when `B β` is integral. -/
theorem coe_discriminantFunction_add_two_mul {B : Matrix ι ι ℤ} (hB : B.IsSymm) (c : ι → ℤ)
    {β : ι → ℂ} (hβ : ∀ j, ∃ N : ℤ, ∑ i, (B j i : ℂ) * β i = N) (x : ι → ℤ) :
    ((discriminantFunction B (fun j => c j + 2 * ∑ i, B j i * x i) β : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = (discriminantFunction B c β : ℂ) := by
  choose N hN using hβ
  have h1 : ∑ j, (∑ i, (B j i : ℂ) * (x i : ℂ)) * β j = ((∑ i, x i * N i : ℤ) : ℂ) := by
    push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hN i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB.apply i j]
    ring
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-∑ i, x i * N i, ?_⟩
  rw [zsmul_eq_mul, mul_one, Int.cast_neg, ← h1]
  simp only [discriminantFunction]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc (2 : ℂ), ← Finset.mul_sum]
  ring

end Discriminant

section Parts

/-- Value. The division by two sends the class of `z` to the class of `z / 2`. -/
theorem half_coe (z : ℂ) :
    half ((z : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
      ((z / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :=
  congrArg _ (by show z * (1 / 2) = z / 2; ring)

/-- Property. The division by two is bijective. -/
theorem half_bijective : Function.Bijective half := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun q => ?_⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [half_coe, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hq
    obtain ⟨k, hk⟩ := hq
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul] at hk ⊢
    linear_combination 2 * hk
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨((2 * z : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), by
      rw [half_coe, mul_div_cancel_left₀ z two_ne_zero]⟩

variable {M : Type u} [TopologicalSpace M]

/-- Value. The cap product with a simplex `s` of coefficient `n` is one simplex, the front 2-face
of `s`, with `n` times the value on the back 1-face. -/
theorem capChainWith_single {A : Type} [AddCommGroup A] (a : singularCochain M A 1)
    (s : (TopCat.toSSet.obj (TopCat.of M)) _⦋3⦌) (n : ℤ) :
    capChainWith a (Finsupp.single s n) =
      Finsupp.single ((TopCat.toSSet.obj (TopCat.of M)).map (frontFace 2 3).op s)
        (ULift.up (n • a ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 1 3).op s))) := by
  refine Finsupp.sum_single_index ?_
  rw [zero_smul]
  exact Finsupp.single_zero _

/-- Property. Over the integers it is the cap product `AlgebraicTopology.capChain`. -/
theorem capChainWith_int (a : singularCochain M ℤ 1) (μ : singularChain M 3) :
    capChainWith a μ =
      Finsupp.mapRange (ULift.up : ℤ → ULift.{u} ℤ) rfl (capChain 2 1 3 a μ) := by
  classical
  change _ = Finsupp.mapRange.addMonoidHom ((AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).symm.toAddMonoidHom)
    (capChain 2 1 3 a μ)
  rw [capChain, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun s _ => ?_
  rw [Finsupp.smul_single]
  exact (Finsupp.mapRange_single (hf := rfl)).symm

/-- Property. The cap product is dual to the cup product: an integral 2-cochain takes on
`a ∩ μ` the value that its cup product with `a` takes on `μ`. -/
theorem capChainWith_dual_cochainCup {A : Type} [AddCommGroup A] (a : singularCochain M A 1)
    (μ : singularChain M 3) (φ : singularCochain M ℤ 2) :
    (capChainWith a μ).sum (fun σ r => φ σ • r.down) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.lsmul ℤ A) 2 1 φ a) μ := by
  rw [sum_capChainWith]
  rfl

/-- The 2-chain `k` with coefficients in `A` is a cycle of the class `y`. -/
def IsCycleOf {A : Type} [AddCommGroup A]
    (k : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ →₀ ULift.{u} A) (y : SecondHomology M A) : Prop :=
  ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} A))).obj (TopCat.of M)).cycles 2,
    sigmaConstLinearEquivFinsupp _ _
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} A))).obj (TopCat.of M)).iCycles 2).hom z) = k ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} A))).obj (TopCat.of M)).homologyπ 2).hom z = y

open scoped Classical in
/-- The cochain with the value `1` at one simplex gives the coefficients of a chain. -/
private theorem sum_single_smul {X : Type u} {A : Type} [AddCommGroup A] (k : X →₀ ULift.{u} A)
    (s : X) : k.sum (fun t r => (Pi.single s (1 : ℤ) : X → ℤ) t • r.down) = (k s).down :=
  (Finsupp.sum_eq_single s (fun t _ h => by simp [h]) fun _ => by simp).trans (by simp)

/-- Property. The Poincaré dual of the class of a cocycle `a` is the class of the cycle on which
every integral 2-cochain takes the value of its cup product with `a` on the fundamental class. -/
theorem isPoincareDual_iff_cochainCup {A : Type} [AddCommGroup A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} {u : singularCohomologyB ℤ M A 1} {y : SecondHomology M A} :
    IsPoincareDual o u y ↔
      ∃ (μ : singularChain M 3) (a : singularCocyclesB ℤ M A 1)
        (k : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ →₀ ULift.{u} A),
        Manifold.IsFundamentalCycle o μ ∧ Submodule.Quotient.mk a = u ∧ IsCycleOf k y ∧
          ∀ φ : singularCochain M ℤ 2, k.sum (fun s r => φ s • r.down) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.lsmul ℤ A) 2 1 φ a.1) μ := by
  constructor
  · rintro ⟨μ, a, z, hμ, ha, hz, hy⟩
    exact ⟨μ, a, _, hμ, ha, ⟨z, hz, hy⟩, capChainWith_dual_cochainCup _ μ⟩
  · rintro ⟨μ, a, k, hμ, ha, ⟨z, hz, hy⟩, h⟩
    refine ⟨μ, a, z, hμ, ha, hz.trans (Finsupp.ext fun s => ULift.down_injective ?_), hy⟩
    rw [← sum_single_smul k, h, ← capChainWith_dual_cochainCup, sum_single_smul]

/-- Failing example. Euclidean space has no Poincaré duality: a manifold with a fundamental
cycle is compact, so no class is dual to another. -/
theorem not_isPoincareDual_euclideanSpace {A : Type} [AddCommGroup A]
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (u : singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 3)) A 1)
    (y : SecondHomology (EuclideanSpace ℝ (Fin 3)) A) : ¬ IsPoincareDual o u y := by
  rintro ⟨μ, -, -, hμ, -⟩
  exact noncompact_univ (EuclideanSpace ℝ (Fin 3)) (isCompact_univ_iff.2 hμ.compactSpace)

/-- Example. On a closed oriented 3-manifold every class `ω` with values in `ℂ/2ℤ` has a dual
`y`, and the half of `y` is the dual of a class that is half of `ω` on every loop. -/
theorem exists_isPoincareDual_and_half {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M)
    (w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ∃ (y : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1),
      IsPoincareDual o w y ∧ IsPoincareDual o u (halfHomology M y) ∧
        ∀ (x : M) (γ : Path x x),
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) γ u =
            half (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w) := by
  obtain ⟨y, hy⟩ := exists_isPoincareDual (I := 𝓡 3) (by simp) o w
  obtain ⟨u, hu, hud⟩ := exists_isPoincareDual_halfHomology hy
  exact ⟨y, u, hy, hud, hu⟩

end Parts

section Presentations

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {σ : SmoothEulerStructure (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The meridians of a surgery presentation are closed curves of the manifold. -/
theorem exists_meridian (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ)
    (j : Fin n) : ∃ μ : C(Circle, M), ∀ z : Circle, μ z = φ (Tb j (0, (z : ℂ))) :=
  ⟨⟨fun z => φ (Tb j (0, (z : ℂ))), hφ.continuousOn.comp_continuous
    ((Tb.contMDiff j).continuous.comp (continuous_const.prodMk continuous_subtype_val))
    fun z => Tb.mem_complement j 0 z.coe_ne_zero⟩, fun _ => rfl⟩

variable {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1} {β : Fin n → ℂ}
  {c : Fin n → ℤ}

/-- Property. In a presentation the meridian of each component, counterclockwise in the disc
coordinate of the tube, has linking number `1` with the component. -/
theorem IsPresentation.sphereLinkingNumber_meridianPair (h : IsPresentation o σ u Tb φ β c)
    (j : Fin n) : (Tb.meridianPair j).sphereLinkingNumber 0 1 = 1 :=
  Tb.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair.1 h.1.1.2.1 j

/-- Non-example. If a tube belongs to a presentation, the conjugate tube, which has the same
parallels but meridians that run the other way, belongs to none. -/
theorem IsPresentation.not_conj (h : IsPresentation o σ u Tb φ β c) (j : Fin n)
    {o' : Manifold.Orientation (𝓡 3) M} {σ' : SmoothEulerStructure (𝓡 3) M}
    {u' : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1}
    {φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {β' : Fin n → ℂ} {c' : Fin n → ℤ} :
    ¬ IsPresentation o' σ' u' Tb.conj φ' β' c' := fun h' =>
  Tb.conj.not_preserves_neg j (h'.1.1.2.1 j) (Knot.Tube.conj_preserves_neg (h.1.1.2.1 j))

/-- Property. In a presentation `B β` is integral: the parallels bound discs in the surgery. -/
theorem IsPresentation.exists_sum_eq_intCast (h : IsPresentation o σ u Tb φ β c) (j : Fin n) :
    ∃ N : ℤ, ∑ i, (framedLinkingMatrix Tb j i : ℂ) * β i = N := by
  have h1 := h.1.1.sum_linkingMatrix_zsmul_eq_zero u
    (fun i => ((β i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) (fun i μ hμ => h.2.2 i μ hμ) j
  have h2 : ((∑ i, (framedLinkingMatrix Tb j i : ℂ) * β i : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = 0 := by
    rw [← h1, ← QuotientAddGroup.mk'_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zsmul_eq_mul, map_zsmul]
    rfl
  obtain ⟨N, hN⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h2)
  exact ⟨N, by rw [← hN, zsmul_eq_mul, mul_one]⟩

/-- Property. The value of a presentation does not depend on the lifts of the values on the
meridians. -/
theorem IsPresentation.coe_discriminantFunction_eq (h : IsPresentation o σ u Tb φ β c)
    {β' : Fin n → ℂ} (h' : IsPresentation o σ u Tb φ β' c) :
    ((discriminantFunction (framedLinkingMatrix Tb) c β' : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      (discriminantFunction (framedLinkingMatrix Tb) c β : ℂ) := by
  have hm : ∀ j, ∃ m : ℤ, β' j = β j + m := fun j => by
    obtain ⟨μ, hμ⟩ := exists_meridian h.1.1 j
    have e := (h.2.2 j μ hμ).symm.trans (h'.2.2 j μ hμ)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 e)
    exact ⟨m, by rw [zsmul_eq_mul, mul_one] at hm; rw [hm]; ring⟩
  choose m hm using hm
  obtain rfl : β' = β + fun j => (m j : ℂ) := funext hm
  exact coe_discriminantFunction_add_intCast (L.linkingMatrix_isSymm _) h.2.1
    h.exists_sum_eq_intCast m

/-- Example. Every `β` with `B β` integral comes from a class of the manifold: it completes a
charge structure with a characteristic vector to a presentation. -/
theorem exists_isPresentation
    (hk : Manifold3.IsChargeStructure o Tb φ
      (fun j => 1 - c j + ∑ i, framedLinkingMatrix Tb j i) σ)
    (hc : ∀ j, Even (c j - framedLinkingMatrix Tb j j))
    (hβ : ∀ j, ∃ N : ℤ, ∑ i, (framedLinkingMatrix Tb j i : ℂ) * β i = N) :
    ∃ u, IsPresentation o σ u Tb φ β c := by
  obtain ⟨u, hu⟩ := hk.1.exists_class_of_sum_linkingMatrix_eq_zero
    (fun i => ((β i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) (fun j => by
      obtain ⟨N, hN⟩ := hβ j
      have e : QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℂ))
          (∑ i, (framedLinkingMatrix Tb j i : ℂ) * β i) = 0 := by
        rw [hN, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact AddSubgroup.mem_zmultiples_iff.2 ⟨N, by rw [zsmul_eq_mul, mul_one]⟩
      rw [← e, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← zsmul_eq_mul, map_zsmul]
      rfl)
  exact ⟨u, hk, hc, hu⟩

/-- Property. The quadratic linking function has at most one value at each class. -/
theorem IsLinkingFunctionValue.unique
    {x : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))}
    {q q' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} (h : IsLinkingFunctionValue o σ x q)
    (h' : IsLinkingFunctionValue o σ x q') : q = q' := by
  obtain ⟨⟨u, n, L, Tb, φ, β, c, hd, hp⟩, hall⟩ := h
  rw [hall u n L Tb φ β c hd hp, h'.2 u n L Tb φ β c hd hp]

/-- Property. A manifold with a value of the quadratic linking function is compact. -/
theorem IsLinkingFunctionValue.compactSpace
    {x : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))}
    {q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} (h : IsLinkingFunctionValue o σ x q) :
    CompactSpace M := by
  obtain ⟨⟨u, n, L, Tb, φ, β, c, -, hp⟩, -⟩ := h
  obtain ⟨hN, -, h, r', s', he, hes, heo, hhs, hho, hcov, hdet, hglue, -⟩ := hp.1.1
  exact Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- Failing example. On Euclidean space the quadratic linking function has no value: there is no
surgery presentation. -/
theorem not_isLinkingFunctionValue_euclideanSpace
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (σ : SmoothEulerStructure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (x : SecondHomology (EuclideanSpace ℝ (Fin 3)) (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)))
    (q : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : ¬ IsLinkingFunctionValue o σ x q := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 3)) (isCompact_univ_iff.2 h.compactSpace)

end Presentations

end IsQuadraticLinkingValue

namespace IsSurgeryCorrection

open IsQuadraticLinkingValue

section Correction

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace.MetrizableSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {σ : SmoothEulerStructure (𝓡 3) M}
  {w w' : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {ψ ψ' ψ'' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {α α' : Fin n → ℂ} {s : Fin n → ℤ}

/-- Value: formula (27). In every presentation of the conjugate structure, with the Chern vector
`-s`, and for all lifts `α` of the values of `ω` on the meridians,
`ψ_σ(ω) = -(1/8) αᵀ B α - (1/4) αᵀ s`. -/
theorem eq_formula (h : IsSurgeryCorrection o σ w ψ)
    (hk : Manifold3.IsChargeStructure o Tb φ
      (fun j => 1 + s j + ∑ i, framedLinkingMatrix Tb j i) σ.conj)
    (hs : ∀ j, Even (s j - framedLinkingMatrix Tb j j))
    (hα : ∀ (j : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (Tb j (0, (z : ℂ)))) →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w = ((α j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ψ = ((-(1 / 8) * ∑ j, ∑ i, α j * (framedLinkingMatrix Tb j i : ℂ) * α i -
      1 / 4 * ∑ j, α j * (s j : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨y, hy, -, hall⟩ := h
  obtain ⟨u, hu, hud⟩ := exists_isPoincareDual_halfHomology hy
  rw [← discriminantFunction_div_two]
  refine hall u n L Tb φ _ _ hud ⟨?_, fun j => ?_, fun j μ hμ => ?_⟩
  · simpa only [Pi.neg_apply, sub_neg_eq_add] using hk
  · obtain ⟨K, hK⟩ := hs j
    exact ⟨-K - framedLinkingMatrix Tb j j, by simp only [Pi.neg_apply]; omega⟩
  · rw [hu, hα j μ hμ, half_coe]

/-- Property. A value comes with a presentation in which formula (27) gives it. -/
theorem exists_formula (h : IsSurgeryCorrection o σ w ψ) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (α : Fin n → ℂ)
      (s : Fin n → ℤ),
      Manifold3.IsChargeStructure o Tb φ
          (fun j => 1 + s j + ∑ i, framedLinkingMatrix Tb j i) σ.conj ∧
        (∀ j, Even (s j - framedLinkingMatrix Tb j j)) ∧
        (∀ (j : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (Tb j (0, (z : ℂ)))) →
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (FundamentalGroup.circleLoop μ) w =
              ((α j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∧
        ψ = ((-(1 / 8) * ∑ j, ∑ i, α j * (framedLinkingMatrix Tb j i : ℂ) * α i -
          1 / 4 * ∑ j, α j * (s j : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  have h' := h
  obtain ⟨y, -, ⟨u, n, L, Tb, φ, β, c, -, hk, hc, -⟩, -⟩ := h'
  choose μ hμ using exists_meridian hk.1
  choose α hα using fun j => QuotientAddGroup.mk_surjective
    (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (FundamentalGroup.circleLoop (μ j)) w)
  have hk' : Manifold3.IsChargeStructure o Tb φ
      (fun j => 1 + (-c) j + ∑ i, framedLinkingMatrix Tb j i) σ.conj := by
    simpa only [Pi.neg_apply, ← sub_eq_add_neg] using hk
  have hs : ∀ j, Even ((-c) j - framedLinkingMatrix Tb j j) := fun j => by
    obtain ⟨K, hK⟩ := hc j
    exact ⟨-K - framedLinkingMatrix Tb j j, by simp only [Pi.neg_apply]; omega⟩
  have hα' : ∀ (j : Fin n) (ν : C(Circle, M)), (∀ z : Circle, ν z = φ (Tb j (0, (z : ℂ)))) →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop ν) w = ((α j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    intro j ν hν
    obtain rfl : ν = μ j := ContinuousMap.ext fun z => (hν z).trans (hμ j z).symm
    exact (hα j).symm
  exact ⟨n, L, Tb, φ, α, -c, hk', hs, hα', eq_formula h hk' hs hα'⟩

/-- Property. There is at most one value. -/
theorem unique (h : IsSurgeryCorrection o σ w ψ) (h' : IsSurgeryCorrection o σ w ψ') :
    ψ = ψ' := by
  obtain ⟨n, L, Tb, φ, α, s, hk, hs, hα, hψ⟩ := exists_formula h
  rw [hψ, eq_formula h' hk hs hα]

/-- Property. `ψ_σ(0) = 0`: even integers lift the values of `0`. -/
theorem eq_zero_of_class_zero (h : IsSurgeryCorrection o σ 0 ψ) : ψ = 0 := by
  obtain ⟨n, L, Tb, φ, α, s, hk, hs, -, -⟩ := exists_formula h
  rw [eq_formula (α := fun _ => 0) h hk hs fun j μ _ => by rw [map_zero]; rfl]
  simp

/-- Property. If `H¹(M; ℂ/2ℤ)` vanishes, so does every value. -/
theorem eq_zero_of_subsingleton
    [Subsingleton (singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)]
    (h : IsSurgeryCorrection o σ w ψ) : ψ = 0 := by
  rw [Subsingleton.elim w 0] at h
  exact eq_zero_of_class_zero h

/-- Property. `ψ_σ` is quadratic: the defect of additivity at `ω` and `ω'` is
`-(1/4) αᵀ B α'`, for lifts `α` and `α'` of their values on the meridians. -/
theorem eq_add (hk : Manifold3.IsChargeStructure o Tb φ
      (fun j => 1 + s j + ∑ i, framedLinkingMatrix Tb j i) σ.conj)
    (hs : ∀ j, Even (s j - framedLinkingMatrix Tb j j))
    (hα : ∀ (j : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (Tb j (0, (z : ℂ)))) →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w = ((α j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hα' : ∀ (j : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (Tb j (0, (z : ℂ)))) →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w' = ((α' j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (h : IsSurgeryCorrection o σ w ψ) (h' : IsSurgeryCorrection o σ w' ψ')
    (h'' : IsSurgeryCorrection o σ (w + w') ψ'') :
    ψ'' = ψ + ψ' + ((-(1 / 4) * ∑ j, ∑ i, α j * (framedLinkingMatrix Tb j i : ℂ) * α' i : ℂ) :
      ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  rw [eq_formula h hk hs hα, eq_formula h' hk hs hα', eq_formula (α := α + α') h'' hk hs
    fun j μ hμ => by rw [map_add, hα j μ hμ, hα' j μ hμ]; rfl,
    ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
  congr 1
  have e := discriminantFunction_add (L.linkingMatrix_isSymm
    fun j => (Tb.corePair j).sphereLinkingNumber 0 1) (-s) (fun j => α j / 2) (fun j => α' j / 2)
  rw [show ((fun j => α j / 2) + fun j => α' j / 2) = fun j => (α + α') j / 2 from
    funext fun j => (add_div _ _ _).symm, discriminantFunction_div_two,
    discriminantFunction_div_two, discriminantFunction_div_two] at e
  rw [e, Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [sub_eq_add_neg (a := _ + _), ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Property. The odd part is the Chern class: `ψ_σ(ω) - ψ_σ(-ω) = -(1/2) αᵀ s`. -/
theorem sub_neg_eq (hk : Manifold3.IsChargeStructure o Tb φ
      (fun j => 1 + s j + ∑ i, framedLinkingMatrix Tb j i) σ.conj)
    (hs : ∀ j, Even (s j - framedLinkingMatrix Tb j j))
    (hα : ∀ (j : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (Tb j (0, (z : ℂ)))) →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w = ((α j : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (h : IsSurgeryCorrection o σ w ψ) (h' : IsSurgeryCorrection o σ (-w) ψ') :
    ψ - ψ' = ((-(1 / 2) * ∑ j, α j * (s j : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  rw [eq_formula h hk hs hα, eq_formula (α := -α) h' hk hs
    fun j μ hμ => by rw [map_neg, hα j μ hμ]; rfl, ← QuotientAddGroup.mk_sub]
  congr 1
  simp only [Pi.neg_apply, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
  ring

omit [TopologicalSpace.MetrizableSpace M] in
/-- Property. The manifold is compact: it is obtained by surgery on the 3-sphere. -/
theorem compactSpace (h : IsSurgeryCorrection o σ w ψ) : CompactSpace M :=
  h.choose_spec.2.compactSpace

/-- Property. The manifold is connected. -/
theorem pathConnectedSpace (h : IsSurgeryCorrection o σ w ψ) : PathConnectedSpace M := by
  obtain ⟨n, L, Tb, φ, α, s, hk, -, -, -⟩ := exists_formula h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hk.1.1
  exact ((Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2
    ⟨φ, hk.1⟩).pathConnectedSpace

/-- Failing example. On Euclidean space `ψ_σ` has no value. -/
theorem not_isSurgeryCorrection_euclideanSpace
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (σ : SmoothEulerStructure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (w : singularCohomologyB ℤ (EuclideanSpace ℝ (Fin 3)) (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : ¬ IsSurgeryCorrection o σ w ψ := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 3)) (isCompact_univ_iff.2 (compactSpace h))

/-- Example, given a charge structure: a knot of framing `p` and a value give
`-(1/8) p a² - (1/4) a c`, where `a` lifts the value of `ω` on the meridian. -/
theorem eq_of_knot
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb : Knot.Tube L}
    (h : IsSurgeryCorrection o σ w ψ) (c : ℤ) (a : ℂ)
    (hc : Even (c - (Tb.corePair 0).sphereLinkingNumber 0 1))
    (hk : Manifold3.IsChargeStructure o Tb φ
      (fun _ => 1 + c + (Tb.corePair 0).sphereLinkingNumber 0 1) σ.conj)
    (ha : ∀ μ : C(Circle, M), (∀ z : Circle, μ z = φ (Tb 0 (0, (z : ℂ)))) →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop μ) w = ((a : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ψ = ((-(1 / 8) * ((Tb.corePair 0).sphereLinkingNumber 0 1 : ℂ) * a ^ 2 - 1 / 4 * a * (c : ℂ) :
        ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  have hB : ∀ i j : Fin 1,
      framedLinkingMatrix Tb i j = (Tb.corePair 0).sphereLinkingNumber 0 1 := by
    intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  rw [eq_formula (Tb := Tb) (φ := φ) (s := fun _ => c) (α := fun _ => a) h (by simpa [hB] using hk)
    (fun j => by rw [hB]; exact hc)
    (fun j μ hμ => by rw [Subsingleton.elim j 0] at hμ; exact ha μ hμ)]
  simp [hB]
  ring_nf

end Correction

section Sphere

/-- Example. The Euler structure of the field `x ↦ x i` of the unit quaternions is its own
conjugate, and `0` is the value of its `ψ_σ` at every class. -/
theorem isSurgeryCorrection_sphere
    (w : singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsSurgeryCorrection (Manifold.sphereOrientation 3)
      (SmoothEulerStructure.mk _ Manifold3.isRelativeVectorField_quatFrame_single).conj w 0 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := subsingleton_singularCohomology_one (R := ℤ)
    (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (A := ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
  obtain ⟨y, hy⟩ := exists_isPoincareDual (I := 𝓡 3) (by simp) (Manifold.sphereOrientation 3) w
  obtain ⟨u, -, hud⟩ := exists_isPoincareDual_halfHomology hy
  refine ⟨y, hy, ?_, fun u' n L Tb φ β c _ hp => ?_⟩
  · refine ⟨u, 0, CGP.emptyLink, CGP.emptyTube, id, Fin.elim0, Fin.elim0, hud, ?_,
      fun j => j.elim0, fun j => j.elim0⟩
    rw [SmoothEulerStructure.conj_conj]
    exact Manifold3.isChargeStructure_emptyTube _
  · have hm : ∀ j, ∃ m : ℤ, β j = m := fun j => by
      obtain ⟨μ, hμ⟩ := exists_meridian hp.1.1 j
      have e := hp.2.2 j μ hμ
      rw [Subsingleton.elim u' 0, map_zero] at e
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
        ((QuotientAddGroup.eq_zero_iff _).1 e.symm)
      exact ⟨m, by rw [← hm, zsmul_eq_mul, mul_one]⟩
    choose m hm using hm
    obtain rfl : β = fun j => (m j : ℂ) := funext hm
    exact (coe_discriminantFunction_intCast (L.linkingMatrix_isSymm _) hp.2.1 m).symm

/-- Value. On the 3-sphere every value, for every orientation, structure and class, is `0`. -/
theorem eq_zero_of_sphere
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {σ : SmoothEulerStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {w : singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {ψ : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} (h : IsSurgeryCorrection o σ w ψ) : ψ = 0 := by
  have := subsingleton_singularCohomology_one_sphere (R := ℤ)
    (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (n := 3) (by norm_num)
  exact eq_zero_of_subsingleton h

/-- Failing example. On the 3-sphere `1/2` is no value. -/
theorem not_isSurgeryCorrection_sphere_half
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {σ : SmoothEulerStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (w : singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ¬ IsSurgeryCorrection o σ w
      ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  intro h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
    ((QuotientAddGroup.eq_zero_iff _).1 (eq_zero_of_sphere h))
  rw [zsmul_eq_mul, mul_one] at hk
  have h2 : ((2 * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [hk]; norm_num
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega

end Sphere

section UnknotSurgery

open Knot.SphereTube

/-- Value. The linking matrix of the unknot with framing `m` is `(m)`. -/
theorem framedLinkingMatrix_tube (m : ℤ) (i j : Fin 1) :
    framedLinkingMatrix (tube m) i j = m := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [sphereLinkingNumber_corePair_tube]

/-- Example. The 3-sphere as surgery on the unknot with framing `-1`: with the zero class and its
lift `0` the Chern number `1` gives a presentation of the class of `x ↦ x i`, since `-1 = 1 - 1 - 1`
is a charge. -/
theorem exists_isPresentation_unknot_neg_one :
    ∃ u, IsPresentation (Manifold.sphereOrientation 3)
      (SmoothEulerStructure.mk _ Manifold3.isRelativeVectorField_quatFrame_single) u (tube (-1))
      Manifold3.UnknotSurgery.unknotTwist (fun _ => 0) (fun _ => 1) := by
  refine exists_isPresentation ?_ (fun j => ?_) fun j => ⟨0, by simp⟩
  · convert Manifold3.UnknotCharge.isChargeStructure_unknot (-1) (Or.inr rfl) using 2 with j
    rw [Fin.sum_univ_one, framedLinkingMatrix_tube]
    norm_num
  · rw [framedLinkingMatrix_tube]
    decide

/-- Example. Surgery on the unknot with framing `m` gives a manifold with first homology `ℤ/m`.
Let `a` be a number with `m a` an even integer and `ω` the class with the value `a` on the
meridian.  For the structure `σ` whose conjugate is presented by the charge `-1`, the Chern vector
is `2 + m`; a presentation with the Poincaré duals of the definition exists, and `ψ_σ(ω)` can only
be `-(1/8) m a² + (1/4) (2 + m) a`. -/
theorem exists_presentation_unknotSurgery (m : ℤ) (a : ℂ) (ha : ∃ K : ℤ, (m : ℂ) * a = 2 * K) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : SigmaCompactSpace N)
      (_ : TopologicalSpace.MetrizableSpace N) (o : Manifold.Orientation (𝓡 3) N)
      (σ : SmoothEulerStructure (𝓡 3) N)
      (w : singularCohomologyB ℤ N (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      (∀ x : N, Nonempty
        (Abelianization (FundamentalGroup N x) ≃* Multiplicative (ZMod m.natAbs))) ∧
      (∃ (y : SecondHomology N (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
        (u : singularCohomologyB ℤ N (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1)
        (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
        IsPoincareDual o w y ∧ IsPoincareDual o u (halfHomology N y) ∧
          IsPresentation o σ.conj u (tube m) φ (fun _ => a / 2) (fun _ => 2 + m)) ∧
      ∀ ψ, IsSurgeryCorrection o σ w ψ →
        ψ = ((-(1 / 8) * (m : ℂ) * a ^ 2 + 1 / 4 * (2 + (m : ℂ)) * a : ℂ) :
          ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨N, i₁, i₂, i₃, o, hN⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere
    (tube m) (fun i => preserves_sphereOrientation m i) (p := 0) (q := 1)
    fun _ => isCoprime_one_right
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ 0 1 o).1 hN
  have hT2 : T2Space N := hφ.1
  obtain ⟨v, hv, -, hk⟩ :=
    Manifold3.UnknotCharge.exists_isChargeStructure_zero_neg_one (m := m) hφ
  have : CompactSpace N := by
    obtain ⟨-, -, h, r', s', he, hes, heo, hhs, hho, hcov, hdet, hglue, -⟩ := hk.1
    exact Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
      (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  have := Manifold.metrizableSpace (𝓡 3) N
  have hB := framedLinkingMatrix_tube m
  obtain ⟨K, hK⟩ := ha
  obtain ⟨w, hw⟩ := hφ.exists_class_of_sum_linkingMatrix_eq_zero
    (fun _ => ((a : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (fun j => by
      rw [Fin.sum_univ_one, ← QuotientAddGroup.mk_zsmul]
      refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨K, ?_⟩)
      have h := hB j 0
      simp only [framedLinkingMatrix] at h
      rw [h, zsmul_eq_mul, zsmul_eq_mul, hK]
      ring)
  obtain ⟨y, hy⟩ := exists_isPoincareDual (I := 𝓡 3) (by simp) o w
  obtain ⟨u, hu, hud⟩ := exists_isPoincareDual_halfHomology hy
  refine ⟨N, i₁, i₂, i₃, hT2, inferInstance, inferInstance, o,
    (SmoothEulerStructure.mk v hv).conj, w, fun x => ?_, ⟨y, u, φ, hy, hud, ?_, fun j => ?_,
      fun j μ hμ => ?_⟩, fun ψ h => ?_⟩
  · have := hφ.nonempty_abelianization_mulEquiv_zmod x
    rwa [sphereLinkingNumber_corePair_tube] at this
  · rw [SmoothEulerStructure.conj_conj]
    convert hk using 2 with j
    rw [Fin.sum_univ_one, hB]
    ring
  · rw [hB]
    exact ⟨1, by ring⟩
  · rw [hu, hw j μ hμ, half_coe]
  · rw [eq_of_knot (Tb := tube m) (φ := φ) h (-2 - m) a
      (by rw [sphereLinkingNumber_corePair_tube]; exact ⟨-1 - m, by ring⟩)
      (by
        rw [SmoothEulerStructure.conj_conj]
        convert hk using 2 with j
        rw [sphereLinkingNumber_corePair_tube]
        ring)
      (fun μ hμ => hw 0 μ hμ), sphereLinkingNumber_corePair_tube]
    congr 1
    push_cast
    ring

/-- Two numbers have different classes modulo `1` if `e` times their difference is an integer
which `e` does not divide. -/
theorem coe_ne_coe {a b : ℂ} {d : ℤ} {e : ℤ} (h : e * (b - a) = d) (he : ¬ e ∣ d) :
    ((a : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ≠ (b : ℂ) := by
  intro hab
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hab)
  rw [zsmul_eq_mul, mul_one] at hk
  have h' : ((e * k : ℤ) : ℂ) = ((d : ℤ) : ℂ) := by
    rw [← h]
    push_cast
    rw [hk]
    ring
  exact he ⟨k, by exact_mod_cast h'.symm⟩

/-- Value. On `S¹ × S²`, surgery on the unknot with framing `0`, there are a structure and a
class `ω` of value `1/2` on the meridian at which `ψ_σ` can only be `1/4`: neither `0` nor
`-1/4` is a value. -/
theorem exists_value_zeroSurgery :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : SigmaCompactSpace N)
      (o : Manifold.Orientation (𝓡 3) N) (σ : SmoothEulerStructure (𝓡 3) N)
      (w : singularCohomologyB ℤ N (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      (∀ x : N, Nonempty (Abelianization (FundamentalGroup N x) ≃* Multiplicative (ZMod 0))) ∧
      (∀ ψ, IsSurgeryCorrection o σ w ψ →
        ψ = ((1 / 4 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ∧
      ¬ IsSurgeryCorrection o σ w 0 ∧
      ¬ IsSurgeryCorrection o σ w
        ((-(1 / 4) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨N, i₁, i₂, i₃, i₄, i₅, i₆, o, σ, w, hH, -, hval⟩ :=
    exists_presentation_unknotSurgery 0 (1 / 2) ⟨0, by simp⟩
  have hq : ∀ ψ, IsSurgeryCorrection o σ w ψ →
      ψ = ((1 / 4 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := fun ψ h => by
    rw [hval ψ h]
    congr 1
    push_cast
    ring
  exact ⟨N, i₁, i₂, i₃, i₄, i₅, o, σ, w, hH, hq,
    fun h => coe_ne_coe (a := 0) (d := 1) (e := 4) (by norm_num) (by decide)
      ((QuotientAddGroup.mk_zero _).trans (hq 0 h)),
    fun h => coe_neg_quarter_ne_coe_quarter (hq _ h)⟩

/-- Value. On projective space, surgery on the unknot with framing `2`, there are a structure and
a class `ω` of value `1` on the meridian at which `ψ_σ` can only be `-1/4`: neither `0` nor `1/4`
is a value. -/
theorem exists_value_projectiveSpace :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : SigmaCompactSpace N)
      (o : Manifold.Orientation (𝓡 3) N) (σ : SmoothEulerStructure (𝓡 3) N)
      (w : singularCohomologyB ℤ N (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      (∀ x : N, Nonempty (Abelianization (FundamentalGroup N x) ≃* Multiplicative (ZMod 2))) ∧
      (∀ ψ, IsSurgeryCorrection o σ w ψ →
        ψ = ((-(1 / 4) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ∧
      ¬ IsSurgeryCorrection o σ w 0 ∧
      ¬ IsSurgeryCorrection o σ w
        ((1 / 4 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨N, i₁, i₂, i₃, i₄, i₅, i₆, o, σ, w, hH, -, hval⟩ :=
    exists_presentation_unknotSurgery 2 1 ⟨1, by norm_num⟩
  have hq : ∀ ψ, IsSurgeryCorrection o σ w ψ →
      ψ = ((-(1 / 4) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := fun ψ h => by
    rw [hval ψ h, QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-1, by norm_num⟩
  exact ⟨N, i₁, i₂, i₃, i₄, i₅, o, σ, w, hH, hq,
    fun h => coe_ne_coe (a := 0) (d := -1) (e := 4) (by norm_num) (by decide)
      ((QuotientAddGroup.mk_zero _).trans (hq 0 h)),
    fun h => coe_neg_quarter_ne_coe_quarter (hq _ h).symm⟩

/-- Value. On the lens space with first homology `ℤ/3`, surgery on the unknot with framing `3`,
there are a structure and a class `ω` of value `2/3` on the meridian at which `ψ_σ` can only be
`2/3`: neither `0`, the value that the formula of the opposite Chern vector gives, nor `1/3`, the
value for the reversed sign, is a value. -/
theorem exists_value_lensSpace :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : SigmaCompactSpace N)
      (o : Manifold.Orientation (𝓡 3) N) (σ : SmoothEulerStructure (𝓡 3) N)
      (w : singularCohomologyB ℤ N (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      (∀ x : N, Nonempty (Abelianization (FundamentalGroup N x) ≃* Multiplicative (ZMod 3))) ∧
      (∀ ψ, IsSurgeryCorrection o σ w ψ →
        ψ = ((2 / 3 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ∧
      ¬ IsSurgeryCorrection o σ w 0 ∧
      ¬ IsSurgeryCorrection o σ w
        ((1 / 3 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨N, i₁, i₂, i₃, i₄, i₅, i₆, o, σ, w, hH, -, hval⟩ :=
    exists_presentation_unknotSurgery 3 (2 / 3) ⟨1, by norm_num⟩
  have hq : ∀ ψ, IsSurgeryCorrection o σ w ψ →
      ψ = ((2 / 3 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := fun ψ h => by
    rw [hval ψ h]
    congr 1
    norm_num
  exact ⟨N, i₁, i₂, i₃, i₄, i₅, o, σ, w, hH, hq,
    fun h => coe_ne_coe (a := 0) (d := 2) (e := 3) (by norm_num) (by decide)
      ((QuotientAddGroup.mk_zero _).trans (hq 0 h)),
    fun h => coe_ne_coe (d := 1) (e := 3) (by norm_num) (by decide) (hq _ h)⟩

end UnknotSurgery

end IsSurgeryCorrection

end CGP
