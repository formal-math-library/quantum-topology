import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Algebra
import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Algebra.Widening.Agreement
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.Segment
import Canon.Lemmas.Hopf.LatticeAlgebra.Apart
import Canon.Lemmas.Hopf.LatticeAlgebra.Examples
import Canon.Lemmas.Hopf.StarTwistScalar
import Canon.Lemmas.Hopf.SweedlerRep
import Canon.Lemmas.Hopf.TriangleGauge
import Canon.Models.LatticeGauge.ToricStar
import Canon.RingTheory.HopfAlgebra.Ribbon.Star.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Tests for covariant tuples

The tests of `Bialgebra.IsCovariant`: a tuple `F = (F_α)` of elements of an algebra `B`
containing the image of a bialgebra `H` is covariant with respect to a matrix representation
`τ` of `H` when `ξ F_α = ∑_β F_β (τ_{βα} ⊗ id)(Δ(ξ))` for all `ξ`.

* `repCoeffComul_eq_sum`, `counit_repCoeffComul`, `repCoeffComul_of_comul_eq_tmul_self`: the
  element `(τ_{βα} ⊗ id)(Δ(ξ))` is `∑ τ_{βα}(aᵢ) bᵢ` for `Δ(ξ) = ∑ aᵢ ⊗ bᵢ`; its counit is
  `τ_{βα}(ξ)`; it is `τ_{βα}(ξ) ξ` for a group-like `ξ`.
* `isCovariant_of_span`, `isCovariant_monoidAlgebra_iff`: covariance may be checked on a
  spanning set, and over a group algebra it is the classical law `g F_α = ∑_β τ_{βα}(g) F_β g`.
* `isCovariant_counit_iff`, `isInvariant_iff`: covariance with respect to the trivial
  representation is commutation with `H`.
* `isCovariant_single_column`: for every `τ`, a covariant tuple in the matrix algebra of
  `k ⊕ kⁿ`.
* `isCovariant_sweedler_x`, `not_isCovariant_sweedler_one`: in Sweedler's Hopf algebra `x` is
  covariant with respect to the sign character and `1` is not.
* `isCovariant_sweedler`, `not_isCovariant_sweedler_swap`: in Sweedler's Hopf algebra the pair
  `(g, x)` is covariant with respect to the two-dimensional representation `g ↦ diag(1, -1)`,
  `x ↦ 2 E₂₁`, and the pair `(x, g)` is not.

# Tests for transported representations and Clebsch–Gordan maps

The tests of `HopfAlgebra.StarTwistEquiv.transportRep` and `transportCG`, for a twist equivalence
`(ι, F)` between ribbon Hopf `*`-algebras `H` and `H'`: the representation `τ ∘ ι` of `H` and the
map `C ∘ (τ₁ ⊗ τ₂)(F)`.

* `transportRep_apply`, `transportCG_apply_tmul`: the values `τ(ι(ξ))` and, for `F = a ⊗ b`,
  `C(τ₁(a) v ⊗ τ₂(b) w)`.
* `transportCG_mem_clebschGordanSpace`: the transported Clebsch–Gordan maps intertwine the
  transported representations.
* `transportCG_scalar`, `transportCG_scalar_I`: for the scalar twist `c ⊗ 1` of `ℂ` the map `C`
  is transported to `c C`.
* `transportCG_laurent`, `transportRep_inv`: in `ℂ[ℤ]` with `F = T ⊗ T` the characters `T ↦ q₁`,
  `T ↦ q₂` give `q₁ q₂ C`, and transport along the inversion `T ↦ T⁻¹` takes the character
  `T ↦ q` to `T ↦ q⁻¹`.

# Tests for link representations

The tests of `LinkGraph.linkRep`, the representation `τ^{I,i}` of the gauge algebra
`⊗_z G_z` on `V ⊗ V*` attached to an oriented link `i` from `x` to `y`: the factor `G_y` acts on
`V` by `τ_y`, the factor `G_x` acts on `V*` by the contragredient of `τ_x`, and the other
factors act through their counits.

* `gaugeRep_tprod`: a pure tensor `⊗_z ξ_z` acts factor by factor, `ξ_z` through the
  representation of `G_z`.
* `linkLocalRep_target`, `linkLocalRep_source`, `linkLocalRep_of_ne`: for a link with distinct
  ends and arbitrary representations `τ_z`, the algebra `G_y` acts by `τ_y ⊗ id`, the algebra
  `G_x` by `id ⊗ τ̄_x` and every other `G_z` through its counit (`condEquiv_condRep`,
  `condRep_of_not`: the two cases of the helper that places a representation at a vertex).
* `condRep_eq_smul_one`, `linkLocalRep_eq_smul_one`: the same for elements acting by scalars.
* `linkRep_tprod_eq_smul_one`: for group-like `ξ_z` that act by scalars, `⊗_z ξ_z` acts by the
  product of the scalar of `τ_y` at `ξ_y`, the scalar of the contragredient of `τ_x` at `ξ_x`
  and the counits of the other `ξ_z`.
* `linkRep_triangle`: on a triangle whose vertices carry the group algebra of the fourth roots
  of unity with the tautological character, `g₀ ⊗ g₁ ⊗ g₂` acts in the representation of the
  link from `0` to `1` by `g₁ g₀⁻¹`.
* `linkRep_triangle_target`, `linkRep_triangle_source`, `linkRep_triangle_other`,
  `linkRep_triangle_source_ne`: the root of unity `i` acts by `i` at the target, by `-i` at the
  source, trivially at the third vertex; at the source it does not act by `i`.
-/

namespace CovariantTupleSanity

open TensorProduct Coalgebra Bialgebra

section General

variable {k H B n : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring B] [Algebra k B]
  [Fintype n] [DecidableEq n]

/-- The element `(τ_{βα} ⊗ id)(Δ(ξ))` in coordinates: for `Δ(ξ) = ∑ aᵢ ⊗ bᵢ` it is
`∑ τ_{βα}(aᵢ) bᵢ`. -/
theorem repCoeffComul_eq_sum {ι : Type*} (s : Finset ι) (a b : ι → H)
    (τ : H →ₐ[k] Matrix n n k) (β α : n) (ξ : H)
    (h : comul (R := k) ξ = ∑ i ∈ s, a i ⊗ₜ[k] b i) :
    repCoeffComul τ β α ξ = ∑ i ∈ s, τ (a i) β α • b i := by
  simp [repCoeffComul, h, map_sum]

/-- The counit of `(τ_{βα} ⊗ id)(Δ(ξ))` is the matrix entry `τ_{βα}(ξ)`. -/
theorem counit_repCoeffComul (τ : H →ₐ[k] Matrix n n k) (β α : n) (ξ : H) :
    counit (R := k) (repCoeffComul τ β α ξ) = τ ξ β α := by
  have key : ∀ t : H ⊗[k] H, counit (R := k) (TensorProduct.lid k H
      (LinearMap.rTensor H (Matrix.entryLinearMap k k β α ∘ₗ τ.toLinearMap) t)) =
      (Matrix.entryLinearMap k k β α ∘ₗ τ.toLinearMap)
        (TensorProduct.rid k H (LinearMap.lTensor H (counit (R := k)) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := key (comul (R := k) ξ)
  rw [lTensor_counit_comul] at h
  simpa [repCoeffComul] using h

/-- For a group-like element `ξ`, with `Δ(ξ) = ξ ⊗ ξ`, the element `(τ_{βα} ⊗ id)(Δ(ξ))` is
`τ_{βα}(ξ) ξ`. -/
theorem repCoeffComul_of_comul_eq_tmul_self (τ : H →ₐ[k] Matrix n n k) (β α : n) (ξ : H)
    (h : comul (R := k) ξ = ξ ⊗ₜ[k] ξ) : repCoeffComul τ β α ξ = τ ξ β α • ξ := by
  simp [repCoeffComul, h]

/-- Covariance is linear in `ξ`: it may be checked on a spanning set of `H`. -/
theorem isCovariant_of_span (φ : H →ₐ[k] B) (τ : H →ₐ[k] Matrix n n k) (F : n → B) (S : Set H)
    (hS : Submodule.span k S = ⊤)
    (h : ∀ ξ ∈ S, ∀ α, φ ξ * F α = ∑ β, F β * φ (repCoeffComul τ β α ξ)) :
    IsCovariant φ τ F := by
  intro ξ α
  have hξ : ξ ∈ Submodule.span k S := hS ▸ Submodule.mem_top
  induction hξ using Submodule.span_induction with
  | mem x hx => exact h x hx α
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib, hx, hy]
  | smul c x _ hx => simp only [map_smul, smul_mul_assoc, mul_smul_comm, ← Finset.smul_sum, hx]

/-- Over a group algebra, the covariance of `F` reads `g F_α = ∑_β τ_{βα}(g) F_β g` for the
group elements `g`: this is the classical transformation law `g F_α g⁻¹ = ∑_β F_β τ_{βα}(g)`. -/
theorem isCovariant_monoidAlgebra_iff {G : Type*} [Monoid G] (φ : MonoidAlgebra k G →ₐ[k] B)
    (τ : MonoidAlgebra k G →ₐ[k] Matrix n n k) (F : n → B) :
    IsCovariant φ τ F ↔ ∀ (g : G) (α : n), φ (MonoidAlgebra.of k G g) * F α =
      ∑ β, τ (MonoidAlgebra.of k G g) β α • (F β * φ (MonoidAlgebra.of k G g)) := by
  have hrcc : ∀ (g : G) (β α : n), repCoeffComul τ β α (MonoidAlgebra.of k G g) =
      τ (MonoidAlgebra.of k G g) β α • MonoidAlgebra.of k G g := fun g β α =>
    repCoeffComul_of_comul_eq_tmul_self τ β α _ (by simp [MonoidAlgebra.of_apply])
  constructor
  · intro h g α
    rw [h (MonoidAlgebra.of k G g) α]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hrcc, map_smul, mul_smul_comm]
  · intro h
    refine isCovariant_of_span φ τ F (Set.range (MonoidAlgebra.of k G)) ?_ ?_
    · rw [eq_top_iff]
      rintro x -
      induction x using MonoidAlgebra.induction_on with
      | of g => exact Submodule.subset_span ⟨g, rfl⟩
      | add x y hx hy => exact add_mem hx hy
      | smul c x hx => exact Submodule.smul_mem _ c hx
    · rintro _ ⟨g, rfl⟩ α
      rw [h g α]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hrcc, map_smul, mul_smul_comm]

/-- A single element `F` is covariant with respect to the trivial representation, the counit,
exactly when it commutes with `H`: `ξ F = F ξ` for all `ξ`. -/
theorem isCovariant_counit_iff (φ : H →ₐ[k] B) (F : B) :
    IsCovariant φ ((Algebra.ofId k (Matrix Unit Unit k)).comp (counitAlgHom k H))
      (fun _ => F) ↔ ∀ ξ, φ ξ * F = F * φ ξ := by
  have hrcc : ∀ ξ : H, repCoeffComul
      ((Algebra.ofId k (Matrix Unit Unit k)).comp (counitAlgHom k H)) () () ξ = ξ := by
    intro ξ
    have h1 : Matrix.entryLinearMap k k () () ∘ₗ
        ((Algebra.ofId k (Matrix Unit Unit k)).comp (counitAlgHom k H)).toLinearMap =
        counit (R := k) (A := H) := by
      ext ξ
      simp [Algebra.ofId_apply, Matrix.algebraMap_matrix_apply]
    rw [repCoeffComul, h1, LinearMap.comp_apply, LinearMap.comp_apply, rTensor_counit_comul]
    simp
  constructor
  · intro h ξ
    have := h ξ ()
    rwa [Fintype.sum_unique, hrcc] at this
  · intro h ξ α
    rw [Fintype.sum_unique, hrcc]
    exact h ξ

/-- Agreement with `Bialgebra.IsInvariant`: an element is invariant exactly when it commutes
with `H`. -/
theorem isInvariant_iff (φ : H →ₐ[k] B) (F : B) :
    IsInvariant φ F ↔ ∀ ξ, φ ξ * F = F * φ ξ :=
  isCovariant_counit_iff φ F

/-- A covariant tuple for every representation `τ`: in the matrix algebra of `k ⊕ kⁿ`, on
which `H` acts by the block-diagonal representation `ε ⊕ τ`, the matrix units `F_α` that send
the basis vector of the trivial line to the `α`-th basis vector of `kⁿ` form a tuple covariant
with respect to `τ`. -/
theorem isCovariant_single_column (τ : H →ₐ[k] Matrix n n k) :
    ∃ φ : H →ₐ[k] Matrix (Unit ⊕ n) (Unit ⊕ n) k,
      (∀ ξ, φ ξ = Matrix.fromBlocks (counit (R := k) ξ • (1 : Matrix Unit Unit k)) 0 0 (τ ξ)) ∧
      IsCovariant φ τ fun α => Matrix.single (Sum.inr α) (Sum.inl ()) (1 : k) := by
  let L : H →ₗ[k] Matrix (Unit ⊕ n) (Unit ⊕ n) k :=
    { toFun := fun ξ => Matrix.fromBlocks (counit (R := k) ξ • (1 : Matrix Unit Unit k)) 0 0 (τ ξ)
      map_add' := fun x y => by simp [Matrix.fromBlocks_add, add_smul]
      map_smul' := fun c x => by simp [Matrix.fromBlocks_smul, mul_smul] }
  refine ⟨AlgHom.ofLinearMap L (by simp [L, Matrix.fromBlocks_one])
    (fun x y => by simp [L, Matrix.fromBlocks_multiply, mul_smul, smul_comm (counit x)]),
    fun ξ => rfl, ?_⟩
  intro ξ α
  ext i j
  rcases i with ⟨⟩ | γ <;> rcases j with ⟨⟩ | δ <;>
    simp [L, Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, Fintype.sum_sum_type,
      counit_repCoeffComul]

end General

section Sweedler

open Hopf.Sweedler

/-- For the sign character `g ↦ -1`, `x ↦ 0` of Sweedler's Hopf algebra, whose coproduct is
`Δ(g) = g ⊗ g`, `Δ(x) = x ⊗ g + 1 ⊗ x`, the map `ξ ↦ (χ ⊗ id)(Δ(ξ))` is
`1 ↦ 1`, `g ↦ -g`, `x ↦ x`, `g x ↦ -(g x)`. -/
theorem repCoeffComul_sweedler_signChar (ξ : Hopf.Sweedler ℚ) :
    repCoeffComul ((Algebra.ofId ℚ (Matrix Unit Unit ℚ)).comp Hopf.Sweedler.signChar) () () ξ =
      ξ.coeffOne • (1 : Hopf.Sweedler ℚ) - ξ.coeffG • g + ξ.coeffX • x - ξ.coeffGX • gx := by
  rw [repCoeffComul, LinearMap.comp_apply, LinearMap.comp_apply, comul_apply]
  simp [Algebra.ofId_apply]
  module

/-- In Sweedler's Hopf algebra, which is not cocommutative, the element `x` is covariant with
respect to the sign character: `g x = -(x g)` and `x x = x x`. -/
theorem isCovariant_sweedler_x :
    IsCovariant (AlgHom.id ℚ (Hopf.Sweedler ℚ))
      ((Algebra.ofId ℚ (Matrix Unit Unit ℚ)).comp Hopf.Sweedler.signChar) fun _ => x := by
  intro ξ α
  rw [Fintype.sum_unique, repCoeffComul_sweedler_signChar]
  ext <;> simp

/-- The unit `1` of Sweedler's Hopf algebra is not covariant with respect to the sign
character, since `g ≠ -g`; it is covariant with respect to the trivial representation. -/
theorem not_isCovariant_sweedler_one :
    ¬ IsCovariant (AlgHom.id ℚ (Hopf.Sweedler ℚ))
        ((Algebra.ofId ℚ (Matrix Unit Unit ℚ)).comp Hopf.Sweedler.signChar) (fun _ => 1) ∧
      IsCovariant (AlgHom.id ℚ (Hopf.Sweedler ℚ))
        ((Algebra.ofId ℚ (Matrix Unit Unit ℚ)).comp (counitAlgHom ℚ (Hopf.Sweedler ℚ)))
        (fun _ => 1) := by
  refine ⟨fun h => ?_, (isCovariant_counit_iff _ _).2 fun ξ => by simp⟩
  have h1 := h g ()
  rw [Fintype.sum_unique, repCoeffComul_sweedler_signChar] at h1
  have h2 := congrArg Hopf.Sweedler.coeffG h1
  simp at h2
  norm_num at h2

end Sweedler

section Adjoint

open Hopf

/-- On a pure tensor, `(τ_{βα} ⊗ id)(a ⊗ b) = τ(a)_{βα} b`. -/
theorem lid_rTensor_entry_tmul {k H n : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Fintype n]
    [DecidableEq n] (τ : H →ₐ[k] Matrix n n k) (β α : n) (a b : H) :
    TensorProduct.lid k H (LinearMap.rTensor H
      (Matrix.entryLinearMap k k β α ∘ₗ τ.toLinearMap) (a ⊗ₜ[k] b)) = τ a β α • b := by
  simp only [LinearMap.rTensor_tmul, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, Matrix.entryLinearMap_apply, TensorProduct.lid_tmul]

/-- The two-dimensional representation of Sweedler's Hopf algebra with `g ↦ diag(1, -1)` and
`x ↦ 2 E₂₁`: the span of `g` and `x` under the adjoint action `ξ · b = ξ₍₁₎ b S(ξ₍₂₎)`. -/
noncomputable def adjointRep : Sweedler ℚ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  AlgHom.ofLinearMap
    { toFun := fun p =>
        !![p.coeffOne + p.coeffG, 0; 2 * (p.coeffX - p.coeffGX), p.coeffOne - p.coeffG]
      map_add' := fun p q => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := fun r p => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring }
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    (fun p q => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)

theorem adjointRep_apply (p : Sweedler ℚ) :
    adjointRep p =
      !![p.coeffOne + p.coeffG, 0; 2 * (p.coeffX - p.coeffGX), p.coeffOne - p.coeffG] := rfl

/-- The values of `(τ_{βα} ⊗ id) ∘ Δ` on Sweedler's algebra for the representation `adjointRep`,
from `Δ g = g ⊗ g`, `Δ x = x ⊗ g + 1 ⊗ x` and `Δ(gx) = gx ⊗ 1 + g ⊗ gx`. -/
theorem repCoeffComul_adjointRep (β α : Fin 2) (p : Sweedler ℚ) :
    repCoeffComul adjointRep β α p =
      p.coeffOne • adjointRep 1 β α • (1 : Sweedler ℚ) +
        p.coeffG • adjointRep Sweedler.g β α • Sweedler.g +
        p.coeffX • (adjointRep Sweedler.x β α • Sweedler.g + adjointRep 1 β α • Sweedler.x) +
        p.coeffGX • (adjointRep Sweedler.gx β α • (1 : Sweedler ℚ) +
          adjointRep Sweedler.g β α • Sweedler.gx) := by
  rw [repCoeffComul, LinearMap.comp_apply, LinearMap.comp_apply, Sweedler.comul_apply]
  simp only [map_add, map_smul]
  erw [lid_rTensor_entry_tmul, lid_rTensor_entry_tmul, lid_rTensor_entry_tmul,
    lid_rTensor_entry_tmul, lid_rTensor_entry_tmul, lid_rTensor_entry_tmul]

/-- A covariant pair over a Hopf algebra that is not cocommutative: in Sweedler's algebra
(`g² = 1`, `x² = 0`, `gx = -xg`, `Δ g = g ⊗ g`, `Δ x = x ⊗ g + 1 ⊗ x`) the pair `(g, x)` is
covariant with respect to the two-dimensional representation `g ↦ diag(1, -1)`, `x ↦ 2 E₂₁`.
The relation at `ξ = x` reads `x g = g x + 2 x g` and `x x = x x`. -/
theorem isCovariant_sweedler :
    ∃ τ : Sweedler ℚ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ, τ Sweedler.g = !![1, 0; 0, -1] ∧
      τ Sweedler.x = !![0, 0; 2, 0] ∧
      IsCovariant (AlgHom.id ℚ (Sweedler ℚ)) τ ![Sweedler.g, Sweedler.x] := by
  refine ⟨adjointRep, ?_, ?_, ?_⟩
  · rw [adjointRep_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [adjointRep_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro ξ α
    simp only [AlgHom.id_apply, Fin.sum_univ_two, repCoeffComul_adjointRep, adjointRep_apply]
    fin_cases α <;> ext <;> simp <;> ring

/-- The pair `(x, g)`, in the other order, is not covariant with respect to a representation
with `g ↦ diag(1, -1)`: at `ξ = g` the relation would read `g x = x g`. -/
theorem not_isCovariant_sweedler_swap (τ : Sweedler ℚ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
    (hG : τ Sweedler.g = !![1, 0; 0, -1]) :
    ¬ IsCovariant (AlgHom.id ℚ (Sweedler ℚ)) τ ![Sweedler.x, Sweedler.g] := by
  intro h
  have h0 := h Sweedler.g 0
  simp only [AlgHom.id_apply, Fin.sum_univ_two,
    repCoeffComul_of_comul_eq_tmul_self τ _ _ _ Sweedler.comul_g, hG] at h0
  have h1 := congrArg Sweedler.coeffGX h0
  simp at h1
  norm_num at h1

end Adjoint

end CovariantTupleSanity

namespace TransportSanity

open TensorProduct Coalgebra HopfAlgebra

section General

variable {k H H' : Type*} [CommRing k] [StarRing k] [Ring H] [HopfAlgebra k H] [StarRing H]
  [StarModule k H] [Ring H'] [HopfAlgebra k H'] [StarRing H'] [StarModule k H'] {R : H ⊗[k] H}
  {v : H} {R' : H' ⊗[k] H'} {v' : H'} (e : StarTwistEquiv R v R' v') {V W U : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

omit [StarModule k H] in
/-- The transported representation is the pullback along `ι`: `τ_x(ξ) = τ(ι(ξ))`. -/
theorem transportRep_apply (τ : H' →ₐ[k] Module.End k V) (ξ : H) :
    e.transportRep τ ξ = τ (e.toAlgEquiv ξ) := rfl

omit [StarModule k H] in
/-- The transported Clebsch–Gordan map on pure tensors, for a twist `F = a ⊗ b`:
`C_x(v ⊗ w) = C(τ₁(a) v ⊗ τ₂(b) w)`. -/
theorem transportCG_apply_tmul (τ₁ : H' →ₐ[k] Module.End k V) (τ₂ : H' →ₐ[k] Module.End k W)
    (C : V ⊗[k] W →ₗ[k] U) {a b : H'} (h : e.twist = a ⊗ₜ[k] b) (x : V) (y : W) :
    e.transportCG τ₁ τ₂ C (x ⊗ₜ[k] y) = C (τ₁ a x ⊗ₜ[k] τ₂ b y) := by
  simp [StarTwistEquiv.transportCG, h, Module.endTensorEndAlgHom_apply]

omit [StarModule k H] in
/-- The transported Clebsch–Gordan maps intertwine the transported representations: if `C`
intertwines `τ₁ ⊗ τ₂` with `τ₃` over `H'`, then `C_x` intertwines the tensor product of the
transported representations with the transported `τ₃` over `H`. -/
theorem transportCG_mem_clebschGordanSpace (τ₁ : H' →ₐ[k] Module.End k V)
    (τ₂ : H' →ₐ[k] Module.End k W) (τ₃ : H' →ₐ[k] Module.End k U) (C : V ⊗[k] W →ₗ[k] U)
    (hC : C ∈ clebschGordanSpace τ₁ τ₂ τ₃) :
    e.transportCG τ₁ τ₂ C ∈
      clebschGordanSpace (e.transportRep τ₁) (e.transportRep τ₂) (e.transportRep τ₃) := by
  intro x
  have h1 : Bialgebra.tensorRep (e.transportRep τ₁) (e.transportRep τ₂) x =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map τ₁ τ₂
        (Algebra.TensorProduct.map e.toAlgEquiv.toAlgHom e.toAlgEquiv.toAlgHom
          (comul (R := k) x))) := by
    simp only [Bialgebra.tensorRep, StarTwistEquiv.transportRep, AlgHom.comp_apply]
    rw [Algebra.TensorProduct.map_comp]
    rfl
  have h2 : Bialgebra.tensorRep τ₁ τ₂ (e.toAlgEquiv x) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map τ₁ τ₂
        (comul (R := k) (e.toAlgEquiv x))) := rfl
  rw [StarTwistEquiv.transportCG, LinearMap.comp_assoc, h1, ← Module.End.mul_eq_comp, ← map_mul,
    ← map_mul, e.comul_apply, map_mul, map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    ← h2, hC (e.toAlgEquiv x)]
  rfl

end General

section Scalar

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

/-- The trivial Hopf algebra `ℂ` with the scalar twist `F = c ⊗ 1`, `c* c = 1`: for its
representations by scalars the transported Clebsch–Gordan map is `c C`, and not `c⁻¹ C`. -/
theorem transportCG_scalar (c : ℂ) (hc : star c * c = 1) (C : V ⊗[ℂ] W →ₗ[ℂ] U) :
    (StarTwistEquiv.scalar c hc).transportCG (Algebra.ofId ℂ (Module.End ℂ V))
      (Algebra.ofId ℂ (Module.End ℂ W)) C = c • C := by
  refine TensorProduct.ext' fun x y => ?_
  rw [transportCG_apply_tmul _ _ _ _ (StarTwistEquiv.scalar_twist c hc)]
  simp only [Algebra.ofId_apply, Module.algebraMap_end_apply, one_smul, LinearMap.smul_apply]
  rw [← TensorProduct.smul_tmul', map_smul]

/-- The case `c = i`: the multiplication `ℂ ⊗ ℂ → ℂ` is transported to `i` times itself. -/
theorem transportCG_scalar_I :
    (StarTwistEquiv.scalar Complex.I (by simp)).transportCG (Algebra.ofId ℂ (Module.End ℂ ℂ))
      (Algebra.ofId ℂ (Module.End ℂ ℂ)) (LinearMap.mul' ℂ ℂ) = Complex.I • LinearMap.mul' ℂ ℂ :=
  transportCG_scalar _ _ _

end Scalar

section Laurent

attribute [local instance] groupAlgebraStarRing groupAlgebraStarModule

/-- In `ℂ[ℤ]` with the twist `F = T ⊗ T`, for the characters `T ↦ q₁` and `T ↦ q₂` on `ℂ`: the
transported Clebsch–Gordan map is `q₁ q₂ C`. -/
theorem transportCG_laurent (q₁ q₂ : ℂ) (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) (C : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ) :
    starTwistEquiv_laurent.transportCG (charC q₁ h₁) (charC q₂ h₂) C = (q₁ * q₂) • C := by
  refine TensorProduct.ext' fun x y => ?_
  rw [transportCG_apply_tmul starTwistEquiv_laurent _ _ _ rfl]
  have h : (q₁ * x) ⊗ₜ[ℂ] (q₂ * y) = (q₁ * q₂) • (x ⊗ₜ[ℂ] y) := by
    rw [← smul_eq_mul q₁ x, ← smul_eq_mul q₂ y, TensorProduct.smul_tmul_smul]
  simp [charC_single, h]

/-- Transport along the inversion `T ↦ T⁻¹` of `ℂ[ℤ]` takes the character `T ↦ q` to the
character `T ↦ q⁻¹`. -/
theorem transportRep_inv (q : ℂ) (hq : q ≠ 0) :
    (GroupAlgebraModel.starTwistEquivInv (G := Multiplicative ℤ) (Multiplicative.ofAdd 1)
      (w := 1) (one_mul 1)).transportRep (charC q hq) = charC q⁻¹ (inv_ne_zero hq) := by
  refine AlgHom.ext fun x => ?_
  rw [transportRep_apply]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single g c =>
    change charC q hq (GroupAlgebraModel.groupAlgebraInv _ (MonoidAlgebra.single g c)) = _
    rw [GroupAlgebraModel.groupAlgebraInv_single, charC_single, charC_single, toAdd_inv, zpow_neg,
      inv_zpow]

end Laurent

end TransportSanity

namespace LinkRepSanity

open TensorProduct Coalgebra HopfAlgebra

section General

variable {k : Type*} [CommRing k]

/-- A representation restricted to a condition: an element that acts by the scalar `c` acts
by `c` when the condition holds, and by its counit when the condition fails. -/
theorem condRep_eq_smul_one {H M : Type*} [Ring H] [Bialgebra k H] [AddCommGroup M] [Module k M]
    (p : Prop) [Decidable p] (σ : H →ₐ[k] Module.End k M) {a : H} {c : k} (h : σ a = c • 1) :
    Bialgebra.condRep p σ a = (if p then c else counit a) • 1 := by
  unfold Bialgebra.condRep
  split_ifs with hp
  · apply LinearMap.ext
    intro x
    simp [LinearEquiv.conjAlgEquiv_apply, h]
  · apply LinearMap.ext
    intro x
    simp [Bialgebra.unitRep, Algebra.ofId_apply, Module.algebraMap_end_apply]

section Local

variable {H M : Type*} [Ring H] [Bialgebra k H] [AddCommGroup M] [Module k M]

variable (k M) in
/-- The identification with `M` of the tensor power of `M` indexed by a condition that
holds. -/
noncomputable abbrev condEquiv {p : Prop} (hp : p) : (⨂[k] _ : PLift p, M) ≃ₗ[k] M :=
  PiTensorProduct.subsingletonEquiv (⟨hp⟩ : PLift p)

/-- A representation restricted to a condition that holds is the representation itself, under
the identification of its carrier with `M`. -/
theorem condEquiv_condRep {p : Prop} [Decidable p] (hp : p) (σ : H →ₐ[k] Module.End k M) (a : H)
    (t : ⨂[k] _ : PLift p, M) :
    condEquiv k M hp (Bialgebra.condRep p σ a t) = σ a (condEquiv k M hp t) := by
  unfold Bialgebra.condRep
  rw [dif_pos hp]
  simp [LinearEquiv.conjAlgEquiv_apply]

/-- A representation restricted to a condition that fails acts through the counit. -/
theorem condRep_of_not {p : Prop} [Decidable p] (hp : ¬ p) (σ : H →ₐ[k] Module.End k M)
    (a : H) : Bialgebra.condRep p σ a = counit (R := k) a • 1 := by
  unfold Bialgebra.condRep
  rw [dif_neg hp]
  apply LinearMap.ext
  intro x
  simp [Bialgebra.unitRep, Algebra.ofId_apply, Module.algebraMap_end_apply]

end Local

/-- The representation of the gauge algebra built from representations of the vertex algebras
acts on a pure tensor `⊗_z ξ_z` factor by factor. -/
theorem gaugeRep_tprod {V : Type*} {G W : V → Type*} [∀ x, Ring (G x)] [∀ x, HopfAlgebra k (G x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module k (W x)] (τ : ∀ x, G x →ₐ[k] Module.End k (W x))
    (ξ : ∀ x, G x) :
    ChernSimons.gaugeRep τ (PiTensorProduct.tprod k ξ) = PiTensorProduct.map fun x => τ x (ξ x) := by
  simp [ChernSimons.gaugeRep]

variable {V L : Type*} [DecidableEq V] [Fintype V] (Γ : LinkGraph V L) {G : V → Type*}
  [∀ x, Ring (G x)] [∀ x, HopfAlgebra k (G x)] {M : Type*} [AddCommGroup M] [Module k M]

omit [Fintype V] in
/-- **The vertex algebra of the target.**  For a link `i` with distinct ends, the algebra `G_y`
of its target `y` acts by `τ_y ⊗ id`, under the identification of the first factor with `M`. -/
theorem linkLocalRep_target (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L)
    (h : Γ.source i ≠ Γ.target i) (a : G (Γ.target i)) :
    TensorProduct.map (condEquiv k M rfl).toLinearMap LinearMap.id ∘ₗ
        Γ.linkLocalRep τ i (Γ.target i) a =
      TensorProduct.map (τ (Γ.target i) a) LinearMap.id ∘ₗ
        TensorProduct.map (condEquiv k M rfl).toLinearMap LinearMap.id := by
  unfold LinkGraph.linkLocalRep
  rw [Bialgebra.tensorRep_of_counit_right _ _ fun a => condRep_of_not h _ a]
  apply TensorProduct.ext'
  intro u c
  simp [condEquiv_condRep]

omit [Fintype V] in
/-- **The vertex algebra of the source.**  For a link `i` with distinct ends, the algebra `G_x`
of its source `x` acts by `id ⊗ τ̄_x`, the contragredient of `τ_x`, under the identification of
the second factor with the dual of `M`. -/
theorem linkLocalRep_source (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L)
    (h : Γ.source i ≠ Γ.target i) (a : G (Γ.source i)) :
    TensorProduct.map LinearMap.id (condEquiv k (Module.Dual k M) rfl).toLinearMap ∘ₗ
        Γ.linkLocalRep τ i (Γ.source i) a =
      TensorProduct.map LinearMap.id (dualRep (τ (Γ.source i)) a) ∘ₗ
        TensorProduct.map LinearMap.id (condEquiv k (Module.Dual k M) rfl).toLinearMap := by
  unfold LinkGraph.linkLocalRep
  rw [Bialgebra.tensorRep_of_counit_left _ _ fun a => condRep_of_not h.symm _ a]
  apply TensorProduct.ext'
  intro u c
  simp [condEquiv_condRep]

omit [Fintype V] in
/-- **The other vertex algebras.**  The algebra `G_z` of a vertex `z` that is not an end of the
link `i` acts through its counit. -/
theorem linkLocalRep_of_ne (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L) (z : V)
    (hy : Γ.target i ≠ z) (hx : Γ.source i ≠ z) (a : G z) :
    Γ.linkLocalRep τ i z a = counit (R := k) a • 1 := by
  unfold LinkGraph.linkLocalRep
  rw [Bialgebra.tensorRep_of_counit_right _ _ fun a => condRep_of_not hx _ a, condRep_of_not hy]
  apply TensorProduct.ext'
  intro u c
  simp [smul_tmul']

omit [Fintype V] in
/-- The representation of the vertex algebra `G_z` in the link representation of `i`: a
group-like element that acts by the scalar `c` in `τ_z` and by `d` in the contragredient of
`τ_z` acts by `c` or its counit on the first factor, as `z` is the target of `i` or not, and by
`d` or its counit on the second, as `z` is the source of `i` or not. -/
theorem linkLocalRep_eq_smul_one (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L) (z : V) {a : G z}
    (ha : comul (R := k) a = a ⊗ₜ a) {c d : k} (hc : τ z a = c • 1)
    (hd : dualRep (τ z) a = d • 1) :
    Γ.linkLocalRep τ i z a = ((if Γ.target i = z then c else counit a) *
      (if Γ.source i = z then d else counit a)) • 1 := by
  unfold LinkGraph.linkLocalRep
  exact Bialgebra.tensorRep_eq_smul_one _ _ ha (condRep_eq_smul_one _ _ hc)
    (condRep_eq_smul_one _ _ hd)

/-- **The link representation on group-like elements that act by scalars.**  Let `ξ_z ∈ G_z` be
group-like elements that act by the scalar `c z` in `τ_z` and by `d z` in the contragredient of
`τ_z`. Then `⊗_z ξ_z` acts in the link representation of `i` by the product of `c y` for the
target `y` of `i`, of `d x` for the source `x` of `i`, and of the counits of the `ξ_z` at the
other vertices (each vertex contributes one factor for each of the two tensor factors of the
carrier). -/
theorem linkRep_tprod_eq_smul_one (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L) (ξ : ∀ z, G z)
    (hξ : ∀ z, comul (R := k) (ξ z) = ξ z ⊗ₜ ξ z) (c d : V → k)
    (hc : ∀ z, τ z (ξ z) = c z • 1) (hd : ∀ z, dualRep (τ z) (ξ z) = d z • 1) :
    Γ.linkRep τ i (PiTensorProduct.tprod k ξ) =
      (∏ z, (if Γ.target i = z then c z else counit (ξ z)) *
        (if Γ.source i = z then d z else counit (ξ z))) • 1 := by
  rw [LinkGraph.linkRep, gaugeRep_tprod,
    funext fun z => linkLocalRep_eq_smul_one Γ τ i z (hξ z) (hc z) (hd z),
    PiTensorProduct.map_smul_one]

end General

section Triangle

open TriangleGauge

/-- On the triangle whose vertices carry the group algebra of `μ₄` with its tautological
character, the element `g₀ ⊗ g₁ ⊗ g₂` acts in the link representation of the link from `0` to
`1` by `g₁ g₀⁻¹`: by the character at the target, by its inverse (the contragredient) at the
source and trivially at the third vertex. -/
theorem linkRep_triangle (g : Fin 3 → rootsOfUnity 4 ℂ) :
    triangle.linkRep (fun _ => chi) (0, true)
        (PiTensorProduct.tprod ℂ fun z => MonoidAlgebra.of ℂ (rootsOfUnity 4 ℂ) (g z)) =
      (((g 1 : ℂˣ) : ℂ) * ((g 0 : ℂˣ) : ℂ)⁻¹) • 1 := by
  rw [linkRep_tprod_eq_smul_one triangle _ _ _ (fun z => MonoidAlgebra.comul_of (g z))
    (fun z => ((g z : ℂˣ) : ℂ)) (fun z => (((g z)⁻¹ : ℂˣ) : ℂ))
    (fun z => MonoidAlgebra.unitsCharRep_of _ (g z))
    (fun z => MonoidAlgebra.dualRep_unitsCharRep_of _ (g z))]
  simp [Fin.prod_univ_three, triangle, LinkGraph.source, mul_comm]

/-- At the target `1` of the link, the root of unity `i` acts by `i`. -/
theorem linkRep_triangle_target :
    triangle.linkRep (fun _ => chi) (0, true) (zetaAt 1) = Complex.I • 1 := by
  rw [zetaAt, linkRep_triangle]
  simp [zetaFamily]

/-- At the source `0` of the link, the root of unity `i` acts by `i⁻¹ = -i`: the source carries
the contragredient representation. -/
theorem linkRep_triangle_source :
    triangle.linkRep (fun _ => chi) (0, true) (zetaAt 0) = (-Complex.I) • 1 := by
  rw [zetaAt, linkRep_triangle]
  simp [zetaFamily]

/-- At the third vertex `2`, the root of unity `i` acts trivially. -/
theorem linkRep_triangle_other :
    triangle.linkRep (fun _ => chi) (0, true) (zetaAt 2) = 1 := by
  rw [zetaAt, linkRep_triangle]
  simp [zetaFamily]

/-- The carrier of the link representation of the triangle is not zero. -/
theorem nontrivial_triangle_carrier :
    Nontrivial (⨂[ℂ] z, ((⨂[ℂ] _ : PLift (triangle.target (0, true) = z), ℂ) ⊗[ℂ]
      (⨂[ℂ] _ : PLift (triangle.source (0, true) = z), Module.Dual ℂ ℂ))) := by
  have h : Nontrivial (Module.Dual ℂ ℂ) :=
    ⟨⟨LinearMap.id, 0, fun h => one_ne_zero (congrArg (fun f : Module.Dual ℂ ℂ => f 1) h)⟩⟩
  have h' : Nontrivial (ℂ ⊗[ℂ] Module.Dual ℂ ℂ) :=
    (TensorProduct.lid ℂ (Module.Dual ℂ ℂ)).toEquiv.nontrivial
  exact (triangle.linkCarrierEquiv ℂ (0, true) (by decide)).toEquiv.nontrivial

/-- The source of the link does not carry the representation itself: there the root of unity
`i` does not act by `i`. -/
theorem linkRep_triangle_source_ne :
    triangle.linkRep (fun _ => chi) (0, true) (zetaAt 0) ≠ Complex.I • 1 := by
  rw [linkRep_triangle_source]
  intro h
  have := nontrivial_triangle_carrier
  obtain ⟨v, hv⟩ := exists_ne (0 : ⨂[ℂ] z, ((⨂[ℂ] _ : PLift (triangle.target (0, true) = z), ℂ)
    ⊗[ℂ] (⨂[ℂ] _ : PLift (triangle.source (0, true) = z), Module.Dual ℂ ℂ)))
  have h1 := congrArg (fun f : Module.End ℂ _ => f v) h
  simp only [LinearMap.smul_apply, Module.End.one_apply] at h1
  have h2 : (2 * Complex.I) • v = 0 := by
    rw [two_mul, add_smul]
    nth_rewrite 1 [← h1]
    rw [← add_smul, neg_add_cancel, zero_smul]
  exact hv ((smul_eq_zero.1 h2).resolve_left (by simp))

end Triangle

section Carrier

variable {k : Type*} [CommRing k] {V L : Type*} [DecidableEq V] [Fintype V] (Γ : LinkGraph V L)
  {G : V → Type*} [∀ x, Ring (G x)] [∀ x, HopfAlgebra k (G x)] {M : Type*} [AddCommGroup M]
  [Module k M]

/-- **The link representation on `M ⊗ M*`.**  For a link from `x` to `y ≠ x`, a pure tensor
`⊗_z ξ_z` acts on `m ⊗ φ` by `(∏_{z ≠ x, y} ε(ξ_z)) · τ_y(ξ_y) m ⊗ (φ ∘ τ_x(S ξ_x))`. -/
theorem linkRep_carrier (τ : ∀ z, G z →ₐ[k] Module.End k M) (i : L)
    (h : Γ.source i ≠ Γ.target i) (ξ : ∀ z, G z) (m : M) (φ : Module.Dual k M) :
    Γ.linkCarrierEquiv M i h (Γ.linkRep τ i (PiTensorProduct.tprod k ξ)
        ((Γ.linkCarrierEquiv M i h).symm (m ⊗ₜ φ))) =
      (∏ z ∈ (Finset.univ.erase (Γ.target i)).erase (Γ.source i), counit (R := k) (ξ z)) •
        ((τ (Γ.target i) (ξ (Γ.target i)) m) ⊗ₜ
          φ.comp (τ (Γ.source i) (antipode k (ξ (Γ.source i))))) :=
  LinearMap.congr_fun (Γ.linkCarrierEquiv_conj_linkRep_tprod τ i h ξ) (m ⊗ₜ φ)

open TriangleGauge in
/-- A vertex algebra with `S ≠ S⁻¹`: on the triangle of copies of Sweedler's algebra, in its
representation on `ℚ²`, the element `gx` at the source acts by the transpose of
`S(gx) = -x`. (The inverse antipode gives the transpose of `x`, as does `gx` itself.) -/
theorem linkRep_triangle_sweedler_source (m : Fin 2 → ℚ) :
    triangle.linkCarrierEquiv (Fin 2 → ℚ) (0, true) (by decide)
        (triangle.linkRep (fun _ => Hopf.Sweedler.rep) (0, true)
          (PiTensorProduct.tprod ℚ (Pi.mulSingle 0 Hopf.Sweedler.gx))
          ((triangle.linkCarrierEquiv (Fin 2 → ℚ) (0, true) (by decide)).symm
            (m ⊗ₜ (LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ))))) =
      m ⊗ₜ (-LinearMap.proj 1 : Module.Dual ℚ (Fin 2 → ℚ)) := by
  rw [linkRep_carrier]
  have hs : triangle.source (0, true) = 0 := by decide
  have ht : triangle.target (0, true) = 1 := by decide
  have hφ : (LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ)).comp
      (Hopf.Sweedler.rep (antipode ℚ (Hopf.Sweedler.gx : Hopf.Sweedler ℚ))) =
      -LinearMap.proj 1 := by
    refine LinearMap.ext fun v => ?_
    simp [Hopf.Sweedler.rep_apply, Hopf.Sweedler.repMatrix_x, Matrix.mulVec, dotProduct]
  rw [hs, ht, Finset.prod_eq_one, one_smul, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_of_ne (by decide), map_one, hφ, Module.End.one_apply]
  intro z hz
  simp only [Finset.mem_erase] at hz
  rw [Pi.mulSingle_eq_of_ne hz.1, Bialgebra.counit_one]

end Carrier

end LinkRepSanity

/-!
# Tests for the lattice algebra

* `latticeGauge_mul_latticeLink`, `latticeLink_mul_latticeLink`: the covariance and braid
  relations hold of the two generators.
* `exists_latticeAlgebra_lift`: the universal property, an algebra map out of `B` is what a map of
  the gauge algebra and a family of link matrices satisfying the source's relations give, and it is
  unique.
* `exists_noncommuting`: over the toric code's gauge algebra two links at a vertex anticommute,
  their braid relation is not that of the opposite order, the gauge algebra does not commute with
  the links, and it embeds in `B`.
* `exists_character_values`: on the loop over `ℤ/2` the two connections give the values `1` and
  `-1` of the nontrivial link generator.
* `exists_segment_connection`: on one edge the unitary `!![0, 1; I, 0]` and its inverse are a
  connection; the first index is at the source and only the map at the source is conjugated.
* `exists_segment_shift`: on one edge, with the R-matrix of `ℤ/3`, the links act by the shifts of
  `ℂ³`, so that the lattice algebra is not zero.
* `exists_algEquiv_hopfLatticeAlgebra`: for a simple graph, the gauge algebra `⨂_x G_x`, its
  R-matrix, the link representations and the Clebsch–Gordan maps of the vertices, `B` is
  `Hopf.LatticeAlgebra`.
* `commute_latticeLink_of_apart`: for these data two links without a common end commute, because
  the R-matrix is the identity in their representations.
-/

namespace LatticeAlgebraSanity

open TensorProduct Coalgebra Bialgebra

section General

variable {V L : Type*} (Γ : CiliatedGraph V L) (k : Type*) [CommRing k] [StarRing k] {G : Type*}
  [Ring G] [HopfAlgebra k G] {ι : Type*} (n : ι → Type*) [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] (R : G ⊗[k] G) (τ : L → ∀ I, G →ₐ[k] Matrix (n I × n I) (n I × n I) k)
  (N : ι → ι → ι →₀ ℕ) (C : V → ∀ I J K, Fin (N I J K) → Matrix (n K) (n I × n J) k)

/-- Covariance: the link generators form a tuple covariant for the link representation. -/
theorem latticeGauge_mul_latticeLink (i : L) (I : ι) :
    IsCovariant (Γ.latticeGauge k n R τ N C) (τ i I)
      fun α : n I × n I => Γ.latticeLink k n R τ N C I i α.1 α.2 := by
  intro ξ α
  have h := RingQuot.mkAlgHom_rel k (s := Γ.latticeRel k n R τ N C)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, I, ξ, α, rfl, rfl⟩)))))
  simp only [map_mul, map_sum] at h
  exact h

/-- The braid relation of two links whose only common end is the vertex to which both point, `i`
before `j`, or that have no common end. -/
theorem latticeLink_mul_latticeLink {i j : L}
    (h : (Γ.linkLE i j ∧ Γ.target i ≠ Γ.toLinkGraph.source j ∧
        Γ.toLinkGraph.source i ≠ Γ.target j ∧
        Γ.toLinkGraph.source i ≠ Γ.toLinkGraph.source j) ∨
      Γ.target i ≠ Γ.target j ∧ Γ.target i ≠ Γ.toLinkGraph.source j ∧
        Γ.toLinkGraph.source i ≠ Γ.target j ∧
        Γ.toLinkGraph.source i ≠ Γ.toLinkGraph.source j) (I J : ι) (α : n I × n I)
    (β : n J × n J) :
    Γ.latticeLink k n R τ N C I i α.1 α.2 * Γ.latticeLink k n R τ N C J j β.1 β.2 =
      ∑ γ : n J × n J, ∑ δ : n I × n I,
        LinearMap.mul' k k (TensorProduct.map (Matrix.entryLinearMap k k δ α ∘ₗ (τ i I).toLinearMap)
          (Matrix.entryLinearMap k k γ β ∘ₗ (τ j J).toLinearMap) R) •
        (Γ.latticeLink k n R τ N C J j γ.1 γ.2 * Γ.latticeLink k n R τ N C I i δ.1 δ.2) := by
  have h' := RingQuot.mkAlgHom_rel k (s := Γ.latticeRel k n R τ N C)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, j, I, J, α, β, h, rfl, rfl⟩)))))))
  simpa [CiliatedGraph.latticeLink, Algebra.smul_def, Algebra.commutes] using h'

/-- The universal property: the gauge algebra and the link matrices generate `B`, and any algebra
with a map of `G` and link matrices satisfying relations (2), (3), (4) receives one algebra map
from `B` carrying the generators to these. -/
theorem exists_latticeAlgebra_lift {B : Type*} [Ring B] [Algebra k B] (φ : G →ₐ[k] B)
    (u : ∀ I, L → Matrix (n I) (n I) B)
    (hcov : ∀ i I, IsCovariant φ (τ i I) fun α : n I × n I => u I i α.1 α.2)
    (hfun : ∀ i I J (p q : n I × n J), u I i p.1 q.1 * u J i p.2 q.2 =
      (∑ K ∈ (N I J).support, ∑ a,
        ((C (Γ.toLinkGraph.source i) I J K a).map star).transpose.map (algebraMap k B) *
          u K i * (C (Γ.target i) I J K a).map (algebraMap k B)) p q)
    (hinv : ∀ i I, u I i * u I (Γ.reverse i) = 1 ∧ u I (Γ.reverse i) * u I i = 1)
    (hbraid : ∀ i j I J (α : n I × n I) (β : n J × n J), ComplementaryLemmas.BraidPair Γ i j →
      u I i α.1 α.2 * u J j β.1 β.2 = ∑ γ : n J × n J, ∑ δ : n I × n I,
        LinearMap.mul' k k (TensorProduct.map (Matrix.entryLinearMap k k δ α ∘ₗ (τ i I).toLinearMap)
          (Matrix.entryLinearMap k k γ β ∘ₗ (τ j J).toLinearMap) R) •
        (u J j γ.1 γ.2 * u I i δ.1 δ.2)) :
    ∃! F : Γ.LatticeAlgebra k n R τ N C →ₐ[k] B,
      F.comp (Γ.latticeGauge k n R τ N C) = φ ∧
        ∀ I i, (Γ.latticeLink k n R τ N C I i).map F = u I i := by
  let f : FreeAlgebra k ((L × Σ I, n I × n I) ⊕ G) →ₐ[k] B :=
    FreeAlgebra.lift k (Sum.elim (fun x => u x.2.1 x.1 x.2.2.1 x.2.2.2) φ)
  have hf : ∀ ⦃x y⦄, Γ.latticeRel k n R τ N C x y → f x = f y := by
    rintro x y (⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨r, a, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
      ⟨i, I, ξ, α, rfl, rfl⟩ | ⟨i, I, J, p, q, rfl, rfl⟩ | ⟨i, I, a, c, hx | hx, rfl⟩ |
      ⟨i, j, I, J, α, β, h, rfl, rfl⟩)
    · simp [f]
    · simp [f]
    · simp [f, Algebra.smul_def]
    · simp [f]
    · simpa [f] using hcov i I ξ α
    · have h := hfun i I J p q
      simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, map_mul, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, map_sum, AlgHom.commutes, f,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl] at h ⊢
      exact h
    · subst hx
      have h := congrFun (congrFun (hinv i I).1 a) c
      rw [Matrix.mul_apply] at h
      simp only [map_sum, map_mul, Matrix.one_apply, apply_ite f, map_one, map_zero] at h ⊢
      simp only [f, Matrix.of_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      exact h
    · subst hx
      have h := congrFun (congrFun (hinv i I).2 a) c
      rw [Matrix.mul_apply] at h
      simp only [map_sum, map_mul, Matrix.one_apply, apply_ite f, map_one, map_zero] at h ⊢
      simp only [f, Matrix.of_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
      exact h
    · simpa [f, Algebra.smul_def, Algebra.commutes] using hbraid i j I J α β h
  refine ⟨RingQuot.liftAlgHom k ⟨f, hf⟩, ⟨AlgHom.ext fun ξ => ?_, fun I i => ?_⟩, ?_⟩
  · simp [CiliatedGraph.latticeGauge, f]
  · ext a b
    simp [CiliatedGraph.latticeLink, f]
  · rintro F ⟨hF, hF'⟩
    refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    rcases x with ⟨i, I, a, b⟩ | ξ
    · simpa [CiliatedGraph.latticeLink, f] using congrFun (congrFun (hF' I i) a) b
    · simpa [CiliatedGraph.latticeGauge, f] using DFunLike.congr_fun hF ξ

end General

section Values

open ToricStarLattice in
/-- A lattice algebra that is neither zero nor commutative: at the vertex with the links `i < j`
the generators anticommute, so that the braid relation read for `j ≤ i` fails, the gauge algebra
does not commute with the links, and it embeds. -/
theorem exists_noncommuting :
    ∃ (Γ : CiliatedGraph (Fin 3) (Fin 4)) (R : (AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)) ⊗[ℂ] (AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)))
      (τ : Fin 4 → ∀ _ : ZMod 2, (AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)) →ₐ[ℂ] Matrix (Unit × Unit) (Unit × Unit) ℂ)
      (N : ZMod 2 → ZMod 2 → ZMod 2 →₀ ℕ)
      (C : Fin 3 → ∀ I J K, Fin (N I J K) → Matrix Unit (Unit × Unit) ℂ) (i j : Fin 4) (ξ : (AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2))),
      (Γ.target i = Γ.target j ∧ ComplementaryLemmas.BraidPair Γ i j) ∧
      (Γ.latticeLink ℂ (fun _ => Unit) R τ N C 1 j () () *
          Γ.latticeLink ℂ (fun _ => Unit) R τ N C 1 i () () ≠
        ∑ γ : Unit × Unit, ∑ δ : Unit × Unit,
          LinearMap.mul' ℂ ℂ (TensorProduct.map
            (Matrix.entryLinearMap ℂ ℂ δ ((), ()) ∘ₗ (τ j 1).toLinearMap)
            (Matrix.entryLinearMap ℂ ℂ γ ((), ()) ∘ₗ (τ i 1).toLinearMap) R) •
          (Γ.latticeLink ℂ (fun _ => Unit) R τ N C 1 i γ.1 γ.2 *
            Γ.latticeLink ℂ (fun _ => Unit) R τ N C 1 j δ.1 δ.2)) ∧
      Γ.latticeLink ℂ (fun _ => Unit) R τ N C 1 i () () *
          Γ.latticeLink ℂ (fun _ => Unit) R τ N C 1 j () () ≠
        Γ.latticeLink ℂ (fun _ => Unit) R τ N C 1 j () () *
          Γ.latticeLink ℂ (fun _ => Unit) R τ N C 1 i () () ∧
      Γ.latticeGauge ℂ (fun _ => Unit) R τ N C ξ *
          Γ.latticeLink ℂ (fun _ => Unit) R τ N C 1 i () () ≠
        Γ.latticeLink ℂ (fun _ => Unit) R τ N C 1 i () () *
          Γ.latticeGauge ℂ (fun _ => Unit) R τ N C ξ ∧
      Function.Injective (Γ.latticeGauge ℂ (fun _ => Unit) R τ N C) := by
  have hne : opB * opA ≠ -(opB * opA) := by
    intro h
    have h1 := congrFun (congrFun h (1, 1)) (0, 0)
    simp +decide [opA, opB, Matrix.mul_apply, ZModTwoLoopGauge.sgn] at h1
    norm_num at h1
  have hBA : rep (U 1 1) * rep (U 1 0) = opB * opA := by simp +decide [rep_U, op]
  have hAB : rep (U 1 0) * rep (U 1 1) = -(opB * opA) := by
    simp +decide [rep_U, op, opA_mul_opB]
  refine ⟨graph, ToricStarLattice.R, rep₁, fusion, cg, 0, 1, AddMonoidAlgebra.single (1, 0) 1,
    ⟨by decide, .inl ⟨linkLE_zero_one, by unfold LinkGraph.source; decide⟩⟩, fun h => ?_,
    fun h => ?_, fun h => ?_, gauge_injective⟩
  · rw [show (Finset.univ : Finset (Unit × Unit)) = {((), ())} from rfl, Finset.sum_singleton,
      Finset.sum_singleton, coeff_R] at h
    have h' := congrArg rep h
    rw [map_smul, map_mul, map_mul, hBA, hAB] at h'
    simp +decide [ZModTwoLoopGauge.sgn] at h'
    exact hne h'
  · have h' := congrArg rep h
    rw [map_mul, map_mul, hBA, hAB] at h'
    exact hne h'.symm
  · have h' := congrArg rep h
    rw [map_mul, map_mul, rep_gauge, rep_U] at h'
    have h1 := congrFun (congrFun h' (1, 0)) (0, 0)
    simp +decide [op, opA, diag_single, Matrix.mul_diagonal, Matrix.diagonal_mul, ZModTwoLoopGauge.sgn] at h1
    norm_num at h1

open ZModTwoLoopGauge in
/-- On one loop over `ℤ/2` the lattice algebra has the two connections as characters, with the
values `1` and `-1` on the nontrivial link generator, and `U¹ U¹ = 1`. -/
theorem exists_character_values :
    loopGraph.latticeLink ℂ nz Rz τz Nz Cz 1 true () () *
        loopGraph.latticeLink ℂ nz Rz τz Nz Cz 1 true () () = 1 ∧
      ∃ e e' : Bz →ₐ[ℂ] ℂ, e (loopGraph.latticeLink ℂ nz Rz τz Nz Cz 1 true () ()) = 1 ∧
        e' (loopGraph.latticeLink ℂ nz Rz τz Nz Cz 1 true () ()) = -1 :=
  ⟨Ub_one_mul_self true, ev₀, ev₁, ev₀_Ub 1 true, ev₁_Ub_one true⟩

end Values

section Segment

open ComplementaryLemmas.LatticeGauge

/-- One edge: the link `true` points from the vertex `0` to the vertex `1`. -/
noncomputable abbrev segment : CiliatedGraph (Fin 2) Bool := edgeGraph

/-- The multiplicity of the only label in its square. -/
noncomputable def segmentMult (_ _ : Unit) : Unit →₀ ℕ := Finsupp.single () 2

/-- The two multiplicity indices. -/
noncomputable def segmentIndex (I J K : Unit) : Fin (segmentMult I J K) ≃ Fin 2 :=
  finCongr (by cases K; simp [segmentMult])

/-- The decompositions `V ⊗ V ≅ V ⊕ V` at the two ends of the edge: the standard one at the
source, that composed with `u ⊗ 1` at the target, for `u = !![0, 1; I, 0]`. -/
noncomputable def segmentCG (x : Fin 2) (I J K : Unit) (a : Fin (segmentMult I J K)) :
    Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun γ pq =>
    (if x = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else !![0, 1; Complex.I, 0])
      (segmentIndex I J K a) pq.1 *
        if γ = pq.2 then 1 else 0

theorem segmentCG_symm (x : Fin 2) (I J K : Unit) (a : Fin 2) :
    segmentCG x I J K ((segmentIndex I J K).symm a) = Matrix.of fun γ pq =>
      (if x = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else !![0, 1; Complex.I, 0]) a pq.1 *
        if γ = pq.2 then 1 else 0 := by
  simp only [segmentCG, Equiv.apply_symm_apply]

/-- A connection on the edge: the link `true` goes to the unitary `u = !![0, 1; I, 0]`, its
reverse to `u⁻¹ = !![0, -I; 1, 0]`, and functoriality holds for the maps above because the first
index is at the source, whose Clebsch–Gordan map is the conjugated one. -/
theorem exists_segment_connection :
    ∃ F : segment.LatticeAlgebra ℂ (fun _ : Unit => Fin 2) (1 : ℂ ⊗[ℂ] ℂ)
        (fun _ _ => Algebra.ofId ℂ _) segmentMult segmentCG →ₐ[ℂ] ℂ,
      (segment.latticeLink ℂ (fun _ : Unit => Fin 2) (1 : ℂ ⊗[ℂ] ℂ) (fun _ _ => Algebra.ofId ℂ _)
        segmentMult segmentCG () true).map F = !![0, 1; Complex.I, 0] ∧
      (segment.latticeLink ℂ (fun _ : Unit => Fin 2) (1 : ℂ ⊗[ℂ] ℂ) (fun _ _ => Algebra.ofId ℂ _)
        segmentMult segmentCG () false).map F = !![0, -Complex.I; 1, 0] := by
  refine (exists_latticeAlgebra_lift segment ℂ (fun _ : Unit => Fin 2)
    (1 : ℂ ⊗[ℂ] ℂ) (fun _ _ => Algebra.ofId ℂ _) segmentMult segmentCG (AlgHom.id ℂ ℂ)
    (fun _ i => if i then !![0, 1; Complex.I, 0] else !![0, -Complex.I; 1, 0])
    ?_ ?_ ?_ ?_).exists.imp fun F hF => ⟨hF.2 () true, hF.2 () false⟩
  · intro i I ξ α
    simp [repCoeffComul, Algebra.ofId_apply,
      CommSemiring.comul_apply, Matrix.one_apply, mul_comm]
  · intro i I J p q
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    rw [show (segmentMult I J).support = {()} from Finsupp.support_single _ two_ne_zero,
      Finset.sum_singleton, ← (segmentIndex I J ()).symm.sum_comp]
    simp only [segmentCG_symm]
    cases i <;> fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
      simp [segment, edgeGraph, LinkGraph.source, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.sum_apply]
  · intro i I
    cases i <;> refine ⟨?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [segment, edgeGraph, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i j I J α β _
    simp [Algebra.ofId_apply, Matrix.one_apply,
      Algebra.TensorProduct.one_def, ite_mul, mul_comm]

open Hopf HandleCalculus in
/-- On one edge with gauge transformations in `ℤ/3` at its target and the R-matrix of `ℤ/3`, the
generator with the label `1` of the link acts on `ℂ³` by the shift. -/
theorem exists_segment_shift :
    ∃ F : edgeGraph.LatticeAlgebra ℂ (fun _ : ZMod 3 => Unit) (cyclicRMatrix ZMod.stdAddChar)
        (segmentRep ZMod.stdAddChar) (fun I J => Finsupp.single (I + J) 1)
        (fun _ _ _ _ _ => Matrix.of fun _ _ => 1) →ₐ[ℂ] Matrix (ZMod 3) (ZMod 3) ℂ,
      F (edgeGraph.latticeLink ℂ (fun _ : ZMod 3 => Unit) (cyclicRMatrix ZMod.stdAddChar)
        (segmentRep ZMod.stdAddChar) (fun I J => Finsupp.single (I + J) 1)
        (fun _ _ _ _ _ => Matrix.of fun _ _ => 1) 1 true () ()) = translMatrix 1 fun _ => 1 := by
  let φ : MonoidAlgebra ℂ (Multiplicative (ZMod 3)) →ₐ[ℂ] Matrix (ZMod 3) (ZMod 3) ℂ :=
    (Matrix.diagonalAlgHom ℂ).comp (AlgHom.pi fun l => cyclicChar ZMod.stdAddChar l)
  let u : ∀ _ : ZMod 3, Bool → Matrix Unit Unit (Matrix (ZMod 3) (ZMod 3) ℂ) := fun p i =>
    Matrix.of fun _ _ => translMatrix (if i then p else -p) fun _ => 1
  have hu : ∀ v w : ZMod 3, translMatrix v (fun _ => (1 : ℂ)) * translMatrix w (fun _ => 1) =
      translMatrix (v + w) fun _ => 1 := fun v w => by
    rw [translMatrix_mul, one_mul, add_comm]
  refine (exists_latticeAlgebra_lift edgeGraph ℂ (fun _ : ZMod 3 => Unit) _ _ _ _ φ u
    ?_ ?_ ?_ ?_).exists.imp fun F hF => congrFun (congrFun (hF.2 1 true) ()) ()
  · intro i p
    refine (CovariantTupleSanity.isCovariant_monoidAlgebra_iff _ _ _).2 fun g α => ?_
    have hφ : φ (MonoidAlgebra.of ℂ _ g) =
        translMatrix 0 fun l => ZMod.stdAddChar (l * g.toAdd) := by
      rw [translMatrix_zero]
      exact congrArg Matrix.diagonal (funext fun l => cyclicChar_cyclicElt _ l g.toAdd)
    have hτ : segmentRep ZMod.stdAddChar i p (MonoidAlgebra.of ℂ _ g) α α =
        ZMod.stdAddChar ((if i then p else -p) * g.toAdd) := by
      rw [segmentRep, AlgHom.comp_apply, Algebra.ofId_apply, Matrix.algebraMap_matrix_apply,
        if_pos rfl]
      exact cyclicChar_cyclicElt _ _ g.toAdd
    rw [Fintype.sum_subsingleton _ α, hφ, hτ]
    simp only [u, Matrix.of_apply, translMatrix_mul, smul_translMatrix, zero_add, add_zero, one_mul,
      mul_one, add_mul, AddChar.map_add_eq_mul, smul_eq_mul]
    exact congrArg _ (funext fun l => mul_comm _ _)
  · intro i p q a b
    have hneg : -p + -q = -(p + q) := (neg_add p q).symm
    simp only [Finset.sum_const, Finset.card_fin]
    simp only [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
      one_smul]
    cases i <;> simp [u, hu, hneg, Matrix.mul_apply]
  · intro i p
    have h : ∀ v w : ZMod 3, v + w = 0 →
        translMatrix v (fun _ => (1 : ℂ)) * translMatrix w (fun _ => 1) = 1 := fun v w h => by
      rw [hu, h, translMatrix_zero_one]
    refine ⟨Matrix.ext fun a b => ?_, Matrix.ext fun a b => ?_⟩ <;>
      rw [Matrix.mul_apply, Fintype.sum_subsingleton _ (), Subsingleton.elim a b,
        Matrix.one_apply_eq] <;> cases i
    · exact h _ _ (neg_add_cancel p)
    · exact h _ _ (add_neg_cancel p)
    · exact h _ _ (add_neg_cancel p)
    · exact h _ _ (neg_add_cancel p)
  · rintro i j p q α β (⟨-, h₁, h₂, h₃⟩ | ⟨h₀, h₁, h₂, h₃⟩) <;> exfalso <;> revert h₁ h₂ h₃ <;>
      unfold LinkGraph.source <;> cases i <;> cases j <;> decide

end Segment

section VertexProduct

open Hopf Hopf.LatticeAlgebra

variable {S L ι : Type*} [Fintype S] [DecidableEq S] {G : S → Type*} [∀ x, Ring (G x)]
  [∀ x, HopfAlgebra ℂ (G x)] {n : ι → Type*} [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)]
  (Γ : CiliatedGraph S L) (Γ' : Combinatorics.CiliatedLinkGraph S L) (D : GaugeData G n)
  {H : Type*} [Ring H] [HopfAlgebra ℂ H] (e : H ≃ₐ[ℂ] ⨂[ℂ] x, G x)

/-- The coefficients of covariance are those of the product of the vertex algebras. -/
theorem map_repCoeffComul_edgeRep
    (he : ∀ ξ, Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (comul (R := ℂ) ξ) =
      gaugeComul G (e ξ)) (i : L) (I : ι) (β α : n I × n I) (ξ : H) :
    e (repCoeffComul ((D.edgeRep Γ' i I).comp e.toAlgHom) β α ξ) =
      coeffComul Γ' D i I β α (e ξ) := by
  simp only [repCoeffComul, coeffComul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← he]
  induction comul (R := ℂ) ξ using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The coefficients of the braid relations are those of the product of the vertex algebras. -/
theorem mul'_map_univR (i j : L) (I J : ι) (δ α : n I × n I) (γ β : n J × n J) :
    LinearMap.mul' ℂ ℂ (TensorProduct.map
      (Matrix.entryLinearMap ℂ ℂ δ α ∘ₗ ((D.edgeRep Γ' i I).comp e.toAlgHom).toLinearMap)
      (Matrix.entryLinearMap ℂ ℂ γ β ∘ₗ ((D.edgeRep Γ' j J).comp e.toAlgHom).toLinearMap)
      (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom D.univR)) =
    braidCoeff Γ' D i j I J δ α γ β := by
  rw [braidCoeff]
  induction D.univR using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [tensorMatrix]
  | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]

omit [Fintype S] [DecidableEq S] in
/-- The matrices of functoriality of a link, written by source and target or by the map of the
link. -/
theorem sum_cg_apply {B : Type*} [Ring B] [Algebra ℂ B] (u : ∀ K, Matrix (n K) (n K) B) (i : L)
    (I J : ι) (p q : n I × n J) :
    (∑ K ∈ (D.mult I J).support, ∑ a,
      ((D.cg (Γ'.target (Γ'.reverse i)) I J K a).map star).transpose.map (algebraMap ℂ B) * u K *
        (D.cg (Γ'.target i) I J K a).map (algebraMap ℂ B)) p q =
    ∑ K ∈ (D.mult I J).support, ∑ a, ∑ γ : n K × n K,
      D.edgeCg Γ' i I J K a γ ((p.1, q.1), (p.2, q.2)) • u K γ.1 γ.2 := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [GaugeData.edgeCg, Matrix.of_apply, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Algebra.smul_def, map_mul]
  rw [mul_assoc, ← Algebra.commutes (D.cg (Γ'.target i) I J K a d q) (u K c d), ← mul_assoc,
    ← map_mul, ← map_mul, mul_comm (star _)]

omit [Fintype S] [DecidableEq S] in
theorem source_eq (hr : ∀ i, Γ.reverse i = Γ'.reverse i) (ht : ∀ i, Γ.target i = Γ'.target i)
    (i : L) : Γ.toLinkGraph.source i = Γ'.target (Γ'.reverse i) := by
  rw [LinkGraph.source, ht, hr]

/-- The data of a product of vertex algebras as data of the lattice algebra of `Γ`: the R-matrix. -/
noncomputable abbrev productR : H ⊗[ℂ] H :=
  Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom D.univR

/-- The data of a product of vertex algebras as data of the lattice algebra of `Γ`: the link
representations. -/
noncomputable abbrev productRep (i : L) (I : ι) : H →ₐ[ℂ] Matrix (n I × n I) (n I × n I) ℂ :=
  (D.edgeRep Γ' i I).comp e.toAlgHom

variable (hΓ : (∀ i, Γ'.target (Γ'.reverse i) ≠ Γ'.target i) ∧
    Function.Injective fun i => (Γ'.target (Γ'.reverse i), Γ'.target i))
  (he : ∀ ξ, Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (comul (R := ℂ) ξ) =
    gaugeComul G (e ξ))
  (hr : ∀ i, Γ.reverse i = Γ'.reverse i) (ht : ∀ i, Γ.target i = Γ'.target i)
  (hle : ∀ i j, Γ.linkLE i j ↔
    ∃ h : Γ'.target i = Γ'.target j, (Γ'.order (Γ'.target j)).le ⟨i, h⟩ ⟨j, rfl⟩)

include he hr ht hle

/-- The relations of `B` hold in `Hopf.LatticeAlgebra`. -/
theorem exists_algHom_to_hopf :
    ∃ F : Γ.LatticeAlgebra ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg →ₐ[ℂ]
        Hopf.LatticeAlgebra Γ' hΓ D,
      F.comp (Γ.latticeGauge ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg) =
          (gauge Γ' hΓ D).comp e.toAlgHom ∧
        ∀ I i, (Γ.latticeLink ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg I i).map F =
          Matrix.of fun a b => link Γ' hΓ D i I (a, b) := by
  have hs := source_eq Γ Γ' hr ht
  refine (exists_latticeAlgebra_lift Γ ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg
    ((gauge Γ' hΓ D).comp e.toAlgHom) (fun I i => Matrix.of fun a b => link Γ' hΓ D i I (a, b))
    ?_ ?_ ?_ ?_).exists
  · intro i I ξ α
    simp only [AlgHom.comp_apply, Matrix.of_apply, AlgEquiv.coe_toAlgHom, Prod.mk.eta,
      map_repCoeffComul_edgeRep Γ' D e he]
    exact gauge_mul_link Γ' hΓ D (e ξ) i I α
  · intro i I J p q
    rw [ht, hs, sum_cg_apply Γ' D _ i I J p q]
    exact link_mul_link_self Γ' hΓ D i I J (p.1, q.1) (p.2, q.2)
  · intro i I
    rw [hr]
    refine ⟨?_, ?_⟩ <;> ext a c <;> simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    · exact sum_link_mul_link_reverse Γ' hΓ D i I a c
    · exact sum_link_reverse_mul_link Γ' hΓ D i I a c
  · intro i j I J α β h
    simp only [Matrix.of_apply, mul'_map_univR, Prod.mk.eta]
    simp only [ComplementaryLemmas.BraidPair, hle, hs, ht] at h
    rcases h with ⟨⟨h, hij⟩, -, -, hss⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · refine link_mul_link_of_lt Γ' hΓ D i j h ?_ I J α β
      exact @lt_of_le_of_ne _ (Γ'.order (Γ'.target j)).toPartialOrder _ _ hij fun h' =>
        hss (congrArg (fun k => Γ'.target (Γ'.reverse k)) (congrArg Subtype.val h'))
    · exact link_mul_link_of_apart Γ' hΓ D i j h₁ h₂ h₃ h₄ I J α β

/-- The relations of `Hopf.LatticeAlgebra` hold in `B`. -/
theorem exists_algHom_from_hopf :
    ∃ F : Hopf.LatticeAlgebra Γ' hΓ D →ₐ[ℂ]
        Γ.LatticeAlgebra ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg,
      (∀ ξ, F (gauge Γ' hΓ D ξ) =
        Γ.latticeGauge ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg (e.symm ξ)) ∧
      ∀ i I α, F (link Γ' hΓ D i I α) =
        Γ.latticeLink ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg I i α.1 α.2 := by
  have hs := source_eq Γ Γ' hr ht
  let m := RingQuot.mkAlgHom ℂ (Γ.latticeRel ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg)
  have hrel {x y} (h : Γ.latticeRel ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg x y) :
      m x = m y := RingQuot.mkAlgHom_rel ℂ h
  refine ⟨Hopf.LatticeAlgebra.lift Γ' hΓ D
    ((Γ.latticeGauge ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg).comp e.symm.toAlgHom)
    (fun i I α => Γ.latticeLink ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg I i α.1 α.2)
    ?_ ?_ ?_ ?_ ?_ ?_, fun ξ => lift_gauge ξ, fun i I α => lift_link i I α⟩
  · intro ξ i I α
    refine (latticeGauge_mul_latticeLink Γ ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg i I
      (e.symm ξ) α).trans (Finset.sum_congr rfl fun β _ => ?_)
    have h := map_repCoeffComul_edgeRep Γ' D e he i I β α (e.symm ξ)
    rw [e.apply_symm_apply] at h
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← h, e.symm_apply_apply]
  · intro i I J α β
    have h := hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, I, J, (α.1, β.1), (α.2, β.2), rfl, rfl⟩))))))
    rw [ht, hs, sum_cg_apply Γ' D _ i I J] at h
    simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, map_mul, map_sum, map_smul] at h
    exact h
  · intro i I a c
    have h := hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, I, a, c, Or.inl rfl, rfl⟩)))))))
    simp only [map_mul, map_sum, Matrix.of_apply, Matrix.one_apply, apply_ite m, map_one,
      map_zero, hr] at h
    exact h
  · intro i I a c
    have h := hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, I, a, c, Or.inr rfl, rfl⟩)))))))
    simp only [map_mul, map_sum, Matrix.of_apply, Matrix.one_apply, apply_ite m, map_one,
      map_zero, hr] at h
    exact h
  · intro i j h hij I J α β
    have hb : ComplementaryLemmas.BraidPair Γ i j := by
      refine Or.inl ⟨(hle i j).2 ⟨h, @le_of_lt _ (Γ'.order (Γ'.target j)).toPreorder _ _ hij⟩, ?_⟩
      simp only [hs, ht]
      refine ⟨h ▸ (hΓ.1 j).symm, h ▸ hΓ.1 i, fun hss => ?_⟩
      obtain rfl : i = j := hΓ.2 (Prod.ext hss h)
      exact @lt_irrefl _ (Γ'.order (Γ'.target i)).toPreorder _ hij
    have h' := hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, j, I, J, α, β, hb, rfl, rfl⟩)))))))
    simp only [mul'_map_univR, Matrix.of_apply, Prod.mk.eta, ← Algebra.commutes,
      ← Algebra.smul_def, map_sum, map_smul, map_mul] at h'
    exact h'
  · intro i j h₁ h₂ h₃ h₄ I J α β
    have h' := hrel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, j, I, J, α, β, Or.inr (by simp only [hs, ht]; exact ⟨h₁, h₂, h₃, h₄⟩), rfl, rfl⟩)))))))
    simp only [mul'_map_univR, Matrix.of_apply, Prod.mk.eta, ← Algebra.commutes,
      ← Algebra.smul_def, map_sum, map_smul, map_mul] at h'
    exact h'

/-- For a simple graph and the product of the Hopf algebras of the vertices, with its R-matrix, the
link representations and the Clebsch–Gordan maps of the vertices, the lattice algebra is
`Hopf.LatticeAlgebra`. -/
theorem exists_algEquiv_hopfLatticeAlgebra :
    ∃ Φ : Γ.LatticeAlgebra ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg ≃ₐ[ℂ]
        Hopf.LatticeAlgebra Γ' hΓ D,
      (∀ ξ, Φ (Γ.latticeGauge ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg ξ) =
        gauge Γ' hΓ D (e ξ)) ∧
      ∀ I i a b, Φ (Γ.latticeLink ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg I i a b) =
        link Γ' hΓ D i I (a, b) := by
  obtain ⟨F, hFg, hFl⟩ := exists_algHom_to_hopf Γ Γ' D e hΓ he hr ht hle
  obtain ⟨F', hF'g, hF'l⟩ := exists_algHom_from_hopf Γ Γ' D e hΓ he hr ht hle
  have hg ξ : F (Γ.latticeGauge ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg ξ) =
      gauge Γ' hΓ D (e ξ) := DFunLike.congr_fun hFg ξ
  have hl I i a b : F (Γ.latticeLink ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg I i a b) =
      link Γ' hΓ D i I (a, b) := congrFun (congrFun (hFl I i) a) b
  refine ⟨AlgEquiv.ofAlgHom F F' (algHom_ext Γ' hΓ D (fun ξ => ?_) fun i I α => ?_)
    (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))), hg, hl⟩
  · rw [AlgHom.comp_apply, AlgHom.id_apply, hF'g, hg, e.apply_symm_apply]
  · rw [AlgHom.comp_apply, AlgHom.id_apply, hF'l, hl]
  · rcases x with ⟨i, I, a, b⟩ | ξ
    · exact (congrArg F' (hl I i a b)).trans (hF'l i I (a, b))
    · exact ((congrArg F' (hg ξ)).trans (hF'g (e ξ))).trans (by rw [e.symm_apply_apply]; rfl)

include hΓ in
/-- For the product of the Hopf algebras of the vertices two links that have no end in common
commute: the exchange coefficients of their braid relation are those of the identity. -/
theorem commute_latticeLink_of_apart (i j : L) (htt : Γ'.target i ≠ Γ'.target j)
    (hts : Γ'.target i ≠ Γ'.target (Γ'.reverse j)) (hst : Γ'.target (Γ'.reverse i) ≠ Γ'.target j)
    (hss : Γ'.target (Γ'.reverse i) ≠ Γ'.target (Γ'.reverse j)) (I J : ι) (a b : n I)
    (c d : n J) :
    Commute (Γ.latticeLink ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg I i a b)
      (Γ.latticeLink ℂ n (productR D e) (productRep Γ' D e) D.mult D.cg J j c d) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_algEquiv_hopfLatticeAlgebra Γ Γ' D e hΓ he hr ht hle
  refine Φ.injective ?_
  rw [map_mul, map_mul, hΦ, hΦ]
  exact commute_link_of_apart Γ' D hΓ i j htt hts hst hss I J (a, b) (c, d)

end VertexProduct

end LatticeAlgebraSanity
