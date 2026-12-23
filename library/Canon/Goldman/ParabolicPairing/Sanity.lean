/-
Tests for the pairing on parabolic cohomology.
-/
import Canon.Goldman.ParabolicPairing
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction.Sanity
import Canon.Goldman.RelativeFundamentalCycle
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Goldman.Parabolic.ChainIdentities
import Canon.Lemmas.Goldman.Parabolic.FourHoledSphere
import Canon.Lemmas.Goldman.Parabolic.RelativeFundamentalClass
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ParabolicPairing
import Canon.Lemmas.Surface.StandardGenerators.BoundedSigns
import Canon.Surface.StandardGenerators

/-!
# Tests for the pairing on parabolic cohomology

The chain of the relation has boundary `∑ⱼ [cⱼ]`; on cocycles the pairing is the one computed
handle by handle, so it is alternating and independent of the `ξⱼ`; it is skew and kills coboundaries;
values for the torus and for the sphere with four holes.
-/

namespace Goldman.ParabolicPairingSanity

open QuasiHamiltonian
open scoped Manifold ContDiff commutatorElement Quaternion

noncomputable section

/-- The boundary of a fan is the sum of the letters minus their product plus `1`. -/
theorem d₂₁_fanChain {π : Type} [Group π] (P : π) (L : List π) :
    ∑ i : Fin L.length, (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom
        (Finsupp.single (P * (L.take i).prod, L[i]) 1) =
      (L.map fun l => Finsupp.single l (1 : ℤ)).sum - Finsupp.single (P * L.prod) 1 +
        Finsupp.single P 1 := by
  induction L generalizing P with
  | nil => simp
  | cons l L ih =>
    rw [← Equiv.sum_comp (finCongr (List.length_cons).symm), Fin.sum_univ_succ]
    simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_succ, List.take_zero,
      List.take_succ_cons, List.prod_nil, List.prod_cons, mul_one, ← mul_assoc, Fin.getElem_fin,
      List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.sum_cons]
    simp only [Fin.getElem_fin] at ih
    rw [ih, groupHomology.d₂₁_single]
    simp only [Representation.trivial_apply]
    abel

/-- The boundary of the chain of a relation is the sum of the boundary loops. -/
theorem d₂₁_relatorChain {π : Type} [Group π] {g r : ℕ} (a b : Fin g → π) (c : Fin r → π)
    (h : (List.ofFn fun i => ⁅a i, b i⁆).prod * (List.ofFn c).prod = 1) :
    (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom (relatorChain a b c) =
      ∑ j, Finsupp.single (c j) (1 : ℤ) := by
  have hw : (handleLetters a b ++ List.ofFn c).prod = 1 := by
    rw [List.prod_append, prod_handleLetters, commutatorPrefix_self]
    exact h
  have hf := d₂₁_fanChain 1 (handleLetters a b ++ List.ofFn c)
  simp only [one_mul] at hf
  rw [hw, sub_add_cancel] at hf
  rw [relatorChain, map_sub, map_sum, fanChain, map_sum]
  erw [hf]
  have hh : ((handleLetters a b).map fun l => Finsupp.single l (1 : ℤ)).sum =
      ∑ i, (Finsupp.single (a i) (1 : ℤ) + (Finsupp.single (b i) 1 +
        (Finsupp.single (a i)⁻¹ 1 + Finsupp.single (b i)⁻¹ 1))) := by
    rw [handleLetters, List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn,
      List.sum_ofFn]
    simp
  rw [List.map_append, List.sum_append, hh, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, map_add]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun i _ => ?_, zero_add]
  erw [groupHomology.d₂₁_single, groupHomology.d₂₁_single, groupHomology.d₂₁_single]
  simp only [Representation.trivial_apply, mul_inv_cancel, mul_one]
  rw [show (Finsupp.single (1 : π) (2 : ℤ)) = Finsupp.single 1 1 + Finsupp.single 1 1 by
    rw [← Finsupp.single_add]; norm_num]
  abel

/-- In the source's case, boundary loops of a surface, the condition fixes the relative class:
every such chain gives parabolic cocycles the pairing that the chain of the relation gives. -/
theorem parabolicCupPairing_eq_of_isRelativeFundamentalGroupCycle {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] {o : Manifold.Orientation (𝓡∂ 2) S} {x : S} {g r : ℕ}
    {a b : Fin g → FundamentalGroup.Concat S x} {ℓ : Fin r → FundamentalGroup.Concat S x}
    (h : Surface.IsStandardGeneratorSystem o x a b ℓ)
    {z : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ}
    (hz : IsRelativeFundamentalGroupCycle o x ℓ z)
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hB : ∀ (w : G) X Y, B (LieGroup.adRepresentation I G w X)
      (LieGroup.adRepresentation I G w Y) = B X Y)
    (φ : FundamentalGroup.Concat S x →* G) {u v : FundamentalGroup.Concat S x → GroupLieAlgebra I G}
    (hu : ∀ γ δ, u (γ * δ) = u γ + LieGroup.adRepresentation I G (φ γ) (u δ))
    (hv : ∀ γ δ, v (γ * δ) = v γ + LieGroup.adRepresentation I G (φ γ) (v δ))
    (ξ : Fin r → GroupLieAlgebra I G) :
    parabolicCupPairing I B φ z ℓ ξ u v =
      parabolicCupPairing I B φ (relatorChain a b ℓ) ℓ ξ u v :=
  (h.parabolicCupPairing_eq I hz B hB φ hu hv ξ).trans
    (h.parabolicCupPairing_eq I h.isRelativeFundamentalGroupCycle B hB φ hu hv ξ).symm

/-- On a bounded surface, the sphere with four holes, with holonomy the quaternion `i` around
every hole, two parabolic cocycles pair on a relative fundamental cycle to `-B (j, j) / 2`, and in
the other order to its negative: the boundary terms count with `+`. -/
theorem parabolicCupPairing_fourHoledSphere :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S) (x : S)
      (ℓ : Fin 4 → FundamentalGroup.Concat S x)
      (z : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ)
      (j : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) (φ : FundamentalGroup.Concat S x →* ℍ[ℝ]ˣ)
      (u v : FundamentalGroup.Concat S x → GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ)
      (ξ η : Fin 4 → GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ),
      Surface.IsOfType S 0 4 0 ∧ IsRelativeFundamentalGroupCycle o x ℓ z ∧
      @id ℍ[ℝ] j = ⟨0, 0, 1, 0⟩ ∧
      (∀ x y, u (x * y) = u x + LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ x) (u y)) ∧
      (∀ x y, v (x * y) = v x + LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ x) (v y)) ∧
      (∀ k, u (ℓ k) = ξ k - LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ (ℓ k)) (ξ k)) ∧
      (∀ k, v (ℓ k) = η k - LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ (ℓ k)) (η k)) ∧
      ∀ B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ),
        parabolicCupPairing 𝓘(ℝ, ℍ[ℝ]) B φ z ℓ ξ u v = -(1 / 2) * B j j ∧
        parabolicCupPairing 𝓘(ℝ, ℍ[ℝ]) B φ z ℓ η v u = 1 / 2 * B j j := by
  obtain ⟨S, t, ch, mf, o, x, a, b, c, hS, h⟩ := Surface.exists_isStandardGeneratorSystem_bounded 0 3
  have := hS.t2Space
  have := hS.compactSpace
  have := hS.connectedSpace
  obtain ⟨i, j, φ, u, v, ξ, η, hj, -, hu, hv, hξ, hη, hB⟩ :=
    exists_parabolicCupPairing_fourHoledSphere h.isPresentedBySurfaceRelation
  exact ⟨S, t, ch, mf, o, x, c, _, j, φ, u, v, ξ, η, hS, h.isRelativeFundamentalGroupCycle, hj,
    hu, hv, hξ, hη, hB⟩

/-- For loops bounded by the chain and an invariant symmetric form the pairing of parabolic
cocycles is skew. -/
theorem parabolicCupPairing_skew {π : Type} [Group π] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {φ : π →* G} {r : ℕ} {ℓ : Fin r → π}
    {c : π × π →₀ ℤ}
    (hc : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom c = ∑ j, Finsupp.single (ℓ j) 1)
    (hB : ∀ (a : π) x y, B (LieGroup.adRepresentation I G (φ a) x)
      (LieGroup.adRepresentation I G (φ a) y) = B x y)
    (hsymm : ∀ x y, B x y = B y x) {u v : π → GroupLieAlgebra I G}
    (hu : ∀ x y, u (x * y) = u x + LieGroup.adRepresentation I G (φ x) (u y))
    (hv : ∀ x y, v (x * y) = v x + LieGroup.adRepresentation I G (φ x) (v y))
    {ξ η : Fin r → GroupLieAlgebra I G}
    (hξ : ∀ j, u (ℓ j) = ξ j - LieGroup.adRepresentation I G (φ (ℓ j)) (ξ j))
    (hη : ∀ j, v (ℓ j) = η j - LieGroup.adRepresentation I G (φ (ℓ j)) (η j)) :
    parabolicCupPairing I B φ c ℓ ξ u v + parabolicCupPairing I B φ c ℓ η v u = 0 :=
  parabolicCupPairing_add_swap hc hB hsymm hu hv hξ hη

/-- A coboundary pairs to zero with every cocycle, its constant being the boundary data. -/
theorem parabolicCupPairing_coboundary_eq_zero {π : Type} [Group π] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {φ : π →* G} {r : ℕ}
    {ℓ : Fin r → π} {c : π × π →₀ ℤ}
    (hc : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom c = ∑ j, Finsupp.single (ℓ j) 1)
    (hB : ∀ (a : π) x y, B (LieGroup.adRepresentation I G (φ a) x)
      (LieGroup.adRepresentation I G (φ a) y) = B x y)
    (z : GroupLieAlgebra I G) {v : π → GroupLieAlgebra I G}
    (hv : ∀ x y, v (x * y) = v x + LieGroup.adRepresentation I G (φ x) (v y)) :
    parabolicCupPairing I B φ c ℓ (fun _ ↦ z)
      (fun γ ↦ z - LieGroup.adRepresentation I G (φ γ) z) v = 0 :=
  parabolicCupPairing_coboundary hc hB z hv

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {π : Type*} [Group π] (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
  (φ : π →* G)

/-- The cup pairing is linear in the chain. -/
theorem cupPairing_eq (c : π × π →₀ ℤ) (u v : π → GroupLieAlgebra I G) :
    cupPairing I B φ c u v = Finsupp.linearCombination ℤ
      (fun ab : π × π => B (u ab.1) (LieGroup.adRepresentation I G (φ ab.1) (v ab.2))) c :=
  rfl

variable {B φ} {u v : π → GroupLieAlgebra I G}

/-- The cup pairing of a fan is the cup sum of its word. -/
theorem sum_fan (hB : ∀ (a : π) x y, B (((LieGroup.adRepresentation I G).comp φ) a x)
      (((LieGroup.adRepresentation I G).comp φ) a y) = B x y)
    (hu : ∀ x y, u (x * y) = u x + ((LieGroup.adRepresentation I G).comp φ) x (u y))
    (hv : ∀ x y, v (x * y) = v x + ((LieGroup.adRepresentation I G).comp φ) x (v y))
    (P : π) (L : List π) :
    ∑ i : Fin L.length, B (u (P * (L.take i).prod))
        (((LieGroup.adRepresentation I G).comp φ) (P * (L.take i).prod) (v L[i])) =
      B (u P) (((LieGroup.adRepresentation I G).comp φ) P (v L.prod)) +
        wordCup ((LieGroup.adRepresentation I G).comp φ) B id u v L := by
  induction L generalizing P with
  | nil => simp [Goldman.cocycle_one hv]
  | cons l L ih =>
    rw [← Equiv.sum_comp (finCongr (List.length_cons).symm), Fin.sum_univ_succ]
    simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_succ, List.take_zero,
      List.take_succ_cons, List.prod_nil, List.prod_cons, mul_one, ← mul_assoc, Fin.getElem_fin,
      List.getElem_cons_zero, List.getElem_cons_succ]
    simp only [Fin.getElem_fin] at ih
    rw [ih, hu, hv, wordCup_cons, wordCocycle_id hv, map_mul, Module.End.mul_apply, map_add,
      map_add, map_add, LinearMap.add_apply, hB]
    simp only [id]
    ring

/-- On cocycles the pairing of the chain of a relation is the pairing computed handle by handle,
so it is alternating, vanishes on coboundaries and is independent of the `ξⱼ`. -/
theorem parabolicCupPairing_relatorChain
    (hB : ∀ (a : π) x y, B (((LieGroup.adRepresentation I G).comp φ) a x)
      (((LieGroup.adRepresentation I G).comp φ) a y) = B x y)
    (hu : ∀ x y, u (x * y) = u x + ((LieGroup.adRepresentation I G).comp φ) x (u y))
    (hv : ∀ x y, v (x * y) = v x + ((LieGroup.adRepresentation I G).comp φ) x (v y))
    {g r : ℕ} (a b : Fin g → π) (c : Fin r → π) (ξ : Fin r → GroupLieAlgebra I G) :
    parabolicCupPairing I B φ (relatorChain a b c) c ξ u v =
      parabolicPairing ((LieGroup.adRepresentation I G).comp φ) B a b c u v ξ := by
  have hf := sum_fan hB hu hv 1 (handleLetters a b ++ List.ofFn c)
  simp only [one_mul, Goldman.cocycle_one hu, map_zero, LinearMap.zero_apply, zero_add] at hf
  have hi : ∀ x : π, B (u x) (((LieGroup.adRepresentation I G).comp φ) x (v x⁻¹)) =
      -B (u x) (v x) := fun x => by
    rw [Goldman.cocycle_inv hv, map_neg, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply, map_neg]
  have h := wordCup_handleLetters hB hu hv a b
  rw [parabolicCupPairing, parabolicPairing, ← prod_handleLetters, cupPairing_eq, relatorChain,
    map_sub, map_sum, fanChain, map_sum]
  simp only [map_add, Finsupp.linearCombination_single, one_smul]
  simp only [MonoidHom.coe_comp, Function.comp_apply] at hi hf
  erw [hf]
  simp only [hi, Goldman.cocycle_one hu, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  rw [wordCup_id_append hB hu, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib]
  rw [Finset.sum_add_distrib] at h
  linear_combination h

/-- In the source's case the value is well defined: parabolic cocycles have the same pairing for
all choices of the `ξⱼ`. -/
theorem parabolicCupPairing_congr
    (hB : ∀ (a : π) x y, B (((LieGroup.adRepresentation I G).comp φ) a x)
      (((LieGroup.adRepresentation I G).comp φ) a y) = B x y)
    (c : π × π →₀ ℤ) {r : ℕ} (ℓ : Fin r → π) (ξ ξ' : Fin r → GroupLieAlgebra I G)
    (hξ : ∀ j, u (ℓ j) = ξ j - LieGroup.adRepresentation I G (φ (ℓ j)) (ξ j))
    (hξ' : ∀ j, u (ℓ j) = ξ' j - LieGroup.adRepresentation I G (φ (ℓ j)) (ξ' j))
    (hv : ∀ j, ∃ η, v (ℓ j) = η - LieGroup.adRepresentation I G (φ (ℓ j)) η) :
    parabolicCupPairing I B φ c ℓ ξ u v = parabolicCupPairing I B φ c ℓ ξ' u v := by
  refine congrArg (cupPairing I B φ c u v + ·) (Finset.sum_congr rfl fun j _ => ?_)
  obtain ⟨η, hη⟩ := hv j
  have hd : LieGroup.adRepresentation I G (φ (ℓ j)) (ξ j - ξ' j) = ξ j - ξ' j := by
    have h := (hξ j).symm.trans (hξ' j)
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub.1 h]
  have h0 : B (ξ j - ξ' j) (LieGroup.adRepresentation I G (φ (ℓ j)) η) = B (ξ j - ξ' j) η := by
    have h := hB (ℓ j) (ξ j - ξ' j) η
    simp only [MonoidHom.coe_comp, Function.comp_apply] at h
    rwa [hd] at h
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, hη, map_sub, h0, sub_self]

end Pairing

/-- Multiplication on the Lie algebra `ℝ` of `ℝˣ`. -/
def realProduct : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :=
  LinearMap.mul ℝ ℝ

/-- The first coordinate class of the torus. -/
def fstClass (γ : Multiplicative (ℤ × ℤ)) : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ :=
  show ℝ from (((Multiplicative.toAdd γ).1 : ℤ) : ℝ)

/-- The second coordinate class of the torus. -/
def sndClass (γ : Multiplicative (ℤ × ℤ)) : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ :=
  show ℝ from (((Multiplicative.toAdd γ).2 : ℤ) : ℝ)

/-- On the torus, with trivial holonomy, the pairing of the two coordinate classes is `1`. -/
theorem parabolicCupPairing_torus :
    parabolicCupPairing 𝓘(ℝ, ℝ) realProduct (1 : Multiplicative (ℤ × ℤ) →* ℝˣ)
      (relatorChain (fun _ : Fin 1 => Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
        (fun _ => Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))
        (fun j : Fin 0 => j.elim0))
      (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0)
      fstClass sndClass = 1 := by
  have had : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ,
      LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ 1 X = X := fun X => by
    rw [map_one]
    rfl
  simp only [parabolicCupPairing, cupPairing_eq, relatorChain, map_sub, map_sum, fanChain]
  simp only [map_add, Finsupp.linearCombination_single, MonoidHom.one_apply, had]
  simp [List.ofFn_succ, realProduct, fstClass, sndClass]
  erw [Fin.sum_univ_four]
  simp
  show (0 : ℝ) * 0 + 1 * 1 + 1 * 0 + 0 * (-1) - (1 * 0 + 0 * (-1) + 2 * (0 * 0)) = 1
  norm_num

end

end Goldman.ParabolicPairingSanity
