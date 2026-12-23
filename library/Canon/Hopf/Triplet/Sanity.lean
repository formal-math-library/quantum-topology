/-
Tests for Hopf doublets and Hopf triplets.
-/
import Canon.Hopf.DoubleTriplet
import Canon.Hopf.Triplet
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Doublet
import Canon.Lemmas.HandleCalculus.CCC.TripletCounit
import Canon.Lemmas.HandleCalculus.Triplets.DoubletMaps
import Canon.Lemmas.Hopf.DoubleTripletMaps
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.CyclicCharacterPairing
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.HalfPairing
import Canon.Lemmas.Hopf.TripletToDouble
import Canon.Lemmas.FurtherNotions.HopfTriplet.Evaluation
import Canon.Lemmas.FurtherNotions.HopfTriplet.Involutory
import Canon.RingTheory.HopfAlgebra.DualityPairing
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Tests for Hopf doublets and triplets

* Examples: the counits; the three pairings of the identity of a Drinfeld double, which for the
  double of a symmetric group tell all orders of factors and legs apart.
* Link: for a cocommutative first algebra a doublet with adjoint antipodes is a Hopf pairing.
* Non-examples: the zero form; the evaluation, a twisted evaluation and the counits, which are
  three doublets on the group algebra of `S₃` and its dual and no triplet.
* Property: triplets may be shifted cyclically; a bundled triplet is `1` at the units and has
  finitely many group-like elements in each algebra, which pair to invertible scalars.
* Link: for a finite-dimensional second algebra a doublet is a morphism of bialgebras to the
  co-opposite dual.
* Link: with the evaluation as first pairing, three pairings form a triplet exactly when the map
  out of the Drinfeld double that they give is a morphism of bialgebras, as in the source.
* Example: the bundled triplet of the group of order three, with `(χ_a, χ_b) ↦ ζ^(a b)`; the
  cyclic triplet on three copies of the algebra of `ℤ/N` with pairing `ω^(a b)`.
* Property: three doublets on cocommutative algebras form a triplet; when the middle pairing of a
  triplet is that of the counits, the two outer images commute.
* Link: on cocommutative involutory algebras a triplet is three Hopf pairings with
  `∑ P a₁ b₁ * Q b₂ c₁ * R c₂ a₂ = ∑ P a₂ b₂ * Q b₁ c₂ * R c₁ a₁`.
* Link: for involutory algebras the identity is the diagram (c) of the source's lemma, one side
  being the other precomposed with the three antipodes.
* Link: three doublets form a triplet exactly when their three maps from Drinfeld doubles to duals
  are maps of Hopf algebras, which is the condition (b) of the source.  The double of a doublet has
  the product of the source, and for the evaluation it is `Hopf.DrinfeldDouble`.
-/

namespace Hopf.TripletSanity

noncomputable section

open TensorProduct Coalgebra

universe u v w

variable {k : Type u} [Field k] {A B C : Type u} [Ring A] [HopfAlgebra k A] [Ring B]
  [HopfAlgebra k B] [Ring C] [HopfAlgebra k C]

/-- Example. The product of the counits is a doublet pairing. -/
theorem isDoubletPairing_counit :
    IsDoubletPairing ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A))
      (counit (R := k) (A := B))) := by
  have key : ∀ {M : Type u} [Ring M] [HopfAlgebra k M] (s t : k) (m : M),
      LinearMap.mul' k k (TensorProduct.map (s • counit (R := k) (A := M))
        (t • counit (R := k) (A := M)) (comul (R := k) m)) = s * t * counit m := by
    intro M _ _ s t m
    have e : ∀ z : M ⊗[k] M, LinearMap.mul' k k (TensorProduct.map (s • counit (R := k) (A := M))
        (t • counit (R := k) (A := M)) z) =
          s * t * counit (TensorProduct.lid k M ((counit (R := k) (A := M)).rTensor M z)) := by
      intro z
      induction z with
      | zero => simp
      | tmul p q => simp; ring
      | add p q hp hq => simp only [map_add, hp, hq, mul_add]
    rw [e, rTensor_counit_comul]
    simp
  have hl : ∀ x : A, ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A))
      (counit (R := k) (A := B))) x = counit (R := k) x • counit (R := k) (A := B) :=
    fun x => LinearMap.ext fun b => rfl
  have hr : ∀ b : B, ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A))
      (counit (R := k) (A := B))).flip b = counit (R := k) b • counit (R := k) (A := A) :=
    fun b => LinearMap.ext fun x => mul_comm _ _
  constructor
  · intro x y b
    rw [hl, hl x, hl y, key]
    simp
  · intro x b c
    rw [hr c, hr b, key]
    simp
    ring
  · simp
  · simp

/-- Non-example. The zero form is no doublet pairing. -/
theorem not_isDoubletPairing_zero : ¬ IsDoubletPairing (0 : A →ₗ[k] B →ₗ[k] k) := fun h => by
  simpa using h.one_left 1

/-- Link. With a cocommutative first algebra a Hopf pairing is the same as a doublet pairing
with adjoint antipodes. -/
theorem isHopfPairing_iff [Coalgebra.IsCocomm k A] (P : A →ₗ[k] B →ₗ[k] k) :
    HopfAlgebra.IsHopfPairing P ↔ IsDoubletPairing P ∧
      ∀ x b, P (HopfAlgebra.antipode k x) b = P x (HopfAlgebra.antipode k b) := by
  have key : ∀ x b c, LinearMap.mul' k k (TensorProduct.map (P.flip c) (P.flip b) (comul x)) =
      LinearMap.mul' k k (TensorProduct.map (P.flip b) (P.flip c) (comul (R := k) x)) :=
    fun x b c => by
      conv_lhs => rw [← Coalgebra.comm_comul (R := k) x]
      exact mul'_map_comm _ _ _
  constructor
  · intro h
    exact ⟨⟨h.mul_left, fun x b c => (h.mul_right x b c).trans (key x b c).symm, h.one_left,
      h.one_right⟩, h.antipode_left⟩
  · rintro ⟨h, hS⟩
    exact ⟨h.mul_left, fun x b c => (h.mul_right x b c).trans (key x b c), h.one_left,
      h.one_right, hS⟩

/-- Link. The source's definition: for a finite-dimensional second algebra a doublet is the same
as a morphism of bialgebras to the dual with the opposite coproduct. -/
theorem isDoubletPairing_iff_bialgHom [FiniteDimensional k B] (P : A →ₗ[k] B →ₗ[k] k) :
    IsDoubletPairing P ↔
      ∃ f : A →ₐc[k] Cop k (Dual k B), ∀ a, Dual.linearEquiv k B (f a) = P a :=
  HandleCalculus.isDoubletPairing_iff_exists_bialgHom P

/-- Non-example. A form on the algebra of the Klein four-group that is multiplicative on one side
only is no doublet pairing, whichever side that is. -/
theorem not_isDoubletPairing_halfPairing :
    ¬ IsDoubletPairing halfPairing ∧ ¬ IsDoubletPairing halfPairing.flip := by
  constructor <;> intro h
  · refine halfPairing_mul_ne ((h.mul_left _ _ _).trans ?_)
    simp [(MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self]
  · refine halfPairing_mul_ne ((h.mul_right _ _ _).trans ?_)
    simp [(MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self, mul_comm]

/-- Non-example. No triplet has the zero form as one of its pairings. -/
theorem not_isTriplet_zero :
    ¬ IsTriplet (0 : A →ₗ[k] B →ₗ[k] k)
        ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := B)) (counit (R := k) (A := C)))
        ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := C)) (counit (R := k) (A := A))) ∧
      ¬ IsTriplet
        ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A)) (counit (R := k) (A := B)))
        (0 : B →ₗ[k] C →ₗ[k] k)
        ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := C)) (counit (R := k) (A := A))) ∧
      ¬ IsTriplet
        ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A)) (counit (R := k) (A := B)))
        ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := B)) (counit (R := k) (A := C)))
        (0 : C →ₗ[k] A →ₗ[k] k) :=
  ⟨fun h => not_isDoubletPairing_zero h.isDoubletPairing_fst,
    fun h => not_isDoubletPairing_zero h.isDoubletPairing_snd,
    fun h => not_isDoubletPairing_zero h.isDoubletPairing_trd⟩

/-- Property. A doublet pairing is determined on products by the coproducts: a group-like
element of the second algebra gives an algebra map on the first. -/
theorem apply_mul_of_isGroupLikeElem {P : A →ₗ[k] B →ₗ[k] k} (h : IsDoubletPairing P) {g : B}
    (hg : IsGroupLikeElem k g) (x y : A) : P (x * y) g = P x g * P y g := by
  rw [h.mul_left, hg.comul_eq_tmul_self]
  simp

/-- Property. A triplet may be shifted cyclically. -/
theorem isTriplet_shift {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k}
    (h : IsTriplet P Q R) : IsTriplet Q R P := by
  refine ⟨h.2, h.3, h.1, fun b c a => ?_⟩
  have e := h.compat a b c
  rw [Finset.sum_comm] at e
  conv at e => rhs; rw [Finset.sum_comm]
  refine Eq.trans ?_ (e.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

section Double

variable {H : Type u} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Example. For every finite-dimensional Hopf algebra `H` the evaluation and the two pairings
with the dual of the Drinfeld double that restrict forms to `H` and to its dual form a
triplet. -/
theorem isTriplet_eval_double :
    IsTriplet (A := OpCop k (Dual k H)) (B := Cop k H) (C := Dual k (DrinfeldDouble k H))
      (Dual.linearEquiv k H).toLinearMap
      ((DrinfeldDouble.inr k H).dualMap ∘ₗ
        (Dual.linearEquiv k (DrinfeldDouble k H)).toLinearMap).flip
      ((DrinfeldDouble.inl k H).dualMap ∘ₗ
        (Dual.linearEquiv k (DrinfeldDouble k H)).toLinearMap) :=
  isTriplet_doubleRestrictions (BialgHom.id k (DrinfeldDouble k H))

end Double

/-- The counit on the right leg. -/
theorem sum_mul_counit_right {M : Type u} [AddCommGroup M] [Module k M] [Coalgebra k M]
    (F : M →ₗ[k] k) (m : M) :
    ∑ j ∈ (ℛ k m).index, F ((ℛ k m).left j) * counit (R := k) ((ℛ k m).right j) = F m := by
  have h := congrArg (TensorProduct.lift (LinearMap.mul k k ∘ₗ F))
    (Coalgebra.sum_tmul_counit_eq (R := k) (ℛ k m))
  rw [map_sum] at h
  simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.mul_apply', mul_one] at h
  exact h

/-- The counit on the left leg. -/
theorem sum_mul_counit_left {M : Type u} [AddCommGroup M] [Module k M] [Coalgebra k M]
    (F : M →ₗ[k] k) (m : M) :
    ∑ j ∈ (ℛ k m).index, F ((ℛ k m).right j) * counit (R := k) ((ℛ k m).left j) = F m := by
  simpa [mul_comm] using congrArg F (Coalgebra.sum_counit_smul (ℛ k m))

/-- A rearrangement of four factors. -/
theorem mul_mul_mul_rearrange (a b c d : k) : a * b * (c * d) = a * (b * d) * c := by ring

/-- A rearrangement of four factors. -/
theorem mul_mul_mul_rearrange' (a b c d : k) : a * (b * d) * c = c * d * (a * b) := by ring

section Antipode

variable {H : Type u} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Coalgebra.IsCocomm k H]

/-- The evaluation after the antipode, `(c, a) ↦ a (S c)`. -/
def antipodeEval : H →ₗ[k] OpCop k (Dual k H) →ₗ[k] k :=
  (Dual.linearEquiv k H).toLinearMap.flip ∘ₗ HopfAlgebra.antipode k

/-- For a cocommutative `H` the evaluation after the antipode is a doublet pairing. -/
theorem isDoubletPairing_antipodeEval : IsDoubletPairing (antipodeEval (k := k) (H := H)) where
  mul_left x y a := antipodeEval_mul_left (k := k) (H := H) x y a
  mul_right x b c := antipodeEval_mul_right (k := k) (H := H) x b c
  one_left a :=
    have h : ∀ a : Dual k H, a (HopfAlgebra.antipode k (1 : H)) = a 1 := fun a => by
      rw [HopfAlgebra.antipode_one]
    h a
  one_right x :=
    (Dual.one_apply (R := k) (H := H) (HopfAlgebra.antipode k x)).trans
      (HopfAlgebra.counit_antipode x)

/-- In such a triplet with the counits in the middle the two outer images would commute. -/
theorem apply_comm_of_isTriplet
    (h : IsTriplet (A := OpCop k (Dual k H)) (B := Cop k H) (C := H)
      (Dual.linearEquiv k H).toLinearMap
      ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := Cop k H)) (counit (R := k) (A := H)))
      (antipodeEval (k := k) (H := H)))
    (f : OpCop k (Dual k H)) (x : Cop k H) (y : H) :
    Dual.linearEquiv k H f ((show H from x) * HopfAlgebra.antipode k y) =
      Dual.linearEquiv k H f (HopfAlgebra.antipode k y * (show H from x)) := by
  have hq : ∀ u v : H, ∑ i ∈ (ℛ k f).index, Dual.linearEquiv k H ((ℛ k f).right i) u *
      Dual.linearEquiv k H ((ℛ k f).left i) v = Dual.linearEquiv k H f (u * v) :=
    fun u v => sum_apply_mul_apply (K := H) f (ℛ k f).index (ℛ k f).right (ℛ k f).left
      (sum_tmul_swap (k := k) (M := Dual k H) (ℛ k f).index (ℛ k f).left (ℛ k f).right _
        (ℛ k f).eq) u v
  have hr : ∀ F : Cop k H →ₗ[k] k,
      (∑ j ∈ (ℛ k x).index, F ((ℛ k x).left j) * counit (R := k) ((ℛ k x).right j) = F x) ∧
      ∑ j ∈ (ℛ k x).index, F ((ℛ k x).right j) * counit (R := k) ((ℛ k x).left j) = F x :=
    fun F => ⟨sum_mul_counit_right F x, sum_mul_counit_left F x⟩
  have hw : ∀ F : H →ₗ[k] k,
      (∑ j ∈ (ℛ k y).index, F ((ℛ k y).left j) * counit (R := k) ((ℛ k y).right j) = F y) ∧
      ∑ j ∈ (ℛ k y).index, F ((ℛ k y).right j) * counit (R := k) ((ℛ k y).left j) = F y :=
    fun F => ⟨sum_mul_counit_right F y, sum_mul_counit_left F y⟩
  have e := h.compat f x y
  refine (hq _ _).symm.trans (Eq.trans ?_ ((e.trans ?_).trans (hq _ _)))
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine (congr (congrArg (· * ·) ((hr ((Dual.linearEquiv k H).toLinearMap ((ℛ k f).right i))).1))
      ((hw (Dual.linearEquiv k H ((ℛ k f).left i) ∘ₗ HopfAlgebra.antipode k)).2)).symm.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact mul_mul_mul_rearrange _ _ _ _
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ ((congr (congrArg (· * ·)
      ((hw (Dual.linearEquiv k H ((ℛ k f).right i) ∘ₗ HopfAlgebra.antipode k)).1))
      ((hr ((Dual.linearEquiv k H).toLinearMap ((ℛ k f).left i))).2)))
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    exact mul_mul_mul_rearrange' _ _ _ _

/-- Non-example. On the group algebra of a group that is not abelian and its dual, the
evaluation, the counits and the evaluation after the antipode are three doublets and no
triplet. -/
theorem not_isTriplet_eval_antipode {G : Type u} [Group G] [Finite G] {a b : G}
    (hab : a * b ≠ b * a) :
    ¬ IsTriplet (A := OpCop k (Dual k (MonoidAlgebra k G))) (B := Cop k (MonoidAlgebra k G))
      (C := MonoidAlgebra k G) (Dual.linearEquiv k (MonoidAlgebra k G)).toLinearMap
      ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := Cop k (MonoidAlgebra k G)))
        (counit (R := k) (A := MonoidAlgebra k G)))
      ((Dual.linearEquiv k (MonoidAlgebra k G)).toLinearMap.flip ∘ₗ
        HopfAlgebra.antipode k) := by
  classical
  intro h
  have e := apply_comm_of_isTriplet h (DrinfeldDouble.groupForm k G (a * b))
    (MonoidAlgebra.single a (1 : k)) (MonoidAlgebra.single b⁻¹ (1 : k))
  simp only [Dual.linearEquiv_apply, MonoidAlgebra.antipode_single, inv_inv,
    HopfAlgebra.antipode_one] at e
  change DrinfeldDouble.groupForm k G (a * b)
      (MonoidAlgebra.single a (1 : k) * MonoidAlgebra.single b (1 : k)) =
    DrinfeldDouble.groupForm k G (a * b)
      (MonoidAlgebra.single b (1 : k) * MonoidAlgebra.single a (1 : k)) at e
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    DrinfeldDouble.groupForm_single, DrinfeldDouble.groupForm_single, if_pos rfl,
    if_neg (fun h => hab h.symm)] at e
  exact one_ne_zero e

end Antipode

section Double

variable {H K : Type u} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [Ring K]
  [HopfAlgebra k K] [FiniteDimensional k K]

/-- Link. The definition of the source: the evaluation and the pairings given by linear maps
`f₁ : H* → K`, `f₂ : H → K` form a triplet exactly when the map out of the double with these
restrictions is a morphism of bialgebras. -/
theorem isTriplet_iff_exists_bialgHom (f₁ : Dual k H →ₗ[k] K) (f₂ : H →ₗ[k] K) :
    IsTriplet (evalPairing (k := k) (H := H)) (rightPairing f₂) (leftPairing f₁) ↔
      ∃ φ : DrinfeldDouble k H →ₐc[k] K,
        (φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ DrinfeldDouble.inl k H = f₁ ∧
          (φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ DrinfeldDouble.inr k H = f₂ := by
  refine ⟨fun h => h.exists_doubleHom, ?_⟩
  rintro ⟨φ, rfl, rfl⟩
  exact isTriplet_doubleRestrictions φ

end Double

/-- Example. The bundled triplet of the group algebra of `ℤ/3` with its R-matrix: the third
pairing takes the value `ζ^(a b)` at the characters `g ↦ ζ^a` and `g ↦ ζ^b`. -/
theorem exists_triplet_cyclic {k : Type u} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1) :
    ∃ hR : IsUniversalRMatrix k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)),
      ∀ a b : ℕ, a < 3 → b < 3 → (quasitriangularTriplet hR).pairCA
          ((Dual.linearEquiv k _).symm (CyclicThree.powerCharacter k hζ3 b).toLinearMap)
          ((Dual.linearEquiv k _).symm (CyclicThree.powerCharacter k hζ3 a).toLinearMap) =
        ζ ^ (a * b) := by
  refine ⟨CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k), fun a b ha hb => ?_⟩
  rw [← CyclicThree.lift_rMatrix_powerCharacter k hζ hζ3 ha hb]
  change Dual.linearEquiv k (MonoidAlgebra k (Multiplicative (ZMod 3)))
      ((Dual.linearEquiv k _).symm (CyclicThree.powerCharacter k hζ3 b).toLinearMap)
    (evalFst k (MonoidAlgebra k (Multiplicative (ZMod 3)))
      (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
      ((Dual.linearEquiv k _).symm (CyclicThree.powerCharacter k hζ3 a).toLinearMap)) = _
  generalize CyclicThree.rMatrix k ζ (CyclicThree.gen k) = X
  induction X with
  | zero => simp
  | tmul u v => simp [Algebra.TensorProduct.lift_tmul]
  | add x y hx hy => simp only [evalFst_add, map_add, hx, hy]

/-- A sum over the two legs of a cocommutative coproduct may exchange them. -/
theorem sum_swap_of_isCocomm {M : Type u} [AddCommGroup M] [Module k M] [Coalgebra k M]
    [Coalgebra.IsCocomm k M] (F : M →ₗ[k] M →ₗ[k] k) (m : M) :
    ∑ i ∈ (ℛ k m).index, F ((ℛ k m).right i) ((ℛ k m).left i) =
      ∑ i ∈ (ℛ k m).index, F ((ℛ k m).left i) ((ℛ k m).right i) := by
  have e := congrArg (TensorProduct.lift F) (Coalgebra.comm_comul (R := k) m)
  rw [← (ℛ k m).eq] at e
  simpa using e

/-- Property. Three doublets on cocommutative algebras form a triplet. -/
theorem isTriplet_of_isCocomm [Coalgebra.IsCocomm k A] [Coalgebra.IsCocomm k B]
    [Coalgebra.IsCocomm k C] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} (hP : IsDoubletPairing P) (hQ : IsDoubletPairing Q)
    (hR : IsDoubletPairing R) : IsTriplet P Q R := by
  refine ⟨hP, hQ, hR, fun a b c => ?_⟩
  let F : A →ₗ[k] A →ₗ[k] k := ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
    Q ((ℛ k b).right j) ((ℛ k c).left l) •
      (LinearMap.mul k k).compl₁₂ (P.flip ((ℛ k b).left j)) (R ((ℛ k c).right l))
  have hF : ∀ x y : A, F x y = ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
      P x ((ℛ k b).left j) * Q ((ℛ k b).right j) ((ℛ k c).left l) * R ((ℛ k c).right l) y :=
    fun x y => by
      simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', LinearMap.flip_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have ha := sum_swap_of_isCocomm F a
  simp only [hF] at ha
  rw [ha]
  refine Finset.sum_congr rfl fun i _ => ?_
  let G : B →ₗ[k] B →ₗ[k] k := ∑ l ∈ (ℛ k c).index, R ((ℛ k c).right l) ((ℛ k a).right i) •
    (LinearMap.mul k k).compl₁₂ (P ((ℛ k a).left i)) (Q.flip ((ℛ k c).left l))
  have hb := (sum_swap_of_isCocomm G b).symm
  simp only [G, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.flip_apply, smul_eq_mul] at hb
  refine Eq.trans ?_ ((hb).trans ?_)
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    let J : C →ₗ[k] C →ₗ[k] k := P ((ℛ k a).left i) ((ℛ k b).right j) •
      (LinearMap.mul k k).compl₁₂ (Q ((ℛ k b).left j)) (R.flip ((ℛ k a).right i))
    have hc := (sum_swap_of_isCocomm J c).symm
    simp only [J, LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.flip_apply, smul_eq_mul] at hc
    refine Eq.trans ?_ ((hc).trans ?_)
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by ring

/-- Link. On cocommutative involutory algebras a triplet is the same as three Hopf pairings with
`∑ P a₁ b₁ * Q b₂ c₁ * R c₂ a₂ = ∑ P a₂ b₂ * Q b₁ c₂ * R c₁ a₁`, the legs of the first algebra
being then interchangeable. -/
theorem isTriplet_iff_isHopfPairing [Coalgebra.IsCocomm k A] [Coalgebra.IsCocomm k B]
    [Coalgebra.IsCocomm k C] (hA : IsInvolutory k A) (hB : IsInvolutory k B)
    (hC : IsInvolutory k C) (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) :
    IsTriplet P Q R ↔ (HopfAlgebra.IsHopfPairing P ∧ HopfAlgebra.IsHopfPairing Q ∧
      HopfAlgebra.IsHopfPairing R) ∧ ∀ a b c,
        (∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
          P ((ℛ k a).left i) ((ℛ k b).left j) * Q ((ℛ k b).right j) ((ℛ k c).left l) *
            R ((ℛ k c).right l) ((ℛ k a).right i)) =
        ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
          P ((ℛ k a).right i) ((ℛ k b).right j) * Q ((ℛ k b).left j) ((ℛ k c).right l) *
            R ((ℛ k c).left l) ((ℛ k a).left i) := by
  have hl : ∀ a b c, (∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
      P ((ℛ k a).right i) ((ℛ k b).left j) * Q ((ℛ k b).right j) ((ℛ k c).left l) *
        R ((ℛ k c).right l) ((ℛ k a).left i)) =
      ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
        P ((ℛ k a).left i) ((ℛ k b).left j) * Q ((ℛ k b).right j) ((ℛ k c).left l) *
          R ((ℛ k c).right l) ((ℛ k a).right i) := by
    intro a b c
    have e := sum_swap_of_isCocomm (∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
      Q ((ℛ k b).right j) ((ℛ k c).left l) • (LinearMap.mul k k).compl₁₂
        (P.flip ((ℛ k b).left j)) (R ((ℛ k c).right l))) a
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', LinearMap.flip_apply, smul_eq_mul] at e
    convert e using 4 <;> ring
  have hr : ∀ a b c, (∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
      P ((ℛ k a).right i) ((ℛ k b).right j) * Q ((ℛ k b).left j) ((ℛ k c).right l) *
        R ((ℛ k c).left l) ((ℛ k a).left i)) =
      ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
        P ((ℛ k a).left i) ((ℛ k b).right j) * Q ((ℛ k b).left j) ((ℛ k c).right l) *
          R ((ℛ k c).left l) ((ℛ k a).right i) := by
    intro a b c
    have e := sum_swap_of_isCocomm (∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
      Q ((ℛ k b).left j) ((ℛ k c).right l) • (LinearMap.mul k k).compl₁₂
        (P.flip ((ℛ k b).right j)) (R ((ℛ k c).left l))) a
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', LinearMap.flip_apply, smul_eq_mul] at e
    convert e using 4 <;> ring
  rw [isHopfPairing_iff, isHopfPairing_iff, isHopfPairing_iff]
  constructor
  · intro h
    refine ⟨⟨⟨h.1, HandleCalculus.apply_antipode_eq h.1 hB⟩,
      ⟨h.2, HandleCalculus.apply_antipode_eq h.2 hC⟩,
      ⟨h.3, HandleCalculus.apply_antipode_eq h.3 hA⟩⟩, fun a b c => ?_⟩
    exact ((hl a b c).symm.trans (h.compat a b c)).trans (hr a b c).symm
  · rintro ⟨⟨hP, hQ, hR⟩, h⟩
    exact ⟨hP.1, hQ.1, hR.1, fun a b c => ((hl a b c).trans (h a b c)).trans (hr a b c)⟩

section Diagram

/-- A sum over the two legs does not depend on the chosen representation of the coproduct. -/
theorem sum_legs {M : Type u} [AddCommGroup M] [Module k M] [Coalgebra k M]
    (F : M →ₗ[k] M →ₗ[k] k) {m : M} {ι : Type*} (s : Finset ι) (l r : ι → M)
    (h : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul m) :
    ∑ i ∈ s, F (l i) (r i) = ∑ i ∈ (ℛ k m).index, F ((ℛ k m).left i) ((ℛ k m).right i) := by
  have e := congrArg (TensorProduct.lift F) (h.trans (ℛ k m).eq.symm)
  simpa using e

/-- The tensor of the diagram (c), with the legs ordered clockwise from the input of each
coproduct node: `∑ P a₁ b₂ * Q b₁ c₂ * R c₁ a₂`. -/
def diagram (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k) (a : A)
    (b : B) (c : C) : k :=
  ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index, ∑ l ∈ (ℛ k c).index,
    P ((ℛ k a).left i) ((ℛ k b).right j) * Q ((ℛ k b).left j) ((ℛ k c).right l) *
      R ((ℛ k c).left l) ((ℛ k a).right i)

/-- The diagram at any representations of the three coproducts. -/
theorem diagram_eq_sum (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    {a : A} {b : B} {c : C} {ι κ τ : Type*} (s : Finset ι) (l r : ι → A) (s' : Finset κ)
    (l' r' : κ → B) (s'' : Finset τ) (l'' r'' : τ → C) (ha : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul a)
    (hb : ∑ i ∈ s', l' i ⊗ₜ[k] r' i = comul b) (hc : ∑ i ∈ s'', l'' i ⊗ₜ[k] r'' i = comul c) :
    ∑ i ∈ s, ∑ j ∈ s', ∑ t ∈ s'', P (l i) (r' j) * Q (l' j) (r'' t) * R (l'' t) (r i) =
      diagram P Q R a b c := by
  let FC : A → A → B → B → C →ₗ[k] C →ₗ[k] k := fun x y u v =>
    P x v • (LinearMap.mul k k).compl₁₂ (R.flip y) (Q u)
  have eC : ∀ x y u v, ∑ t ∈ s'', P x v * Q u (r'' t) * R (l'' t) y =
      ∑ t ∈ (ℛ k c).index, P x v * Q u ((ℛ k c).right t) * R ((ℛ k c).left t) y := fun x y u v => by
    refine Eq.trans ?_ ((sum_legs (FC x y u v) s'' l'' r'' hc).trans ?_) <;>
      exact Finset.sum_congr rfl fun t _ => by simp [FC]; ring
  let FB : A → A → B →ₗ[k] B →ₗ[k] k := fun x y => ∑ t ∈ (ℛ k c).index,
    R ((ℛ k c).left t) y • (LinearMap.mul k k).compl₁₂ (Q.flip ((ℛ k c).right t)) (P x)
  have eB : ∀ x y, ∑ j ∈ s', ∑ t ∈ (ℛ k c).index,
      P x (r' j) * Q (l' j) ((ℛ k c).right t) * R ((ℛ k c).left t) y =
      ∑ j ∈ (ℛ k b).index, ∑ t ∈ (ℛ k c).index,
        P x ((ℛ k b).right j) * Q ((ℛ k b).left j) ((ℛ k c).right t) * R ((ℛ k c).left t) y :=
    fun x y => by
      refine Eq.trans ?_ ((sum_legs (FB x y) s' l' r' hb).trans ?_) <;>
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [FB, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
          LinearMap.mul_apply', LinearMap.flip_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
  let FA : A →ₗ[k] A →ₗ[k] k := ∑ j ∈ (ℛ k b).index, ∑ t ∈ (ℛ k c).index,
    Q ((ℛ k b).left j) ((ℛ k c).right t) •
      (LinearMap.mul k k).compl₁₂ (P.flip ((ℛ k b).right j)) (R ((ℛ k c).left t))
  simp only [eC, eB]
  refine Eq.trans ?_ ((sum_legs FA s l r ha).trans ?_) <;>
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [FA, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', LinearMap.flip_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring

/-- Link. The source's lemma (c): for involutory algebras three doublets form a triplet exactly
when the diagram is unchanged by the antipodes on its three inputs. -/
theorem isTriplet_iff_diagram {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} (hP : IsDoubletPairing P) (hQ : IsDoubletPairing Q)
    (hR : IsDoubletPairing R) (hA : IsInvolutory k A) (hB : IsInvolutory k B)
    (hC : IsInvolutory k C) :
    IsTriplet P Q R ↔ ∀ a b c, diagram P Q R a b c = diagram P Q R (HopfAlgebra.antipode k a)
      (HopfAlgebra.antipode k b) (HopfAlgebra.antipode k c) := by
  have key : ∀ a b c, diagram P Q R (HopfAlgebra.antipode k a) (HopfAlgebra.antipode k b)
      (HopfAlgebra.antipode k c) = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
        ∑ l ∈ (ℛ k c).index, P ((ℛ k a).right i) ((ℛ k b).left j) *
          Q ((ℛ k b).right j) ((ℛ k c).left l) * R ((ℛ k c).right l) ((ℛ k a).left i) := by
    intro a b c
    rw [← diagram_eq_sum P Q R _ _ _ _ _ _ _ _ _
      (Hopf.comul_antipode_eq_sum _ _ _ (ℛ k a).eq.symm).symm
      (Hopf.comul_antipode_eq_sum _ _ _ (ℛ k b).eq.symm).symm
      (Hopf.comul_antipode_eq_sum _ _ _ (ℛ k c).eq.symm).symm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
    rw [HandleCalculus.apply_antipode_eq hP hB, hB _, HandleCalculus.apply_antipode_eq hQ hC,
      hC _, HandleCalculus.apply_antipode_eq hR hA, hA _]
  refine ⟨fun h a b c => (key a b c).trans (h.compat a b c) |>.symm, fun h => ⟨hP, hQ, hR, ?_⟩⟩
  exact fun a b c => (key a b c).symm.trans (h a b c).symm

end Diagram

section Doubles

/-- Link. The condition (b) of the source: a triplet is three doublets for which the three maps from
the double of the opposite of one algebra and the co-opposite of the next to the dual of the third
are maps of Hopf algebras, the first being `a ⊗ b ↦ (c ↦ ∑ R c₁ a * Q b c₂)`. -/
theorem isTriplet_iff_isHopfHom [FiniteDimensional k A] [FiniteDimensional k B]
    [FiniteDimensional k C] (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k)
    (R : C →ₗ[k] A →ₗ[k] k) :
    IsTriplet P Q R ↔
      ∃ (hP : IsDoubletPairing P) (hQ : IsDoubletPairing Q) (hR : IsDoubletPairing R),
        FurtherNotions.IsHopfHom (FurtherNotions.tripletMap hP Q R) ∧
          FurtherNotions.IsHopfHom (FurtherNotions.tripletMap hQ R P) ∧
            FurtherNotions.IsHopfHom (FurtherNotions.tripletMap hR P Q) :=
  FurtherNotions.isTriplet_iff_isHopfHom_tripletMap

/-- Link. For involutory algebras the double of a doublet has the product of the source, in which
the tensor `U` of two crossings exchanges `b` and `a'`. -/
theorem doubletDouble_mul {P : A →ₗ[k] B →ₗ[k] k} (h : IsDoubletPairing P) (hA : IsInvolutory k A)
    (hB : IsInvolutory k B) (a a' : A) (b b' : B) :
    FurtherNotions.DoubletDouble.of h (a ⊗ₜ b) * FurtherNotions.DoubletDouble.of h (a' ⊗ₜ b') =
      FurtherNotions.DoubletDouble.of h
        ((a ⊗ₜ 1) * FurtherNotions.doubleCrossing P (a' ⊗ₜ b) * (1 ⊗ₜ b')) :=
  FurtherNotions.DoubletDouble.of_mul_of_eq_doubleCrossing h hA hB a b a' b'

/-- Link. The double of the doublet of the evaluation is the Drinfeld double of the algebra, by the
identity of `H* ⊗ H`. -/
theorem exists_doubletDouble_equiv {H : Type u} [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] :
    ∃ e : FurtherNotions.DoubletDouble (FurtherNotions.isDoubletPairing_evaluationPairing k H) ≃ₐc[k]
      DrinfeldDouble k H, ∀ z, e (FurtherNotions.DoubletDouble.of _ z) = z :=
  ⟨FurtherNotions.evaluationDoubleEquiv k H, FurtherNotions.evaluationDoubleEquiv_of⟩

end Doubles

section Cyclic

variable {N : ℕ} [NeZero N]

/-- The pairing `(a, b) ↦ ω ^ (a b)` on two copies of the algebra of `ℤ/N`. -/
def cyclicPairing (ω : k) : MonoidAlgebra k (Multiplicative (ZMod N)) →ₗ[k]
    MonoidAlgebra k (Multiplicative (ZMod N)) →ₗ[k] k :=
  (MonoidAlgebra.basis _ k).constr k fun a => (MonoidAlgebra.basis _ k).constr k fun b =>
    ω ^ (a.toAdd.val * b.toAdd.val)

/-- The pairing at two group elements. -/
theorem cyclicPairing_single (ω : k) (a b : Multiplicative (ZMod N)) :
    cyclicPairing ω (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1) =
      ω ^ (a.toAdd.val * b.toAdd.val) := by
  rw [cyclicPairing, ← MonoidAlgebra.basis_apply, ← MonoidAlgebra.basis_apply,
    Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- Example. For an `N`th root of unity the cyclic pairing is a doublet pairing. -/
theorem isDoubletPairing_cyclicPairing {ω : k} (hω : ω ^ N = 1) :
    IsDoubletPairing (cyclicPairing (k := k) (N := N) ω) := by
  have hm : ∀ (a b : ZMod N) (c : ℕ),
      ω ^ ((a + b).val * c) = ω ^ (a.val * c) * ω ^ (b.val * c) := fun a b c => by
    rw [← pow_add, pow_eq_pow_mod _ hω, pow_eq_pow_mod (a.val * c + b.val * c) hω, ZMod.val_add,
      ← add_mul, Nat.mod_mul_mod]
  constructor
  · intro x y z
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq =>
      simp only [add_mul, map_add, LinearMap.add_apply, hp, hq, TensorProduct.map_add_left]
    | single a r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq =>
        simp only [mul_add, map_add, LinearMap.add_apply, hp, hq, TensorProduct.map_add_right]
      | single b s =>
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | single c t =>
          have hs : ∀ (g : Multiplicative (ZMod N)) (u : k),
              MonoidAlgebra.single g u = u • MonoidAlgebra.single g (1 : k) := by simp
          rw [MonoidAlgebra.single_mul_single, hs _ (r * s), hs a r, hs b s, hs c t]
          simp only [map_smul, LinearMap.smul_apply, TensorProduct.map_smul_left,
            TensorProduct.map_smul_right, cyclicPairing_single, smul_eq_mul, toAdd_mul,
            (MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self,
            TensorProduct.map_tmul, LinearMap.mul'_apply, hm]
          ring
  · intro z x y
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq =>
      simp only [add_mul, map_add, LinearMap.add_apply, hp, hq, TensorProduct.map_add_right]
    | single a r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq =>
        simp only [mul_add, map_add, LinearMap.add_apply, hp, hq, TensorProduct.map_add_left]
      | single b s =>
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp
        | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
        | single c t =>
          have hs : ∀ (g : Multiplicative (ZMod N)) (u : k),
              MonoidAlgebra.single g u = u • MonoidAlgebra.single g (1 : k) := by simp
          rw [MonoidAlgebra.single_mul_single, hs _ (r * s), hs a r, hs b s, hs c t]
          simp only [map_smul, LinearMap.smul_apply, TensorProduct.map_smul_left,
            TensorProduct.map_smul_right, cyclicPairing_single, smul_eq_mul, toAdd_mul,
            (MonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self,
            TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply,
            mul_comm (Multiplicative.toAdd c).val, hm]
          ring
  · intro b
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single c t =>
      rw [MonoidAlgebra.one_def, show MonoidAlgebra.single c t = t • MonoidAlgebra.single c (1 : k) by simp, map_smul, map_smul,
        cyclicPairing_single, (MonoidAlgebra.isGroupLikeElem_single_one c).counit_eq_one]
      simp
  · intro b
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | single c t =>
      rw [MonoidAlgebra.one_def, show MonoidAlgebra.single c t = t • MonoidAlgebra.single c (1 : k) by simp, map_smul, map_smul,
        LinearMap.smul_apply, cyclicPairing_single,
        (MonoidAlgebra.isGroupLikeElem_single_one c).counit_eq_one]
      simp

/-- Example. The cyclic triplet of an `N`th root of unity, bundled, with its values. -/
theorem exists_cyclic_triplet {ω : k} (hω : ω ^ N = 1) :
    ∃ h : IsTriplet (cyclicPairing (N := N) ω) (cyclicPairing (N := N) ω)
        (cyclicPairing (N := N) ω), ∀ a b : Multiplicative (ZMod N),
      (Triplet.of _ _ _ h).pairAB (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1) =
        ω ^ (a.toAdd.val * b.toAdd.val) :=
  ⟨isTriplet_of_isCocomm (isDoubletPairing_cyclicPairing hω) (isDoubletPairing_cyclicPairing hω)
      (isDoubletPairing_cyclicPairing hω),
    fun a b => cyclicPairing_single ω a b⟩

/-- Example. Over `ℚ` the cyclic triplet of order two takes the value `-1` at the generator in
each place, so it is not the triplet of the counits. -/
theorem exists_triplet_value_neg_one :
    ∃ T : Triplet ℚ, ∃ (a : T.algA) (b : T.algB), IsGroupLikeElem ℚ a ∧ IsGroupLikeElem ℚ b ∧
      T.pairAB a b = -1 := by
  obtain ⟨h, hv⟩ := exists_cyclic_triplet (k := ℚ) (N := 2) (ω := -1) (by norm_num)
  exact ⟨Triplet.of _ _ _ h, MonoidAlgebra.single (Multiplicative.ofAdd 1) 1,
    MonoidAlgebra.single (Multiplicative.ofAdd 1) 1, MonoidAlgebra.isGroupLikeElem_single_one _,
    MonoidAlgebra.isGroupLikeElem_single_one _, by rw [hv]; simp [ZMod.val_one]⟩

end Cyclic

/-- Value. A bundled triplet keeps its pairings. -/
theorem pair_of [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C]
    (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (h : IsTriplet P Q R) (a : A) (b : B) (c : C) :
    (Triplet.of P Q R h).pairAB a b = P a b ∧ (Triplet.of P Q R h).pairBC b c = Q b c ∧
      (Triplet.of P Q R h).pairCA c a = R c a :=
  ⟨rfl, rfl, rfl⟩

/-- Property. In a bundled triplet with the counits in the middle the two outer images commute. -/
theorem sum_legs_comm_of_counit {k : Type u} [Field k] (T : Triplet k)
    (hQ : ∀ b c, T.pairBC b c = counit (R := k) b * counit (R := k) c)
    (a : T.algA) (b : T.algB) (c : T.algC) :
    ∑ i ∈ (ℛ k a).index, T.pairAB ((ℛ k a).right i) b * T.pairCA c ((ℛ k a).left i) =
      ∑ i ∈ (ℛ k a).index, T.pairAB ((ℛ k a).left i) b * T.pairCA c ((ℛ k a).right i) :=
  HandleCalculus.sum_legs_comm_of_counit T hQ a b c

/-- Property. In a bundled triplet group-like elements pair to invertible scalars, the inverse
being read off at the antipode, in each of the three places. -/
theorem pair_mul_antipode_pair_of_isGroupLikeElem {k : Type u} [Field k] (T : Triplet k)
    {a : T.algA} {b : T.algB} {c : T.algC} (ha : IsGroupLikeElem k a) (hb : IsGroupLikeElem k b)
    (hc : IsGroupLikeElem k c) :
    T.pairAB a b * T.pairAB (HopfAlgebra.antipode k a) b = 1 ∧
      T.pairBC b c * T.pairBC (HopfAlgebra.antipode k b) c = 1 ∧
      T.pairCA c a * T.pairCA (HopfAlgebra.antipode k c) a = 1 := by
  have key : ∀ {X Y : Type u} [Ring X] [HopfAlgebra k X] [Ring Y] [HopfAlgebra k Y]
      {P : X →ₗ[k] Y →ₗ[k] k}, IsDoubletPairing P → ∀ {x : X} {y : Y}, IsGroupLikeElem k x →
      IsGroupLikeElem k y → P x y * P (HopfAlgebra.antipode k x) y = 1 := by
    intro X Y _ _ _ _ P h x y hx hy
    have e := h.mul_left x (HopfAlgebra.antipode k x) y
    rw [hy.comul_eq_tmul_self, hx.mul_antipode_cancel, h.one_left, hy.counit_eq_one] at e
    simpa using e.symm
  exact ⟨key T.isTriplet.1 ha hb, key T.isTriplet.2 hb hc, key T.isTriplet.3 hc ha⟩

/-- Property. A bundled triplet takes the value `1` at the units. -/
theorem pair_one {k : Type u} [Field k] (T : Triplet k) :
    T.pairAB 1 1 = 1 ∧ T.pairBC 1 1 = 1 ∧ T.pairCA 1 1 = 1 :=
  HandleCalculus.triplet_apply_one T

/-- Property. The algebras of a bundled triplet have only finitely many group-like elements. -/
theorem finite_groupLike {k : Type u} [Field k] (T : Triplet k) :
    {a : T.algA | IsGroupLikeElem k a}.Finite ∧ {b : T.algB | IsGroupLikeElem k b}.Finite ∧
      {c : T.algC | IsGroupLikeElem k c}.Finite :=
  HandleCalculus.finite_groupLike_triplet T

end

end Hopf.TripletSanity
