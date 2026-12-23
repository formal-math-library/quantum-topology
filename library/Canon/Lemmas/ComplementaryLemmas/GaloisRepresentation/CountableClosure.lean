/-
Countably many representations have few characters in their Tannakian closure.
-/
import Canon.Lemmas.ComplementaryLemmas.GaloisRepresentation.FrobeniusCharacter
import Mathlib.Algebra.AlgebraicCard
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The Tannakian closure of countably many representations

Let `G` be a group and `g` an element of it.  The representations of `G` on which `g` acts
algebraically over a given subfield are closed under tensor products, duals, sums, subobjects and
quotients.  For countably many representations there is such a subfield that is countable.  So the
characters that are made from them take only countably many values at `g`.

## Main results

* `ComplementaryLemmas.CountableClosure.exists_closure`: the closure of countably many representations.
* `ComplementaryLemmas.CountableClosure.exists_character_notMem`: an `ℓ`-adic character of the absolute
  Galois group of a finite field whose value at Frobenius avoids a countable set.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory Limits Module
open scoped TensorProduct

namespace ComplementaryLemmas.CountableClosure

/-- Products of commuting algebraic elements are algebraic. -/
theorem isAlgebraic_mul {F R : Type*} [Field F] [Ring R] [Algebra F R] {a b : R} (h : Commute a b)
    (ha : IsAlgebraic F a) (hb : IsAlgebraic F b) : IsAlgebraic F (a * b) := by
  have h0 := Algebra.isMulCommutative_adjoin F (s := {a, b}) (by simp [h.eq])
  generalize hS : Algebra.adjoin F {a, b} = S at h0
  have h1 : a ∈ S := hS ▸ Algebra.subset_adjoin (by simp)
  have h2 : b ∈ S := hS ▸ Algebra.subset_adjoin (by simp)
  have hi := Subtype.val_injective (p := (· ∈ S))
  have h3 : IsAlgebraic F (⟨a, h1⟩ : S) := (isAlgebraic_algHom_iff S.val hi).1 ha
  have h4 : IsAlgebraic F (⟨b, h2⟩ : S) := (isAlgebraic_algHom_iff S.val hi).1 hb
  have key (x y : S) (hx : IsAlgebraic F x) (hy : IsAlgebraic F y) : IsAlgebraic F (x * y) := by
    let : CommRing S := { (inferInstance : Ring S) with mul_comm := h0.is_comm.comm }
    exact hx.mul hy
  exact (isAlgebraic_algHom_iff S.val hi).2 (key _ _ h3 h4)

/-- Inverses of algebraic elements are algebraic. -/
theorem isAlgebraic_of_mul_eq_one {F R : Type*} [Field F] [Ring R] [Algebra F R] {a b : R}
    (h : a * b = 1) (h' : b * a = 1) (ha : IsAlgebraic F a) : IsAlgebraic F b := by
  have h0 := Algebra.isMulCommutative_adjoin F (s := {a, b}) (by simp [h, h'])
  generalize hS : Algebra.adjoin F {a, b} = S at h0
  have h1 : a ∈ S := hS ▸ Algebra.subset_adjoin (by simp)
  have h2 : b ∈ S := hS ▸ Algebra.subset_adjoin (by simp)
  have hi := Subtype.val_injective (p := (· ∈ S))
  have h3 : IsAlgebraic F (⟨a, h1⟩ : S) := (isAlgebraic_algHom_iff S.val hi).1 ha
  have key (x y : S) (hx : IsAlgebraic F x) (hxy : x * y = 1) : IsAlgebraic F y := by
    let : CommRing S := { (inferInstance : Ring S) with mul_comm := h0.is_comm.comm }
    let : Invertible x := ⟨y, (mul_comm y x).trans hxy, hxy⟩
    exact hx.invOf
  exact (isAlgebraic_algHom_iff S.val hi).2 (key _ ⟨b, h2⟩ h3 (Subtype.ext h))

variable {k : Type u} [Field k] (F : Subfield k) {G : Type v} [Group G] (g : G)

/-- The representations on which `g` acts algebraically over `F`. -/
def algebraicAt : ObjectProperty (FDRep k G) := fun V => IsAlgebraic F (V.ρ g)

variable {F g}

/-- A linear map that commutes with two endomorphisms commutes with polynomials in them. -/
theorem map_aeval {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {f : End k V} {h : End k W} {φ : V →ₗ[k] W} (e : ∀ x, φ (f x) = h (φ x)) (p : Polynomial F)
    (x : V) : φ (Polynomial.aeval f p x) = Polynomial.aeval h p (φ x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    have e' (y : V) : φ ((f ^ n) y) = (h ^ n) (φ y) := by
      induction n generalizing y with
      | zero => rfl
      | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, e]
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      LinearMap.map_smul_of_tower, e']

/-- The underlying linear map of a morphism of representations. -/
def toLinear {A B : FDRep k G} (i : A ⟶ B) : A →ₗ[k] B :=
  ((forget₂ (FDRep k G) (Rep k G)).map i).hom.toLinearMap

theorem toLinear_aeval {A B : FDRep k G} (i : A ⟶ B) (p : Polynomial F) (x : A) :
    toLinear i (Polynomial.aeval (A.ρ g) p x) = Polynomial.aeval (B.ρ g) p (toLinear i x) :=
  map_aeval (fun x => Rep.hom_comm_apply ((forget₂ (FDRep k G) (Rep k G)).map i) g x) p x

/-- **Subobjects.** -/
theorem algebraicAt_of_mono {A B : FDRep k G} (i : A ⟶ B) [Mono i] (h : algebraicAt F g B) :
    algebraicAt F g A := by
  obtain ⟨p, hp, h0⟩ := h
  have hi := (Rep.mono_iff_injective ((forget₂ (FDRep k G) (Rep k G)).map i)).1 inferInstance
  exact ⟨p, hp, LinearMap.ext fun x => hi ((toLinear_aeval i p x).trans
    ((LinearMap.congr_fun h0 _).trans (map_zero (toLinear i)).symm))⟩

/-- **Quotients.** -/
theorem algebraicAt_of_epi {A B : FDRep k G} (i : A ⟶ B) [Epi i] (h : algebraicAt F g A) :
    algebraicAt F g B := by
  obtain ⟨p, hp, h0⟩ := h
  have hi := (Rep.epi_iff_surjective ((forget₂ (FDRep k G) (Rep k G)).map i)).1 inferInstance
  refine ⟨p, hp, LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hi y
  refine (toLinear_aeval i p x).symm.trans ?_
  rw [h0]
  exact map_zero (toLinear i)

/-- **Products.** -/
theorem algebraicAt_prod {A B : FDRep k G} (hA : algebraicAt F g A) (hB : algebraicAt F g B) :
    algebraicAt F g (A ⨯ B) := by
  obtain ⟨p, hp, hp0⟩ := hA
  obtain ⟨q, hq, hq0⟩ := hB
  have e : 𝟙 (A ⨯ B) = prod.fst ≫ prod.lift (𝟙 A) 0 + prod.snd ≫ prod.lift 0 (𝟙 B) :=
    Limits.prod.hom_ext
      (by rw [Preadditive.add_comp, Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst,
        comp_zero, add_zero, Category.comp_id, Category.id_comp])
      (by rw [Preadditive.add_comp, Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd,
        comp_zero, zero_add, Category.comp_id, Category.id_comp])
  have e' (x : (A ⨯ B : FDRep k G)) : x = toLinear (prod.lift (𝟙 A) 0) (toLinear prod.fst x) +
      toLinear (prod.lift 0 (𝟙 B)) (toLinear prod.snd x) :=
    congrArg (fun f => toLinear f x) e
  refine ⟨p * q, mul_ne_zero hp hq, LinearMap.ext fun x => ?_⟩
  have h1 : toLinear prod.fst (Polynomial.aeval ((A ⨯ B).ρ g) (p * q) x) = 0 := by
    rw [toLinear_aeval, map_mul, hp0, zero_mul, LinearMap.zero_apply]
  have h2 : toLinear prod.snd (Polynomial.aeval ((A ⨯ B).ρ g) (p * q) x) = 0 := by
    rw [toLinear_aeval, map_mul, hq0, mul_zero, LinearMap.zero_apply]
  refine (e' _).trans ?_
  rw [h1, h2, map_zero, map_zero, add_zero, LinearMap.zero_apply]

/-- **The unit.** -/
theorem algebraicAt_unit : algebraicAt F g (𝟙_ (FDRep k G)) :=
  isAlgebraic_one

/-- **Tensor products.** -/
theorem algebraicAt_tensor {A B : FDRep k G} (hA : algebraicAt F g A) (hB : algebraicAt F g B) :
    algebraicAt F g (A ⊗ B) := by
  have h := isAlgebraic_mul (F := F) (R := End k (A ⊗[k] B))
    (a := Module.End.rTensorAlgHom k A B (A.ρ g)) (b := Module.End.lTensorAlgHom k B A (B.ρ g))
    (TensorProduct.ext' fun _ _ => rfl)
    (hA.algHom ((Module.End.rTensorAlgHom k A B).restrictScalars F))
    (hB.algHom ((Module.End.lTensorAlgHom k B A).restrictScalars F))
  have e : (A ⊗ B).ρ g = Module.End.rTensorAlgHom k A B (A.ρ g) *
      Module.End.lTensorAlgHom k B A (B.ρ g) := TensorProduct.ext' fun _ _ => rfl
  exact (congrArg (IsAlgebraic F (A := End k (A ⊗[k] B))) e).mpr h

/-- Transposes of algebraic endomorphisms are algebraic. -/
theorem isAlgebraic_transpose {V : Type*} [AddCommGroup V] [Module k V] {f : End k V}
    (h : IsAlgebraic F f) : IsAlgebraic F (Module.Dual.transpose f : End k (Dual k V)) := by
  obtain ⟨p, hp, h0⟩ := h
  have key (q : Polynomial F) : Polynomial.aeval (Module.Dual.transpose f : End k (Dual k V)) q =
      Module.Dual.transpose (Polynomial.aeval f q) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      have e (l : Dual k V) (x : V) : ((Module.Dual.transpose f : End k (Dual k V)) ^ n) l x =
          l ((f ^ n) x) := by
        induction n generalizing x with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
          rfl
      refine LinearMap.ext fun l => LinearMap.ext fun x => ?_
      simp [Polynomial.aeval_monomial, Module.Dual.transpose_apply, e]
  exact ⟨p, hp, by rw [key, h0, map_zero]⟩

/-- **Duals.** -/
theorem algebraicAt_dual {A : FDRep k G} (hA : algebraicAt F g A) :
    algebraicAt F g (FDRep.of (Representation.dual A.ρ)) :=
  isAlgebraic_transpose (isAlgebraic_of_mul_eq_one (R := End k A) (b := A.ρ g⁻¹)
    (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one]) hA)

/-- Eigenvalues are algebraic. -/
theorem isAlgebraic_eigenvalue {A : FDRep k G} (hA : algebraicAt F g A) {c : k} {x : A}
    (hx : x ≠ 0) (h : A.ρ g x = c • x) : IsAlgebraic F c := by
  obtain ⟨p, hp, h0⟩ := hA
  have e := map_aeval (F := F) (f := algebraMap k (End k k) c) (h := A.ρ g)
    (φ := LinearMap.toSpanSingleton k A x) (fun r => by simp [h, smul_smul, mul_comm]) p 1
  rw [h0, Polynomial.aeval_algebraMap_apply] at e
  refine ⟨p, hp, ?_⟩
  simpa [hx] using e

variable (G) in
/-- **The Tannakian closure of countably many representations**: their characters take countably
many values at a given element. -/
theorem exists_closure (S : ℕ → FDRep k G) (g : G) :
    ∃ (T : Set k) (P : ObjectProperty (FDRep k G)), T.Countable ∧ (∀ n, P (S n)) ∧
      P (𝟙_ _) ∧ (∀ A B, P A → P B → P (A ⊗ B)) ∧
      (∀ A, P A → P (FDRep.of (Representation.dual A.ρ))) ∧ (∀ A B, P A → P B → P (A ⨯ B)) ∧
      (∀ {A B : FDRep k G} (i : A ⟶ B), Mono i → P B → P A) ∧
      (∀ {A B : FDRep k G} (i : A ⟶ B), Epi i → P A → P B) ∧
      ∀ (V : FDRep k G) (x : V) (c : k), P V → x ≠ 0 → V.ρ g x = c • x → c ∈ T := by
  let s : Set k := ⋃ n, Set.range ((S n).ρ g).charpoly.coeff
  let F := Subfield.closure s
  have hF : Countable F := by
    have := (Set.countable_iUnion fun n => Set.countable_range ((S n).ρ g).charpoly.coeff)
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max s).trans
      (max_le (Cardinal.mk_le_aleph0_iff.2 this) le_rfl)
  refine ⟨{c | IsAlgebraic F c}, algebraicAt F g, Algebraic.countable F k, fun n => ?_,
    algebraicAt_unit, fun _ _ => algebraicAt_tensor, fun _ => algebraicAt_dual,
    fun _ _ => algebraicAt_prod, fun i _ => algebraicAt_of_mono i, fun i _ => algebraicAt_of_epi i,
    fun V x c hV hx h => isAlgebraic_eigenvalue hV hx h⟩
  obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (f := algebraMap F k) (p := ((S n).ρ g).charpoly) ((Polynomial.lifts_iff_coeff_lifts _).2
      fun i => ⟨⟨_, Subfield.subset_closure (Set.mem_iUnion.2 ⟨n, i, rfl⟩)⟩, rfl⟩)
    (LinearMap.charpoly_monic _)
  exact ⟨q, hm.ne_zero, by
    rw [← Polynomial.aeval_map_algebraMap k, hq, LinearMap.aeval_self_charpoly]⟩

/-- A countable set of `ℓ`-adic numbers does not contain all units. -/
theorem exists_unit_notMem {l : ℕ} [Fact l.Prime] {T : Set ℚ_[l]} (hT : T.Countable) :
    ∃ u : ℤ_[l]ˣ, ((u : ℤ_[l]) : ℚ_[l]) ∉ T := by
  obtain ⟨x, hxT, hx⟩ := (hT.dense_compl ℚ_[l]).exists_mem_open
    (Metric.isOpen_ball (x := (1 : ℚ_[l])) (ε := 1)) ⟨1, Metric.mem_ball_self one_pos⟩
  have h1 : ‖x‖ = 1 := by
    rw [mem_ball_iff_norm, ← norm_one (α := ℚ_[l])] at hx
    exact (Padic.norm_eq_of_norm_sub_lt_right hx).trans norm_one
  exact ⟨PadicInt.mkUnits h1, hxT⟩

/-- **A character that avoids a countable set of values**: for a countable set `T` of `ℓ`-adic
numbers there is a continuous `ℓ`-adic character of the absolute Galois group of a finite field
whose value at Frobenius is not in `T`. -/
theorem exists_character_notMem (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] {l : ℕ} [Fact l.Prime] {T : Set ℚ_[l]}
    (hT : T.Countable) : ∃ χ : Gal(L/K) →* ℤ_[l]ˣ, Continuous χ ∧
      ((χ (FiniteField.frobeniusAlgEquivOfAlgebraic K L) : ℤ_[l]) : ℚ_[l]) ∉ T := by
  obtain ⟨u, hu⟩ := exists_unit_notMem hT
  obtain ⟨χ, hc, hχ⟩ := FrobeniusCharacter.exists_padic_character K L u
  exact ⟨χ, hc, by rwa [hχ]⟩

end ComplementaryLemmas.CountableClosure
