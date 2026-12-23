import Canon.Lemmas.QuantumAffine.CategoryO.BaxterIdentity
import Canon.Lemmas.QuantumAffine.CategoryO.Classification
import Canon.Lemmas.QuantumAffine.CategoryO.RestrictCharacter
import Canon.QuantumGroup.BaxterRelations.Statements

/-!
# Proof of Baxter's relations

## Main statements

* `QuantumGroup.QuantumAffine.baxterRelations_proved`.
-/

open Module
open scoped ModuleCat

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine CategoryO

section

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- Two modules with the same `L(Ψ)` are isomorphic, and one exists in category `O`. -/
theorem exists_unique_simple (Ψ : I → PowerSeries ℂ) (hΨ : Borel.IsRationalLWeight Ψ) :
    ∃ L : ModuleCat.{0} (borel C q), Borel.IsCategoryO C q L ∧ Borel.IsSimpleOfLWeight C q L Ψ ∧
      ∀ L' : ModuleCat.{0} (borel C q), Borel.IsSimpleOfLWeight C q L' Ψ →
        Nonempty (L' ≃ₗ[borel C q] L) := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have hB := borelModes hqi hC hind
  obtain ⟨L, hs, v, h0, hv⟩ := exists_simple_of_twist hB hC hqi hind
    (Loop.exists_isTwist hC hind hq) Ψ fun i => (hΨ i).1
  refine ⟨L, isCategoryO_of_isRational hB hC hqi hv h0 hΨ,
    isSimpleOfLWeight_of_highest hB hv h0, fun L' hL' => ?_⟩
  have := hL'.1
  obtain ⟨v', h0', hv'⟩ := exists_isHighestVector hL'
  exact nonempty_linearEquiv_of_simple hB hC hqi hv' hv h0' h0

/-- The simple objects of category `O` are among the `L(Ψ)`, `Ψ` rational. -/
theorem exists_rational_of_simple (L : ModuleCat.{0} (borel C q)) (hO : Borel.IsCategoryO C q L)
    (hs : IsSimpleModule (borel C q) L) :
    ∃ Ψ, Borel.IsRationalLWeight Ψ ∧ Borel.IsSimpleOfLWeight C q L Ψ := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have hB := borelModes hqi hC hind
  have := IsSimpleModule.nontrivial (borel C q) L
  obtain ⟨Ψ, v, h0, hr, hv⟩ := exists_highest_of_isCategoryO hB hC hqi hO
  exact ⟨Ψ, hr, isSimpleOfLWeight_of_highest hB hv h0⟩

omit hC hind hq in
/-- A relation between the members of a flattened list. -/
theorem forall₂_flatMap_replicate {α β : Type*} {R : α → β → Prop} {κ : Type*} (l : List κ)
    (n n' : κ → ℕ) (f f' : κ → α) (g g' : κ → β) (h : ∀ x, R (f x) (g x))
    (h' : ∀ x, R (f' x) (g' x)) :
    List.Forall₂ R (l.flatMap fun x => List.replicate (n x) (f x) ++ List.replicate (n' x) (f' x))
      (l.flatMap fun x => List.replicate (n x) (g x) ++ List.replicate (n' x) (g' x)) := by
  have hrep : ∀ (k : ℕ) {a b}, R a b → List.Forall₂ R (List.replicate k a) (List.replicate k b) :=
    fun k a b hab => by
      induction k with
      | zero => exact List.Forall₂.nil
      | succ k ih => exact List.Forall₂.cons hab ih
  induction l with
  | nil => exact List.Forall₂.nil
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (List.rel_append (hrep _ (h x)) (hrep _ (h' x))) ih

omit hC hind hq in
/-- The product of a flattened list. -/
theorem prod_flatMap_replicate {β κ : Type*} [CommMonoid β] (S : Finset κ) (n n' : κ → ℕ)
    (g g' : κ → β) :
    (S.toList.flatMap fun x => List.replicate (n x) (g x) ++ List.replicate (n' x) (g' x)).prod =
      ∏ x ∈ S, (g x ^ n x * g' x ^ n' x) := by
  rw [← Finset.prod_map_toList]
  induction S.toList with
  | nil => simp
  | cons x l ih => simp [ih, List.prod_append, List.prod_replicate, mul_assoc]

/-- A product in any order has the product character. -/
theorem hasCharacter_of_perm (hB : BorelModes C q) {l l₀ : List (ModuleCat.{0} (borel C q))}
    {fs : List (MonoidAlgebra (MvPowerSeries I ℕ) (I → (PowerSeries ℂ)ˣ))}
    (h : List.Forall₂ (fun (M : ModuleCat.{0} (borel C q)) f =>
      Borel.IsCategoryO C q M ∧ HasCharacter hB (M : Type) f) l₀ fs) (hl : l.Perm l₀)
    {T : ModuleCat.{0} (borel C q)} (hT : Borel.IsTensorProduct C q l.get T) :
    Borel.IsCategoryO C q T ∧ HasCharacter hB (T : Type) fs.prod := by
  obtain ⟨fs', h', hp⟩ := List.perm_comp_forall₂ hl h
  rw [← hp.prod_eq]
  exact HasCharacter.list hC hind hq h' T hT

end

open Borel in
/-- **Baxter's relations hold.**

Route: Frenkel–Hernandez deduce the relation from the injectivity of the q-character map on the
Grothendieck ring (Hernandez–Jimbo) and the q-characters of the modules.  Here the dimensions of
the ℓ-weight spaces are multiplicative on tensor products (`IsBinaryTensor.lWeightDim_eq`, from
the triangular coproduct of the Cartan currents `IsComulTriple.map_phi`) and determine the
composition multiplicities (`QuantumGroup.QuantumAffine.CategoryO.seriesMultiplicity_eq_sum`).  Of
the q-character of `L⁺_{i,a}` only the shape is used, one series for each node times the highest
ℓ-weight (`exists_hasCharacter_prefundamental`, by `hasCharacter_of_polynomial` and the grading
twist `finrank_weightSpace_prefundamental_eq`), not the product formula of the source; that of a
restriction is `hasCharacter_restrict`.  The simple objects come from `exists_simple_of_twist`,
`isCategoryO_of_isRational` and `exists_highest_of_isCategoryO`. -/
theorem baxterRelations_proved {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) :
    (∀ Ψ : I → PowerSeries ℂ, IsRationalLWeight Ψ →
      ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ ∧
        ∀ L' : ModuleCat.{0} (borel C q), IsSimpleOfLWeight C q L' Ψ →
          Nonempty (L' ≃ₗ[borel C q] L)) ∧
    (∀ L : ModuleCat.{0} (borel C q), IsCategoryO C q L → IsSimpleModule (borel C q) L →
      ∃ Ψ, IsRationalLWeight Ψ ∧ IsSimpleOfLWeight C q L Ψ) ∧
    (∀ (n : ℕ) (M : Fin n → ModuleCat.{0} (borel C q)), (∀ r, IsCategoryO C q (M r)) →
      ∃ T, Borel.IsTensorProduct C q M T ∧ IsCategoryO C q T) ∧
    (∀ M N T T' : ModuleCat.{0} (borel C q), IsCategoryO C q M → IsCategoryO C q N →
      Borel.IsTensorProduct C q ![M, N] T → Borel.IsTensorProduct C q ![N, M] T' →
        grothendieckClass C q T = grothendieckClass C q T') ∧
    (∀ (y : I → ℤ) (M : ModuleCat.{0} (borel C q)),
      IsSimpleOfLWeight C q M (constantLWeight (weightCharacter C q y)) →
        Module.finrank ℂ M = 1) ∧
    (∀ (y z : I → ℤ) (M N T : ModuleCat.{0} (borel C q)),
      IsSimpleOfLWeight C q M (constantLWeight (weightCharacter C q y)) →
      IsSimpleOfLWeight C q N (constantLWeight (weightCharacter C q z)) →
      Borel.IsTensorProduct C q ![M, N] T →
        IsSimpleOfLWeight C q T (constantLWeight (weightCharacter C q (y + z)))) ∧
    (∀ V : TypeOneModule C q, IsCategoryO C q (Borel.restrict C q V)) ∧
    ∀ (V : TypeOneModule C q) (S : Finset (I × ℂˣ)) (N : ℕ),
      (∀ x, x ∈ S ↔ ∃ m, (qCharacter C q V).coeff m ≠ 0 ∧ m x ≠ 0) →
      (∀ m x, (qCharacter C q V).coeff m ≠ 0 → |m x| ≤ N) →
      ∀ L : I → ℂˣ → ModuleCat.{0} (borel C q),
        (∀ i a, IsSimpleOfLWeight C q (L i a) (prefundamentalLWeight i a 1)) →
      ∀ one : (I → ℤ) → ModuleCat.{0} (borel C q),
        (∀ y, IsSimpleOfLWeight C q (one y) (constantLWeight (weightCharacter C q y))) →
      ∀ (lhs : List (ModuleCat.{0} (borel C q))) (T₀ : ModuleCat.{0} (borel C q)),
        lhs.Perm (Borel.restrict C q V :: S.toList.flatMap fun x =>
          List.replicate N (L x.1 (x.2 * (q ^ C.d x.1)⁻¹)) ++
            List.replicate N (L x.1 (x.2 * q ^ C.d x.1))) →
        Borel.IsTensorProduct C q lhs.get T₀ →
      ∀ (rhs : (I × ℂˣ →₀ ℤ) → List (ModuleCat.{0} (borel C q)))
        (T : (I × ℂˣ →₀ ℤ) → ModuleCat.{0} (borel C q)),
        (∀ m, (qCharacter C q V).coeff m ≠ 0 →
          (rhs m).Perm (one (fun i => ∑ x ∈ S, if x.1 = i then m x else 0) ::
            S.toList.flatMap fun x =>
              List.replicate ((N : ℤ) + m x).toNat (L x.1 (x.2 * (q ^ C.d x.1)⁻¹)) ++
                List.replicate ((N : ℤ) - m x).toNat (L x.1 (x.2 * q ^ C.d x.1))) ∧
          Borel.IsTensorProduct C q (rhs m).get (T m)) →
      grothendieckClass C q T₀ =
        ∑ m ∈ (qCharacter C q V).coeff.support,
          ((qCharacter C q V).coeff m).toNat • grothendieckClass C q (T m) := by
  classical
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have hB := borelModes hqi hfin hsimple
  refine ⟨exists_unique_simple hfin hsimple hq, exists_rational_of_simple hfin hsimple hq,
    fun n M hM => Loop.exists_borelTensor_isCategoryO hfin hq hsimple M hM,
    fun M N T T' hM hN hT hT' => funext fun Ψ =>
      compositionMultiplicity_tensor_comm hB hfin hsimple hq hM hN hT hT' Ψ,
    fun y M hM => finrank_eq_one_of_isSimpleOfLWeight_constant hfin hsimple hq hM,
    fun y z M N T hM hN hT => weightCharacter_add (C := C) (q := q) y z ▸
      isSimpleOfLWeight_constant_tensor hfin hsimple hq hM hN hT,
    isCategoryO_restrict,
    fun V S N hS hN L hL one hone lhs T₀ hlhs hT₀ rhs T hrhs => funext fun Ψ => ?_⟩
  obtain ⟨P, hP⟩ := exists_hasCharacter_prefundamental hfin hsimple hq hB hL
  -- the left side
  have h₀ := hasCharacter_of_perm hfin hsimple hq hB
    (List.Forall₂.cons ⟨isCategoryO_restrict V, hasCharacter_restrict hB hfin hq V⟩
      (forall₂_flatMap_replicate S.toList (fun _ => N) (fun _ => N) _ _
        (fun x => MonoidAlgebra.single (prefundamentalUnit x.1 (x.2 * (q ^ C.d x.1)⁻¹)) (P x.1))
        (fun x => MonoidAlgebra.single (prefundamentalUnit x.1 (x.2 * q ^ C.d x.1)) (P x.1))
        (fun x => hP _ _) fun x => hP _ _)) hlhs hT₀
  rw [List.prod_cons, prod_flatMap_replicate] at h₀
  set c := (qCharacter C q V).coeff
  have hmem : ∀ m ∈ c.support, ∀ x, m x ≠ 0 → x ∈ S := fun m hm x hx =>
    (hS x).2 ⟨m, Finsupp.mem_support_iff.1 hm, hx⟩
  have hbound : ∀ m ∈ c.support, ∀ x, |m x| ≤ (N : ℤ) := fun m hm x =>
    hN m x (Finsupp.mem_support_iff.1 hm)
  -- each term of the right side
  have hterm : ∀ m ∈ c.support, IsCategoryO C q (T m) ∧ HasCharacter hB (T m : Type)
      (MonoidAlgebra.single (monomialLWeight C q m) 1 *
        ∏ x ∈ S,
          (MonoidAlgebra.single (prefundamentalUnit x.1 (x.2 * (q ^ C.d x.1)⁻¹)) (P x.1) ^ N *
            MonoidAlgebra.single (prefundamentalUnit x.1 (x.2 * q ^ C.d x.1)) (P x.1) ^ N)) := by
    intro m hm
    obtain ⟨hperm, hT⟩ := hrhs m (Finsupp.mem_support_iff.1 hm)
    have h := hasCharacter_of_perm hfin hsimple hq hB
      (List.Forall₂.cons (hasCharacter_constant hfin hsimple hq hB (hone _))
        (forall₂_flatMap_replicate S.toList (fun x => ((N : ℤ) + m x).toNat)
          (fun x => ((N : ℤ) - m x).toNat) _ _
          (fun x => MonoidAlgebra.single (prefundamentalUnit x.1 (x.2 * (q ^ C.d x.1)⁻¹)) (P x.1))
          (fun x => MonoidAlgebra.single (prefundamentalUnit x.1 (x.2 * q ^ C.d x.1)) (P x.1))
          (fun x => hP _ _) fun x => hP _ _)) hperm hT
    rw [List.prod_cons, prod_flatMap_replicate] at h
    unfold monomialLWeight
    rwa [character_identity P (hmem m hm) N (hbound m hm)]
  simp only [grothendieckClass, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul,
    compositionMultiplicity_eq]
  refine seriesMultiplicity_eq_sum hB hfin hqi c.support (fun m => (c m).toNat)
    (fun m => (T m : Type)) h₀.1 (fun m hm => (hterm m hm).1) (fun Φ hΦ => ?_) Ψ
  set U : I → (PowerSeries ℂ)ˣ := fun i =>
    (PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 (hΦ i))).unit
  rw [show Φ = series U from funext fun i => (IsUnit.unit_spec _).symm]
  show lWeightDim hB T₀ U = _
  rw [h₀.2 U, Finset.sum_mul, charValue_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [smul_mul_assoc, charValue_nsmul, ← (hterm m hm).2 U]
  rfl

end QuantumGroup.QuantumAffine
