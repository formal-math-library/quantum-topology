/-
The assembly of Example 2.4 of Jones's Planar algebras I from its parts.
-/
import Canon.PlanarAlgebra.BMW.LinkDiagram
import Canon.PlanarAlgebra.Basic
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.BMWPlanar.CloseRight
import Canon.Lemmas.BMW.GenericBasis
import Canon.Lemmas.BMW.Finite
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# The planar algebra BMW is the tower of Birman–Murakami–Wenzl algebras: the assembly

Example 2.4 of Jones's Planar algebras I is proved in four parts, and this file derives the
whole statement from them.  For invertible parameters `a`, `x` of a field let `P n` be the
`n`-th algebra of the planar algebra with labels `R`, `Q`, the relations (i) to (v) and the value
of a closed string, and `W n` the Birman–Murakami–Wenzl algebra on `n` strands.  The parts are:

* (A) surjective algebra maps `W n → P n` which take the generator `g i` to `R` placed on the
  strings `i`, `i + 1` for even `i` and to `Q` placed there for odd `i`;
* (C) algebra maps `P n → W n` which take the placed boxes to the generators and their inverses;
* (Z) a linear form on `P 0` whose value on a closed network with unshaded outer region is `1`
  for the empty network and otherwise the value of a closed string times a Kauffman invariant of
  the link diagram of the network;
* (Z') a linear form on `P 1` with the value `1` on the straight string and, on a non-empty
  closed network with shaded outer region put on the right of a straight string, the value of a
  closed string times the same invariant of its link diagram.

## Main results

* `PlanarAlgebraB.BMW.presented_bijective_bmwAlgebra_of_parts`: the statement of Example 2.4 from
  the four parts.
* `PlanarAlgebraB.BMW.incl_injective_succ`: adding a string on the right is injective on the
  algebras with at least one string.
* `PlanarAlgebraB.Presentation.partitionFunction_false_eq_of_linearForm`,
  `PlanarAlgebraB.Presentation.partitionFunction_true_eq_of_linearForm`: the partition function
  from a linear form that is one on the unit.
-/

universe u v w

namespace PlanarAlgebraB

namespace Presentation

variable {K : Type w} {L : ℕ → Type u} {P : ℕ → Type v} [CommRing K] [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- When the closed networks are multiples of the empty one and a linear form takes the value
one on it, the partition function on networks with unshaded outer region is that form. -/
theorem partitionFunction_false_eq_of_linearForm (Φ : Presentation K L P incl)
    (h0 : ∀ X : P 0, ∃ c : K, algebraMap K (P 0) c = X) (Z : P 0 →ₗ[K] K) (hZ : Z 1 = 1)
    (y : MonoidAlgebra K (TangleB L false 0 0)) :
    Φ.partitionFunction false y = Z (Φ.toFun 0 y) := by
  obtain ⟨c, hc⟩ := h0 (Φ.toFun 0 y)
  have hZa : ∀ d : K, Z (algebraMap K (P 0) d) = d := fun d => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hZ, smul_eq_mul, mul_one]
  have hex : ∃! c : K, algebraMap K (P 0) c = Φ.toFun 0 y :=
    ⟨c, hc, fun d hd => by rw [← hZa d, hd, ← hc, hZa]⟩
  rw [Presentation.partitionFunction, dif_pos hex]
  conv_rhs => rw [← hex.exists.choose_spec, hZa]

/-- When the tangles on one string are multiples of the straight string and a linear form takes
the value one on it, the partition function on networks with shaded outer region is that form
on the network put on the right of a straight string. -/
theorem partitionFunction_true_eq_of_linearForm (Φ : Presentation K L P incl)
    (h1 : ∀ X : P 1, ∃ c : K, algebraMap K (P 1) c = X) (Z : P 1 →ₗ[K] K) (hZ : Z 1 = 1)
    (y : MonoidAlgebra K (TangleB L true 0 0)) :
    Φ.partitionFunction true y =
      Z (Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft y)) := by
  obtain ⟨c, hc⟩ := h1 (Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft y))
  have hZa : ∀ d : K, Z (algebraMap K (P 1) d) = d := fun d => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hZ, smul_eq_mul, mul_one]
  have hex : ∃! c : K, algebraMap K (P 1) c =
      Φ.toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft y) :=
    ⟨c, hc, fun d hd => by rw [← hZa d, hd, ← hc, hZa]⟩
  rw [Presentation.partitionFunction, dif_pos hex]
  conv_rhs => rw [← hex.exists.choose_spec, hZa]

end Presentation

namespace BMW

open Diagram

section Ring

variable {K : Type} [CommRing K] (a x : Kˣ)

/-- Adding a string on the right is injective on the algebras with at least one string: closing
the new string after multiplying by a box placed on the last two strings gives the element back,
up to the invertible factor `a`. -/
theorem incl_injective_succ (k : ℕ) :
    Function.Injective (Presented.incl K (relationsWithLoop a x) (k + 1)) := by
  refine (injective_iff_map_eq_zero _).2 fun X hX => ?_
  have h := Presented.closeRight_incl_mul_mul_incl K (relationsWithLoop a x) (k + 1) X 1
    (Presented.mk K _ (k + 2) (MonoidAlgebra.of K _
      (place (if k % 2 = 0 then Label.R else Label.Q) (k + 2) k)))
  rw [hX, zero_mul, zero_mul, map_zero, closeRight_place_pos, mul_one, mul_smul_comm, mul_one]
    at h
  have h' : ((a⁻¹ : Kˣ) : K) • ((a : K) • X) = 0 := by rw [← h, smul_zero]
  rwa [smul_smul, Units.inv_mul, one_smul] at h'

/-- The closed string is the value of a closed string times the empty network. -/
theorem mk_closeRight_one_eq :
    Presented.mk K (relationsWithLoop a x) 0
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1))) =
      BMWAlgebraB.delta a x • 1 := by
  rw [← Presented.closeRight_mk_of, map_one, map_one]
  exact closeRight_one a x 0

/-- The closed string with shaded outer region, on the right of a straight string, is the value
of a closed string times the straight string. -/
theorem mk_addStrandLeft_closeRight_one_eq :
    Presented.mk K (relationsWithLoop a x) 1 (MonoidAlgebra.of K _
        (TangleB.addStrandLeft (TangleB.closeRight (1 : TangleB Label true 1 1)))) =
      BMWAlgebraB.delta a x • 1 :=
  mk_loop_one a x (by decide)

/-- The relations with the value of a closed string present the algebras of the planar algebra,
with the maps that add a string on the right, as a general planar algebra as soon as these maps
are injective. -/
theorem exists_presentation
    (hinj : ∀ k, Function.Injective (Presented.incl K (relationsWithLoop a x) k)) :
    ∃ Φ : Presentation K Label (fun k => Presented K (relationsWithLoop a x) k)
        (Presented.incl K (relationsWithLoop a x)),
      ∀ k : ℕ, Φ.toFun k = Presented.mk K (relationsWithLoop a x) k :=
  ⟨{ toFun := fun k => Presented.mk K (relationsWithLoop a x) k
     surjective := fun k => Presented.mk_surjective K _ k
     incl_injective := hinj
     map_addStrand := fun k T => (Presented.incl_mk_of_tangle K _ k T).symm
     annular := fun j k A y hy => (Presented.mk_eq_zero_iff K _ k _).2
       (Presented.mapDomain_act_mem_relationSpan K _ A ((Presented.mk_eq_zero_iff K _ j y).1 hy)) },
    fun _ => rfl⟩

end Ring

section Field

variable {K : Type} [Field K]

/-- A subalgebra of an algebra of dimension one has dimension one. -/
theorem finrank_subalgebra_eq_one {A : Type*} [Ring A] [Algebra K A]
    (h : Module.finrank K A = 1) (B : Subalgebra K A) : Module.finrank K B = 1 := by
  have : Module.Finite K A := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have h1 : Module.finrank K B ≤ 1 := h ▸ Submodule.finrank_le (Subalgebra.toSubmodule B)
  have h2 : 0 < Module.finrank K B := Module.finrank_pos
  omega

/-- A surjective algebra map with a left inverse is bijective, and so is the left inverse. -/
theorem bijective_of_comp_eq_id {A B : Type*} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {ψ : A →ₐ[K] B} {φ : B →ₐ[K] A} (hψ : Function.Surjective ψ)
    (h : φ.comp ψ = AlgHom.id K A) : Function.Bijective ψ ∧ Function.Bijective φ := by
  have hl : Function.LeftInverse φ ψ := fun w => by
    rw [← AlgHom.comp_apply, h, AlgHom.id_apply]
  have hr : Function.RightInverse φ ψ := by
    intro p
    obtain ⟨w, rfl⟩ := hψ p
    rw [hl w]
  exact ⟨⟨hl.injective, hψ⟩, ⟨hr.injective, hl.surjective⟩⟩

variable {a x : Kˣ} {n : ℕ}

/-- The composite of the map of part (A) with a map that takes the placed boxes to the
generators and their inverses is the identity of the Birman–Murakami–Wenzl algebra. -/
theorem comp_eq_id_of_place
    {ψ : BMWAlgebraB K a x n →ₐ[K] Presented K (relationsWithLoop a x) n}
    {φ : Presented K (relationsWithLoop a x) n →ₐ[K] BMWAlgebraB K a x n}
    (hψ : ∀ i : Fin (n - 1), ψ (BMWAlgebraB.g a x i : BMWAlgebraB K a x n) =
      Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _
        (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) n i)))
    (hφ : ∀ i : Fin (n - 1),
      φ (Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _ (place Label.R n i))) =
          (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
            (BMWAlgebraB K a x n)ˣ) ∧
        φ (Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _ (place Label.Q n i))) =
          (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
            (BMWAlgebraB K a x n)ˣ)) :
    φ.comp ψ = AlgHom.id K (BMWAlgebraB K a x n) := by
  refine BMWAlgebraB.algHom_ext_g a x fun i => ?_
  rw [AlgHom.comp_apply, hψ i, AlgHom.id_apply]
  by_cases h : (i : ℕ) % 2 = 0
  · rw [if_pos h, (hφ i).1, if_pos h]
  · rw [if_neg h, (hφ i).2, if_neg h]

variable (a x)

/-- **The planar algebra BMW is the tower of Birman–Murakami–Wenzl algebras, from its parts.**
Given the surjections of part (A), the maps of part (C), and linear forms on the closed networks
and on the tangles with one string that compute a Kauffman invariant `Λ` of link diagrams, the
statement of Example 2.4 of Jones's Planar algebras I holds over every field. -/
theorem presented_bijective_bmwAlgebra_of_parts
    (hA : ∀ n : ℕ, ∃ ψ : BMWAlgebraB K a x n →ₐ[K] Presented K (relationsWithLoop a x) n,
      Function.Surjective ψ ∧ ∀ i : Fin (n - 1),
        ψ (BMWAlgebraB.g a x i : BMWAlgebraB K a x n) =
          Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _
            (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) n i)))
    (hC : ∀ n : ℕ, ∃ φ : Presented K (relationsWithLoop a x) n →ₐ[K] BMWAlgebraB K a x n,
      ∀ i : Fin (n - 1),
        φ (Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
              (BMWAlgebraB K a x n)ˣ) ∧
          φ (Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
              (BMWAlgebraB K a x n)ˣ))
    (Λ : PD → K) (hΛ : LinkPoly.IsKauffmanLambda a (x : K) Λ)
    (hZ : ∃ Z : Presented K (relationsWithLoop a x) 0 →ₗ[K] K,
      ∀ (w : List (Slice Label)) (h : Valid false 0 w 0),
        Z (Presented.mk K (relationsWithLoop a x) 0 (MonoidAlgebra.of K _ (TangleB.ofWord w h))) =
          if w = [] then 1 else BMWAlgebraB.delta a x * Λ (diagramOfWord w))
    (hZ' : ∃ Z : Presented K (relationsWithLoop a x) 1 →ₗ[K] K, Z 1 = 1 ∧
      ∀ (w : List (Slice Label)) (h : Valid true 0 w 0), w ≠ [] →
        Z (Presented.mk K (relationsWithLoop a x) 1
            (MonoidAlgebra.of K _ (TangleB.ofWord w h).addStrandLeft)) =
          BMWAlgebraB.delta a x * Λ (diagramOfWord w))
    (S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap K _ (((a : K) + ((a⁻¹ : Kˣ) : K)) / x - 1)⟩ (relations a x)) :
    (∀ n : ℕ,
      (∃! φ : Presented K S n →ₐ[K] BMWAlgebraB K a x n, ∀ i : Fin (n - 1),
        φ (Presented.mk K S n (MonoidAlgebra.of K _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
              (BMWAlgebraB K a x n)ˣ) ∧
          φ (Presented.mk K S n (MonoidAlgebra.of K _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
              (BMWAlgebraB K a x n)ˣ)) ∧
      (∀ φ : Presented K S n →ₐ[K] BMWAlgebraB K a x n, (∀ i : Fin (n - 1),
        φ (Presented.mk K S n (MonoidAlgebra.of K _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
              (BMWAlgebraB K a x n)ˣ) ∧
          φ (Presented.mk K S n (MonoidAlgebra.of K _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
              (BMWAlgebraB K a x n)ˣ)) → Function.Bijective φ) ∧
      Module.Finite K (Presented K S n) ∧
      Module.finrank K (Presented K S n) ≤ Nat.doubleFactorial (2 * n - 1)) ∧
    ∃ Φ : Presentation K Label (fun k => Presented K S k) (Presented.incl K S),
      (∀ k : ℕ, Φ.toFun k = Presented.mk K S k) ∧
      ((a : K) + ((a⁻¹ : Kˣ) : K) ≠ x → Φ.IsPlanar) ∧
      Module.finrank K (Presented K S 0) = 1 ∧
      Module.finrank K (Φ.straight 1 1) = 1 ∧
      ∃ Λ : Diagram.PD → K, LinkPoly.IsKauffmanLambda a (x : K) Λ ∧
        ∀ (s : Bool) (T : TangleB Label s 0 0), T ≠ 1 → ∀ D ∈ linkDiagrams T,
          Φ.partitionFunction s (MonoidAlgebra.of K _ T) =
            (((a : K) + ((a⁻¹ : Kˣ) : K)) / x - 1) * Λ D := by
  have hδ : ((a : K) + ((a⁻¹ : Kˣ) : K)) / x - 1 = BMWAlgebraB.delta a x := by
    rw [BMWAlgebraB.delta, div_eq_mul_inv, ← Units.val_inv_eq_inv_val]
  have hS' : S = relationsWithLoop a x := by
    rw [hS, hδ]
    rfl
  subst hS'
  have hAC : ∀ n : ℕ,
      ∃ (ψ : BMWAlgebraB K a x n →ₐ[K] Presented K (relationsWithLoop a x) n)
        (φ : Presented K (relationsWithLoop a x) n →ₐ[K] BMWAlgebraB K a x n),
      Function.Bijective ψ ∧ φ.comp ψ = AlgHom.id K _ ∧
      (∀ i : Fin (n - 1), ψ (BMWAlgebraB.g a x i : BMWAlgebraB K a x n) =
        Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _
          (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) n i))) ∧
      ∀ i : Fin (n - 1),
        φ (Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _ (place Label.R n i))) =
            (if (i : ℕ) % 2 = 0 then BMWAlgebraB.g a x i else (BMWAlgebraB.g a x i)⁻¹ :
              (BMWAlgebraB K a x n)ˣ) ∧
          φ (Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _ (place Label.Q n i))) =
            (if (i : ℕ) % 2 = 0 then (BMWAlgebraB.g a x i)⁻¹ else BMWAlgebraB.g a x i :
              (BMWAlgebraB K a x n)ˣ) := by
    intro n
    obtain ⟨ψ, hψs, hψ⟩ := hA n
    obtain ⟨φ, hφ⟩ := hC n
    have hid := comp_eq_id_of_place hψ hφ
    exact ⟨ψ, φ, (bijective_of_comp_eq_id hψs hid).1, hid, hψ, hφ⟩
  have hfin : ∀ n : ℕ, Module.finrank K (Presented K (relationsWithLoop a x) n) =
      Nat.doubleFactorial (2 * n - 1) := by
    intro n
    obtain ⟨ψ, -, hψ, -⟩ := hAC n
    rw [← BMWAlgebraB.finrank_eq a x n]
    exact (LinearEquiv.ofBijective ψ.toLinearMap hψ).finrank_eq.symm
  have hscal : ∀ n : ℕ, n ≤ 1 → ∀ X : Presented K (relationsWithLoop a x) n,
      ∃ c : K, algebraMap K _ c = X := by
    intro n hn X
    obtain ⟨ψ, -, hψ, -⟩ := hAC n
    obtain ⟨w, rfl⟩ := hψ.2 X
    obtain ⟨c, rfl⟩ := BMWAlgebraB.exists_algebraMap_eq_of_le_one a x hn w
    exact ⟨c, (ψ.commutes c).symm⟩
  have hf0 : Module.finrank K (Presented K (relationsWithLoop a x) 0) = 1 := by
    rw [hfin 0]
    rfl
  have hf1 : Module.finrank K (Presented K (relationsWithLoop a x) 1) = 1 := by
    rw [hfin 1]
    rfl
  have hnt0 : Nontrivial (Presented K (relationsWithLoop a x) 0) :=
    Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have hnt1 : Nontrivial (Presented K (relationsWithLoop a x) 1) :=
    Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have hinj : ∀ k, Function.Injective (Presented.incl K (relationsWithLoop a x) k) := by
    intro k
    rcases k with _ | k
    · refine (injective_iff_map_eq_zero _).2 fun X hX => ?_
      obtain ⟨c, rfl⟩ := hscal 0 (Nat.zero_le 1) X
      rw [AlgHom.commutes] at hX
      rw [(map_eq_zero_iff _ (algebraMap K (Presented K (relationsWithLoop a x) 1)).injective).1
        hX, map_zero]
    · exact incl_injective_succ a x k
  obtain ⟨Φ, hΦ⟩ := exists_presentation a x hinj
  obtain ⟨Z, hZ⟩ := hZ
  obtain ⟨Z', hZ'1, hZ'⟩ := hZ'
  have hZ1 : Z 1 = 1 := by
    have h := hZ [] rfl
    rw [if_pos rfl] at h
    rw [← h, ← map_one (Presented.mk K (relationsWithLoop a x) 0),
      ← map_one (MonoidAlgebra.of K (TangleB Label false 0 0))]
    rfl
  refine ⟨fun n => ?_, Φ, hΦ, ?_, hf0, finrank_subalgebra_eq_one hf1 _, Λ, hΛ, ?_⟩
  · obtain ⟨ψ, φ, hψ, hid, hψg, hφ⟩ := hAC n
    refine ⟨⟨φ, hφ, fun φ' hφ' => ?_⟩, fun φ' hφ' => ?_, ?_, (hfin n).le⟩
    · have hid' := comp_eq_id_of_place hψg hφ'
      refine AlgHom.ext fun p => ?_
      obtain ⟨w, rfl⟩ := hψ.2 p
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hid, hid']
    · exact (bijective_of_comp_eq_id hψ.2 (comp_eq_id_of_place hψg hφ')).2
    · have := BMWAlgebraB.finite a x n
      exact Module.Finite.of_surjective ψ.toLinearMap hψ.2
  · intro hne
    have hδ0 : BMWAlgebraB.delta a x ≠ 0 := by
      intro h0
      rw [← hδ, sub_eq_zero, div_eq_one_iff_eq x.ne_zero] at h0
      exact hne h0
    refine ⟨hf0, finrank_subalgebra_eq_one hf1 _, ?_, ?_⟩
    · rw [hΦ, mk_closeRight_one_eq]
      exact smul_ne_zero hδ0 one_ne_zero
    · rw [hΦ, mk_addStrandLeft_closeRight_one_eq]
      exact smul_ne_zero hδ0 one_ne_zero
  · intro s T hT D hD
    obtain ⟨w, h, rfl, rfl⟩ := hD
    have hw : w ≠ [] := by
      rintro rfl
      exact hT rfl
    rw [hδ]
    cases s
    · rw [Φ.partitionFunction_false_eq_of_linearForm (hscal 0 (Nat.zero_le 1)) Z hZ1, hΦ, hZ w h,
        if_neg hw]
    · rw [Φ.partitionFunction_true_eq_of_linearForm (hscal 1 le_rfl) Z' hZ'1, hΦ,
        MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
      exact hZ' w h hw

end Field

end BMW

end PlanarAlgebraB
