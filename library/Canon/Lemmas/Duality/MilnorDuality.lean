/-
Milnor's duality theorem for a space with a shift that is étale over Euclidean space.
-/
import Canon.Lemmas.Duality.MilnorShift.Equiv
import Canon.Lemmas.Duality.PairingCohomology
import Canon.Lemmas.Duality.ShiftDuality

/-!
# Duality on a space with a shift

Let `E` be a space with a shift (`AlgebraicTopology.MilnorShift.ShiftData`): a homeomorphism
`τ`, a height function raised by `τ` and a family of supports, such that the cochains with
bounded support are the cochains with compact support.  The example in view is an infinite
cyclic cover of the complement of a compact set `Z` of a closed manifold, with its deck
transformation.  Let `E` carry a duality of dimension `n`: pairings of the rational cohomology of
degree `j` with the cohomology with compact support of degree `q`, for `j + q = n`, which
identify the former with the dual of the latter and are invariant under `τ`; for an oriented
manifold and an orientation-preserving `τ` this is the cup pairing
`AlgebraicTopology.Oriented.cohomologyCupPairing`.

Suppose that the rational cohomology of `E` is finite dimensional in every degree, that `τ - 1`
is bijective on it in positive degrees, and that a power of `τ - 1` kills, on representatives,
the kernel and the cokernel of the map from the cohomology with supports in the family to the
cohomology of `E`.  Then

* `AlgebraicTopology.MilnorShift.ShiftData.exists_pairing_singularCohomologyB`: for
  `q, q' ≥ 1` with `q + q' + 1 = n` the cohomology groups of degrees `q` and `q'` are in perfect
  duality, by a pairing invariant under `τ`;
* `AlgebraicTopology.MilnorShift.ShiftData.subsingleton_singularCohomologyB`: the cohomology of
  degree `n - 1` vanishes, if `τ` acts trivially in degree `0`.

The proof passes from representatives to classes (`Submodule.Subquotient`) and applies the
linear algebra of `Canon.Lemmas.Duality.ShiftDuality` to the given duality and Milnor's shift
(`AlgebraicTopology.MilnorShift.ShiftData.exists_linearEquiv_compactSupport`).
-/

open Submodule Polynomial

namespace AlgebraicTopology.MilnorShift

universe u v w

/-- The coboundaries of a family of cochains are coboundaries. -/
theorem coboundariesOf_le_singularCoboundariesB {R : Type w} [CommRing R] {X : Type u}
    [TopologicalSpace X] {A : Type v} [AddCommGroup A] [Module R A]
    (C : ∀ k, Submodule R (singularCochain X A k)) (k : ℕ) :
    coboundariesOf C k ≤ singularCoboundariesB R X A k := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rintro _ ⟨γ, -, rfl⟩
    exact ⟨γ, rfl⟩

namespace ShiftData

variable {E : Type} [TopologicalSpace E] (D : ShiftData E)

/-- The rational cohomology of a space with a shift with supports in the family of supports: the
cocycles supported in a member of the family modulo the coboundaries of the cochains supported
in a member of the family. -/
abbrev properCohomology (k : ℕ) : Type :=
  Subquotient (D.proper ℚ ℚ k ⊓ LinearMap.ker (singularCoboundary ℚ E ℚ k))
    (coboundariesOf (D.proper ℚ ℚ) k)

/-- The endomorphism of the cohomology with supports in the family induced by the pull-back
along the shift. -/
noncomputable def properCohomologyMap (k : ℕ) : Module.End ℚ (D.properCohomology k) :=
  Subquotient.map (singularCochainMap ℚ ℚ k (D.τ : C(E, E)))
    (fun _ h => D.singularCochainMap_mem_proper_inf_ker _ (fun _ => rfl) h)
    (fun _ _ h => D.singularCochainMap_mem_coboundariesOf_proper _ (fun _ => rfl) h)

/-- The comparison map from the cohomology with supports in the family to the cohomology of the
space. -/
noncomputable def properCohomologyToCohomology (k : ℕ) :
    D.properCohomology k →ₗ[ℚ] singularCohomologyB ℚ E ℚ k :=
  Subquotient.map LinearMap.id (fun _ hφ => (Submodule.mem_inf.1 hφ).2)
    (fun _ _ hφ => coboundariesOf_le_singularCoboundariesB _ k hφ)

/-- The comparison map commutes with the pull-backs along the shift. -/
theorem properCohomologyToCohomology_map (k : ℕ) (x : D.properCohomology k) :
    D.properCohomologyToCohomology k (D.properCohomologyMap k x) =
      singularCohomologyB.map ℚ ℚ k (D.τ : C(E, E)) (D.properCohomologyToCohomology k x) := by
  obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk x
  rfl

variable {D}

/-- If a power of `τ - 1` sends the cochains of the family that are coboundaries to coboundaries
of the family, a power of `τ - 1` kills the kernel of the comparison map. -/
theorem exists_pow_sub_one_eq_zero {m : ℕ}
    (hker : ∀ (q : ℕ) (φ : singularCochain E ℚ q), φ ∈ D.proper ℚ ℚ q →
      φ ∈ singularCoboundariesB ℚ E ℚ q →
      ((singularCochainMap ℚ ℚ q (D.τ : C(E, E)) - 1) ^ m) φ ∈ coboundariesOf (D.proper ℚ ℚ) q)
    (k : ℕ) (x : D.properCohomology k) (hx : D.properCohomologyToCohomology k x = 0) :
    ∃ m' : ℕ, ((D.properCohomologyMap k - 1) ^ m') x = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk x
  have hφB : φ ∈ singularCoboundariesB ℚ E ℚ k :=
    (Subquotient.mk_eq_zero_iff (Z := singularCocyclesB ℚ E ℚ k)
      (B := singularCoboundariesB ℚ E ℚ k) (Submodule.mem_inf.1 hφ).2).1 hx
  exact ⟨m, (Subquotient.pow_sub_one_map_mk _ _ _ m hφ).trans
    ((Subquotient.mk_eq_zero_iff _).2 (hker k φ (Submodule.mem_inf.1 hφ).1 hφB))⟩

/-- If a power of `τ - 1` sends every cocycle to a cocycle of the family, up to a coboundary, a
power of `τ - 1` sends every class into the range of the comparison map. -/
theorem exists_pow_sub_one_mem_range {m : ℕ}
    (hcoker : ∀ (q : ℕ) (ψ : singularCochain E ℚ q), singularCoboundary ℚ E ℚ q ψ = 0 →
      ∃ ψ' ∈ D.proper ℚ ℚ q, singularCoboundary ℚ E ℚ q ψ' = 0 ∧
        ((singularCochainMap ℚ ℚ q (D.τ : C(E, E)) - 1) ^ m) ψ - ψ' ∈
          singularCoboundariesB ℚ E ℚ q)
    (k : ℕ) (y : singularCohomologyB ℚ E ℚ k) :
    ∃ m' : ℕ, ((singularCohomologyB.map ℚ ℚ k (D.τ : C(E, E)) - 1 :
      Module.End ℚ (singularCohomologyB ℚ E ℚ k)) ^ m') y ∈
        LinearMap.range (D.properCohomologyToCohomology k) := by
  obtain ⟨ψ, hψ, rfl⟩ := Subquotient.exists_mk (Z := singularCocyclesB ℚ E ℚ k)
    (B := singularCoboundariesB ℚ E ℚ k) y
  obtain ⟨ψ', hψ', hδ', hdiff⟩ := hcoker k ψ (mem_singularCocycles_iff.1 hψ)
  have hmem : ψ' ∈ D.proper ℚ ℚ k ⊓ LinearMap.ker (singularCoboundary ℚ E ℚ k) :=
    Submodule.mem_inf.2 ⟨hψ', LinearMap.mem_ker.2 hδ'⟩
  refine ⟨m, Subquotient.mk hmem, ?_⟩
  have h1 := Subquotient.pow_sub_one_map_mk (B := singularCoboundariesB ℚ E ℚ k)
    (singularCochainMap ℚ ℚ k (D.τ : C(E, E)))
    (fun φ hφ => (singularCocycleMap ℚ ℚ k (D.τ : C(E, E)) ⟨φ, hφ⟩).2)
    (fun φ hφ hB => singularCoboundaries_le_comap_singularCocycleMap ℚ ℚ k (D.τ : C(E, E))
      (show (⟨φ, hφ⟩ : singularCocyclesB ℚ E ℚ k) ∈ _ from hB)) m hψ
  refine Eq.trans ?_ h1.symm
  exact ((Subquotient.mk_eq_mk_iff _ _).2 hdiff).symm

variable (D)

/-- **Milnor's shift on classes.**  On a space with a shift whose cochains with bounded support
are the cochains with compact support: if the classes of degrees `q` and `q + 1` with supports
in the family and with compact support are killed by non-zero polynomials in the pull-back along
`τ`, the cohomology with supports in the family in degree `q` is isomorphic to the cohomology
with compact support in degree `q + 1`, compatibly with the pull-backs along `τ`. -/
theorem exists_linearEquiv_properCohomology
    (hDb : ∀ k, D.bounded ℚ ℚ k = compactSupportCochains Set.univ k) (q : ℕ)
    (hU : ∀ k, k = q ∨ k = q + 1 → ∀ x : D.properCohomology k,
      ∃ a : ℚ[X], a ≠ 0 ∧ aeval (D.properCohomologyMap k) a x = 0)
    (hW : ∀ k, k = q ∨ k = q + 1 →
      ∀ y : Subquotient (compactSupportCocycles (Set.univ : Set E) k)
        (compactSupportCoboundaries Set.univ k),
      ∃ a : ℚ[X], a ≠ 0 ∧ aeval (compactSupportCohomologyMap k D.τ) a y = 0) :
    ∃ e : D.properCohomology q ≃ₗ[ℚ] Subquotient (compactSupportCocycles (Set.univ : Set E) (q + 1))
        (compactSupportCoboundaries Set.univ (q + 1)),
      ∀ x, e (D.properCohomologyMap q x) = compactSupportCohomologyMap (q + 1) D.τ (e x) := by
  obtain ⟨e, he, -⟩ := D.exists_linearEquiv_compactSupport hDb (D.τ : C(E, E)) (fun _ => rfl)
    (fun _ _ h => D.singularCochainMap_mem_proper_inf_ker _ (fun _ => rfl) h)
    (fun _ _ _ h => D.singularCochainMap_mem_coboundariesOf_proper _ (fun _ => rfl) h)
    (fun _ => singularCochainMap_mem_compactSupportCocycles_univ D.τ)
    (fun _ φ _ hφ => singularCochainMap_mem_compactSupportCoboundaries_univ D.τ φ hφ) q hU hW
  exact ⟨e, he⟩

section Duality

variable {n : ℕ}
  {P : ∀ j q, j + q = n → singularCohomologyB ℚ E ℚ j →ₗ[ℚ]
    Subquotient (compactSupportCocycles (Set.univ : Set E) q)
      (compactSupportCoboundaries Set.univ q) →ₗ[ℚ] ℚ}
  (hPi : ∀ j q h, Function.Injective (P j q h)) (hPs : ∀ j q h, Function.Surjective (P j q h))
  (hPT : ∀ j q h x y, P j q h (singularCohomologyB.map ℚ ℚ j (D.τ : C(E, E)) x)
    (compactSupportCohomologyMap q D.τ y) = P j q h x y)
  (hDb : ∀ k, D.bounded ℚ ℚ k = compactSupportCochains Set.univ k)
  (hfin : ∀ k, Module.Finite ℚ (singularCohomologyB ℚ E ℚ k))
  (hT : ∀ k, 1 ≤ k → Function.Bijective
    (singularCohomologyB.map ℚ ℚ k (D.τ : C(E, E)) - 1 :
      Module.End ℚ (singularCohomologyB ℚ E ℚ k)))
  {m : ℕ}
  (hcoker : ∀ (q : ℕ) (ψ : singularCochain E ℚ q), singularCoboundary ℚ E ℚ q ψ = 0 →
    ∃ ψ' ∈ D.proper ℚ ℚ q, singularCoboundary ℚ E ℚ q ψ' = 0 ∧
      ((singularCochainMap ℚ ℚ q (D.τ : C(E, E)) - 1) ^ m) ψ - ψ' ∈
        singularCoboundariesB ℚ E ℚ q)
  (hker : ∀ (q : ℕ) (φ : singularCochain E ℚ q), φ ∈ D.proper ℚ ℚ q →
    φ ∈ singularCoboundariesB ℚ E ℚ q →
    ((singularCochainMap ℚ ℚ q (D.τ : C(E, E)) - 1) ^ m) φ ∈ coboundariesOf (D.proper ℚ ℚ) q)

include hPi hPs hPT hDb hfin hT hcoker hker in
/-- **Milnor's duality theorem, the pairing.**  Let `E` be a space with a shift `τ` whose
cochains with bounded support are the cochains with compact support, and let `P` be a duality
of dimension `n` on `E`: bilinear pairings of the rational cohomology of degree `j` and the
cohomology with compact support of degree `q`, for `j + q = n`, which identify the former with
the dual of the latter and are invariant under the pull-back along `τ`.  Suppose that the
rational cohomology of `E` is finite dimensional, that `τ - 1` is bijective on it in positive
degrees, and that a power of `τ - 1` sends every cocycle to a cocycle supported in a member of
the family of supports, up to a coboundary, and every coboundary supported in a member of the
family to the coboundary of a cochain supported in a member of the family.  Then for
`q, q' ≥ 1` with `q + q' + 1 = n` there is a bilinear pairing of the cohomology groups of
degrees `q` and `q'`, non-degenerate on both sides and invariant under the pull-back along
`τ`. -/
theorem exists_pairing_singularCohomologyB {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqn : q + q' + 1 = n) :
    ∃ β : singularCohomologyB ℚ E ℚ q →ₗ[ℚ] singularCohomologyB ℚ E ℚ q' →ₗ[ℚ] ℚ,
      Function.Injective β ∧ Function.Injective β.flip ∧
      ∀ x y, β (singularCohomologyB.map ℚ ℚ q (D.τ : C(E, E)) x)
        (singularCohomologyB.map ℚ ℚ q' (D.τ : C(E, E)) y) = β x y := by
  refine ShiftDuality.exists_pairing (V := fun k => singularCohomologyB ℚ E ℚ k)
    (W := fun k => Subquotient (compactSupportCocycles (Set.univ : Set E) k)
      (compactSupportCoboundaries Set.univ k))
    (U := fun k => D.properCohomology k)
    (T := fun k => singularCohomologyB.map ℚ ℚ k (D.τ : C(E, E)))
    (S := fun k => compactSupportCohomologyMap k D.τ) (R := fun k => D.properCohomologyMap k)
    (P := P) (ι := fun k => D.properCohomologyToCohomology k) hfin hT hPs hPT ?_ ?_ ?_ ?_ hPi hq
    hq' hqn
  · exact D.properCohomologyToCohomology_map
  · exact exists_pow_sub_one_eq_zero hker
  · exact exists_pow_sub_one_mem_range hcoker
  · exact fun q _ => D.exists_linearEquiv_properCohomology hDb q

include hPs hPT hDb hfin hT hcoker hker in
/-- **Milnor's duality theorem, the top degree.**  Under the hypotheses of
`ShiftData.exists_pairing_singularCohomologyB`, if moreover `τ` acts trivially on the cohomology
of degree `0`, the rational cohomology of `E` of degree `n - 1 ≥ 1` vanishes. -/
theorem subsingleton_singularCohomologyB
    (hT0 : singularCohomologyB.map ℚ ℚ 0 (D.τ : C(E, E)) = 1) {q : ℕ} (hq : 1 ≤ q)
    (hqn : q + 1 = n) : Subsingleton (singularCohomologyB ℚ E ℚ q) := by
  refine ShiftDuality.subsingleton (V := fun k => singularCohomologyB ℚ E ℚ k)
    (W := fun k => Subquotient (compactSupportCocycles (Set.univ : Set E) k)
      (compactSupportCoboundaries Set.univ k))
    (U := fun k => D.properCohomology k)
    (T := fun k => singularCohomologyB.map ℚ ℚ k (D.τ : C(E, E)))
    (S := fun k => compactSupportCohomologyMap k D.τ) (R := fun k => D.properCohomologyMap k)
    (P := P) (ι := fun k => D.properCohomologyToCohomology k) hfin hT hPs hPT ?_ ?_ ?_ ?_ hT0 hq
    hqn
  · exact D.properCohomologyToCohomology_map
  · exact exists_pow_sub_one_eq_zero hker
  · exact exists_pow_sub_one_mem_range hcoker
  · exact fun q _ => D.exists_linearEquiv_properCohomology hDb q

end Duality

end ShiftData

end AlgebraicTopology.MilnorShift
