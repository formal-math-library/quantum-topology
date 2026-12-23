/-
The cup product of singular cocycles is commutative up to sign and a coboundary.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.SingularCohomology.Reversal

/-!
# Graded commutativity of the cup product of singular cochains

The cup product of singular cochains is not commutative, but it is commutative up to the sign
`(-1) ^ (p q)` and a coboundary on cocycles of degrees `p` and `q`.  The proof is the classical
one: reversing the vertices of the singular simplices, with the sign `(-1) ^ (n (n + 1) / 2)` in
degree `n`, is homotopic to the identity on cochains, and it takes the product of `φ` and `ψ` to
`(-1) ^ (p q)` times the product of the reversals of `ψ` and of `φ`, since the front face of a
reversed simplex is the reversed back face.

## Main statements

* `AlgebraicTopology.reversal_cochainCupAux`: the reversal of a product of cochains.
* `AlgebraicTopology.cochainCupAux_sub_mem_singularCoboundaries`: for cocycles `φ` and `ψ` of
  degrees `p` and `q`, the cochain `φ ⌣ ψ - (-1) ^ (p q) • ψ ⌣ φ` is a coboundary.
* `AlgebraicTopology.cochainCup_sub_mem_singularCoboundaries`: the same for two cocycles of the
  same degree, in terms of `AlgebraicTopology.cochainCup`.
-/

open CategoryTheory Simplicial Opposite

universe u v v' v'' w

namespace AlgebraicTopology

open SingularSimplex

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The front `p`-face of a singular simplex is its pull-back along the identity of the
vertices `0, …, p`. -/
theorem map_frontFace_eq_pull (p n : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).map (frontFace p n).op s = pull p id s :=
  rfl

/-- The back `q`-face of a singular `n`-simplex is its pull-back along the function that takes
the vertex `k` to the vertex `n - (q - k)`. -/
theorem map_backFace_eq_pull (q n : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).map (backFace q n).op s =
      pull q (fun k => n - (q - k)) s := by
  rw [map_eq_reindex, pull]
  congr 1
  funext i
  apply Fin.ext
  rw [clamp_val, backFace_val]
  omega

/-- The front `p`-face of a reversed singular `(p + q)`-simplex is the reversed back `p`-face. -/
theorem map_frontFace_pull_rev (p q : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + q⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).map (frontFace p (p + q)).op (pull (p + q) (rev (p + q)) s) =
      pull p (rev p) ((TopCat.toSSet.obj (TopCat.of X)).map (backFace p (p + q)).op s) := by
  rw [map_frontFace_eq_pull, map_backFace_eq_pull,
    pull_pull (fun k hk => by simp only [id]; omega),
    pull_pull (fun k hk => by simp only [rev]; omega)]
  exact pull_congr (fun k hk => by simp only [Function.comp_apply, rev, id]; omega) s

/-- The back `q`-face of a reversed singular `(p + q)`-simplex is the reversed front `q`-face. -/
theorem map_backFace_pull_rev (p q : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + q⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).map (backFace q (p + q)).op (pull (p + q) (rev (p + q)) s) =
      pull q (rev q) ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace q (p + q)).op s) := by
  rw [map_frontFace_eq_pull, map_backFace_eq_pull,
    pull_pull (fun k hk => by omega),
    pull_pull (fun k hk => by simp only [rev]; omega)]
  exact pull_congr (fun k hk => by simp only [Function.comp_apply, rev, id]; omega) s

/-- **The reversal of a cup product of singular cochains**: for a `p`-cochain `φ` and a
`q`-cochain `ψ`, the reversal of `φ ⌣ ψ` is `(-1) ^ (p q)` times the product of the reversal of
`ψ` and the reversal of `φ`, for the pairing of the coefficients with its arguments swapped. -/
theorem reversal_cochainCupAux (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ) (φ : singularCochain X A p)
    (ψ : singularCochain X B q) :
    reversal (p + q) (cochainCupAux m p q (p + q) φ ψ) =
      (-1 : ℤ) ^ (p * q) •
        cochainCupAux m.flip q p (p + q) (reversal q ψ) (reversal p φ) := by
  funext s
  rw [reversal, cochainCupAux_apply, map_frontFace_pull_rev, map_backFace_pull_rev, Pi.smul_apply,
    cochainCupAux_apply, LinearMap.flip_apply, reversal, reversal, map_zsmul, map_zsmul,
    LinearMap.smul_apply, smul_smul, smul_smul, revSign_add]
  congr 1
  ring

/-- A product of singular cochains, in the degree that is the sum of their degrees, is a
coboundary when the first factor is a coboundary and the second factor is a cocycle. -/
theorem cochainCupAux_mem_singularCoboundaries_left (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ singularCoboundariesB R X A p) (hψ : ψ ∈ singularCocyclesB R X B q) (N : ℕ)
    (hN : N = p + q) : cochainCupAux m p q N φ ψ ∈ singularCoboundariesB R X C N := by
  subst hN
  exact cochainCup_mem_singularCoboundaries_left m hφ hψ

/-- A product of singular cochains, in the degree that is the sum of their degrees, is a
coboundary when the first factor is a cocycle and the second factor is a coboundary. -/
theorem cochainCupAux_mem_singularCoboundaries_right (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ singularCocyclesB R X A p) (hψ : ψ ∈ singularCoboundariesB R X B q) (N : ℕ)
    (hN : N = p + q) : cochainCupAux m p q N φ ψ ∈ singularCoboundariesB R X C N := by
  subst hN
  exact cochainCup_mem_singularCoboundaries_right m hφ hψ

/-- **The cup product of singular cocycles is commutative up to sign and a coboundary**: for
cocycles `φ` and `ψ` of degrees `p` and `q`, the cochain `φ ⌣ ψ - (-1) ^ (p q) • ψ ⌣ φ` of
degree `p + q` is a coboundary.  The second product is taken for the pairing of the coefficients
with its arguments swapped. -/
theorem cochainCupAux_sub_mem_singularCoboundaries (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ singularCocyclesB R X A p) (hψ : ψ ∈ singularCocyclesB R X B q) :
    cochainCupAux m p q (p + q) φ ψ - (-1 : ℤ) ^ (p * q) • cochainCupAux m.flip q p (p + q) ψ φ ∈
      singularCoboundariesB R X C (p + q) := by
  have hχ : cochainCupAux m p q (p + q) φ ψ ∈ singularCocyclesB R X C (p + q) :=
    cochainCup_mem_singularCocycles m hφ hψ
  have h1 := reversal_sub_mem_singularCoboundaries hχ
  rw [reversal_cochainCupAux] at h1
  have h2 : cochainCupAux m.flip q p (p + q) (reversal q ψ) (reversal p φ) -
      cochainCupAux m.flip q p (p + q) ψ φ ∈ singularCoboundariesB R X C (p + q) := by
    have e : cochainCupAux m.flip q p (p + q) (reversal q ψ) (reversal p φ) -
        cochainCupAux m.flip q p (p + q) ψ φ =
        cochainCupAux m.flip q p (p + q) (reversal q ψ) (reversal p φ - φ) +
          cochainCupAux m.flip q p (p + q) (reversal q ψ - ψ) φ := by
      rw [map_sub, map_sub, LinearMap.sub_apply]
      abel
    rw [e]
    exact Submodule.add_mem _
      (cochainCupAux_mem_singularCoboundaries_right m.flip (reversal_mem_singularCocycles hψ)
        (reversal_sub_mem_singularCoboundaries hφ) _ (Nat.add_comm p q))
      (cochainCupAux_mem_singularCoboundaries_left m.flip
        (reversal_sub_mem_singularCoboundaries hψ) hφ _ (Nat.add_comm p q))
  have e : cochainCupAux m p q (p + q) φ ψ -
      (-1 : ℤ) ^ (p * q) • cochainCupAux m.flip q p (p + q) ψ φ =
      (-1 : ℤ) ^ (p * q) • (cochainCupAux m.flip q p (p + q) (reversal q ψ) (reversal p φ) -
        cochainCupAux m.flip q p (p + q) ψ φ) -
      ((-1 : ℤ) ^ (p * q) • cochainCupAux m.flip q p (p + q) (reversal q ψ) (reversal p φ) -
        cochainCupAux m p q (p + q) φ ψ) := by
    rw [smul_sub]
    abel
  rw [e]
  exact Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ _ h2) h1

/-- **The cup product of two singular cocycles of the same degree `k` is commutative up to the
sign `(-1) ^ (k k)` and a coboundary.**  The second product is taken for the pairing of the
coefficients with its arguments swapped. -/
theorem cochainCup_sub_mem_singularCoboundaries (m : A →ₗ[R] B →ₗ[R] C) {k : ℕ}
    {φ : singularCochain X A k} {ψ : singularCochain X B k}
    (hφ : φ ∈ singularCocyclesB R X A k) (hψ : ψ ∈ singularCocyclesB R X B k) :
    cochainCup m k k φ ψ - (-1 : ℤ) ^ (k * k) • cochainCup m.flip k k ψ φ ∈
      singularCoboundariesB R X C (k + k) :=
  cochainCupAux_sub_mem_singularCoboundaries m hφ hψ

end AlgebraicTopology
