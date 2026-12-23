/-
The cup pairing of an oriented manifold on cohomology classes.
-/
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.Duality.PairingCohomology
import Canon.Lemmas.Duality.Oriented.CupPairingInvariance
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.Duality.Oriented.PairingCohomology.Basic

/-!
# The cup pairing of an oriented manifold on cohomology classes

Let `M` be a Hausdorff manifold of dimension `n` with an orientation `O` on chains
(`AlgebraicTopology.IsOrientation`) and `j + q = n`.  The cup pairing of cochains
(`AlgebraicTopology.Oriented.cupPairing`) on the whole manifold induces a bilinear map

`AlgebraicTopology.Oriented.cohomologyCupPairing hO hjq : H^j(M; ℚ) → H_c^q(M; ℚ) → ℚ`,

where `H^j(M; ℚ)` is `AlgebraicTopology.singularCohomologyB ℚ M ℚ j` and the cohomology with
compact support `H_c^q(M; ℚ)` is the subquotient of the cocycles with compact support by the
coboundaries of the cochains with compact support.  This file is Poincaré duality
(`AlgebraicTopology.Oriented.isPoincareDualityOn_univ`) in terms of classes: for `n ≠ 0` the
pairing identifies `H^j(M; ℚ)` with the dual of `H_c^q(M; ℚ)`, and it is invariant under the
homeomorphisms of `M` which preserve the orientation.

## Main definitions

* `AlgebraicTopology.Oriented.cocycleCupPairing`: the cup pairing as a bilinear map on cocycles
  and cocycles with compact support.
* `AlgebraicTopology.Oriented.cohomologyCupPairing`: the induced bilinear map on classes.

## Main statements

* `AlgebraicTopology.Oriented.cohomologyCupPairing_injective`,
  `AlgebraicTopology.Oriented.cohomologyCupPairing_surjective`: the map from `H^j(M; ℚ)` to the
  dual of `H_c^q(M; ℚ)` is bijective.
* `AlgebraicTopology.Oriented.cohomologyCupPairing_map`: invariance under the homeomorphisms
  whose inverse carries the orientation to itself.
* `AlgebraicTopology.Oriented.exists_cohomologyCupPairing_of_isLocalHomeomorph`: a manifold
  which covers an oriented one carries such a pairing, invariant under the deck
  transformations.
-/

open Set Submodule

noncomputable section

namespace AlgebraicTopology

namespace Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- **The cup pairing on classes**, for a Hausdorff oriented manifold `M` and `j + q = n`:
the bilinear map from the rational cohomology of `M` of degree `j` and the cohomology with
compact support of degree `q`, the subquotient of the cocycles with compact support by the
coboundaries of the cochains with compact support, which sends the classes of `ψ` and `φ` to the
cup pairing of `ψ` and `φ`. -/
def cohomologyCupPairing (hO : IsOrientation O) {j q : ℕ} (hjq : j + q = n) :
    singularCohomologyB ℚ M ℚ j →ₗ[ℚ]
      Subquotient (compactSupportCocycles (univ : Set M) q)
        (compactSupportCoboundaries univ q) →ₗ[ℚ] ℚ :=
  (cocycleCupPairing hO hjq).liftQ₂ _ _
    (fun ψ hψ => by
      ext φ
      exact cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_univ hjq
        (by rw [coboundariesOn_univ]; exact hψ) φ.2)
    (fun φ hφ => by
      ext ψ
      exact cupPairing_eq_zero_of_mem_compactSupportCoboundaries hO isOpen_univ hjq
        (by rw [cocyclesOn_univ]; exact ψ.2) hφ)

/-- The cup pairing of the classes of a cocycle `ψ` and of a cocycle `φ` with compact support is
the cup pairing of `ψ` and `φ`. -/
theorem cohomologyCupPairing_mk (hO : IsOrientation O) {j q : ℕ} (hjq : j + q = n)
    {ψ : singularCochain M ℚ j} (hψ : ψ ∈ singularCocyclesB ℚ M ℚ j)
    {φ : singularCochain M ℚ q} (hφ : φ ∈ compactSupportCocycles (univ : Set M) q) :
    cohomologyCupPairing hO hjq (Subquotient.mk hψ) (Subquotient.mk hφ) = cupPairing O univ ψ φ :=
  rfl

/-- **Poincaré duality, on classes: the cup pairing detects the cohomology.**  For a Hausdorff
oriented manifold `M` of dimension `n ≠ 0` and `j + q = n`, a class of `H^j(M; ℚ)` whose cup pairing
with every class of the cohomology with compact support of degree `q` vanishes is zero. -/
theorem cohomologyCupPairing_injective (hO : IsOrientation O) (hn : n ≠ 0) {j q : ℕ}
    (hjq : j + q = n) : Function.Injective (cohomologyCupPairing hO hjq) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨ψ, hψ, rfl⟩ := Subquotient.exists_mk x
  refine (Subquotient.mk_eq_zero_iff hψ).2 ?_
  rw [← coboundariesOn_univ]
  refine (isPoincareDualityOn_univ hO hn).mem_coboundariesOn
    (by rw [cocyclesOn_univ]; exact hψ) fun q' hq' φ hφ => ?_
  obtain rfl : q' = q := by omega
  rw [← cohomologyCupPairing_mk hO hjq hψ hφ, hx, LinearMap.zero_apply]

/-- **Poincaré duality, on classes: every functional is a cup pairing.**  For a Hausdorff oriented
manifold `M` of dimension `n ≠ 0` and `j + q = n`, every linear functional on the cohomology with
compact support of degree `q` is the cup pairing with a class of `H^j(M; ℚ)`. -/
theorem cohomologyCupPairing_surjective (hO : IsOrientation O) (hn : n ≠ 0) {j q : ℕ}
    (hjq : j + q = n) : Function.Surjective (cohomologyCupPairing hO hjq) := by
  intro l
  -- extend the functional from the cocycles with compact support to all cochains
  obtain ⟨l', hl'⟩ := LinearMap.exists_extend
    (l ∘ₗ ((compactSupportCoboundaries (univ : Set M) q).submoduleOf
      (compactSupportCocycles univ q)).mkQ)
  have hl'' : ∀ (φ : singularCochain M ℚ q) (hφ : φ ∈ compactSupportCocycles (univ : Set M) q),
      l' φ = l (Subquotient.mk hφ) := fun φ hφ => LinearMap.congr_fun hl' ⟨φ, hφ⟩
  obtain ⟨ψ, hψ, h⟩ := (isPoincareDualityOn_univ hO hn).exists_cupPairing_eq (j := j) hjq l'
    fun φ hφ => by
      have hφZ := compactSupportCoboundaries_le_compactSupportCocycles univ q hφ
      rw [LinearMap.mem_ker, hl'' φ hφZ, (Subquotient.mk_eq_zero_iff hφZ).2 hφ, map_zero]
  rw [cocyclesOn_univ] at hψ
  refine ⟨Subquotient.mk hψ, LinearMap.ext fun y => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk y
  rw [cohomologyCupPairing_mk, h φ hφ, hl'' φ hφ]

/-- **The cup pairing on classes is invariant under orientation preserving homeomorphisms.**
Let `f` be a homeomorphism of a Hausdorff oriented manifold `M` whose inverse carries the
orientation to itself, for instance a deck transformation of a covering of an oriented manifold,
for the pulled-back orientation.  The cup pairing of the pull-backs along `f` of two classes is
the cup pairing of the classes. -/
theorem cohomologyCupPairing_map (hO : IsOrientation O) {j q : ℕ} (hjq : j + q = n)
    (f : M ≃ₜ M) (hf : MapsOrientation (f.symm : C(M, M)) O O)
    (x : singularCohomologyB ℚ M ℚ j)
    (y : Subquotient (compactSupportCocycles (univ : Set M) q)
      (compactSupportCoboundaries univ q)) :
    cohomologyCupPairing hO hjq (singularCohomologyB.map ℚ ℚ j (f : C(M, M)) x)
      (compactSupportCohomologyMap q f y) = cohomologyCupPairing hO hjq x y := by
  obtain ⟨ψ, hψ, rfl⟩ := Subquotient.exists_mk x
  obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk y
  rw [compactSupportCohomologyMap_mk, cohomologyCupPairing_mk hO hjq hψ hφ]
  exact cupPairing_singularCochainMap hO hO f hf isOpen_univ hjq
    (by rw [cocyclesOn_univ]; exact hψ) hφ

/-- **Duality on a space étale over an oriented manifold.**  Let `p : E → B` be a local
homeomorphism of a Hausdorff space `E` to a manifold `B` of dimension `n ≠ 0` with an orientation
`O`, for instance a covering map.  Then there are bilinear pairings of the rational cohomology of
`E` of degree `j` and the cohomology with compact support of degree `q`, for `j + q = n`, which
identify the former with the dual of the latter and are invariant under the homeomorphisms of `E`
over `B`: the cup pairings of `E` for the orientation pulled back along `p`. -/
theorem exists_cohomologyCupPairing_of_isLocalHomeomorph (hn : n ≠ 0) {B : Type}
    [TopologicalSpace B] [T1Space B] {O : singularChain B n → B → Prop} (hO : IsOrientation O)
    {p : M → B} (hp : IsLocalHomeomorph p) :
    ∃ P : ∀ j q, j + q = n → singularCohomologyB ℚ M ℚ j →ₗ[ℚ]
        Subquotient (compactSupportCocycles (univ : Set M) q)
          (compactSupportCoboundaries univ q) →ₗ[ℚ] ℚ,
      (∀ j q h, Function.Injective (P j q h)) ∧ (∀ j q h, Function.Surjective (P j q h)) ∧
      ∀ f : M ≃ₜ M, (∀ x, p (f x) = p x) → ∀ j q h x y,
        P j q h (singularCohomologyB.map ℚ ℚ j (f : C(M, M)) x)
          (compactSupportCohomologyMap q f y) = P j q h x y := by
  have hp' : IsLocalHomeomorph (⟨p, hp.continuous⟩ : C(M, B)) := hp
  have hO' := hO.pullback hp'
  refine ⟨fun _ _ h => cohomologyCupPairing hO' h,
    fun _ _ h => cohomologyCupPairing_injective hO' hn h,
    fun _ _ h => cohomologyCupPairing_surjective hO' hn h,
    fun f hf _ _ h x y => cohomologyCupPairing_map hO' h f ?_ x y⟩
  refine mapsOrientation_pullbackOrientation_of_comp_eq (g := (f.symm : C(M, M)))
    f.symm.injective f.symm.isOpenMap fun x => ?_
  have h1 := hf (f.symm x)
  rw [f.apply_symm_apply] at h1
  exact h1.symm

end Oriented

end AlgebraicTopology
