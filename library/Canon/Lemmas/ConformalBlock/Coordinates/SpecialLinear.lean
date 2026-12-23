/-
Conformal blocks of integrable modules of affine sl_N do not depend on the coordinates.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Transport
import Canon.Lemmas.ConformalBlock.Integrable.SpecialLinear
import Canon.Lemmas.ConformalBlock.Sugawara.SpecialLinear

/-!
# Changes of coordinate for affine `sl_N`

For the trace form of `sl_N` the Casimir is `2N`, so at a level `ℓ` with `ℓ + N ≠ 0` a highest
weight vector of an irreducible smooth module is an eigenvector of `L 0`: every change of variable
has an intertwiner and the conformal blocks do not depend on the local coordinates.

## Main results

* `LieAlgebra.AffineLaurent.exists_intertwiner_sl`.
* `CFT.nonempty_equiv_conformalBlocks_of_point_eq_sl`.
-/

open scoped TensorProduct Manifold ContDiff
open Module HahnSeries LaurentSeries

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

open SpecialLinear

variable {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : LevelModule hκ hκs ℓ M}

/-- **Changes of variable act on irreducible highest weight modules of affine `sl_N`** of level
`ℓ` with `ℓ + N ≠ 0`. -/
theorem exists_intertwiner_sl (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace)
    (hℓ : ℓ + ((n + 2 : ℕ) : ℂ) ≠ 0) (hsm : IsSmoothModule ρ) {v : M} (hv : v ≠ 0)
    (hpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
    (hupper : ∀ (i j : Fin (n + 2)) (h : i ≠ j), i < j →
      ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single i j h (1 : ℂ))) v = 0)
    (hweight : ∀ i : Fin (n + 1), ∃ c : ℂ, ρ.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle i.castSucc i.succ (1 : ℂ))) v = c • v)
    (hirr : ∀ T : Submodule ℂ M, (∀ u, ∀ w ∈ T, ρ.toLieHom u w ∈ T) → T = ⊥ ∨ T = ⊤)
    (σ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries ℂ)
    (hσ : ∀ N, ∀ f ∈ orderFrom ℂ N, σ f ∈ orderFrom ℂ N)
    (hσ1 : (σ (HahnSeries.single 1 1)).coeff 1 ≠ 0) :
    ∃ G : M ≃ₗ[ℂ] M, ∀ f x w, G (loopAction ρ f x w) = loopAction ρ (σ f) x (G w) := by
  classical
  obtain rfl : κ = (sl (Fin (n + 2)) ℂ).matrixTraceForm :=
    LinearMap.ext fun A => LinearMap.ext fun B => by
      rw [htr, LieSubalgebra.matrixTraceForm_apply]
  let b := Module.finBasis ℂ (sl (Fin (n + 2)) ℂ)
  set J := currents ρ hsm
  set R := J.mode 0
  have hone : (1 : LaurentSeries ℂ) = HahnSeries.single (0 : ℤ) 1 := rfl
  have hR : ∀ x y, R x * R y - R y * R x = R ⁅x, y⁆ := fun x y => by
    rw [J.commutator, add_zero, if_pos rfl, Int.cast_zero, zero_mul, zero_smul, add_zero]
  have hmode : ∀ m : ℤ, 0 < m → ∀ x, J.mode m x v = 0 := fun m hm x =>
    hpos _ x fun k hk => coeff_single_of_ne (by omega)
  have hdiag : ∀ i : Fin (n + 2), ∃ c : ℂ,
      R (slProjection (Matrix.single i i 1)) v = c • v := by
    intro i
    have hle : Submodule.span ℂ (Set.range fun j : Fin (n + 1) =>
        (singleSubSingle j.castSucc j.succ (1 : ℂ) : sl (Fin (n + 2)) ℂ)) ≤
        (Submodule.span ℂ {v}).comap ((LinearMap.applyₗ v).comp R) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := hweight j
      rw [hone] at hc
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    have hmem : slProjection (Matrix.single i i 1) ∈ diagonalPart (n + 2) := fun a b hab => by
      have h1 : Matrix.single i i (1 : ℂ) a b = 0 :=
        Matrix.single_apply_of_ne _ _ _ _ _ fun h => hab (h.1.symm.trans h.2)
      simp [slProjection, Matrix.one_apply_ne hab, h1]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle (diagonalPart_le_span_coroot hmem))
    exact ⟨c, hc.symm⟩
  choose l hl using hdiag
  have hup : ∀ i j : Fin (n + 2), i < j → R (slProjection (Matrix.single i j 1)) v = 0 := by
    intro i j hij
    have h := hupper i j hij.ne hij
    rw [hone] at h
    rwa [← slProjection_apply_sl (single i j hij.ne (1 : ℂ))] at h
  have hΔ := J.sugawara_zero_apply traceForm_nondegenerate b hκs (h := ((n + 2 : ℕ) : ℂ)) hmode
  rw [sum_apply_highestWeight R hR hup hl b, smul_smul] at hΔ
  exact exists_intertwiner_of_eigenvector hsm traceForm_nondegenerate b
    (fun y => sum_lie_lie_dualBasis_trace b y) hℓ hv hmode hΔ hirr σ hσ hσ1

end LieAlgebra.AffineLaurent

namespace CFT

open LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

variable {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- **Conformal blocks of affine `sl_N` do not depend on the coordinates**, for irreducible smooth
highest weight modules, as given by `exists_integrable_highestWeight_sl`. -/
theorem nonempty_equiv_conformalBlocks_of_point_eq_sl (P P' : InsertionData X ι)
    (hpt : ∀ i, P'.point i = P.point i) (ρ : ∀ i, LevelModule hκ hκs ℓ (H i))
    (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace)
    (hℓ : ℓ + ((n + 2 : ℕ) : ℂ) ≠ 0) (hsm : ∀ i, IsSmoothModule (ρ i)) (v : ∀ i, H i)
    (hv : ∀ i, v i ≠ 0)
    (hpos : ∀ i (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      (ρ i).toLieHom (loop hκ hκs (f ⊗ₜ x)) (v i) = 0)
    (hupper : ∀ i (a b : Fin (n + 2)) (h : a ≠ b), a < b →
      (ρ i).toLieHom (loop hκ hκs (1 ⊗ₜ single a b h (1 : ℂ))) (v i) = 0)
    (hweight : ∀ i (a : Fin (n + 1)), ∃ c : ℂ, (ρ i).toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle a.castSucc a.succ (1 : ℂ))) (v i) = c • v i)
    (hirr : ∀ i, ∀ T : Submodule ℂ (H i), (∀ u, ∀ w ∈ T, (ρ i).toLieHom u w ∈ T) →
      T = ⊥ ∨ T = ⊤) :
    Nonempty (conformalBlocks P' ρ ≃ₗ[ℂ] conformalBlocks P ρ) :=
  nonempty_equiv_conformalBlocks_of_point_eq P P' ρ hpt fun i σ hσ hσ1 =>
    exists_intertwiner_sl htr hℓ (hsm i) (hv i) (hpos i) (hupper i) (hweight i) (hirr i) σ hσ hσ1

end CFT
