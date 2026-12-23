/-
A counterexample to the construction of Ginzburg and Kazhdan with untwisted gluing.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.GluingCubic
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.NegatingPoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PrincipalTriple
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# The construction of Ginzburg and Kazhdan with untwisted gluing fails for `SL₃`

Gluing adds two comoment maps and takes the same group on both sides, without the Chevalley
involution.  So the cubics of two legs of `T*SL₃` are opposite, the gluings of `A 3` with `A 1`
make the cubics of each two legs of `A 3` opposite, and in `A 2` two points of the slice that a
point of the group carries to the negatives of one another would have equal cubics.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.not_exists_gluingAlgebras`: for `SL₃` no algebras glue
  into `T*G` as asked.
* `GarsideBaxter.MooreTachikawa.not_forall_exists_ginzburgKazhdan`: so the statement of
  `HamiltonianAlgebra.exists_ginzburgKazhdan` needs the involution.
-/

noncomputable section

open CategoryTheory HopfAlgebra ComplexAlgebraicGroup
open SlThree (Lie mat)
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

namespace SlThree

/-- For `SL₃` and a slice through `jordanSliceMatrix`, no algebras of one, two and three factors
with `A 1` the bundle of the slice and `A 2` that of `T*G` glue as asked. -/
theorem not_exists_gluingAlgebras {K : Set (Module.Dual ℂ Lie)}
    (hK : ∀ c, traceDual (jordanSliceMatrix c) ∈ K)
    (A : ∀ n : ℕ, HamiltonianAlgebra fun _ : Fin n ↦ specialLinear 3)
    (h₁ : ∃ S u, HamiltonianAlgebra.IsSliceBundle K S ∧ S.IsIsomorphicAlong (A 1) u)
    (h₂ : ∃ u, (A 2).IsCotangentAlong u) :
    ¬ ∀ i : Fin 3, ∃ u, HamiltonianAlgebra.IsGluingAlong (A 3) (A 1) (A 2) i 0 u := by
  intro hglue
  obtain ⟨S, u, hS, hiso⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  obtain ⟨φ, -, -, hφ⟩ := isomorphic_iff.mp hiso
  have hpoint : ∀ c, ∃ ψ : (A 1).carrier →ₐ[ℂ] ℂ,
      ∀ ξ, ψ (((A 1).action 0).comoment ξ) = traceDual (jordanSliceMatrix c) ξ := fun c ↦ by
    obtain ⟨ψ, hψ⟩ := exists_sliceBundle_point hS (hK c)
    refine ⟨ψ.comp φ.symm.toAlgHom, fun ξ ↦ ?_⟩
    rw [show (0 : Fin 1) = u () from Subsingleton.elim _ _]
    exact (congrArg ψ ((φ.symm_apply_eq).2 (hφ () ξ).symm)).trans (LinearMap.congr_fun hψ ξ)
  obtain ⟨ψ, hψ⟩ := hpoint 1
  obtain ⟨ψ', hψ'⟩ := hpoint (-1)
  obtain ⟨e₀, he₀⟩ := hglue 0
  obtain ⟨e₁, he₁⟩ := hglue 1
  obtain ⟨e₂, he₂⟩ := hglue 2
  have h02 := cubicMoment_add_mem he₁ (a := ⟨0, by decide⟩) (b := ⟨2, by decide⟩)
    (cubicMoment_isCotangentAlong hv (e₁.injective.ne (by simp))) ψ
  have h01 := cubicMoment_add_mem he₂ (a := ⟨0, by decide⟩) (b := ⟨1, by decide⟩)
    (cubicMoment_isCotangentAlong hv (e₂.injective.ne (by simp))) ψ'
  obtain ⟨g, hg⟩ := exists_negating_point
  let a : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
  let b : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
  have hab : e₀ (.inl a) ≠ e₀ (.inl b) := e₀.injective.ne (by simp [a, b])
  obtain ⟨χ, ha, hb⟩ := exists_cotangent_point hv hab (s := traceDual (jordanSliceMatrix 1))
    (t := traceDual (jordanSliceMatrix (-1))) (g := g) (by simpa using hg (-1)) (hg 1)
  have key := cubicMoment_eq_of_isGluingAlong he₀ (a := a) (b := b) χ (by
    refine (congrArg (· ∈ Ideal.span _) (add_sub_add_left_eq_sub _ _ _)).mp
      (sub_mem (Ideal.span_mono ?_ h01) (Ideal.span_mono ?_ h02))
    · rintro _ ⟨ξ, rfl⟩
      refine Or.inr ⟨ξ, ?_⟩
      dsimp only
      rw [show χ (((A 2).action (e₀ (.inl b))).comoment ξ) =
          -(traceDual (jordanSliceMatrix (-1)) ξ) from
        LinearMap.congr_fun hb ξ, hψ', map_neg, sub_neg_eq_add]
    · rintro _ ⟨ξ, rfl⟩
      refine Or.inl ⟨ξ, ?_⟩
      dsimp only
      rw [show χ (((A 2).action (e₀ (.inl a))).comoment ξ) =
          -(traceDual (jordanSliceMatrix 1) ξ) from
        LinearMap.congr_fun ha ξ, hψ, map_neg, sub_neg_eq_add])
  rw [ha, hb, cubicMoment_neg, cubicMoment_neg, cubicMoment_traceDual (trace_jordanSliceMatrix _),
    cubicMoment_traceDual (trace_jordanSliceMatrix _), det_jordanSliceMatrix,
    det_jordanSliceMatrix] at key
  norm_num at key

end SlThree

/-- The theorem of Ginzburg and Kazhdan with the identity in place of a Chevalley involution is
false: it fails for `SL₃` with the triple of the Jordan block. -/
theorem not_forall_exists_ginzburgKazhdan :
    ¬ ∀ (G : ComplexAlgebraicGroup) [ConnectedSpace (PrimeSpectrum G.functions)]
      [LieAlgebra.IsSemisimple ℂ (HopfAlgebra.PointDerivation ℂ G.functions)]
      (e h f : HopfAlgebra.PointDerivation ℂ G.functions)
      (hehf : ComplexAlgebraicGroup.IsPrincipalSl2Triple e h f),
      ∃ A : ∀ n : ℕ, HamiltonianAlgebra fun _ : Fin n ↦ G,
        (∀ n, 1 ≤ n → (A n).IsSymmetric) ∧
        (∃ S u, HamiltonianAlgebra.IsSliceBundle (ComplexAlgebraicGroup.kostantSlice hehf) S ∧
          S.IsIsomorphicAlong (A 1) u) ∧
        (∃ u, (A 2).IsCotangentAlong u) ∧
        (∀ m n, 1 ≤ m → 1 ≤ n → 3 ≤ m + n → ∀ (i : Fin m) (j : Fin n),
          ∃ u, HamiltonianAlgebra.IsGluingAlong (A m) (A n) (A (m + n - 2)) i j u) ∧
        ((∀ n, 1 ≤ n → Algebra.FiniteType ℂ (A n).carrier) →
          (∀ n, 1 ≤ n → (A n).poisson.IsGenericallySymplecticNormalVariety ∧
            ringKrullDim (A n).carrier +
                ((n * LieAlgebra.rank ℂ (HopfAlgebra.PointDerivation ℂ G.functions) : ℕ) : ℕ∞) =
              ((n * Module.finrank ℂ (HopfAlgebra.PointDerivation ℂ G.functions) +
                2 * LieAlgebra.rank ℂ (HopfAlgebra.PointDerivation ℂ G.functions) : ℕ) : ℕ∞)) ∧
          ∃ Z : ∀ {M N : BordismB.ClosedOrientedManifold 1}, (M ⟶ N) →
              HamiltonianAlgebra fun _ :
                ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G,
            HamiltonianAlgebra.IsFieldTheory Z False ∧
            (∀ {M N : BordismB.ClosedOrientedManifold 1} (W : M ⟶ N),
              Algebra.FiniteType ℂ (Z W).carrier) ∧
            (∃ S u, HamiltonianAlgebra.IsCapValue Z S ∧ S.IsIsomorphicAlong (A 1) u) ∧
            (∃ u, (A 2).IsIsomorphicAlong (Z (𝟙 BordismB.circle)) u) ∧
            HamiltonianAlgebra.IsPantsValue Z (A 3)) := by
  intro hall
  have := SlThree.connectedSpace_primeSpectrum
  have := SlThree.isSemisimple_lie
  obtain ⟨e, h, f, hehf, hK⟩ := SlThree.exists_principalTriple_slice
  obtain ⟨A, -, h₁, h₂, h₃, -⟩ := hall (specialLinear 3) e h f hehf
  exact SlThree.not_exists_gluingAlgebras hK A h₁ h₂
    fun i ↦ h₃ 3 1 (by norm_num) le_rfl (by norm_num) i 0

end GarsideBaxter.MooreTachikawa
