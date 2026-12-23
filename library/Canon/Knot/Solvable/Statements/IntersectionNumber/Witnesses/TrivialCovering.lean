/-
Equivariant intersection numbers in the trivial infinite cyclic covering.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber.Witnesses.NumberPiece
import Canon.Lemmas.Duality.OrientationToManifold
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverOrientation
import Canon.Lemmas.MixedLemmas.HalfSolvable.TrivialCovering

/-!
# Equivariant intersection numbers in the trivial covering

The trivial infinite cyclic covering `ℤ × N` consists of disjoint copies of `N`, permuted by the
translation.  The equivariant intersection number of a class of one copy and a class of another is a
multiple of a power of the variable.

## Main results

* `MixedLemmas.exists_orientation_copy`: the orientation of `ℤ × N`.
* `MixedLemmas.isEquivariantIntersectionNumber_copy`
-/

open AlgebraicTopology CategoryTheory Set TopManifold Topology
open scoped LaurentPolynomial

noncomputable section

namespace MixedLemmas

variable {N : Type} [TopologicalSpace N] {k : ℕ}

/-- The trivial covering has an orientation that agrees on every copy with that of the base. -/
theorem exists_orientation_copy {d : ℕ} (hN : IsTopologicalManifold (d + 1) N)
    (o : Orientation (d + 1) N) :
    ∃ o' : Orientation (d + 1) (ℤ × N), ∀ i, o.PreservesOn o' (copy i) univ := by
  have := hN.2.1
  obtain ⟨O, hO, hOo⟩ := o.exists_isOrientation hN
  obtain ⟨π, o', hπp, hπ, -, ho'⟩ := HalfSolvable.exists_orientation_pullback (E := ℤ × N) hN
    (p := ⟨Prod.snd, continuous_snd⟩) isLocalHomeomorph_snd hO
  refine ⟨o', fun i => ?_⟩
  obtain ⟨o₁, h₁⟩ := exists_orientation_preservesOn (isOpenEmbedding_copy (N := N) i) o'
  suffices o = o₁ by rwa [this]
  refine (orientation_eq_iff o o₁).2 fun p => ?_
  obtain ⟨g, hg, hgf⟩ := exists_isOpenEmbedding_manifoldInterior (d + 1)
    (isOpenEmbedding_copy (N := N) i)
  obtain ⟨W, hW, z, hz, hzW⟩ := hO.exists_nhds p
  have hp := hzW p (mem_of_mem_nhds hW)
  have h2 := PreservesOn.map_eq h₁ isOpen_univ id continuous_id Function.injective_id
    (fun _ => trivial) g g.continuous hg.injective hgf p (o₁.toFun p).val
      (homologyAlong.map_eq_of_eq_id ℤ id continuous_id Function.injective_id (fun _ => rfl)
        (fun y => (o₁.toFun y).val) p)
  refine (homologyAlong.bijective_map ℤ g hg p (d + 1)).1 (Eq.trans ?_ h2.symm)
  have h3 := map_relChainClass (n := d + 1) (S := {p}ᶜ) (T := {g p}ᶜ) g
    (fun q hq h => hq (hg.injective h)) ((hOo z p).1 hp).1
  rw [((hOo z p).1 hp).2] at h3
  refine h3.trans (ho' _ _ (mapsOrientation_pullbackOrientation_of_comp_eq (O := O) hg.injective
    hg.isOpenMap (p := ContinuousMap.id _) (fun q => Subtype.ext ?_) z p
      (pullbackOrientation_of_push Function.injective_id ?_)))
  · rw [hπp, hgf]
    rfl
  · rwa [singularChainPush_id]

/-- **The trivial covering.**  A class of the copy `i` and a class of the copy `j` have the
equivariant intersection number `m T ^ (i - j)`, where `m` is their number in `N`: its coefficient
at `T ^ n` is the intersection number of the first class and the `n`-th translate of the second. -/
theorem isEquivariantIntersectionNumber_copy (hN : IsTopologicalManifold (k + k) N) (hk : 0 < k)
    (o : Orientation (k + k) N) : ∃ o' : Orientation (k + k) (ℤ × N), ∀ {x y m},
      IsIntersectionNumber o x y m → ∀ i j n : ℤ, IsIntersectionNumber o'
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom (copy i))).hom x)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ((translation N ^ n : ℤ × N ≃ₜ ℤ × N) : C(ℤ × N, ℤ × N)))).hom
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom (copy j))).hom y))
        ((LaurentPolynomial.C m * LaurentPolynomial.T (i - j) : ℤ[T;T⁻¹]).coeff n) := by
  have := hN.2.1
  have : NeZero (k + k) := ⟨by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  obtain ⟨o', ho'⟩ := exists_orientation_copy (d := d + 1 + d) hN o
  refine ⟨o', fun {x y m} h i j n => ?_⟩
  have hT : (LaurentPolynomial.C m * LaurentPolynomial.T (i - j) : ℤ[T;T⁻¹]).coeff n =
      if n = i - j then m else 0 := by
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [hT, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, ← TopCat.ofHom_comp,
    translation_zpow_comp_copy]
  split_ifs with hn
  · rw [show j + n = i by omega]
    exact h.map_isOpenEmbedding (isOpenEmbedding_copy i) (ho' i)
  · obtain ⟨y', rfl⟩ := (bijective_homologyMap_manifoldInterior hN (d + 1)).2 y
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, ← TopCat.ofHom_comp]
    refine h.zero_of_disjoint (isOpenEmbedding_copy i) (ho' i) _ (fun u => ?_) ?_ _
    · exact (mem_manifoldInterior_iff_of_isOpenEmbedding (isOpenEmbedding_copy (j + n)) u.1).2 u.2
    · rintro u ⟨p, hp⟩
      exact hn (by have := congrArg Prod.fst hp; simp [copy] at this; omega)

end MixedLemmas
