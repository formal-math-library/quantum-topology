import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Canon.Lemmas.RingTheory.AmitsurUnits

/-!
# Descent of loops

Loops of an affine group over a finite product of algebras are families of loops, and for a
faithfully flat algebra `B` over `A` a loop over `B` with equal images over `B ⊗[A] B` comes from
`A`, as its coefficients do.

## Main results

* `AlgebraicGeometry.LoopGroup.exists_map_eval_eq`: a finite family of loops is a loop over the
  product.
* `AlgebraicGeometry.LoopGroup.exists_map_eq`: loops descend along faithfully flat maps.
-/

noncomputable section

open HopfAlgebra TensorProduct Algebra.TensorProduct

/-- Laurent series over a finite product are families of Laurent series. -/
theorem LaurentSeries.bijective_pi_mapAlgHom (k : Type*) [CommRing k] {ι : Type*} [Finite ι]
    (Y : ι → Type*) [∀ i, CommRing (Y i)] [∀ i, Algebra k (Y i)] :
    Function.Bijective (AlgHom.pi (R := k) (A := fun i => LaurentSeries (Y i)) fun i =>
      LaurentSeries.mapAlgHom (Pi.evalAlgHom k Y i)) := by
  refine ⟨fun f g h => HahnSeries.ext (funext fun n => funext fun i =>
    congrArg (fun u : ∀ i, LaurentSeries (Y i) => (u i).coeff n) h), fun f => ?_⟩
  cases nonempty_fintype ι
  have hs := (Finset.univ : Finset ι).isPWO_bUnion.2 fun i _ => (f i).isPWO_support
  refine ⟨⟨fun n i => (f i).coeff n, hs.mono fun n hn => ?_⟩, funext fun i => HahnSeries.ext rfl⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  exact Set.mem_biUnion (Finset.mem_univ i) hi

namespace AlgebraicGeometry.LoopGroup

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- A finite family of loops is the family of images of a loop over the product. -/
theorem exists_map_eval_eq {ι : Type*} [Finite ι] {Y : ι → Type*} [∀ i, CommRing (Y i)]
    [∀ i, Algebra k (Y i)] (g : ∀ i, LoopGroup k H (Y i)) :
    ∃ l : LoopGroup k H (∀ i, Y i), ∀ i, LoopGroup.map k H (Pi.evalAlgHom k Y i) l = g i := by
  let e := AlgEquiv.ofBijective _ (LaurentSeries.bijective_pi_mapAlgHom k Y)
  refine ⟨Points.ofAlgHom k H (e.symm.toAlgHom.comp (AlgHom.pi fun i => (g i).toAlgHom)),
    fun i => Points.toAlgHom_injective (AlgHom.ext fun x => ?_)⟩
  exact congrFun (e.apply_symm_apply fun i => (g i).toAlgHom x) i

/-- **Loops descend along faithfully flat maps.** -/
theorem exists_map_eq {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [Module.FaithfullyFlat A B] {g : LoopGroup k H B}
    (hg : LoopGroup.map k H ((includeLeft : B →ₐ[A] B ⊗[A] B).restrictScalars k) g =
      LoopGroup.map k H ((includeRight : B →ₐ[A] B ⊗[A] B).restrictScalars k) g) :
    ∃ l : LoopGroup k H A, LoopGroup.map k H (IsScalarTower.toAlgHom k A B) l = g := by
  let j := LaurentSeries.mapAlgHom (IsScalarTower.toAlgHom k A B)
  have hAB := FaithfulSMul.algebraMap_injective A B
  have hj : Function.Injective j := fun f f' h => HahnSeries.ext (funext fun n =>
    hAB (congrArg (fun u : LaurentSeries B => u.coeff n) h))
  have hmem : ∀ x, g.toAlgHom x ∈ j.range := fun x => by
    have h : ∀ n, ∃ a, algebraMap A B a = (g.toAlgHom x).coeff n := fun n =>
      mem_range_algebraMap_of_tmul_one_eq (congrArg (fun u => (Points.toAlgHom u x).coeff n) hg)
    choose a ha using h
    exact ⟨⟨a, (g.toAlgHom x).isPWO_support.mono fun n hn h =>
      hn (hAB ((ha n).trans (h.trans (map_zero _).symm)))⟩, HahnSeries.ext (funext ha)⟩
  refine ⟨Points.ofAlgHom k H ((AlgEquiv.ofInjective j hj).symm.toAlgHom.comp
    (g.toAlgHom.codRestrict j.range hmem)), Points.toAlgHom_injective (AlgHom.ext fun x => ?_)⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply ⟨_, hmem x⟩)

end AlgebraicGeometry.LoopGroup

end
