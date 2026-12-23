/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Semistable.Adjoint
import Canon.Lemmas.ClassicalLanglands.Semistable.TorusReduction
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.LanglandsSpectral.LS.GroupClasses
import Canon.Lemmas.FurtherProofs.SemistableCriterion.LineSums

/-!
# Bundles that come from a split torus

A representation of a split torus is a sum of characters. So a torsor of a split torus over a curve
whose lines have degree at most zero has no associated bundle with a subsheaf of positive degree,
and a torsor of a reductive group that it maps to is semistable.

## Main results

* `FDComod.exists_coordinates`: a representation of a split torus has maps to characters that
  determine a vector.
* `AlgebraicGeometry.SchemeTorsor.degree_nonpos_of_character`
* `AlgebraicGeometry.SchemeTorsor.hasSemistableAdjoint_of_torsorMapAlong`
-/

universe u

open CategoryTheory AlgebraicGeometry Module
open scoped TensorProduct

namespace FDComod

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- A representation of a split torus has a basis of weight vectors. -/
theorem exists_basis_coact (W : FDComod.{u, u} k (AddMonoidAlgebra k M)) :
    ∃ (J : Type u) (b : Basis J k W) (χ : J → M),
      ∀ j, W.coact (b j) = b j ⊗ₜ AddMonoidAlgebra.single (χ j) 1 := by
  classical
  let φ := BialgHom.id k (AddMonoidAlgebra k M)
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace φ W) (iSup_weightSpace φ W)
  refine ⟨_, h.collectedBasis fun χ ↦ Basis.ofVectorSpace k (weightSpace φ W χ), fun j ↦ j.1,
    fun j ↦ ?_⟩
  have h1 := mem_weightSpace.1 (h.collectedBasis_mem (fun χ ↦ Basis.ofVectorSpace k _) j)
  have h2 : φ.toCoalgHom.toLinearMap = LinearMap.id := rfl
  rw [h2, LinearMap.lTensor_id] at h1
  exact h1

/-- **Coordinates of weights**: a representation of a split torus has maps to characters that
determine a vector, with coefficients in any module. -/
theorem exists_coordinates (W : FDComod.{u, u} k (AddMonoidAlgebra k M)) :
    ∃ (J : Type u) (χ : J → M) (p : ∀ j, W ⟶ FDComod.character k (χ j)),
      ∀ {A : Type u} [AddCommGroup A] [Module k A] (s : A ⊗[k] W),
        (∀ j, (FDComod.Hom.toLinearMap (p j)).lTensor A s = 0) → s = 0 := by
  classical
  obtain ⟨J, b, χ, hb⟩ := exists_basis_coact W
  let l (j : J) : W →ₗ[k] FDComod.character k (χ j) := b.coord j
  have hl {i j} (hij : i ≠ j) : l j (b i) = 0 :=
    (b.coord_apply j _).trans (by rw [b.repr_self]; exact Finsupp.single_eq_of_ne hij.symm)
  have h (j : J) : (FDComod.character k (χ j)).coact ∘ₗ l j = (l j).rTensor _ ∘ₗ W.coact :=
    b.ext fun i ↦ by
      refine Eq.trans ?_ (congrArg ((l j).rTensor _) (hb i)).symm
      rw [LinearMap.rTensor_tmul, LinearMap.comp_apply]
      obtain rfl | hij := eq_or_ne i j
      · rfl
      · rw [hl hij, map_zero, TensorProduct.zero_tmul]
  refine ⟨J, χ, fun j ↦ FDComod.ofHom (l j) (h j), fun {A} _ _ s hs ↦ ?_⟩
  refine (TensorProduct.equivFinsuppOfBasisRight b).map_eq_zero_iff.1 (Finsupp.ext fun j ↦ ?_)
  have key (t : A ⊗[k] W) : TensorProduct.equivFinsuppOfBasisRight b t j =
      TensorProduct.rid k A ((b.coord j).lTensor A t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a w => simp
  exact (key s).trans ((congrArg _ (hs j)).trans (map_zero _))

end FDComod

open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.CurveBridge LanglandsSpectral

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {Y : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor (SplitTorus.scheme k M) Y}
  {K : Type u} [Field K] [IsAlgClosed K] {f : Y.left ⟶ Spec (CommRingCat.of K)}
  [IsSmoothProjectiveCurve f]

/-- The vector bundles associated with a torsor of a split torus whose lines have degree at most
zero have no subsheaf of positive degree. -/
theorem degree_nonpos_of_character
    (hF : ∀ χ : M, ∃ d ≤ 0, (F.associatedBundle (FDComod.character k χ)).HasLineDegree f d)
    (W : FDComod.{u, u} k (AddMonoidAlgebra k M)) {N : Y.left.Modules}
    (i : N ⟶ F.associatedBundle W) [Mono i] {r : ℕ} (hN : Scheme.Modules.IsLocallyFreeOfRank r N)
    {d : ℤ} (hd : (Scheme.Modules.det N r).HasLineDegree f d) : d ≤ 0 := by
  have : AlgebraicGeometry.IsIntegral Y.left := hd.1
  have : IsLocallyNoetherian Y.left := hd.2.1
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian Y.left := {}
  have hW (V : FDComod.{u, u} k (AddMonoidAlgebra k M)) : HasFrames (F.associatedBundle V) :=
    hasFrames_of_isLocallyFreeOfRank (F.isTorsorAction.isLocallyFreeOfRank_associatedBundle V)
  obtain ⟨J, χ, p, hp⟩ := FDComod.exists_coordinates W
  let q (j : J) : F.associatedBundle W ⟶ F.associatedBundle (FDComod.character k (χ j)) :=
    ClassicalLanglands.associatedBundleMap Y.hom F.proj.left F.schemeAct F.schemeAct_proj (p j)
  refine degree_nonpos_of_lines f (hW W) q (fun v hv ↦ ?_) (fun j ↦ hF _) i hN hd
  obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre v
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have hs : s = 0 := Subtype.ext (hp _ fun j ↦ ?_)
  · rw [hs, map_zero]
  · have h := hv j
    rw [fibreMap_toFibre] at h
    exact congrArg Subtype.val (toFibre_injective (hW _) U (h.trans (map_zero _).symm))

/-- **A torsor that comes from a torsor of a split torus** whose lines have degree at most zero is
semistable. -/
theorem hasSemistableAdjoint_of_torsorMapAlong [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] (hH : HopfAlgebra.IsReductive k H)
    {ν : H →ₐc[k] AddMonoidAlgebra k M}
    {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
    (w : TorsorMapAlong ν F E)
    (hF : ∀ χ : M, ∃ d ≤ 0, (F.associatedBundle (FDComod.character k χ)).HasLineDegree f d) :
    E.HasSemistableAdjoint f := by
  refine ⟨hH, fun N (i : N ⟶ E.associatedBundle (HopfAlgebra.adjointComodule k H)) r hi hN d hd ↦
    ?_⟩
  have := w.isIso_bundleRestrict (HopfAlgebra.adjointComodule k H)
  have : Mono i := hi
  exact degree_nonpos_of_character hF _ (i ≫ w.bundleRestrict _) hN hd

end AlgebraicGeometry.SchemeTorsor
