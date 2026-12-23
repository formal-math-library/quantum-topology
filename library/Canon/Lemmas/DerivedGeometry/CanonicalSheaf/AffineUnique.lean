import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.Affine
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.ModuleSheaf
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.SmoothCharts
import Canon.Lemmas.DerivedGeometry.DGModule.ConcentratedModules
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology

/-!
# Canonical sheaves on smooth affine schemes

On a smooth affine scheme there is a canonical sheaf in every degree, and two of them are
isomorphic.  A sheaf is canonical when its global value has the top forms as homology.

## Main results

* `DerivedGeometry.Prestack.isCanonicalSheafInDegree_iff_of_pairAt_eq`: the criterion.
* `DerivedGeometry.Prestack.exists_isCanonicalSheafInDegree`: existence.
* `DerivedGeometry.Prestack.IsCanonicalSheafInDegree.nonempty_iso`: uniqueness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {d : ℕ} {n : ℤ}

/-- Modules over one algebra with the top forms as homology, in one degree, are isomorphic. -/
theorem nonempty_iso_of_forms {v : (DGAlgebra k) _⦋0⦌}
    {a b : (InfinityCat.underlying (modProj v) : SSet.{u + 1}) _⦋0⦌} {X Y : SemifreePair k}
    (hX : SemifreePair.ofVertex ((underlyingToSingle v).app _ a) = X)
    (hY : SemifreePair.ofVertex ((underlyingToSingle v).app _ b) = Y)
    (hX₀ : ∀ m ≠ n, Subsingleton (X.module.toDGModule.homology m))
    (hY₀ : ∀ m ≠ n, Subsingleton (Y.module.toDGModule.homology m))
    (θ : X.module.toDGModule.homology n ≃ₗ[X.alg.1.zeroHomology]
      canonicalModule k X.alg.1.zeroHomology d)
    (θ' : Y.module.toDGModule.homology n ≃ₗ[Y.alg.1.zeroHomology]
      canonicalModule k Y.alg.1.zeroHomology d) :
    Nonempty (HomotopyCategory.mk (V := (truncation 2).obj
      (InfinityCat.underlying (modProj v) : SSet.{u + 1})) a ≅ HomotopyCategory.mk b) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject a
  obtain ⟨N, rfl⟩ := exists_eq_moduleObject b
  rw [underlyingToSingle_moduleObject, SemifreePair.ofVertex_toSingle] at hX hY
  subst hX hY
  exact DGModule.nonempty_hoObj_iso_of_homology
    (fun j hj => (DGModule.homologyVanishes_iff_subsingleton j).2 (hX₀ j hj))
    (fun j hj => (DGModule.homologyVanishes_iff_subsingleton j).2 (hY₀ j hj)) (θ.trans θ'.symm)

variable {Y : Prestack k}

/-- The pair of a sheaf at a dg point over `R` is a module over `R`. -/
theorem exists_pairAt_eq {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ M : SemifreeModule R.1.obj, pairAt F y = ⟨R, M⟩ := by
  have key : ∀ {v : (DGAlgebra k) _⦋0⦌} (_ : v = algebraVertex R)
      (a : (InfinityCat.underlying (modProj v) : SSet.{u + 1}) _⦋0⦌),
      ∃ M, SemifreePair.ofVertex ((underlyingToSingle v).app _ a) = ⟨R, M⟩ := by
    rintro _ rfl a
    obtain ⟨M, rfl⟩ := exists_eq_moduleObject a
    exact ⟨M, by rw [underlyingToSingle_moduleObject, SemifreePair.ofVertex_toSingle]⟩
  obtain ⟨M, hM⟩ := key hR ((underlyingEvaluation Y y).app _ F)
  exact ⟨M, (congrArg SemifreePair.ofVertex
    (underlyingToSingle_underlyingEvaluation y F)).symm.trans hM⟩

variable {c : AffineChart Y} (hc : IsStronglyInitial c.1) {F G : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

include hc

/-- **Uniqueness of canonical sheaves on affine schemes.** -/
theorem IsCanonicalSheafInDegree.nonempty_iso (hF : IsCanonicalSheafInDegree Y d n F)
    (hG : IsCanonicalSheafInDegree Y d n G) :
    Nonempty (HomotopyCategory.mk (V := (truncation 2).obj (QCoh Y : SSet.{u + 1})) F ≅
      HomotopyCategory.mk G) := by
  obtain ⟨hF₀, θ, -⟩ := hasCanonicalHomology_iff.1 hF.2
  obtain ⟨hG₀, θ', -⟩ := hasCanonicalHomology_iff.1 hG.2
  obtain ⟨i⟩ := nonempty_iso_of_forms (X := pairAt F c.1) (Y := pairAt G c.1)
    (congrArg SemifreePair.ofVertex (underlyingToSingle_underlyingEvaluation c.1 F))
    (congrArg SemifreePair.ofVertex (underlyingToSingle_underlyingEvaluation c.1 G))
    (hF₀ c.1 c.2) (hG₀ c.1 c.2) (θ c.1 c.2) (θ' c.1 c.2)
  have := isEquivalence_hoFunctor_map
    (isEquivalence_underlyingEvaluation_of_isStronglyInitial Y hc)
  exact ⟨(hoFunctor.map (underlyingEvaluation Y c.1)).toFunctor.preimageIso i⟩

/-- **Canonical sheaves on a smooth affine scheme**, by the pair of the global value. -/
theorem isCanonicalSheafInDegree_iff_of_pairAt_eq {X : SemifreePair k} (hX : pairAt F c.1 = X) :
    IsCanonicalSheafInDegree Y d n F ↔ IsSmoothOfDimension Y d ∧
      (∀ m ≠ n, Subsingleton (X.module.toDGModule.homology m)) ∧
        Nonempty (X.module.toDGModule.homology n ≃ₗ[X.alg.1.zeroHomology]
          canonicalModule k X.alg.1.zeroHomology d) := by
  subst hX
  refine and_congr_right fun hY => ?_
  obtain ⟨M, hM⟩ := exists_pairAt_eq (algebraVertex_algebraOf _).symm F
  have key : ∀ {X : SemifreePair k}, X = ⟨c.algebra, M⟩ →
      Algebra.Smooth k X.alg.1.zeroHomology := by
    rintro _ rfl
    exact AlgebraicGeometry.algebra_smooth_of_smoothOfRelativeDimension
      ((isSmoothOfDimension_iff_charts.1 hY).2.2 c).2
  have : Algebra.Smooth k (sheafHomologyAt F n c.1).ring := key hM
  exact hasCanonicalHomology_iff_of_isStronglyInitial hc c.2

/-- **Existence of canonical sheaves on smooth affine schemes**, in every degree. -/
theorem exists_isCanonicalSheafInDegree (hY : IsSmoothOfDimension Y d) (n : ℤ) :
    ∃ F : (QCoh Y : SSet.{u + 1}) _⦋0⦌, IsCanonicalSheafInDegree Y d n F := by
  obtain ⟨M, hM, ⟨θ⟩⟩ := exists_semifree_of_zeroHomologyModule c.algebra.2.deg_eq_bot
    (canonicalModule k c.algebra.1.zeroHomology d)
  have hR := (algebraVertex_algebraOf ((dgPoints.algebra Y).app _ c.1)).symm
  obtain ⟨F, hF⟩ := exists_sheaf_of_module hc hR (M.shift n)
  obtain ⟨N, hN⟩ := exists_pairAt_eq hR F
  have hF' : ∀ m, Nonempty (SemifreePair.ringHomologyIn m ⟨c.algebra, M.shift n⟩ ≅
      SemifreePair.ringHomologyIn m ⟨c.algebra, N⟩) := fun m => (hF m).map fun i =>
    i.symm ≪≫ eqToIso (congrArg (SemifreePair.ringHomologyIn m) hN)
  refine ⟨F, (isCanonicalSheafInDegree_iff_of_pairAt_eq hc hN).2 ⟨hY, fun m hm => ?_, ?_⟩⟩
  · obtain ⟨i⟩ := hF' m
    obtain ⟨e⟩ := DGModule.nonempty_homology_shift_equiv M (sub_add_cancel m n)
    have : Subsingleton (M.toDGModule.homology (m - n)) :=
      (DGModule.homologyVanishes_iff_subsingleton _).1 (hM _ (sub_ne_zero.2 hm))
    have : Subsingleton ((M.shift n).toDGModule.homology m) := e.symm.injective.subsingleton
    exact Function.Injective.subsingleton (f := i.inv.map)
      (Function.LeftInverse.injective (g := i.hom.map) fun c =>
        congrArg (fun f : SemifreePair.ringHomologyIn m ⟨_, N⟩ ⟶ _ => f.map c) i.inv_hom_id)
  · obtain ⟨i⟩ := hF' n
    obtain ⟨e⟩ := DGModule.nonempty_homology_shift_equiv M (zero_add n)
    exact ⟨RingModule.formsOfIso i (e.symm.trans θ)⟩

end DerivedGeometry.Prestack
