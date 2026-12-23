import Canon.Bordism.Higher.ChiralValue
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Bordism.Higher.FramedPoint
import Canon.FactorizationHomology.IteratedAlgebra
import Canon.Lemmas.Bordism.Higher.PointPieces
import Canon.Lemmas.FactorizationHomology.ChiralInvariant
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.TrivialDelta
import Canon.Lemmas.Bordism.Higher.DiskProduct

/-!
# The chiral homology of the point is the algebra

The point is the product of a point with the cube, and its pieces for the grids in the cube are
the cubes of the grids. So an algebra of shape `([0], …, [0])` formed by the chiral homology of
the point comes from an algebra with `n` compatible multiplications, which is the iterated algebra
of the coefficients.

## Main results

* `HigherBord.isProductWithDisk_point_zero`
* `HigherBord.exists_algebra_of_isChiralValue_point`
-/

universe w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  FactorizationHomology

namespace HigherBord

open PBordFrGamma

variable {n : ℕ}

/-- The point is the product of a manifold of dimension zero with the cube. -/
theorem isProductWithDisk_point_zero :
    IsProductWithDisk (K := fun _ => ⦋0⦌) 0 (PBordFrGamma.point n) := by
  refine isProductWithDisk_of_forall_mem (fun _ _ => rfl) fun z hz y _ hy => ?_
  obtain ⟨h₁, -, h₃, h₄⟩ := (mem_point_graph n z).1 hz
  exact (mem_point_graph n _).2 ⟨h₁, fun i => hy i (Nat.zero_le _), h₃, h₄⟩

/-- An algebra formed by the chiral homology of the point is the restriction of an algebra with
`n` compatible multiplications, which for `n ≥ 1` is the iterated algebra of the coefficients. -/
theorem exists_algebra_of_isChiralValue_point {V C : SSet.{w}} [SSet.Quasicategory V]
    [SSet.Quasicategory C] {q : V ⟶ NFin.{w}}
    {p : C ⟶ NDelta.{w} n} {t : C ⟶ V} {𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V}
    {F : FrOp.{w} n ⟶ V} {𝒜 : NDelta.over.{w} (fun _ : Fin n => ⦋0⦌) ⟶ C}
    (h𝔸 : IsSymMonFunctor (cubeFamilies.proj n) q 𝔸)
    (h : IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) q p t 𝔸 F 0 (PBordFrGamma.point n) 𝒜) :
    ∃ A : NDelta.{w} n ⟶ C, (1 ≤ n → IsIteratedAlgebraOf q p t 𝔸 A) ∧
      AreNaturallyEquivalentOver p (NDelta.overProj.{w} (fun _ => ⦋0⦌) ≫ A) 𝒜 := by
  have : SSet.InnerFibration q := innerFibration_of_quasicategory_nerve q
  have : SSet.InnerFibration p := innerFibration_of_quasicategory_nerve p
  obtain ⟨⟨I, hI, -⟩⟩ := NDelta.isIso_overProj_zero.{w} n
  have hA : NDelta.overProj.{w} (fun _ : Fin n => ⦋0⦌) ≫ I ≫ 𝒜 = 𝒜 := by
    rw [reassoc_of% hI]
  refine ⟨I ≫ 𝒜, fun hn => ?_, ?_⟩
  · refine ⟨hn, h.2.2.1.2.1.2.choose_spec.2.1, h.2.2.1.1, h𝔸,
      (isDeltaAlg_overProj_zero_comp_iff p _).1 ?_, ?_⟩
    · rw [hA]
      exact h.2.2.2.1
    · have e : nerveMap ((Grid.toOver : CubeGrid.{w} n ⥤ _) ⋙ (Over.forget _).op) ≫
          (I ≫ 𝒜) ≫ t = nerveMap halfGrid.{w} ≫ nerveMap Grid.toOver ≫ 𝒜 ≫ t := by
        show (nerveMap halfGrid.{w} ≫ nerveMap Grid.toOver ≫
          NDelta.overProj.{w} (fun _ : Fin n => ⦋0⦌)) ≫ _ = _
        exact (Category.assoc _ _ _).trans (congrArg (nerveMap halfGrid.{w} ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (nerveMap Grid.toOver ≫ ·)
            ((congrArg (NDelta.overProj.{w} (fun _ : Fin n => ⦋0⦌) ≫ ·)
              (Category.assoc _ _ _)).trans ((reassoc_of% hI) (𝒜 ≫ t))))))
      refine (congrArg (AreNaturallyEquivalentOver q · _) e).mpr ?_
      have h₁ : AreNaturallyEquivalentOver q
          (nerveMap halfGrid.{w} ≫ nerveMap Grid.toOver ≫ 𝒜 ≫ t)
          (nerveMap (halfGrid ⋙ pieces (K := fun _ => ⦋0⦌) (PBordFrGamma.point n)) ≫
            FrOp.ofNerve n ≫ F) :=
        h.2.2.2.2.precomp_of_quasicategory (nerveMap halfGrid.{w})
      have h₂ : AreNaturallyEquivalentOver q
          (nerveMap (CubeGrid.toCubes.{w} n) ≫ FrOp.ofNerve n ≫ F)
          (nerveMap (halfGrid ⋙ pieces (K := fun _ => ⦋0⦌) (PBordFrGamma.point n)) ≫
            FrOp.ofNerve n ≫ F) := by
        refine (areNaturallyEquivalentOver_nerveMap_of_natIso (FrFam.indexFunctor n)
          toCubesIsoPieces fun g => ⟨rfl, index_toCubesIsoPieces g⟩).postcomp_of_quasicategory
            (q' := q) (FrOp.ofNerve n ≫ F) ?_
        exact (Category.assoc _ _ _).trans
          ((congrArg (FrOp.ofNerve n ≫ ·) h.2.2.1.2.1.1.1).trans (FrOp.ofNerve_comp_toNerve _))
      refine AreNaturallyEquivalentOver.trans_of_nerve (π := q) h₁
        (AreNaturallyEquivalentOver.trans_of_nerve (π := q)
          (AreNaturallyEquivalentOver.symm_of_nerve (π := q) h₂) ?_)
      have h₃ := h.2.2.1.2.2.precomp_of_quasicategory (CubeGrid.toCubeFamilies.{w} n)
      rw [← Category.assoc] at h₃
      exact (congrArg (fun φ => AreNaturallyEquivalentOver q (φ ≫ F) _)
        (SSet.Subcomplex.lift_ι _ _)).mp h₃
  · rw [hA]
    exact AreNaturallyEquivalentOver.refl_of_quasicategory p 𝒜

end HigherBord
