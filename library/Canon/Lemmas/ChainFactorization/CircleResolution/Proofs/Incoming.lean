/-
Cyclic words as a model of an incoming circle.
-/
import Canon.Lemmas.ChainFactorization.CircleResolution.Endomorphisms
import Canon.Lemmas.ChainFactorization.CircleResolution.Letter
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.ResolutionCap

/-!
# Cyclic words as a model of an incoming circle

When there is a brane, the annuli from the complex of cyclic words to the circle induce
quasi-isomorphisms on the complexes of morphisms from these objects, beside any object, to any
object of `OC^d_Λ`.

* `ChainFactorization.CircleResolution.isHomologyIso_leftComp_annuli`
-/

universe u

noncomputable section

namespace CategoryTheory.ChainDGCategory

open DGSymmetricMonoidalCategory ChainFactorization

/-- The union with `A` on the left induces a quasi-isomorphism if that on the right does. -/
theorem isHomologyIso_leftComp_braid {R C : Type*} [CommRing R] [Category C] [Preadditive C]
    [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] {r c W Z : C} {A : r ⟶ c}
    (hA : closedDegZero C A) (h : IsHomologyIso (d (tensorObj W c) Z) (d (tensorObj W r) Z)
      (Linear.leftComp R Z (tensorHom (𝟙 W) A))) :
    IsHomologyIso (d (tensorObj c W) Z) (d (tensorObj r W) Z)
      (Linear.leftComp R Z (tensorHom A (𝟙 W))) :=
  (ClosedArrow.isStable_leftComp Z).iso
    (.braid (ClosedArrow.ofObj R W) (⟨r, c, A, hA⟩ : ClosedArrow R C)) h

end CategoryTheory.ChainDGCategory

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory AnnulusFreeness ClosedSector
  StatementNotions.OpenModuli FurtherNotions.CircleCap StrictUnitalDGSymmetricMonoidalCategory

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

variable (K d) in
/-- A circle can be doubled. -/
theorem exists_doubling_areHomologous (b : L) :
    ∃ (P : oneCircle K d L ⟶ tensorObj (oneCircle K d L) (oneCircle K d L))
      (Q : oneCircle K d L ⟶ tensorObj (⟨capInterval b⟩ : OpenClosed K d L) ⟨capInterval b⟩),
    ChainDGCategory.d _ _ P = 0 ∧ ChainDGCategory.d _ _ Q = 0 ∧
    AreHomologous (P ≫ fill (rightUnit K (OpenClosed K d L)) (fillCircle K d L) (oneCircle K d L))
      (𝟙 (oneCircle K d L)) ∧
    AreHomologous (P ≫ tensorHom (𝟙 (oneCircle K d L)) (openCircle K d b))
      (Q ≫ tensorHom (closeInterval K d b) (𝟙 (⟨capInterval b⟩ : OpenClosed K d L))) := by
  obtain ⟨P, Q, -, hP, -, hQ, h, h'⟩ := exists_doubling K d b
  refine ⟨P, Q, hP, hQ, ⟨0, ?_⟩, h'⟩
  rw [map_zero]
  exact (sub_eq_zero.2 h).symm

/-- **Cyclic words as a model of an incoming circle**, beside `W`. -/
theorem isHomologyIso_leftComp_annuli (b : L) (W Z : OpenClosed K d L) :
    IsHomologyIso
      (ChainDGCategory.d (tensorObj
        ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj (oneCircle K d L))
          ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj W))
        ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj Z))
      (ChainDGCategory.d (tensorObj (closedResolution K d L)
          ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj W))
        ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj Z))
      (Linear.leftComp K ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj Z)
        (tensorHom (annuli K d L)
          (𝟙 ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj W)))) := by
  obtain ⟨P, Q, hP, hQ, hPe, hPQ⟩ := exists_doubling_areHomologous K d b
  obtain ⟨j, hj, hja⟩ := exists_comp_annuli (K := K) (d := d) b
  exact isHomologyIso_leftComp_braid closed_annuli
    (DGSymmetricMonoidalFunctor.isHomologyIso_leftComp_resolution
      (F := TwistedComplexes.inclusion.{u} K (OpenClosed K d L)) (W := W) (Z := Z)
      (r := closedResolution K d L) (c := oneCircle K d L) (b := ⟨capInterval b⟩)
      (b' := ⟨capInterval b⟩) (u := unit) (A := annuli K d L) (P := P) (Q := Q)
      (k := openCircle K d b) (a := closeInterval K d b) (e := fillCircle K d L)
      TwistedComplexes.inclusion_bijective
      (rightUnit K (OpenClosed K d L)).isPreserved_twistedComplexes (fillCircle_mem K d L)
      (d_fillCircle K d L) closed_annuli (isHomologyIso_rightComp_closedResolution K d L)
      isHomologyIso_rightComp_annuli_beside hP hPe (openCircle_mem K d b) (d_openCircle K d b) hQ
      hj.2 hja hPQ (fun _ _ _ hw h => exists_factor_openCircle hw h)
      (fun _ => mem_range_of_openCircle b W Z) fun _ _ h => mem_range_of_closeInterval h)

end ChainFactorization.CircleResolution
