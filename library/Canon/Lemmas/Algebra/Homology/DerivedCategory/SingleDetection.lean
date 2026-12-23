import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Shifts of objects of the heart detect isomorphisms

In the derived category of an abelian category a complex that receives no non-zero map from any
single object in any degree is acyclic: its cycles map onto its homology.

## Main results

* `DerivedCategory.isZero_of_forall_single`: detection of zero objects.
* `DerivedCategory.isIso_of_bijective_single`: detection of isomorphisms.
-/

universe w v u

open CategoryTheory Category Limits Pretriangulated

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- **Single objects detect zero objects.** -/
theorem isZero_of_forall_single (Z : DerivedCategory A)
    (h : ∀ (M : A) (n : ℤ) (φ : (singleFunctor A n).obj M ⟶ Z), φ = 0) : IsZero Z := by
  refine (IsZero.iff_id_eq_zero Z).2 ?_
  suffices IsIso (0 : Z ⟶ Z) by
    exact (cancel_epi (0 : Z ⟶ Z)).1 (by simp)
  rw [isIso_iff]
  intro n
  suffices IsZero ((homologyFunctor A n).obj Z) by
    exact ⟨0, this.eq_of_src _ _, this.eq_of_src _ _⟩
  obtain ⟨K, ⟨e⟩⟩ : ∃ K, Nonempty (Q.obj K ≅ Z) :=
    ⟨_, ⟨Q.objObjPreimageIso Z⟩⟩
  let c : (HomologicalComplex.single A (ComplexShape.up ℤ) n).obj (K.cycles n) ⟶ K :=
    HomologicalComplex.mkHomFromSingle (K.iCycles n) fun j _ => K.iCycles_d n j
  have hc : (homologyFunctor A n).map (Q.map c) = 0 := by
    have := h (K.cycles n) n
      (((singleFunctorIsoCompQ A n).app (K.cycles n)).hom ≫ Q.map c ≫ e.hom)
    rw [← comp_zero (f := ((singleFunctorIsoCompQ A n).app (K.cycles n)).hom), cancel_epi,
      ← zero_comp (f := e.hom), cancel_mono] at this
    exact (congrArg (homologyFunctor A n).map this).trans (Functor.map_zero _ _ _)
  have hc' : HomologicalComplex.homologyMap c n = 0 :=
    (NatIso.naturality_1 (homologyFunctorFactors A n) c).symm.trans
      ((congrArg (_ ≫ ·) ((congrArg (· ≫ _) hc).trans zero_comp)).trans comp_zero)
  have hπ : K.homologyπ n = 0 := by
    have e₁ : HomologicalComplex.cyclesMap c n =
        (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n (K.cycles n)).hom := by
      rw [← cancel_mono (K.iCycles n)]
      simp [c, HomologicalComplex.singleObjCyclesSelfIso_hom]
    rw [← cancel_epi
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n (K.cycles n)).hom, ← e₁,
      ← HomologicalComplex.homologyπ_naturality, hc', comp_zero, comp_zero]
  exact IsZero.of_iso ((IsZero.iff_id_eq_zero (K.homology n)).2
      (by rw [← cancel_epi (K.homologyπ n), hπ]; simp))
    ((homologyFunctor A n).mapIso e.symm ≪≫ (homologyFunctorFactors A n).app K)

/-- **Single objects detect isomorphisms.** -/
theorem isIso_of_bijective_single {X Y : DerivedCategory A} (f : X ⟶ Y)
    (hf : ∀ (M : A) (n : ℤ),
      Function.Bijective fun γ : (singleFunctor A n).obj M ⟶ X => γ ≫ f) : IsIso f :=
  Triangulated.isIso_of_bijective_of_detects (fun p : A × ℤ => (singleFunctor A p.2).obj p.1)
    (fun ⟨M, n⟩ m => ⟨⟨M, n - m⟩, ⟨(((singleFunctors A).shiftIso m (n - m) n (by omega)).app M).symm⟩⟩)
    (fun Z hZ => isZero_of_forall_single Z fun M n => hZ (M, n)) f fun ⟨M, n⟩ => hf M n

end DerivedCategory
