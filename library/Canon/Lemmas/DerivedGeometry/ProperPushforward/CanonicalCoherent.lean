import Canon.DerivedGeometry.CanonicalSheaf
import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.DerivedGeometry.ProperPushforward.FiniteHomologyTransfer
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Algebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# A canonical sheaf is coherent

On a derived scheme almost of finite type the top forms of the homology algebra of degree zero of
an affine open form a finite module, so a sheaf that is the canonical sheaf in one degree is
coherent.  The homology at level zero of the forms is that of the module itself.

## Main results

* `DerivedGeometry.SemifreeTuple.hasFiniteHomology_of_level_zero`: finite homology read at level
  zero of the forms;
* `DerivedGeometry.Prestack.mem_coherentObjects_of_hasCanonicalHomology`: a sheaf with the homology
  of a canonical sheaf is coherent.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreeTuple

variable (T : SemifreeTuple k) (a : Fin T.index.card) {n : ℤ}

/-- Vanishing of homology is read at level zero of the forms. -/
theorem homologyVanishes_of_level_zero
    (h : ((T.forms.obj (op ⦋0⦌)).obj a).HomologyVanishes n) :
    (T.obj a).toDGModule.HomologyVanishes n := fun _ hz =>
  SemifreePair.mem_boundaries_toLevel_zero_iff.1
    (h (SemifreePair.mem_cycles_toLevel_zero_iff.2 hz))

/-- Finite generation of homology is read at level zero of the forms. -/
theorem hasFiniteHomology_of_level_zero
    (h : ((T.forms.obj (op ⦋0⦌)).obj a).HasFiniteHomology n) :
    (T.obj a).toDGModule.HasFiniteHomology n := by
  classical
  obtain ⟨s, hs, hgen⟩ := h
  let L : (T.obj a).toDGModule.carrier →+ ((T.forms.obj (op ⦋0⦌)).obj a).carrier :=
    DGModule.toLevel (T.obj a) (op ⦋0⦌)
  have hL : Function.Bijective L := DGModule.toLevel_bijective_zero
  choose g hg using hL.2
  refine ⟨s.image g, fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    refine (SemifreePair.mem_cycles_toLevel_zero_iff (u := g w)).1 ?_
    exact (hg w).symm ▸ hs hw
  · obtain ⟨p, hp, b, hb, hpb⟩ := AddSubgroup.mem_sup.1
      (hgen (SemifreePair.mem_cycles_toLevel_zero_iff.2 hz))
    obtain ⟨b, rfl⟩ := hL.2 b
    obtain ⟨p, rfl⟩ := hL.2 p
    obtain rfl : p + b = z := hL.1 ((map_add L p b).trans hpb)
    refine add_mem (AddSubgroup.mem_sup_left ?_)
      (AddSubgroup.mem_sup_right (SemifreePair.mem_boundaries_toLevel_zero_iff.1 hb))
    suffices h : AddSubgroup.closure _ ≤ AddSubgroup.map L (AddSubgroup.closure
        {y | ∃ c ∈ T.alg.1.obj.deg 0, T.alg.1.obj.d c = 0 ∧
          ∃ x ∈ s.image g, c • x = y}) by
      obtain ⟨p', hp', e⟩ := h hp
      exact hL.1 e ▸ hp'
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨c, hc, hdc, x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := DGModule.constIncl_zero_bijective.2 c
    have hinj := (DGModule.constIncl_zero_bijective (R := T.alg.1)).1
    have hc0 : c ∈ T.alg.1.obj.deg 0 := by
      have e := hinj ((CommDGAlgCat.map_decompose ((constIncl T.alg.1).app (op ⦋0⦌)) _ _).trans
        (DirectSum.decompose_of_mem_same _ hc))
      exact e ▸ Subtype.property _
    have hdc0 : T.alg.1.obj.d c = 0 :=
      hinj (((((constIncl T.alg.1).app (op ⦋0⦌)).hom.map_d c).trans hdc).trans
        (map_zero _).symm)
    refine ⟨c • g x, AddSubgroup.subset_closure
      ⟨c, hc0, hdc0, g x, Finset.mem_image_of_mem _ hx, rfl⟩, ?_⟩
    exact ((T.obj a).toBaseChange_smul _ c (g x)).trans (congrArg (_ • ·) (hg x))

/-- The homology algebra of degree zero at level zero of the forms is of finite type with that of
the algebra. -/
theorem finiteType_zeroHomology_level_zero (h : Algebra.FiniteType k T.alg.1.zeroHomology) :
    Algebra.FiniteType k (T.forms.obj (op ⦋0⦌)).alg.zeroHomology := by
  refine finiteType_zeroHomology_of_surjective ((constIncl T.alg.1).app (op ⦋0⦌))
    (fun x => ?_) h
  obtain ⟨⟨c, hc, hdc⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, rfl⟩ := DGModule.constIncl_zero_bijective.2 c
  have hinj := (DGModule.constIncl_zero_bijective (R := T.alg.1)).1
  have hc0 : c ∈ T.alg.1.obj.deg 0 := by
    have e := hinj ((CommDGAlgCat.map_decompose ((constIncl T.alg.1).app (op ⦋0⦌)) _ _).trans
      (DirectSum.decompose_of_mem_same _ hc))
    exact e ▸ Subtype.property _
  have hdc0 : T.alg.1.obj.d c = 0 :=
    hinj (((((constIncl T.alg.1).app (op ⦋0⦌)).hom.map_d c).trans hdc).trans (map_zero _).symm)
  exact ⟨CommDGAlgCat.toZeroHomology T.alg.1 ⟨c, hc0, hdc0⟩, rfl⟩

end SemifreeTuple

namespace Prestack

variable [Algebra ℚ k] {X : Prestack k}

/-- **A sheaf with the homology of a canonical sheaf is coherent**, on a derived scheme almost of
finite type. -/
theorem mem_coherentObjects_of_hasCanonicalHomology
    (hX : ∀ y, IsAffineOpenPoint X y → animatedAlgebras.IsAlmostFiniteType (X.proj.app _ y))
    {d : ℕ} {n : ℤ} {F : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (hF : HasCanonicalHomology (sheafSection F) {y | IsAffineOpenPoint X y.1.1} d n) :
    F ∈ coherentObjects X := by
  obtain ⟨θ, hvan, -⟩ := hF
  have hval : ∀ y, valueTuple X F y = tupleOf ((sheafSection F).app _ y) := fun y =>
    congrArg tupleOf (evaluation_eq_section X y F.1)
  have hzero : ∀ y, IsAffineOpenPoint X y.1.1 → ∀ a (m : ℤ), m ≠ n →
      ((valueTuple X F y).obj a).toDGModule.HomologyVanishes m := by
    intro y hy
    rw [hval y]
    exact fun a m hm => SemifreeTuple.homologyVanishes_of_level_zero _ a (hvan y hy a m hm)
  refine ⟨⟨n, n, fun y hy a m hm => hzero y hy a m (by omega)⟩, fun y hy => ?_⟩
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F
    (R := AffineChart.algebra (⟨y, hy⟩ : AffineChart X)) (algebraVertex_algebraOf _).symm
  have hfin : Algebra.FiniteType k (tupleOf ((sheafSection F).app _ y)).alg.1.zeroHomology := by
    rw [← hval y, hM]
    exact AffineChart.finiteType_zeroHomology hX ⟨y, hy⟩
  rw [hval y]
  intro a m
  by_cases hm : m = n
  · subst hm
    have := SemifreeTuple.finiteType_zeroHomology_level_zero _ hfin
    exact SemifreeTuple.hasFiniteHomology_of_level_zero _ a
      ((DGModule.hasFiniteHomology_iff_finite m).2 (Module.Finite.equiv (θ y hy a).symm))
  · refine ⟨∅, by simp, fun z hz => AddSubgroup.mem_sup_right ?_⟩
    exact SemifreeTuple.homologyVanishes_of_level_zero _ a (hvan y hy a m hm) hz

end Prestack

end DerivedGeometry

end
