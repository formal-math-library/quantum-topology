import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointFamilies
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.SphereClasses

/-!
# The cycles of a polynomial algebra with forms

Over a `ℚ`-algebra the cycles of degree zero of `k[a] ⊗ Ω(Δᵐ)` are the constants `k[a]`, as the
forms have no part of degree one and the Poincaré lemma holds. A simplex of maps out of a
polynomial algebra is a point of the cycles, and its point is the value of the simplex at the
tautological point.

* `DerivedGeometry.bijective_tautologicalPoint`: the constants are all the cycles.
* `DerivedGeometry.bijective_simplexOfPoint`, `DerivedGeometry.simplexOfPoint_postcomp`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DirectSum

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- With coefficients in degree zero there are no forms of degree one. -/
theorem eq_zero_of_mem_deg_one (A : Type u) [CommRing A] [Algebra k A] {d : SimplexCategoryᵒᵖ}
    {y : (formsAlg (CommDGAlgCat.ofAlgebra k A) d).carrier}
    (hy : y ∈ (formsAlg (CommDGAlgCat.ofAlgebra k A) d).deg 1) : y = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, c, b, hij, hc, hb, rfl⟩ := hx
    by_cases hi : i = 0
    · rw [show b = 0 from by
        have hb' : b ∈ PolynomialForm.deg k d.unop.len j := hb
        rw [PolynomialForm.deg_of_pos (by omega)] at hb'
        exact (Submodule.mem_bot k).1 hb']
      exact CommDGAlgCat.tm_zero _
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi hc]
      exact CommDGAlgCat.zero_tm _
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy]; exact add_zero _
  | smul c x _ hx => rw [hx]; exact smul_zero c

/-- The constants embed. -/
theorem injective_constForms (S : CommDGAlgCat.{u} k) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (constForms S d) := fun x y h => by
  have h' := congrArg (formsAlgMap S (SimplexCategory.const ⦋0⦌ d.unop 0).op).toAlgHom h
  rw [formsAlgMap_constForms, formsAlgMap_constForms] at h'
  exact constForms_zero_bijective.1 h'

/-- With coefficients in degree zero over a `ℚ`-algebra the cycles are the constants. -/
theorem bijective_constCycle_ofAlgebra [Algebra ℚ k] (A : Type u) [CommRing A] [Algebra k A]
    (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (constCycle (S := CommDGAlgCat.ofAlgebra k A) d) := by
  refine ⟨fun x y h => Subtype.ext (injective_constForms _ d (congrArg Subtype.val h)), fun z => ?_⟩
  induction d using Opposite.rec with | _ d => ?_
  induction d using SimplexCategory.rec with | _ m => ?_
  let S := CommDGAlgCat.ofAlgebra k A
  have hdz : PolynomialForm.tensorD (CommDGAlgCat.degreeSign S) S.obj.d
      (formsCoefficients S m z.1) = 0 :=
    (formsCoefficients_d S z.1).symm.trans
      ((congrArg (formsCoefficients S m) z.2.2).trans (map_zero _))
  obtain ⟨c, y, -, e⟩ := PolynomialForm.exists_cycle_add_boundary
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d hdz
  have hz : z.1 = constForms S (op ⦋m⦌) c +
      (formsAlg S (op ⦋m⦌)).d ((formsCoefficients S m).symm y) := by
    apply (formsCoefficients S m).injective
    rw [map_add, formsCoefficients_d, LinearEquiv.apply_symm_apply]
    exact e.trans (congrArg (· + _) ((formsCoefficients S m).apply_symm_apply _).symm)
  refine ⟨⟨c, CommDGAlgCat.mem_degreeZeroDeg_zero c, rfl⟩, Subtype.ext ?_⟩
  refine (val_constCycle _ _).trans ?_
  have hd := CommDGAlgCat.d_decompose (A := (tensorForms S).obj (op ⦋m⦌))
    ((formsCoefficients S m).symm y) 1
  rw [sub_self, eq_zero_of_mem_deg_one A (decompose (formsAlg S (op ⦋m⦌)).deg _ 1).2,
    map_zero] at hd
  refine Eq.trans ?_ (decompose_of_mem_same (formsAlg S (op ⦋m⦌)).deg z.2.1)
  rw [hz, decompose_add, DirectSum.add_apply, Submodule.coe_add, ← hd, add_zero,
    decompose_of_mem_same _ (constForms_mem (CommDGAlgCat.mem_degreeZeroDeg_zero c))]

/-- The cycles of a polynomial algebra with forms are its elements. -/
theorem bijective_tautologicalPoint [Algebra ℚ k] (a : PolynomialAlgebraCat k)
    (d : SimplexCategoryᵒᵖ) : Function.Bijective (tautologicalPoint a d) := by
  have h : ⇑(tautologicalPoint a d) = constCycle (S := (polynomialDGAlgebra k a.arity).1) d ∘
      fun x : a.Ring => (⟨x, CommDGAlgCat.mem_degreeZeroDeg_zero _, rfl⟩ :
        CommDGAlgCat.zeroCycles (CommDGAlgCat.ofAlgebra k a.Ring)) :=
    funext fun x => Subtype.ext rfl
  rw [h]
  exact (bijective_constCycle_ofAlgebra a.Ring d).comp
    ⟨fun _ _ h => congrArg Subtype.val h, fun z => ⟨z.1, rfl⟩⟩

variable {S : SemifreeObj k}

/-- The simplices of maps out of a polynomial algebra are the points of the cycles. -/
theorem bijective_simplexOfPoint (a : PolynomialAlgebraCat k) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (simplexOfPoint (S := S) (a := a) (d := d)) := by
  refine (mapsUnderFormsEquiv (polynomialDGAlgebra k a.arity).1 S.1 d).symm.bijective.comp
    ⟨fun g g' h => AlgHom.ext fun x => Subtype.ext
      (congrArg (fun f : (polynomialDGAlgebra k a.arity).1 ⟶ (tensorForms S.1).obj d =>
        f.hom.toAlgHom x) h), fun f => ?_⟩
  exact ⟨f.hom.toAlgHom.codRestrict _ (CommDGAlgCat.mem_zeroCycles_of_hom f),
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl))⟩

/-- A simplex of maps out of a polynomial algebra is the simplex of its value at the tautological
point. -/
theorem simplexOfPoint_postcomp {a : PolynomialAlgebraCat k} {d : SimplexCategoryᵒᵖ}
    (φ : (sHom ((polynomialInclusion k).obj a) S).obj d) :
    simplexOfPoint ((CommDGAlgCat.degreeZeroCycles.map (φ.1.app d (𝟙 d))).hom.comp
      (tautologicalPoint a d)) = φ := by
  refine (simplexOfPoint_sComp (Y := (polynomialInclusion k).obj a) (tautologicalPoint a d)
    φ).symm.trans ?_
  exact (congrArg (CoherentNerve.sComp · φ) (simplexOfPoint_tautologicalPoint a d)).trans
    (CoherentNerve.sId_comp φ)

end DerivedGeometry

end
