/-
The quotient of the 2-category of `sl_2` foams by the parameter.
-/
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.Lemmas.Bicategory.PresentedSubst
import Canon.Lemmas.FoamCategories.PresentedFunctor.Completion

/-!
# Setting the parameter equal to zero

The foam relations together with the vanishing of the three-dotted sphere present
`FoamCat.Sl2.FoamZero m`, so sending every foam to itself is a quotient 2-functor from
`FoamCat.Sl2.Foam m`.

* `FoamCat.Sl2.Foam.toZero m`: this 2-functor.
-/

open CategoryTheory PresentedBicategory Bicategory

noncomputable section

namespace FoamCat.Sl2

variable (m : ℕ)

/-- A generating foam as a combination of foams. -/
abbrev Gen.toCell (g : Gen m) : Cell m := FreeAlgebra.ι ℤ ([], g, [])

/-- A generating foam is a diagram between its two words. -/
theorem Gen.toCell_mem_cells (g : Gen m) :
    Gen.toCell m g ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod g.reg g.dom g.cod :=
  ι_mem_cells ⟨rfl, g.2.2.1, (List.append_nil _).symm, List.append_nil _⟩

/-- The relations of foams hold when the parameter is set equal to zero. -/
theorem toCell_subst_mem_ideal (x : Option (Labels m)) (u v : List (Rung m)) (ρ : Cell m)
    (h : ρ ∈ relations x u v)
    (hc : ρ ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod x u v) :
    subst (Gen.toCell m) ρ ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod relationsZero x u v := by
  refine Submodule.subset_span ⟨[], [], u, v, ρ, 1, 1, Or.inl (Or.inl h), hc, ?_, ?_, ?_⟩
  · simpa using one_mem_cells (k := ℤ) x u
  · simpa using one_mem_cells (k := ℤ) x v
  · simp only [one_mul, mul_one, whisk_nil]
    exact subst_ι_self ρ

/-- The strict quotient 2-functor on foams of every degree: the identity on objects, ladders and
generating foams.

See more: lqr-khovanov-homology-skew p.160
Convention: on foams of every degree, before shifts and sums are adjoined. -/
def FoamDiagrams.toZero : StrictPseudofunctor (FoamDiagrams m) (FoamZeroDiagrams m) :=
  substFunctor (Gen.toCell m) (Gen.toCell_mem_cells m) (toCell_subst_mem_ideal m)

/-- The quotient map is additive on 2-morphisms. -/
theorem FoamDiagrams.toZero_map₂_add {a b : FoamDiagrams m} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (toZero m).map₂ (η + θ) = (toZero m).map₂ η + (toZero m).map₂ θ :=
  map_add (Hom₂.substMap (Gen.toCell m) (Gen.toCell_mem_cells m) (toCell_subst_mem_ideal m)
    a.as f.1 g.1) η θ

/-- The quotient map preserves degrees. -/
theorem FoamDiagrams.toZero_map₂_mem {a b : FoamDiagrams m} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g}
    (h : η ∈ Grading.deg f g n) :
    (toZero m).map₂ η ∈ Grading.deg ((toZero m).map f) ((toZero m).map g) n :=
  substFunctor_map₂_mem_deg (gdeg := Gen.degree) (gdeg' := Gen.degree) (Gen.toCell m)
    (Gen.toCell_mem_cells m) (toCell_subst_mem_ideal m)
    (fun x u v ρ h _ => relations_homogeneous x u v ρ h)
    (fun x u v ρ h _ => relationsZero_homogeneous x u v ρ h)
    (fun g => ι_mem_homogeneousPart (gdeg := Gen.degree) ([], g, [])) h

/-- The constraints of the quotient map have degree zero. -/
theorem FoamDiagrams.toZero_mapId_mem (a : FoamDiagrams m) :
    ((toZero m).toPseudofunctor.mapId a).hom ∈ Grading.deg ((toZero m).toPseudofunctor.map (𝟙 a))
      (𝟙 ((toZero m).toPseudofunctor.obj a)) 0 :=
  Grading.id_mem _

/-- The constraints of the quotient map at composites have degree zero. -/
theorem FoamDiagrams.toZero_mapComp_mem {a b c : FoamDiagrams m} (f : a ⟶ b) (g : b ⟶ c) :
    ((toZero m).toPseudofunctor.mapComp f g).hom ∈
      Grading.deg ((toZero m).toPseudofunctor.map (f ≫ g))
        ((toZero m).toPseudofunctor.map f ≫ (toZero m).toPseudofunctor.map g) 0 :=
  Grading.id_mem _

/-- The quotient map on shifted ladders and foams of degree zero. -/
def FoamDiagrams.toZeroShifted :
    Pseudofunctor (Shifted (FoamDiagrams m)) (Shifted (FoamZeroDiagrams m)) :=
  shiftedPseudofunctor (toZero m).toPseudofunctor (toZero_map₂_mem m)
    (toZero_mapId_mem m) (toZero_mapComp_mem m)

/-- The quotient map is additive on foams of degree zero. -/
theorem FoamDiagrams.toZeroShifted_map₂_add {a b : Shifted (FoamDiagrams m)} {f g : a ⟶ b}
    (η θ : f ⟶ g) :
    (toZeroShifted m).map₂ (η + θ) = (toZeroShifted m).map₂ η + (toZeroShifted m).map₂ θ :=
  Subtype.ext (FoamDiagrams.toZero_map₂_add m η.1 θ.1)

/-- The quotient 2-functor from the 2-category of `sl_2` foams to the one in which the sphere
with three dots is `0`: it sends a sum of shifted ladders to the same sum and a foam to its
class.

See more: lqr-khovanov-homology-skew p.160
Convention: a pseudofunctor whose constraints are the canonical identifications. -/
def Foam.toZero : Pseudofunctor (Foam m) (FoamZero m) :=
  formalSumsPseudofunctor (FoamDiagrams.toZeroShifted m)
    (FoamDiagrams.toZeroShifted_map₂_add m)

end FoamCat.Sl2
