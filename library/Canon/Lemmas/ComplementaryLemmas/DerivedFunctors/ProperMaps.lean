import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Points

/-!
# The fibres of proper maps on the points of a site

Over an object `c` of a site of perfectoid spaces which has no proper covers and only finitely many
maps to every object, the fibres of proper maps are finite.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry.Perfectoid
  AlgebraicGeometry.Perfectoid.PerfdData

universe u v w

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

variable {C : Type u} [Category.{v} C] {c : C} {W : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}}
  (p : W ⋙ typeToCat ⟶ Y) (y : (points c).obj Y)

/-- A point of the fibre, as a section of the base change. -/
def fibreSection (z : Σ w, y ⟶ ((points c).map p).toFunctor.obj w) :
    yoneda.obj c ⟶ Y.fiber (Functor.whiskerRight p Cat.objects) y.of :=
  pullback.lift (yonedaEquiv.symm ⟨(p.app (op c)).toFunctor.obj z.1.of, y.of, z.2.iso.symm⟩)
    (prod.lift (yonedaEquiv.symm z.1.of) (𝟙 _)) (by
      refine Limits.prod.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, Functor.isosEnds, prod.lift_fst, prod.map_fst,
          prod.lift_fst_assoc]
        refine yonedaEquiv.injective ?_
        rw [yonedaEquiv_comp, yonedaEquiv_comp]
        exact (congrArg (fun e : Y.isos.obj (op c) => e.1) (yonedaEquiv.apply_symm_apply _)).trans
          (congrArg (ConcreteCategory.hom ((Functor.whiskerRight p Cat.objects).app (op c)))
            (yonedaEquiv.apply_symm_apply z.1.of)).symm
      · rw [Category.assoc, Category.assoc, Functor.isosEnds, prod.lift_snd, prod.map_snd,
          prod.lift_snd_assoc, Category.id_comp]
        refine yonedaEquiv.injective ?_
        rw [yonedaEquiv_comp]
        exact (congrArg (fun e : Y.isos.obj (op c) => e.2.1)
          (yonedaEquiv.apply_symm_apply _)).trans
            ((yonedaEquiv (F := Y ⋙ Cat.objects)).apply_symm_apply y.of).symm)

/-- Different points of the fibre give different sections of the base change. -/
lemma fibreSection_injective : Function.Injective (fibreSection p y) := by
  rintro ⟨⟨⟨w⟩⟩, h⟩ ⟨⟨⟨w'⟩⟩, h'⟩ e
  have h₁ := congrArg (· ≫ pullback.snd _ _ ≫ prod.fst) e
  have h₂ := congrArg (· ≫ pullback.fst _ _) e
  simp only [fibreSection, pullback.lift_snd_assoc, prod.lift_fst, pullback.lift_fst] at h₁ h₂
  obtain rfl : w = w' := congrArg Discrete.as (yonedaEquiv.symm.injective h₁)
  have h₃ := yonedaEquiv.symm.injective h₂
  have h₄ := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h₃).2)).2
  exact congrArg (Sigma.mk _) (Core.hom_ext (congrArg Iso.inv h₄))

/-- The fibres of a map with proper base changes are finite, over an object with finitely many maps
to every object of the site and without proper covers. -/
theorem finite_fibre_of_isProper {P : PerfdData.{u, v, w} C} (hfin : ∀ T, Finite (c ⟶ T))
    (hc : ∀ R ∈ P.vTopology c, R (𝟙 c))
    (hp : P.IsProper (Y.fiberProj (Functor.whiskerRight p Cat.objects) y.of)) :
    Finite (Fibre ((points c).map p).toFunctor y) := by
  obtain ⟨T, t, -, -, ht, -⟩ := hp.separated.isClosedEmbedding
  have := hfin T
  have h : Finite ((Y.fiber (Functor.whiskerRight p Cat.objects) y.of).obj (op c)) := by
    refine Finite.of_surjective (fun g : c ⟶ T => t.app (op c) g) fun s => ?_
    obtain ⟨g, hg⟩ := hc _ (Presheaf.imageSieve_mem P.vTopology t s)
    exact ⟨g, hg.trans (by simp)⟩
  have := Finite.of_equiv _ (yonedaEquiv (X := c)
    (F := Y.fiber (Functor.whiskerRight p Cat.objects) y.of)).symm
  have := Finite.of_injective _ (fibreSection_injective p y)
  exact inferInstanceAs (Finite (Quotient _))

end ComplementaryLemmas.DerivedFunctors
