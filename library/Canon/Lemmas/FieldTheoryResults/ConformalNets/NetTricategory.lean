/-
The tricategory of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.NetMorphisms
import Canon.StatementNotions.Dicategory.Tricategory

/-!
# The tricategory of conformal nets

A dicategory object whose cells are those of conformal nets, defects and sectors has an associated
tricategory, in which nets, defects, sectors and intertwiners are the objects and the 1-, 2- and
3-morphisms.

## Main results

* `FieldTheoryResults.ConformalNets.HasNetMorphisms.exists_equiv_tricategory`: the morphisms of the
  associated tricategory.
-/

noncomputable section

open CategoryTheory ConformalNet

namespace FieldTheoryResults.ConformalNets

variable {K : ConcreteTwoCategory.{1, 0}} {C : Dicategory K}

/-- **Nets form a tricategory.**  In the tricategory of a dicategory object with the cells of nets,
the objects are the finite nets, the 1-morphisms the defects between them, the 2-morphisms the
sectors between defects and the 3-morphisms the intertwiners of sectors, composed as maps. -/
theorem HasNetMorphisms.exists_equiv_tricategory (h : HasNetMorphisms C.toCells) :
    ∃ (e₀ : C.tricategory.Obj ≃ FiniteNet)
      (e₁ : ∀ {a b : C.tricategory.Obj}, C.tricategory.Hom a b ≃ Defect (e₀ a) (e₀ b))
      (e₂ : ∀ {a b : C.tricategory.Obj} {D E : C.tricategory.Hom a b},
        (D ⟶ E) ≃ DefectSector (e₁ D) (e₁ E))
      (e₃ : ∀ {a b : C.tricategory.Obj} {D E : C.tricategory.Hom a b} {H L : D ⟶ E},
        (H ⟶ L) ≃ Sector.Hom (e₂ H).sector (e₂ L).sector),
      ∀ {a b : C.tricategory.Obj} {D E : C.tricategory.Hom a b} {H L M : D ⟶ E} (f : H ⟶ L)
        (g : L ⟶ M), (e₃ (f ≫ g)).toCLM = (e₃ g).toCLM ∘L (e₃ f).toCLM := by
  have h₀ : C.C₀.carrier = FiniteNet := congrArg Bundled.α h.cells.eq.1.1
  let e₀ : C.tricategory.Obj ≃ FiniteNet := Equiv.cast h₀
  have he₀ (a : C.tricategory.Obj) : HEq a (e₀ a) := (cast_heq h₀ a).symm
  choose e₁ he₁ using fun a b : C.tricategory.Obj =>
    h.oneCell (e₀ a) (e₀ b) a b (he₀ a) (he₀ b)
  choose e₂ he₂ using fun (a b : C.tricategory.Obj) (D E : C.tricategory.Hom a b) =>
    h.twoCell (e₁ a b D) (e₁ a b E) D.1 E.1 (he₁ a b D) (he₁ a b E)
  obtain ⟨e₃, -, he₃⟩ := h.threeCell
  exact ⟨e₀, e₁ _ _, e₂ _ _ _ _, e₃ _ _ _ _ (he₂ _ _ _ _ _) (he₂ _ _ _ _ _),
    fun f g => he₃ _ _ _ _ _ _ _ _ _ f g⟩

end FieldTheoryResults.ConformalNets

end
