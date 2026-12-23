import Canon.AlgebraicTopology.ModelCategory.Equivariant.Topological
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Biproducts

open CategoryTheory Limits

namespace InducedGSpectrumWidening

/-- The complex `ℤ` concentrated in degree `n`, as an object of `K(ℤ)`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition I.3.7.

Catalogue: ht-def-induced-g-spectrum. -/
noncomputable abbrev intComplex (n : ℤ) :
    HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient _ _).obj
    ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) n).obj (ModuleCat.of ℤ ℤ))

/-- The test functor `ind : Discrete Bool ⥤ K(ℤ)`: `true ↦ ℤ[0]`, `false ↦ ℤ` in degree `1`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition I.3.7.

Catalogue: ht-def-induced-g-spectrum. -/
noncomputable def boolInduction :
    Discrete Bool ⥤ HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) :=
  Discrete.functor fun b ↦ intComplex (if b then 0 else 1)

/-- Fact (1), the instance: each object `ind(b)` lies in `ind.inducedSpectra`, for the functor
`ind` out of `Discrete Bool`.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition I.3.7.
Catalogue: ht-def-induced-g-spectrum. -/
theorem mem_inducedSpectra_boolInduction (b : Bool) :
    boolInduction.inducedSpectra (boolInduction.obj ⟨b⟩) :=
  (le_sInf (a := (fun Z ↦ Z = boolInduction.obj ⟨b⟩ :
      ObjectProperty (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))))
    fun _ hQ Z (hZ : Z = boolInduction.obj ⟨b⟩) ↦
      hZ ▸ hQ.2.2 _ (boolInduction.obj_mem_essImage ⟨b⟩)) _ rfl

/-- Fact (2), the dropped assumption fails at the same instance: the source `Discrete Bool` of
`ind` has no zero object (a zero object would map to both `true` and `false`), whereas the
induction `X ↦ ⊕_{g ∈ G} X` of the print is a functor out of spectra, which have one.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition I.3.7.
Catalogue: ht-def-induced-g-spectrum. -/
theorem not_hasZeroObject_discreteBool : ¬ HasZeroObject (Discrete Bool) := fun h ↦ by
  obtain ⟨Z, hZ⟩ := h.zero
  have h₁ := Discrete.eq_of_hom (hZ.to_ (⟨true⟩ : Discrete Bool))
  have h₂ := Discrete.eq_of_hom (hZ.to_ (⟨false⟩ : Discrete Bool))
  exact Bool.false_ne_true (h₂.symm.trans h₁)

end InducedGSpectrumWidening
