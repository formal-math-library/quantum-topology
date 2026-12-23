import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.AssociatedFunctors
import Canon.Bridge.Proofs.InfinityCat.NerveCone.FibreColimit
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.DiagramShapes
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ProductShapes
import Canon.Lemmas.InfinityCat.Proofs.ColimitFibreTransport

/-!
# Colimits at the corolla of shapes with an initial object

In a presentably symmetric monoidal infinity-category a colimit cone in the fibre over `{*, 1}` on
a small category with an initial object is a colimit cone over pointed finite sets: the functors
associated to the maps out of `{*, 1}` preserve such colimits (Lurie, *Higher algebra*, the proof
of Proposition 3.1.3.13).

## Main results

* `InfinityCat.isColimitOver_of_isColimitCocone_corolla`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat

open NerveCone

/-- **A colimit cone over the corolla on a shape with an initial object is one over pointed
finite sets.** -/
theorem isColimitOver_of_isColimitCocone_corolla {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : C.IsPresentablySymmetricMonoidal.{w}) {K : Type u} [Category.{0} K] {a₀ : K}
    (ha₀ : IsInitial a₀) (hKs : ∀ n, Small.{w} ((nerve K).obj n))
    {F : nerve (Join K (Fin 1)) ⟶ (underlying C.proj : SSet.{u})}
    (hF : IsColimitCocone (cylinder K ≫ F) (F.app _ (rightVertex K 0 0))) :
    IsColimitOver (C.proj : C.total ⟶ nerve FinPtd.{u})
      (F ≫ (fibre C.proj (NFin.pt 1)).ι) := by
  have hp : IsCoCartesianFibration (C.proj : C.total ⟶ nerve FinPtd.{u}) :=
    C.isSymmetricMonoidal.isCoCartesianFibration
  have := hp.1
  have : ∀ v, Quasicategory (fibre C.proj v : SSet.{u}) :=
    haveI := C.isSymmetricMonoidal.isCoCartesianFibration.1; fun _ ↦ quasicategory_fibre _ _
  let d : nerve K ⟶ (underlying C.proj : SSet.{u}) := nerveMap (Join.inclLeft K (Fin 1)) ≫ F
  refine isColimitOver_of_isColimitCocone_comp (p := (C.proj : C.total ⟶ nerve FinPtd.{u}))
    (s := FinPtd.of 1) hp fun {t} φ G hG ↦ ?_
  choose G' hG' using fun i ↦
    C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.rho.{u} 1 i)
  obtain ⟨G₀, hG₀, hpres⟩ := hC.exists_preservesColimitOf_product_of_isPullback
    (X' := C.total) (S' := NFin.{u}) (top := 𝟙 C.total) (p' := C.proj) (g := 𝟙 NFin.{u})
    IsPullback.of_id_fst (L := fun _ : Fin 1 ↦ nerve K) (fun _ ↦ hKs)
    (fun _ ↦ ⟨nerveEquiv.symm a₀⟩)
    (fun _ ↦ DiagramShapes.isWeakEquivalence_toPt_nerve_of_isInitial ha₀)
    (π := fun _ ↦ 𝟙 (nerve K))
    (fun n ↦ ⟨fun x y h ↦ congrFun h 0, fun x ↦ ⟨x 0, funext fun i ↦ congrArg x
      (Subsingleton.elim (0 : Fin 1) i)⟩⟩)
    (fun i ↦ d ≫ G' i) hG' (s := NFin.pt 1) rfl (Iso.refl _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    (d := d) (fun i ↦ by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      exact AreEquivalentMaps.refl _)
    (nerve.edgeMk φ)
  obtain ⟨T, hT, hT₀, hT₁⟩ := hG₀
  have hG₀G := hG.areEquivalentMaps_of_transformation hp hT (a := 𝟙 _)
    (hT₀.trans (Category.id_comp _).symm) hT₁
  have : Quasicategory (fibre (C.proj : C.total ⟶ nerve FinPtd.{u}) (nerveEquiv.symm t) :
      SSet.{u}) := quasicategory_fibre _ _
  exact isColimitCocone_iff_isColimitCylinder.2 (hpres.congr_map (hG₀G.trans (AreEquivalentMaps.of_eq (Category.id_comp _)))
    (cylinder K ≫ F) _
    (by rw [← Category.assoc, ι₀_cylinder]) (isColimitCocone_iff_isColimitCylinder.1 hF))

end InfinityCat
