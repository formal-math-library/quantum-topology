/-
Tensor products of objects read in the homotopy category, and their images.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.TensorSpan
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap
import Canon.TensorCat.TC.Presentation
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tensor products of objects

The product of two objects that a witness exhibits is their tensor product in the homotopy
category, and maps of symmetric monoidal spaces act on homotopy categories by monoidal functors.
In a symmetric monoidal category an object `z` equivalent to the product of a dual `q` of `p` with
`b` has `z ⊗ z*` equivalent to the product of `p ⊗ q` with `b ⊗ b*`.

* `HigherFusion.hoMap`: a map on homotopy categories, as a map of diagrams.
* `HigherFusion.nonempty_monoidal_map`: it is monoidal.
* `HigherFusion.nonempty_iso_tensor_of_isTensorObj`: tensor products exhibited by witnesses.
* `HigherFusion.nonempty_iso_dualTensor`: the product of an object with its dual.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The functors between homotopy categories of a map, as a map of diagrams. -/
def hoMap (u : A ⟶ B) : hoDiagram A ⟶ hoDiagram B where
  app k := (hoCat.map (u.app k)).toCatHom
  naturality k k' f := Cat.ext <| by
    show hoCat.map (A.map f) ⋙ hoCat.map (u.app k') = hoCat.map (u.app k) ⋙ hoCat.map (B.map f)
    rw [← hoCat.map_comp, ← hoCat.map_comp, u.naturality f]

/-- A map of symmetric monoidal complete spaces is monoidal on homotopy categories. -/
theorem nonempty_monoidal_map (hA : IsSymmetricMonoidalComplete A)
    (hB : IsSymmetricMonoidalComplete B) (u : A ⟶ B) :
    letI := tensorCategory hA
    letI := tensorCategory hB
    Nonempty (hoCat.map (u.app (1 : ℕ))).Monoidal := by
  obtain ⟨br⟩ := SegalDiagram.nonempty_braided_map (hoMap u)
    (FusionFieldTheory.segalDiagram_hoDiagram hA) (FusionFieldTheory.segalDiagram_hoDiagram hB)
  exact ⟨br.toMonoidal⟩

/-- A product exhibited by a witness is the tensor product in the homotopy category. -/
theorem nonempty_iso_tensor_of_isTensorObj (hA : IsSymmetricMonoidalComplete A)
    {x y z : (A.obj (1 : ℕ)).Obj} (h : TensorCat.IsTensorObj A x y z) :
    letI := tensorCategory hA
    Nonempty (hoCat.mk x ⊗ hoCat.mk y ≅ hoCat.mk z) := by
  obtain ⟨p, hx, hy, hz⟩ := h
  let τ : (tensorSpan hA).Point (objMap (A.map (SegalGamma.segalMorphism 2 0)) p)
      (objMap (A.map (SegalGamma.segalMorphism 2 1)) p) (objMap (A.map gammaFold) p) :=
    ⟨p, rfl, rfl, rfl⟩
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj hx
  obtain ⟨j⟩ := hoCat.nonempty_iso_of_isEquivalentObj hy
  obtain ⟨l⟩ := hoCat.nonempty_iso_of_isEquivalentObj hz
  let _ := tensorCategory hA
  exact ⟨(tensorIso i.symm j.symm) ≪≫ asIso (pointHom hA τ) ≪≫
    eqToIso (congrArg (fun g => hoCat.mk (objMap (A.map g) p)) (SegalGamma.hom_ext (by decide))) ≪≫
      l⟩

/-- In a symmetric monoidal category, if `z` is the product of a dual of `p` with `b`, its product
with its dual is that of the products of `p` and of `b` with theirs. -/
theorem nonempty_iso_dualTensor {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]
    [SymmetricCategory 𝒞] {p q b b' z z' : 𝒞} [ExactPairing p q] [ExactPairing b b']
    (hz : ExactPairing z z') (i : z ≅ q ⊗ b) :
    Nonempty (z ⊗ z' ≅ (p ⊗ q) ⊗ (b ⊗ b')) := by
  have : ExactPairing q p := BraidedCategory.exactPairing_swap p q
  have h : ExactPairing z (b' ⊗ p) := exactPairingCongrLeft i
  exact ⟨tensorIso i (rightDualIso hz h ≪≫ β_ b' p) ≪≫
    ⟨tensorμ q b p b', tensorδ q b p b', tensorμ_tensorδ q b p b', tensorδ_tensorμ q b p b'⟩ ≪≫
      tensorIso (β_ q p) (Iso.refl _)⟩

end HigherFusion

end
