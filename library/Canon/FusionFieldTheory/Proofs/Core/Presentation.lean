/-
The space of objects of a presented 3-category of finite tensor categories is 3-truncated.
-/
import Canon.HigherCat.ArrowSpace
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.FusionFieldTheory.Proofs.Core.PathArrow
import Canon.FusionFieldTheory.Proofs.Core.Truncation
import Canon.Lemmas.HigherCat.BoundaryFilling
import Canon.TensorCat.TC.Presentation

/-!
# The homotopy type of a presented 3-category of finite tensor categories

In a complete fold Segal space the loops of the space of objects at an object are the invertible
endomorphisms, so truncation of the spaces of endomorphisms bounds that of the space of objects.
For a presentation of the 3-category of finite tensor categories the 3-morphisms are homotopy
discrete, so the spaces of objects, of 1-morphisms and of 2-morphisms are 3-, 2- and 1-truncated.

* `FusionFieldTheory.Core.isTruncatedSpace_core_succ`: the step.
* `FusionFieldTheory.Core.isTruncatedSpace_core`: the space of objects is 3-truncated.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace FusionFieldTheory.Core

open HigherCat NUpleSimplicialSpace TensorCat

/-- In a complete `(n + 1)`-fold Segal space, if every object is equivalent to one whose space of
endomorphisms is `j`-truncated, then the space of objects is `(j + 1)`-truncated. -/
theorem isTruncatedSpace_core_succ {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {j : ℕ}
    (h : ∀ x : X.Obj, ∃ b : X.Obj, IsEquivalentObj X b x ∧
      IsTruncatedSpace j (X.homSpace b b).core) :
    IsTruncatedSpace (j + 1) X.core := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  let t := toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))
  have hgt : g ≫ t = 𝟙 _ := hom_zeroIndex_ext _ _
  have htg : t ≫ g = 𝟙 _ := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  let e : X.core ≅ X.zeroSlice _⦋0⦌ :=
    X.mapIso (Iso.op
      (⟨t, g, htg, hgt⟩ : (consFunctor n).obj (⦋0⦌, zeroIndex n) ≅ zeroIndex (n + 1)))
  have hZ := isCompleteSegalSpace_zeroSlice hX
  have := hZ.1.1 0
  have : SSet.KanComplex X.core := hX.2.1 _
  suffices IsTruncatedSpace (j + 1) (X.zeroSlice _⦋0⦌) from
    ⟨inferInstance, fun k hk =>
      ((isWeakEquivalence_of_isIso e.hom).exists_comp_eq_iff _).2 (this.2 k hk)⟩
  refine isTruncatedSpace_succ_of_loops fun z => ?_
  obtain ⟨b, hb, hT⟩ := h (e.inv.app (op ⦋0⦌) z)
  refine ⟨X.objZero b, ?_, isTruncatedSpace_paths _ _ _ hZ hT⟩
  have hz : X.objZero (e.inv.app (op ⦋0⦌) z) = z :=
    congrArg (fun φ => φ.app (op ⦋0⦌) z) e.inv_hom_id
  exact ((π₀_mk_objZero_eq_iff X b _).2
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 hb)).trans (congrArg SSet.π₀.mk hz)

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A)
include P

/-- In a presentation the space of 2-morphisms between two labelled 1-morphisms is
1-truncated. -/
theorem isTruncatedSpace_twoHom_core {C D : FinTensorCat.{w, w, w + 1} k}
    (M N : FinBimodCat k C D) :
    IsTruncatedSpace 1 (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).core := by
  have h1 := isCompleteNFoldSegal_homSpace P.complete (P.obj C) (P.obj D)
  have h2 := isCompleteNFoldSegal_homSpace h1 (P.one M) (P.one N)
  refine isTruncatedSpace_core_succ h2 fun x => ?_
  obtain ⟨f, hf⟩ := P.two_essSurj x
  refine ⟨P.two f, hf, ?_⟩
  have h3 := isCompleteNFoldSegal_homSpace h2 (P.two f) (P.two f)
  have : SSet.KanComplex
      ((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).homSpace (P.two f) (P.two f)).core :=
    h3.2.1 _
  obtain ⟨S, φ, hφ⟩ := P.three_discrete f f
  have : SSet.KanComplex ((SimplicialObject.const (Type w)).obj S) := discrete_kanComplex S
  exact ⟨inferInstance, fun _ hk =>
    (hφ.exists_comp_eq_iff _).2 fun a => exists_boundary_ι_comp_eq_discrete (by omega) a⟩

/-- In a presentation the space of 1-morphisms between two labelled objects is 2-truncated. -/
theorem isTruncatedSpace_oneHom_core (C D : FinTensorCat.{w, w, w + 1} k) :
    IsTruncatedSpace 2 (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).core := by
  have h1 := isCompleteNFoldSegal_homSpace P.complete (P.obj C) (P.obj D)
  refine isTruncatedSpace_core_succ h1 fun x => ?_
  obtain ⟨M, hM⟩ := P.one_essSurj x
  exact ⟨P.one M, hM, isTruncatedSpace_twoHom_core P M M⟩

/-- The space of objects of a presented 3-category of finite tensor categories is 3-truncated:
its boundaries of simplices of dimension at least 5 can be filled. -/
theorem isTruncatedSpace_core : IsTruncatedSpace 3 (A.obj (1 : ℕ)).core := by
  refine isTruncatedSpace_core_succ P.complete fun x => ?_
  obtain ⟨C, hC⟩ := P.obj_essSurj x
  exact ⟨P.obj C, hC, isTruncatedSpace_oneHom_core P C C⟩

end FusionFieldTheory.Core
