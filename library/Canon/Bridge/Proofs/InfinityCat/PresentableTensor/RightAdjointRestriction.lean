import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.InducedFunctor
import Canon.InfinityFoundations.AdjointFunctor.Proofs.Adjoints
import Canon.Lemmas.InfinityCat.Monadicity.Comonadic
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.PresentableTensor.Proofs.Localised
import Canon.Lemmas.InfinityCat.PreservesLimitsOp
import Canon.Lemmas.InfinityCat.SolutionSet.InitialVertex
import Canon.Lemmas.InfinityCat.Stable.IndOfRightExact

/-!
# Functors with left adjoints are determined on generators

A functor `Cᵒᵖ ⟶ D` with a left adjoint is the opposite of a functor `C ⟶ Dᵒᵖ` that preserves
small colimits.  So if `i : J ⟶ C` generates `C` and `D` is presentable, restriction along `iᵒᵖ`
embeds `RFun(Cᵒᵖ, D)` fully into `Fun(Jᵒᵖ, D)`.

See more: Lurie, *Higher topos theory*, Theorem 5.1.5.6, and *Higher algebra*,
Proposition 4.8.1.17.

## Main results

* `InfinityCat.IsFullEmbedding.op`: opposites of full embeddings are full embeddings.
* `InfinityCat.isFullEmbedding_rightAdjointFunctors_pre`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {A X : SSet.{u}}

/-- Isomorphic vertices are isomorphic in the opposite. -/
theorem vertexIso_opObjEquiv_symm [Quasicategory X] {a b : X _⦋0⦌} (h : X.VertexIso a b) :
    X.op.VertexIso (opObjEquiv.symm b) (opObjEquiv.symm a) := by
  obtain ⟨m⟩ := h
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq m.hom
  have hinv : X.IsInvertibleEdge ε.edge := by
    rw [isInvertibleEdge_iff_isIso_homMk, hε]
    exact ⟨m.inv, m.hom_inv_id, m.inv_hom_id⟩
  exact nonempty_hoIso_of_edge (opEdge ε)
    (isInvertibleEdge_of_edge_eq (f := opEdge (Edge.mk' ε.edge)) rfl (isInvertibleEdge_mk' hinv).opEdge)

/-- **The opposite of a full embedding is a full embedding.** -/
theorem IsFullEmbedding.op [Quasicategory X] {f : A ⟶ X} (hf : IsFullEmbedding f) :
    IsFullEmbedding (opFunctor.map f) := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have := JoyalHorn.quasicategory_op (S := (fullSubcomplex X (imageClosure f) : SSet.{u}))
  let Q : Set (X.op _⦋0⦌) := {y | opObjEquiv y ∈ imageClosure f}
  obtain ⟨e, he⟩ := exists_op_fullSubcomplex_iso (Iso.refl X.op)
    (P := imageClosure f) (Q := Q) (fun _ => Iff.rfl)
  refine (isFullEmbedding_of_lift (Q := Q) (r := opFunctor.map (toImageClosure f) ≫ e.hom)
    (fun a b hab ha => ?_) ?_ ((IsEquivalence.op hf).comp (isEquivalence_of_isIso e.hom))).1
  · obtain ⟨x, hx⟩ := ha
    refine ⟨x, ?_⟩
    have h' := vertexIso_opObjEquiv_symm (X := X) hx
    have h'' : X.op.VertexIso b (opObjEquiv.symm (f.app _ x)) := ⟨hab.some.symm ≪≫ h'.some⟩
    exact nonempty_hoIso_map (opFunctorCompOpFunctorIso.hom.app X)
      (vertexIso_opObjEquiv_symm (X := X.op) h'')
  · rw [Category.assoc, he, Iso.refl_hom, Category.comp_id, ← Functor.map_comp, toImageClosure_ι]

/-- The opposite of the maps `Cᵒᵖ ⟶ D`, as the maps `C ⟶ Dᵒᵖ`. -/
def opFunctorsIso (C D : SSet.{u}) : ((ihom C.op).obj D).op ≅ (ihom C).obj D.op :=
  ihomOpIso C.op D ≪≫
    (MonoidalClosed.internalHom.mapIso (opFunctorCompOpFunctorIso.app C).symm.op).app D.op

/-- A map `Cᵒᵖ ⟶ D` corresponds to its opposite. -/
theorem homOfVertex_opFunctorsIso (C D : SSet.{u}) (a : ((ihom C.op).obj D) _⦋0⦌) :
    homOfVertex ((opFunctorsIso C D).hom.app _ (opObjEquiv.symm a)) =
      (opFunctorCompOpFunctorIso.app C).inv ≫ opFunctor.map (homOfVertex a) := by
  refine (homOfVertex_pre (opFunctorCompOpFunctorIso.app C).inv
    ((ihomOpIso C.op D).hom.app _ (opObjEquiv.symm a))).trans ?_
  rw [homOfVertex_ihomOpIso]

/-- The correspondence commutes with restriction. -/
theorem opFunctor_map_pre_opFunctorsIso {J C : SSet.{u}} (i : J ⟶ C) (D : SSet.{u}) :
    opFunctor.map ((pre (opFunctor.map i)).app D) ≫ (opFunctorsIso J D).hom =
      (opFunctorsIso C D).hom ≫ (pre i).app D.op := by
  have h := congrArg (fun w => w.natTrans.app D)
    (expComparison_whiskerLeft opFunctor.{u} (opFunctor.map i))
  have hζ : i ≫ (opFunctorCompOpFunctorIso.app C).inv =
      (opFunctorCompOpFunctorIso.app J).inv ≫ opFunctor.map (opFunctor.map i) :=
    opFunctorCompOpFunctorIso.inv.naturality i
  change opFunctor.map ((pre (opFunctor.map i)).app D) ≫ (ihomOpIso J.op D).hom ≫
      (pre (opFunctorCompOpFunctorIso.app J).inv).app D.op =
    ((ihomOpIso C.op D).hom ≫ (pre (opFunctorCompOpFunctorIso.app C).inv).app D.op) ≫
      (pre i).app D.op
  rw [Category.assoc (ihomOpIso C.op D).hom, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, hζ,
    MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc, ← Category.assoc]
  congr 1
  simpa [ihomOpIso] using h.symm

/-- **Restriction of functors with left adjoints to generators is a full embedding.** -/
theorem isFullEmbedding_rightAdjointFunctors_pre {C D J : SSet.{u}} [Quasicategory C]
    [Quasicategory D] (hD : IsPresentable.{w} D) {i : J ⟶ C} (hi : IsGenerating.{w} i) :
    IsFullEmbedding ((rightAdjointFunctors C.op D).ι ≫ (pre (opFunctor.map i)).app D) := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  -- the maps `g : C ⟶ Dᵒᵖ` whose opposites have left adjoints
  let back : (C ⟶ D.op) → (C.op ⟶ D) := fun g =>
    opFunctor.map g ≫ (opFunctorCompOpFunctorIso.app D).hom
  let S : Set (((ihom C).obj D.op) _⦋0⦌) :=
    {x | ∃ L : D ⟶ C.op, IsLeftAdjoint L (back (homOfVertex x))}
  have hclosed : ∀ a b, ((ihom C).obj D.op).VertexIso a b → a ∈ S → b ∈ S := fun a b hab ⟨L, hL⟩ => by
    have e : NatEquiv (homOfVertex a) (homOfVertex b) := by
      rwa [natEquiv_iff_vertexIso, diagramVertex_homOfVertex_eq, diagramVertex_homOfVertex_eq]
    exact ⟨L, hL.of_natEquiv_right (natEquiv_comp_right (natEquiv_opFunctor_map e) _)⟩
  have hsub : S ⊆ cocontinuousMaps.{w} C D.op := fun x ⟨L, hL⟩ => by
    have h := preservesSmallColimits_opFunctor_map
      (InfinityFoundations.preservesSmallLimits_of_isLeftAdjoint.{w} hL)
    have := JoyalHorn.quasicategory_op (S := C.op)
    have : Quasicategory ((𝟭 SSet.{u}).obj C) := ‹Quasicategory C›
    have : Quasicategory ((opFunctor ⋙ opFunctor).obj C) := JoyalHorn.quasicategory_op (S := C.op)
    have hc := PresentableObj.preservesSmallColimits_comp
      (isEquivalence_of_isIso (opFunctorCompOpFunctorIso.app C).inv).preservesSmallColimits h
    change SSet.PreservesSmallColimits.{w} (homOfVertex x)
    have e : (opFunctorCompOpFunctorIso.app C).inv ≫
        opFunctor.map (back (homOfVertex x)) = homOfVertex x := by
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_
      rfl
    exact e ▸ hc
  have hdet : IsDeterminedOn i S :=
    (hi D.op fun K hK => hasColimitsOfShape_op hD.hasSmallLimits hK).mono hsub hclosed
  obtain ⟨e, he⟩ := exists_op_fullSubcomplex_iso (opFunctorsIso C D)
    (P := {v | ∃ L : D ⟶ C.op, IsLeftAdjoint L ((homVertexEquiv C.op D).symm v)}) (Q := S)
    fun a => by
      change (∃ L : D ⟶ C.op, IsLeftAdjoint L ((homVertexEquiv C.op D).symm a)) ↔
        ∃ L : D ⟶ C.op, IsLeftAdjoint L (back (homOfVertex _))
      rw [homOfVertex_opFunctorsIso, homVertexEquiv_symm_eq_homOfVertex,
        show back _ = homOfVertex a from comp_doubleOp_eq (homOfVertex a)]
  have hop : opFunctor.map ((rightAdjointFunctors C.op D).ι ≫ (pre (opFunctor.map i)).app D) =
      e.hom ≫ restrictionOn i S ≫ (opFunctorsIso J D).inv := by
    rw [restrictionOn, ← Category.assoc e.hom, ← Category.assoc e.hom, he, Functor.map_comp,
      Category.assoc (opFunctor.map _), Category.assoc (opFunctor.map _)]
    refine congrArg (opFunctor.map (rightAdjointFunctors C.op D).ι ≫ ·) ?_
    exact ((Iso.comp_inv_eq _).2 (opFunctor_map_pre_opFunctorsIso i D).symm).symm
  have hR : Quasicategory (rightAdjointFunctors C.op D : SSet.{u}) := quasicategory_fullSubcomplex _
  have hembed : IsFullEmbedding
      (opFunctor.map ((rightAdjointFunctors C.op D).ι ≫ (pre (opFunctor.map i)).app D)) := by
    rw [hop]
    have := JoyalHorn.quasicategory_op (S := (ihom J.op).obj D)
    have := JoyalHorn.quasicategory_op (S := (fullSubcomplex ((ihom C.op).obj D)
      {v | ∃ L : D ⟶ C.op, IsLeftAdjoint L ((homVertexEquiv C.op D).symm v)} : SSet.{u}))
    exact (isEquivalence_of_isIso e.hom).isFullEmbedding.1.comp
      (hdet.comp (isEquivalence_of_isIso (opFunctorsIso J D).inv).isFullEmbedding.1)
  let R : SSet.{u} := rightAdjointFunctors C.op D
  have := JoyalHorn.quasicategory_op (S := (ihom J.op).obj D)
  have := JoyalHorn.quasicategory_op (S := ((ihom J.op).obj D).op)
  have := JoyalHorn.quasicategory_op (S := R)
  have := JoyalHorn.quasicategory_op (S := R.op)
  have : Quasicategory ((𝟭 SSet.{u}).obj R) := hR
  have : Quasicategory ((𝟭 SSet.{u}).obj ((ihom J.op).obj D)) :=
    inferInstanceAs (Quasicategory ((ihom J.op).obj D))
  have : Quasicategory ((opFunctor ⋙ opFunctor).obj R) := JoyalHorn.quasicategory_op (S := R.op)
  have : Quasicategory ((opFunctor ⋙ opFunctor).obj ((ihom J.op).obj D)) :=
    JoyalHorn.quasicategory_op (S := ((ihom J.op).obj D).op)
  have h := (isEquivalence_of_isIso (opFunctorCompOpFunctorIso.app R).inv).isFullEmbedding.1.comp
    (hembed.op.comp
      (isEquivalence_of_isIso
        (opFunctorCompOpFunctorIso.app ((ihom J.op).obj D)).hom).isFullEmbedding.1)
  rw [map_map_doubleOp, Iso.inv_hom_id_assoc] at h
  exact h

end InfinityCat
