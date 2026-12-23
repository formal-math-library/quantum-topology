import Canon.Geometry.Manifold.Bordism.HalationCategory

open CategoryTheory Limits Opposite Manifold Module
open scoped ContDiff

noncomputable section

namespace ProManifold.Halation

open SmoothManifoldCat

variable {X X' : SmoothManifoldCat}

/-- The hypothesis on `j : X' → X` for restricting halations over `X` to `X'`: `j` is a smooth
embedding (`X'` is a submanifold of `X`), and `e ∘ j` is a smooth embedding for every smooth
embedding `e` of `X` into the interior of a manifold `Y`. The print says only ⸤submanifold⸥, the
first clause; the second follows from it once the composition of smooth embeddings is proved, which
Mathlib does not yet do, so it is carried here as a hypothesis.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def RestrictHyp (j : C^∞⟮X'.I, X'.M; X.I, X.M⟯) : Prop :=
  IsSmoothEmbedding X'.I X.I ∞ j ∧
    ∀ (Y : SmoothManifoldCat) (e : X.InteriorEmbedding Y),
      IsSmoothEmbedding X'.I Y.I ∞ (e.toFun ∘ j)

/-- The ambient manifold `Y` of a chosen representative embedding `X ↪ Y` of a halation `A`.


See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def repAmbient (A : ProManifold.Halation X) : SmoothManifoldCat :=
  Classical.choose (Classical.choose_spec A.property)

/-- A chosen representative embedding `X ↪ Y` of a halation `A`, into the interior of `Y`.


See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def repEmb (A : ProManifold.Halation X) : X.InteriorEmbedding A.repAmbient :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec A.property))

/-- The chosen isomorphism, under `X`, of the halation `A` with the halation of its chosen
representative embedding.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def repIso (A : ProManifold.Halation X) : Under.mk A.obj.hom ≅ Under.mk A.repEmb.toNbhd :=
  Classical.choice
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec A.property))).2

/-- Under `RestrictHyp j`, the composite of the chosen representative embedding of `A` with `j`
is a smooth embedding.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem restrict_hyp {j : C^∞⟮X'.I, X'.M; X.I, X.M⟯} (hj : RestrictHyp j)
    (A : ProManifold.Halation X) :
    IsSmoothEmbedding X'.I A.repAmbient.I ∞ (A.repEmb.toFun ∘ j) :=
  hj.2 _ _

/-- The *restriction* `X̂|_{X'}` of a halation `X ↪ X̂` over `X` to a submanifold `j : X' ↪ X`:
choose a representative embedding `X ↪ Y` and take the halation of `X' ↪ X ↪ Y`, whose
pro-manifold runs through the open `Z ⊆ Y` without boundary containing `X'`. That the value does
not depend on the chosen representative, up to isomorphism, is not proved here.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def restrict (j : C^∞⟮X'.I, X'.M; X.I, X.M⟯) (hj : RestrictHyp j) :
    ProManifold.Halation X → ProManifold.Halation X' := fun A =>
  ⟨Under.mk (A.repEmb.restrict j (restrict_hyp hj A)).toNbhd,
    ⟨_, _, A.repEmb.restrict j (restrict_hyp hj A), rfl, ⟨Iso.refl _⟩⟩⟩

end ProManifold.Halation

namespace SmoothManifoldCat.InteriorEmbedding

variable {X X' Y : SmoothManifoldCat}

/-- The restriction map `(X' ⊆ Y)^ → (X ⊆ Y)^` lies over `j`: composed with the halation of
`X' ↪ Y` it is `j` followed by the halation of `X ↪ Y`.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem toNbhd_restrict_comp_restrictNbhdMap (e : X.InteriorEmbedding Y)
    (j : C^∞⟮X'.I, X'.M; X.I, X.M⟯) (hj : IsSmoothEmbedding X'.I Y.I ∞ (e.toFun ∘ j)) :
    (e.restrict j hj).toNbhd ≫ e.restrictNbhdMap j hj =
      ProManifold.ofFunctor.map j ≫ e.toNbhd := by
  have hj' : colimit.ι ((ProManifold.of X).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) ≫
      (ProManifold.ofFunctor.map j).hom.unop =
        coyoneda.map (show X' ⟶ X from j).op ≫
          colimit.ι ((ProManifold.of X').diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) :=
    colimit.ι_desc _ _
  have hr : ∀ V, colimit.ι ((e.restrict j hj).nbhd.diagram.op ⋙ coyoneda) V ≫
      (e.restrict j hj).toNbhd.hom.unop = coyoneda.map ((e.restrict j hj).corestrict V.unop).op ≫
        colimit.ι ((ProManifold.of X').diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) :=
    fun V => colimit.ι_desc _ _
  apply InducedCategory.hom_ext
  apply Quiver.Hom.unop_inj
  apply colimit.hom_ext
  intro U
  erw [colimit.ι_desc_assoc, colimit.ι_desc_assoc]
  erw [Category.assoc, hj']
  dsimp only
  erw [hr]
  ext T g
  rfl

end SmoothManifoldCat.InteriorEmbedding

namespace ProManifold.Halation

variable {X X' : SmoothManifoldCat}

/-- The map `X̂|_{X'} → X̂` of pro-manifolds from the restriction of a halation to the halation:
the restriction map at the chosen representative, followed by the chosen isomorphism.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def restrictMap (j : C^∞⟮X'.I, X'.M; X.I, X.M⟯) (hj : RestrictHyp j)
    (A : ProManifold.Halation X) : (A.restrict j hj).obj.right ⟶ A.obj.right :=
  A.repEmb.restrictNbhdMap j (restrict_hyp hj A) ≫ A.repIso.inv.right

/-- The restriction of a halation lies over `j`: `X' → X̂|_{X'} → X̂` equals `X' → X → X̂`.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem restrictMap_comm (j : C^∞⟮X'.I, X'.M; X.I, X.M⟯) (hj : RestrictHyp j)
    (A : ProManifold.Halation X) :
    (A.restrict j hj).obj.hom ≫ A.restrictMap j hj = ProManifold.ofFunctor.map j ≫ A.obj.hom := by
  have hw : A.repEmb.toNbhd ≫ A.repIso.inv.right = A.obj.hom := Under.w A.repIso.inv
  change (A.repEmb.restrict j (restrict_hyp hj A)).toNbhd ≫
      (A.repEmb.restrictNbhdMap j (restrict_hyp hj A) ≫ A.repIso.inv.right) = _
  rw [← Category.assoc, SmoothManifoldCat.InteriorEmbedding.toNbhd_restrict_comp_restrictNbhdMap]
  erw [Category.assoc, hw]
  rfl

end ProManifold.Halation

end
