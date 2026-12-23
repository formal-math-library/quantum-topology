import Canon.Lemmas.Bordism.HalfProjectiveTheories
import Canon.Lemmas.CategoryTheory.ModuleCatDual
import Canon.Lemmas.LinearAlgebra.ZigzagProjective

/-!
# Duality and finiteness for half-projective topological quantum field theories

The gluings in the two zigzag identities of the bent cylinders over a closed manifold `M` have
`μ = 0`, so a half-projective theory, with respect to any element `x`, takes them to composites.
Hence the modules of `M` and of `M` with the opposite orientation are dual to each other, as for
a topological quantum field theory, and the modules are finitely generated and projective.

## Main definitions

* `BordismB.HalfProjectiveTQFT.exactPairing Z M`: the exact pairing of the modules of `M` and of
  `M.reverse`.
* `BordismB.HalfProjectiveTQFT.dualEquiv Z M`: the module of `M.reverse` is the dual of the
  module of `M`.

## Main results

* `BordismB.HalfProjectiveTQFT.map_ofDiffeo_comp`, `BordismB.HalfProjectiveTQFT.map_comp_ofDiffeo`:
  composition with a mapping cylinder is respected.
* `BordismB.HalfProjectiveTQFT.finite_obj`, `BordismB.HalfProjectiveTQFT.projective_obj`: the
  modules are finitely generated and projective.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

namespace HalfProjectiveTQFT

open ClosedOrientedManifold

variable {m : ℕ} {R : Type} [CommRing R] {x : R} {M N P : ClosedOrientedManifold m}
  (Z : HalfProjectiveTQFT m R x)

open scoped Manifold ContDiff in
/-- The value of a mapping cylinder followed by a class is the composite of the values. -/
theorem map_ofDiffeo_comp (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : N ⟶ P) :
    Z.map ((Hom.ofDiffeo f hf : M ⟶ N) ≫ g) = Z.map (Hom.ofDiffeo f hf : M ⟶ N) ≫ Z.map g := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep g
  exact Z.map_comp_of_gluingRank_eq_zero (ofDiffeo f hf) W (gluingRank_ofDiffeo_left f hf W)

open scoped Manifold ContDiff in
/-- The value of a class followed by a mapping cylinder is the composite of the values. -/
theorem map_comp_ofDiffeo (g : M ⟶ N) (f : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hf : N.orientation.Preserves P.orientation f) :
    Z.map (g ≫ (Hom.ofDiffeo f hf : N ⟶ P)) = Z.map g ≫ Z.map (Hom.ofDiffeo f hf : N ⟶ P) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep g
  exact Z.map_comp_of_gluingRank_eq_zero W (ofDiffeo f hf) (gluingRank_ofDiffeo_right W f hf)

open scoped Manifold ContDiff in
/-- The values of an isomorphism given by a diffeomorphism and of its inverse are inverse to
each other. -/
theorem map_hom_inv_of_eq_ofDiffeo (e : M ≅ N) (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (he : e.hom = Hom.ofDiffeo f hf) :
    Z.map e.hom ≫ Z.map e.inv = 𝟙 _ := by
  have h := Z.map_ofDiffeo_comp f hf e.inv
  rw [← he, e.hom_inv_id, Z.map_id] at h
  exact h.symm

open scoped Manifold ContDiff in
/-- The values of the inverse of an isomorphism given by a diffeomorphism and of the isomorphism
are inverse to each other. -/
theorem map_inv_hom_of_eq_ofDiffeo (e : M ≅ N) (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (he : e.hom = Hom.ofDiffeo f hf) :
    Z.map e.inv ≫ Z.map e.hom = 𝟙 _ := by
  have h := Z.map_comp_ofDiffeo e.inv f hf
  rw [← he, e.inv_hom_id, Z.map_id] at h
  exact h.symm

/-- The value on a class whiskered on the right. -/
theorem map_whiskerRight (f : M ⟶ N) (P : ClosedOrientedManifold m) :
    Z.map (f ▷ P) = (Z.tensorIso M P).inv ≫ Z.map f ▷ Z.obj P ≫ (Z.tensorIso N P).hom := by
  have h := Z.tensorIso_natural f (𝟙 P)
  rw [Z.map_id, tensorHom_id, tensorHom_id] at h
  rw [Iso.eq_inv_comp, h]

/-- The value on a class whiskered on the left. -/
theorem map_whiskerLeft (P : ClosedOrientedManifold m) (f : M ⟶ N) :
    Z.map (P ◁ f) = (Z.tensorIso P M).inv ≫ Z.obj P ◁ Z.map f ≫ (Z.tensorIso P N).hom := by
  have h := Z.tensorIso_natural (𝟙 P) f
  rw [Z.map_id, id_tensorHom, id_tensorHom] at h
  rw [Iso.eq_inv_comp, h]

/-- The value on the associativity isomorphism. -/
theorem map_associator (M N P : ClosedOrientedManifold m) :
    Z.map (α_ M N P).hom = (Z.tensorIso (M ⊗ N) P).inv ≫ (Z.tensorIso M N).inv ▷ Z.obj P ≫
      (α_ (Z.obj M) (Z.obj N) (Z.obj P)).hom ≫ Z.obj M ◁ (Z.tensorIso N P).hom ≫
        (Z.tensorIso M (N ⊗ P)).hom := by
  rw [← Z.associativity M N P]
  simp

/-- The value on the inverse of the associativity isomorphism. -/
theorem map_associator_inv (M N P : ClosedOrientedManifold m) :
    Z.map (α_ M N P).inv = (Z.tensorIso M (N ⊗ P)).inv ≫ Z.obj M ◁ (Z.tensorIso N P).inv ≫
      (α_ (Z.obj M) (Z.obj N) (Z.obj P)).inv ≫ (Z.tensorIso M N).hom ▷ Z.obj P ≫
        (Z.tensorIso (M ⊗ N) P).hom := by
  have h := Z.map_inv_hom_of_eq_ofDiffeo (α_ M N P) (sumAssoc M N P) (preserves_sumAssoc M N P) rfl
  rw [map_associator] at h
  have h2 := congrArg (fun f => f ≫ (Z.tensorIso M (N ⊗ P)).inv ≫
    Z.obj M ◁ (Z.tensorIso N P).inv ≫ (α_ (Z.obj M) (Z.obj N) (Z.obj P)).inv ≫
      (Z.tensorIso M N).hom ▷ Z.obj P ≫ (Z.tensorIso (M ⊗ N) P).hom) h
  simpa using h2

/-- The value on the left unit isomorphism. -/
theorem map_leftUnitor (M : ClosedOrientedManifold m) :
    Z.map (λ_ M).hom = (Z.tensorIso (𝟙_ _) M).inv ≫ Z.unitIso.inv ▷ Z.obj M ≫
      (λ_ (Z.obj M)).hom := by
  rw [Z.left_unitality M]
  simp

/-- The value on the right unit isomorphism. -/
theorem map_rightUnitor (M : ClosedOrientedManifold m) :
    Z.map (ρ_ M).hom = (Z.tensorIso M (𝟙_ _)).inv ≫ Z.obj M ◁ Z.unitIso.inv ≫
      (ρ_ (Z.obj M)).hom := by
  rw [Z.right_unitality M]
  simp

/-- The value on the inverse of the left unit isomorphism. -/
theorem map_leftUnitor_inv (M : ClosedOrientedManifold m) :
    Z.map (λ_ M).inv = (λ_ (Z.obj M)).inv ≫ Z.unitIso.hom ▷ Z.obj M ≫
      (Z.tensorIso (𝟙_ _) M).hom := by
  have h := Z.map_hom_inv_of_eq_ofDiffeo (λ_ M) (emptySum M) (preserves_emptySum M) rfl
  rw [map_leftUnitor] at h
  have h2 := congrArg (fun f => (λ_ (Z.obj M)).inv ≫ Z.unitIso.hom ▷ Z.obj M ≫
    (Z.tensorIso (𝟙_ _) M).hom ≫ f) h
  simpa using h2

/-- The value on the inverse of the right unit isomorphism. -/
theorem map_rightUnitor_inv (M : ClosedOrientedManifold m) :
    Z.map (ρ_ M).inv = (ρ_ (Z.obj M)).inv ≫ Z.obj M ◁ Z.unitIso.hom ≫
      (Z.tensorIso M (𝟙_ _)).hom := by
  have h := Z.map_hom_inv_of_eq_ofDiffeo (ρ_ M) (sumEmpty M) (preserves_sumEmpty M) rfl
  rw [map_rightUnitor] at h
  have h2 := congrArg (fun f => (ρ_ (Z.obj M)).inv ≫ Z.obj M ◁ Z.unitIso.hom ≫
    (Z.tensorIso M (𝟙_ _)).hom ≫ f) h
  simpa using h2

/-- The value on the first zigzag of the bent cylinders over `M`. -/
theorem map_zigzag (M : ClosedOrientedManifold m) :
    Z.map (η_ M M.reverse ▷ M) ≫ Z.map (α_ M M.reverse M).hom ≫ Z.map (M ◁ ε_ M M.reverse) =
      Z.map (λ_ M).hom ≫ Z.map (ρ_ M).inv := by
  have e := congrArg (fun f => Z.map f) (ExactPairing.evaluation_coevaluation M M.reverse)
  have hR : Z.map ((λ_ M).hom ≫ (ρ_ M).inv) = Z.map (λ_ M).hom ≫ Z.map (ρ_ M).inv :=
    Z.map_ofDiffeo_comp (emptySum M) (preserves_emptySum M) _
  have h1 : η_ M M.reverse ▷ M ≫ (α_ M M.reverse M).hom =
      Hom.mk (((cylinder M).bendIn.sum (cylinder M)).relabelOut (sumAssoc M M.reverse M)
        (preserves_sumAssoc M M.reverse M)) :=
    Hom.mk_comp_ofDiffeo _ _ _
  have h2 : Z.map ((η_ M M.reverse ▷ M ≫ (α_ M M.reverse M).hom) ≫ M ◁ ε_ M M.reverse) =
      Z.map (η_ M M.reverse ▷ M ≫ (α_ M M.reverse M).hom) ≫ Z.map (M ◁ ε_ M M.reverse) := by
    rw [h1]
    exact Z.map_comp_of_gluingRank_eq_zero _ _ (gluingRank_zigzag M)
  have h3 : Z.map (η_ M M.reverse ▷ M ≫ (α_ M M.reverse M).hom) =
      Z.map (η_ M M.reverse ▷ M) ≫ Z.map (α_ M M.reverse M).hom :=
    Z.map_comp_ofDiffeo _ (sumAssoc M M.reverse M) (preserves_sumAssoc M M.reverse M)
  rw [← Category.assoc, ← h3, ← h2, Category.assoc, ← hR]
  exact e

/-- The value on the second zigzag of the bent cylinders over `M`. -/
theorem map_zigzag_mate (M : ClosedOrientedManifold m) :
    Z.map (M.reverse ◁ η_ M M.reverse) ≫ Z.map (α_ M.reverse M M.reverse).inv ≫
        Z.map (ε_ M M.reverse ▷ M.reverse) =
      Z.map (ρ_ M.reverse).hom ≫ Z.map (λ_ M.reverse).inv := by
  have e := congrArg (fun f => Z.map f) (ExactPairing.coevaluation_evaluation M M.reverse)
  have hR : Z.map ((ρ_ M.reverse).hom ≫ (λ_ M.reverse).inv) =
      Z.map (ρ_ M.reverse).hom ≫ Z.map (λ_ M.reverse).inv :=
    Z.map_ofDiffeo_comp (sumEmpty M.reverse) (preserves_sumEmpty M.reverse) _
  have h1 : M.reverse ◁ η_ M M.reverse ≫ (α_ M.reverse M M.reverse).inv =
      Hom.mk (((cylinder M.reverse).sum (cylinder M).bendIn).relabelOut
        (sumAssoc M.reverse M M.reverse).symm (preserves_sumAssoc_symm M.reverse M M.reverse)) :=
    Hom.mk_comp_ofDiffeo _ _ _
  have h2 : Z.map ((M.reverse ◁ η_ M M.reverse ≫ (α_ M.reverse M M.reverse).inv) ≫
        ε_ M M.reverse ▷ M.reverse) =
      Z.map (M.reverse ◁ η_ M M.reverse ≫ (α_ M.reverse M M.reverse).inv) ≫
        Z.map (ε_ M M.reverse ▷ M.reverse) := by
    rw [h1]
    exact Z.map_comp_of_gluingRank_eq_zero _ _ (gluingRank_zigzag_mate M)
  have h3 : Z.map (M.reverse ◁ η_ M M.reverse ≫ (α_ M.reverse M M.reverse).inv) =
      Z.map (M.reverse ◁ η_ M M.reverse) ≫ Z.map (α_ M.reverse M M.reverse).inv :=
    Z.map_comp_ofDiffeo _ (sumAssoc M.reverse M M.reverse).symm
      (preserves_sumAssoc_symm M.reverse M M.reverse)
  rw [← Category.assoc, ← h3, ← h2, Category.assoc, ← hR]
  exact e

/-- The modules of a half-projective theory on `M` and on `M` with the opposite orientation are
dual to each other: the coevaluation and the evaluation are the values on the two bent
cylinders, composed with the structure isomorphisms. -/
@[reducible]
def exactPairing (M : ClosedOrientedManifold m) : ExactPairing (Z.obj M) (Z.obj M.reverse) where
  coevaluation' := Z.unitIso.hom ≫ Z.map (η_ M M.reverse) ≫ (Z.tensorIso M M.reverse).inv
  evaluation' := (Z.tensorIso M.reverse M).hom ≫ Z.map (ε_ M M.reverse) ≫ Z.unitIso.inv
  evaluation_coevaluation' := by
    have k := Z.map_zigzag M
    rw [map_whiskerRight, map_associator, map_whiskerLeft, map_leftUnitor,
      map_rightUnitor_inv] at k
    simp only [Category.assoc, Iso.hom_inv_id_assoc, cancel_epi] at k
    have k' : Z.map (η_ M M.reverse) ▷ Z.obj M ≫ (Z.tensorIso M M.reverse).inv ▷ Z.obj M ≫
        (α_ (Z.obj M) (Z.obj M.reverse) (Z.obj M)).hom ≫
          Z.obj M ◁ (Z.tensorIso M.reverse M).hom ≫ Z.obj M ◁ Z.map (ε_ M M.reverse) =
        Z.unitIso.inv ▷ Z.obj M ≫ (λ_ (Z.obj M)).hom ≫ (ρ_ (Z.obj M)).inv ≫
          Z.obj M ◁ Z.unitIso.hom := by
      rw [← cancel_mono (Z.tensorIso M (𝟙_ _)).hom]
      simpa only [Category.assoc] using k
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% k']
    simp
  coevaluation_evaluation' := by
    have k := Z.map_zigzag_mate M
    rw [map_whiskerRight, map_associator_inv, map_whiskerLeft, map_rightUnitor,
      map_leftUnitor_inv] at k
    simp only [Category.assoc, Iso.hom_inv_id_assoc, cancel_epi] at k
    have k' : Z.obj M.reverse ◁ Z.map (η_ M M.reverse) ≫
        Z.obj M.reverse ◁ (Z.tensorIso M M.reverse).inv ≫
          (α_ (Z.obj M.reverse) (Z.obj M) (Z.obj M.reverse)).inv ≫
            (Z.tensorIso M.reverse M).hom ▷ Z.obj M.reverse ≫
              Z.map (ε_ M M.reverse) ▷ Z.obj M.reverse =
        Z.obj M.reverse ◁ Z.unitIso.inv ≫ (ρ_ (Z.obj M.reverse)).hom ≫
          (λ_ (Z.obj M.reverse)).inv ≫ Z.unitIso.hom ▷ Z.obj M.reverse := by
      rw [← cancel_mono (Z.tensorIso (𝟙_ _) M.reverse).hom]
      simpa only [Category.assoc] using k
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% k']
    simp

/-- The modules of a half-projective theory are finitely generated. -/
theorem finite_obj (M : ClosedOrientedManifold m) : Module.Finite R (Z.obj M) :=
  letI := Z.exactPairing M
  ModuleCat.finite_of_exactPairing (Z.obj M) (Z.obj M.reverse)

/-- The modules of a half-projective theory are projective. -/
theorem projective_obj (M : ClosedOrientedManifold m) : Module.Projective R (Z.obj M) :=
  letI := Z.exactPairing M
  Module.projective_of_zigzag (η_ (Z.obj M) (Z.obj M.reverse)).hom
    (ε_ (Z.obj M) (Z.obj M.reverse)).hom
    (ModuleCat.rid_lTensor_evaluation_assoc_coevaluation (Z.obj M) (Z.obj M.reverse))

/-- The module of a half-projective theory on `M` with the opposite orientation is the dual of
the module on `M`: an element `b` corresponds to the linear form which pairs `b` with the
elements of the module of `M` through the value on the cylinder over `M` with both ends
incoming. -/
def dualEquiv (M : ClosedOrientedManifold m) : Z.obj M.reverse ≃ₗ[R] Module.Dual R (Z.obj M) :=
  letI := Z.exactPairing M
  ModuleCat.exactPairingDualEquiv (Z.obj M) (Z.obj M.reverse)

end HalfProjectiveTQFT

end BordismB
