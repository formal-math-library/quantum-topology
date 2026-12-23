/-
The images of the cylinders of a state sum as a theory of extended bordisms.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.PlainRestriction
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualUnion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.Transport

/-!
# The images of cylinders as a plain theory

A consistent state sum that respects gluings and disjoint unions of bordisms gives, on the images
of its cylinders, a theory satisfying the laws that dimension counts need: the coherence
bordisms act as those of the theory of the dual surfaces.

## Main results

* `FieldTheoryResults.Orbifold.IsStateSum.isPlainTheory_image`: the laws.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DGGPR DefectTQFT BordismB.ClosedOrientedManifold

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Isomorphisms of equal surfaces with one diffeomorphism have corresponding operators. -/
theorem operator_eqToHom (Z : RTTheory k θ r) {A B A' B' : DecoratedSurface C} (hA : A = A')
    (hB : B = B') (g : SurfaceIso A B) (g' : SurfaceIso A' B')
    (h : HEq g.toDiffeomorph g'.toDiffeomorph) :
    eqToHom (congrArg Z.obj hA) ≫ (MappingCylinder.operator Z.isGraphTQFT.1 g').hom =
      (MappingCylinder.operator Z.isGraphTQFT.1 g).hom ≫ eqToHom (congrArg Z.obj hB) := by
  subst hA hB
  obtain rfl : g = g' := SurfaceIso.ext (eq_of_heq h)
  simp

namespace IsStateSum

variable {V : StateValues D Z} (hV : IsStateSum D Z V)

/-- The inclusions are monomorphisms. -/
theorem mono_triangulationIncl (S : BordismB.ExtendedSurface)
    (τ : OrderedTriangulation S.surface) : Mono (hV.triangulationIncl S τ) :=
  (ModuleCat.mono_iff_injective _).2 (hV.injective_triangulationIncl S τ)

/-- A mapping cylinder acts on the images by the operator of the diffeomorphism. -/
theorem imageMap_mappingCylinder_incl {S T : BordismB.ExtendedSurface}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hL : S.lagrangian.comap
      (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian)
    (σ : OrderedTriangulation T.surface) :
    hV.imageMap (BordismB.ExtendedBordismB.mappingCylinder f hf) ≫ hV.triangulationIncl T σ =
      hV.triangulationIncl S (pullTriangulation f hf σ) ≫
        (MappingCylinder.operator Z.isGraphTQFT.1 (pullIso D hf hL σ)).hom ≫
          V (trivialCylinder T) σ σ := by
  rw [hV.imageMap_incl _ (pullTriangulation f hf σ) σ, hV.value_mappingCylinder hf hL σ]

/-- A triangulation of `(S ⊔ T) ⊔ U` includes the products as the theory does. -/
theorem imageTensor_incl_left {S T U : BordismB.ExtendedSurface}
    (a : OrderedTriangulation S.surface) (b : OrderedTriangulation T.surface)
    (c : OrderedTriangulation U.surface) (ab : OrderedTriangulation (S.sum T).surface)
    (p : OrderedTriangulation ((S.sum T).sum U).surface)
    (hab : ∃ x y, OrderedTriangulation.IsSum (X := S.surface) (Y := T.surface) ab a b x y)
    (hp : ∃ x y, OrderedTriangulation.IsSum (X := (S.sum T).surface) (Y := U.surface) p ab c x y) :
    ((hV.imageTensor S T).hom ▷ hV.imageSpace U) ≫ (hV.imageTensor (S.sum T) U).hom ≫
        hV.triangulationIncl ((S.sum T).sum U) p =
      ((hV.triangulationIncl S a ⊗ₘ hV.triangulationIncl T b) ⊗ₘ hV.triangulationIncl U c) ≫
        ((Z.μ _ _).hom ▷ _) ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj
          ((congrArg (fun X : DecoratedSurface C => X.sum _) (sum_dualSurface D hab)).trans
            (sum_dualSurface D hp))) := by
  rw [hV.imageTensor_incl_of_isSum hp (sum_dualSurface D hp), ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, hV.imageTensor_incl_of_isSum hab (sum_dualSurface D hab),
    Category.id_comp]
  conv_lhs => rw [← Category.comp_id (hV.triangulationIncl U c)]
  rw [← tensorHom_comp_tensorHom, tensorHom_id, comp_whiskerRight, Category.assoc,
    Category.assoc, reassoc_of% (eqToHom_whiskerRight_μ Z (sum_dualSurface D hab) _)]
  simp only [eqToHom_trans]

/-- A triangulation of `S ⊔ (T ⊔ U)` includes the products as the theory does. -/
theorem imageTensor_incl_right {S T U : BordismB.ExtendedSurface}
    (a : OrderedTriangulation S.surface) (b : OrderedTriangulation T.surface)
    (c : OrderedTriangulation U.surface) (bc : OrderedTriangulation (T.sum U).surface)
    (σ : OrderedTriangulation (S.sum (T.sum U)).surface)
    (hbc : ∃ x y, OrderedTriangulation.IsSum (X := T.surface) (Y := U.surface) bc b c x y)
    (hσ : ∃ x y,
      OrderedTriangulation.IsSum (X := S.surface) (Y := (T.sum U).surface) σ a bc x y) :
    (hV.imageSpace S ◁ (hV.imageTensor T U).hom) ≫ (hV.imageTensor S (T.sum U)).hom ≫
        hV.triangulationIncl (S.sum (T.sum U)) σ =
      (hV.triangulationIncl S a ⊗ₘ (hV.triangulationIncl T b ⊗ₘ hV.triangulationIncl U c)) ≫
        (_ ◁ (Z.μ _ _).hom) ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj
          ((congrArg (fun X => DecoratedSurface.sum _ X) (sum_dualSurface D hbc)).trans
            (sum_dualSurface D hσ))) := by
  rw [hV.imageTensor_incl_of_isSum hσ (sum_dualSurface D hσ), ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, hV.imageTensor_incl_of_isSum hbc (sum_dualSurface D hbc),
    Category.id_comp]
  conv_lhs => rw [← Category.comp_id (hV.triangulationIncl S a)]
  rw [← tensorHom_comp_tensorHom, id_tensorHom, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc,
    reassoc_of% (whiskerLeft_eqToHom_μ Z _ (sum_dualSurface D hbc))]
  simp only [eqToHom_trans]

/-- A map that acts on unions of triangulations by the symmetry is the symmetry. -/
theorem imageTensor_braiding_of_incl {S T : BordismB.ExtendedSurface}
    (F : hV.imageSpace (S.sum T) ⟶ hV.imageSpace (T.sum S))
    (a : OrderedTriangulation S.surface) (b : OrderedTriangulation T.surface)
    (p : OrderedTriangulation (S.sum T).surface) (σ : OrderedTriangulation (T.sum S).surface)
    (hp : ∃ x y, OrderedTriangulation.IsSum (X := S.surface) (Y := T.surface) p a b x y)
    (hσ : ∃ x y, OrderedTriangulation.IsSum (X := T.surface) (Y := S.surface) σ b a x y)
    (g : SurfaceIso (D.dualSurface (S.sum T) p) (D.dualSurface (T.sum S) σ))
    (hg : HEq (SurfaceIso.sumComm (D.dualSurface S a) (D.dualSurface T b)).toDiffeomorph
      g.toDiffeomorph)
    (hF : F ≫ hV.triangulationIncl (T.sum S) σ = hV.triangulationIncl (S.sum T) p ≫
      (MappingCylinder.operator Z.isGraphTQFT.1 g).hom ≫ V (trivialCylinder (T.sum S)) σ σ) :
    (hV.imageTensor S T).hom ≫ F =
      (β_ (hV.imageSpace S) (hV.imageSpace T)).hom ≫ (hV.imageTensor T S).hom := by
  have := hV.mono_triangulationIncl (T.sum S) σ
  obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder
    (SurfaceIso.sumComm (D.dualSurface S a) (D.dualSurface T b))
  have hb := Z.isGraphTQFT.1.braided _ _ M hM
  beta_reduce at hb
  rw [MappingCylinder.map_eq_operator Z.isGraphTQFT.1 hM] at hb
  have hop := operator_eqToHom Z (sum_dualSurface D hp) (sum_dualSurface D hσ) _ g hg
  rw [← cancel_mono (hV.triangulationIncl (T.sum S) σ), Category.assoc, Category.assoc, hF,
    reassoc_of% (hV.imageTensor_incl_of_isSum hp (sum_dualSurface D hp)), reassoc_of% hop,
    reassoc_of% hb,
    ← hV.triangulationIncl_cylinder (T.sum S) σ σ,
    reassoc_of% (hV.imageTensor_incl_of_isSum hσ (sum_dualSurface D hσ))]
  simp only [BraidedCategory.braiding_naturality_assoc]

/-- The symmetries of the spaces agree with that of the bordisms. -/
theorem imageTensor_braiding (S T : BordismB.ExtendedSurface) :
    (hV.imageTensor S T).hom ≫ hV.imageMap (BordismB.ExtendedBordismB.mappingCylinder
        (S := S.sum T) (S' := T.sum S) (sumComm S.surface T.surface)
        (preserves_sumComm S.surface T.surface)) =
      (β_ (hV.imageSpace S) (hV.imageSpace T)).hom ≫ (hV.imageTensor T S).hom :=
  hV.imageTensor_braiding_of_incl _ (hV.base S) (hV.base T) _ _
    (isSum_pull_sumComm (hV.base S) (hV.base T)) ⟨_, _, OrderedTriangulation.isSum_sum⟩ _ HEq.rfl
    (hV.imageMap_mappingCylinder_incl (S := S.sum T) (T := T.sum S) _
      (BordismB.sumLagrangian_comap_sumComm S.lagrangian T.lagrangian)
      ((hV.base T).sum (hV.base S)))

/-- A map that acts on unions of triangulations by the associativity is the associator. -/
theorem imageTensor_associator_of_incl {S T U : BordismB.ExtendedSurface}
    (F : hV.imageSpace ((S.sum T).sum U) ⟶ hV.imageSpace (S.sum (T.sum U)))
    (a : OrderedTriangulation S.surface) (b : OrderedTriangulation T.surface)
    (c : OrderedTriangulation U.surface) (ab : OrderedTriangulation (S.sum T).surface)
    (bc : OrderedTriangulation (T.sum U).surface)
    (p : OrderedTriangulation ((S.sum T).sum U).surface)
    (σ : OrderedTriangulation (S.sum (T.sum U)).surface)
    (hab : ∃ x y, OrderedTriangulation.IsSum (X := S.surface) (Y := T.surface) ab a b x y)
    (hp : ∃ x y, OrderedTriangulation.IsSum (X := (S.sum T).surface) (Y := U.surface) p ab c x y)
    (hbc : ∃ x y, OrderedTriangulation.IsSum (X := T.surface) (Y := U.surface) bc b c x y)
    (hσ : ∃ x y, OrderedTriangulation.IsSum (X := S.surface) (Y := (T.sum U).surface) σ a bc x y)
    (g : SurfaceIso (D.dualSurface ((S.sum T).sum U) p) (D.dualSurface (S.sum (T.sum U)) σ))
    (hg : HEq (SurfaceIso.sumAssoc (D.dualSurface S a) (D.dualSurface T b)
      (D.dualSurface U c)).toDiffeomorph g.toDiffeomorph)
    (hF : F ≫ hV.triangulationIncl (S.sum (T.sum U)) σ =
      hV.triangulationIncl ((S.sum T).sum U) p ≫
        (MappingCylinder.operator Z.isGraphTQFT.1 g).hom ≫
          V (trivialCylinder (S.sum (T.sum U))) σ σ) :
    ((hV.imageTensor S T).hom ▷ hV.imageSpace U) ≫ (hV.imageTensor (S.sum T) U).hom ≫ F =
      (α_ (hV.imageSpace S) (hV.imageSpace T) (hV.imageSpace U)).hom ≫
        (hV.imageSpace S ◁ (hV.imageTensor T U).hom) ≫ (hV.imageTensor S (T.sum U)).hom := by
  have := hV.mono_triangulationIncl (S.sum (T.sum U)) σ
  obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder
    (SurfaceIso.sumAssoc (D.dualSurface S a) (D.dualSurface T b) (D.dualSurface U c))
  have hb := Z.isGraphTQFT.1.associativity _ _ _ M hM
  beta_reduce at hb
  rw [MappingCylinder.map_eq_operator Z.isGraphTQFT.1 hM] at hb
  have hop := operator_eqToHom Z
    ((congrArg (fun X : DecoratedSurface C => X.sum _) (sum_dualSurface D hab)).trans
      (sum_dualSurface D hp))
    ((congrArg (fun X => DecoratedSurface.sum _ X) (sum_dualSurface D hbc)).trans
      (sum_dualSurface D hσ)) _ g hg
  rw [← cancel_mono (hV.triangulationIncl (S.sum (T.sum U)) σ)]
  simp only [Category.assoc]
  rw [hF, reassoc_of% (hV.imageTensor_incl_left a b c ab p hab hp), reassoc_of% hop,
    reassoc_of% hb]
  conv_rhs => rw [← hV.triangulationIncl_cylinder (S.sum (T.sum U)) σ σ,
    reassoc_of% (hV.imageTensor_incl_right a b c bc σ hbc hσ)]
  rw [associator_naturality_assoc]

/-- The associators of the spaces agree with that of the bordisms. -/
theorem imageTensor_associator (S T U : BordismB.ExtendedSurface) :
    ((hV.imageTensor S T).hom ▷ hV.imageSpace U) ≫ (hV.imageTensor (S.sum T) U).hom ≫
        hV.imageMap (BordismB.ExtendedBordismB.mappingCylinder (S := (S.sum T).sum U)
          (S' := S.sum (T.sum U)) (sumAssoc S.surface T.surface U.surface)
          (preserves_sumAssoc S.surface T.surface U.surface)) =
      (α_ (hV.imageSpace S) (hV.imageSpace T) (hV.imageSpace U)).hom ≫
        (hV.imageSpace S ◁ (hV.imageTensor T U).hom) ≫ (hV.imageTensor S (T.sum U)).hom :=
  hV.imageTensor_associator_of_incl _ (hV.base S) (hV.base T) (hV.base U) _ _ _ _
    ⟨_, _, OrderedTriangulation.isSum_sum⟩
    (isSum_pull_sumAssoc (hV.base S) (hV.base T) (hV.base U))
    ⟨_, _, OrderedTriangulation.isSum_sum⟩ ⟨_, _, OrderedTriangulation.isSum_sum⟩ _ HEq.rfl
    (hV.imageMap_mappingCylinder_incl (S := (S.sum T).sum U) (T := S.sum (T.sum U)) _
      (BordismB.sumLagrangian_comap_sumAssoc S.lagrangian T.lagrangian U.lagrangian)
      ((hV.base S).sum ((hV.base T).sum (hV.base U))))

/-- A map that acts on unions with the empty surface on the left as the unit does is the left
unitor. -/
theorem imageTensor_leftUnitor_of_incl {S : BordismB.ExtendedSurface}
    (F : hV.imageSpace (BordismB.ExtendedSurface.empty.sum S) ⟶ hV.imageSpace S)
    (e : OrderedTriangulation BordismB.ExtendedSurface.empty.surface)
    (a : OrderedTriangulation S.surface)
    (p : OrderedTriangulation (BordismB.ExtendedSurface.empty.sum S).surface)
    (hp : ∃ x y, OrderedTriangulation.IsSum (X := BordismB.ExtendedSurface.empty.surface)
      (Y := S.surface) p e a x y)
    (g : SurfaceIso (D.dualSurface (BordismB.ExtendedSurface.empty.sum S) p) (D.dualSurface S a))
    (hg : HEq (SurfaceIso.emptySum (D.dualSurface S a)).toDiffeomorph g.toDiffeomorph)
    (hF : F ≫ hV.triangulationIncl S a =
      hV.triangulationIncl (BordismB.ExtendedSurface.empty.sum S) p ≫
        (MappingCylinder.operator Z.isGraphTQFT.1 g).hom ≫ V (trivialCylinder S) a a) :
    (λ_ (hV.imageSpace S)).hom = (hV.imageUnit.hom ▷ hV.imageSpace S) ≫
      (hV.imageTensor BordismB.ExtendedSurface.empty S).hom ≫ F := by
  have := hV.mono_triangulationIncl S a
  obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder
    (SurfaceIso.emptySum (D.dualSurface S a))
  have hb := Z.isGraphTQFT.1.left_unitality _ M hM
  beta_reduce at hb
  rw [MappingCylinder.map_eq_operator Z.isGraphTQFT.1 hM] at hb
  have hop := operator_eqToHom Z
    ((congrArg (fun X : DecoratedSurface C => X.sum _) (hV.dualSurface_empty e)).trans
      (sum_dualSurface D hp)) rfl _ g hg
  rw [eqToHom_refl, Category.comp_id] at hop
  rw [← cancel_mono (hV.triangulationIncl S a)]
  simp only [Category.assoc]
  rw [hF, reassoc_of% (hV.imageTensor_incl_of_isSum hp (sum_dualSurface D hp)), ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, hV.imageUnit_incl e (hV.dualSurface_empty e), Category.id_comp]
  conv_rhs =>
    rw [← Category.id_comp (Z.unit.hom ≫ _), ← Category.comp_id (hV.triangulationIncl S a)]
  rw [← tensorHom_comp_tensorHom_assoc, tensorHom_id, comp_whiskerRight_assoc, id_tensorHom,
    reassoc_of% (eqToHom_whiskerRight_μ Z (hV.dualSurface_empty e) _), eqToHom_trans_assoc,
    reassoc_of% hop, ← reassoc_of% hb, leftUnitor_naturality_assoc,
    hV.triangulationIncl_cylinder]

/-- The left unitors of the spaces agree with that of the bordisms. -/
theorem imageTensor_leftUnitor (S : BordismB.ExtendedSurface) :
    (λ_ (hV.imageSpace S)).hom = (hV.imageUnit.hom ▷ hV.imageSpace S) ≫
      (hV.imageTensor BordismB.ExtendedSurface.empty S).hom ≫
      hV.imageMap (BordismB.ExtendedBordismB.mappingCylinder
        (S := BordismB.ExtendedSurface.empty.sum S) (S' := S) (emptySum S.surface)
        (preserves_emptySum S.surface)) :=
  hV.imageTensor_leftUnitor_of_incl _ (hV.base _) (hV.base S) _
    (isSum_pull_emptySum (hV.base BordismB.ExtendedSurface.empty) (hV.base S)) _ HEq.rfl
    (hV.imageMap_mappingCylinder_incl (S := BordismB.ExtendedSurface.empty.sum S) (T := S) _
      (BordismB.sumLagrangian_comap_emptySum S.lagrangian) (hV.base S))

/-- A map that acts on unions with the empty surface on the right as the unit does is the right
unitor. -/
theorem imageTensor_rightUnitor_of_incl {S : BordismB.ExtendedSurface}
    (F : hV.imageSpace (S.sum BordismB.ExtendedSurface.empty) ⟶ hV.imageSpace S)
    (a : OrderedTriangulation S.surface)
    (e : OrderedTriangulation BordismB.ExtendedSurface.empty.surface)
    (p : OrderedTriangulation (S.sum BordismB.ExtendedSurface.empty).surface)
    (hp : ∃ x y, OrderedTriangulation.IsSum (X := S.surface)
      (Y := BordismB.ExtendedSurface.empty.surface) p a e x y)
    (g : SurfaceIso (D.dualSurface (S.sum BordismB.ExtendedSurface.empty) p) (D.dualSurface S a))
    (hg : HEq (SurfaceIso.sumEmpty (D.dualSurface S a)).toDiffeomorph g.toDiffeomorph)
    (hF : F ≫ hV.triangulationIncl S a =
      hV.triangulationIncl (S.sum BordismB.ExtendedSurface.empty) p ≫
        (MappingCylinder.operator Z.isGraphTQFT.1 g).hom ≫ V (trivialCylinder S) a a) :
    (ρ_ (hV.imageSpace S)).hom = (hV.imageSpace S ◁ hV.imageUnit.hom) ≫
      (hV.imageTensor S BordismB.ExtendedSurface.empty).hom ≫ F := by
  have := hV.mono_triangulationIncl S a
  obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder
    (SurfaceIso.sumEmpty (D.dualSurface S a))
  have hb := Z.isGraphTQFT.1.right_unitality _ M hM
  beta_reduce at hb
  rw [MappingCylinder.map_eq_operator Z.isGraphTQFT.1 hM] at hb
  have hop := operator_eqToHom Z
    ((congrArg (fun X => DecoratedSurface.sum _ X) (hV.dualSurface_empty e)).trans
      (sum_dualSurface D hp)) rfl _ g hg
  rw [eqToHom_refl, Category.comp_id] at hop
  rw [← cancel_mono (hV.triangulationIncl S a)]
  simp only [Category.assoc]
  rw [hF, reassoc_of% (hV.imageTensor_incl_of_isSum hp (sum_dualSurface D hp)), ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, hV.imageUnit_incl e (hV.dualSurface_empty e), Category.id_comp]
  conv_rhs =>
    rw [← Category.id_comp (Z.unit.hom ≫ _), ← Category.comp_id (hV.triangulationIncl S a)]
  rw [← tensorHom_comp_tensorHom_assoc, tensorHom_id, id_tensorHom,
    MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% (whiskerLeft_eqToHom_μ Z _ (hV.dualSurface_empty e)), eqToHom_trans_assoc,
    reassoc_of% hop, ← reassoc_of% hb, rightUnitor_naturality_assoc,
    hV.triangulationIncl_cylinder]

/-- The right unitors of the spaces agree with that of the bordisms. -/
theorem imageTensor_rightUnitor (S : BordismB.ExtendedSurface) :
    (ρ_ (hV.imageSpace S)).hom = (hV.imageSpace S ◁ hV.imageUnit.hom) ≫
      (hV.imageTensor S BordismB.ExtendedSurface.empty).hom ≫
      hV.imageMap (BordismB.ExtendedBordismB.mappingCylinder
        (S := S.sum BordismB.ExtendedSurface.empty) (S' := S) (sumEmpty S.surface)
        (preserves_sumEmpty S.surface)) :=
  hV.imageTensor_rightUnitor_of_incl _ (hV.base S) (hV.base _) _
    (isSum_pull_sumEmpty (hV.base S) (hV.base BordismB.ExtendedSurface.empty)) _ HEq.rfl
    (hV.imageMap_mappingCylinder_incl (S := S.sum BordismB.ExtendedSurface.empty) (T := S) _
      (BordismB.sumLagrangian_comap_sumEmpty S.lagrangian) (hV.base S))

/-- **The images of the cylinders satisfy the laws of a plain theory**, if the values respect
gluings and unions of bordisms. -/
theorem isPlainTheory_image
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    (hunion : ∀ {S T S' T' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S T)
      (W' : BordismB.ExtendedBordismB S' T') (τ : OrderedTriangulation S.surface)
      (σ : OrderedTriangulation T.surface) (τ' : OrderedTriangulation S'.surface)
      (σ' : OrderedTriangulation T'.surface) (τ'' : OrderedTriangulation (S.sum S').surface)
      (σ'' : OrderedTriangulation (T.sum T').surface),
      (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) →
      (∃ a b, OrderedTriangulation.IsSum (X := T.surface) (Y := T'.surface) σ'' σ σ' a b) →
      ∀ (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'')
        (h' : (D.dualSurface T σ).sum (D.dualSurface T' σ') = D.dualSurface (T.sum T') σ''),
        (V W τ σ ⊗ₘ V W' τ' σ') ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h') =
          (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ V (W.sum W') τ'' σ'') :
    IsPlainTheory hV.imageSpace (fun {_ _} W => hV.imageMap W) hV.imageTensor hV.imageUnit where
  map_class W W' h hw := by
    simp only [IsFoamSum.imageMap, hV.value_eq_of_equiv W W' (Quotient.exact h) hw]
  map_gluing {S T U} W₁ W₂ X j₁ j₂ h := by
    simp only [IsFoamSum.imageMap, Category.assoc, hV.baseProj_baseIncl_assoc]
    rw [← hcomp W₁ W₂ X j₁ j₂ h (hV.base S) (hV.base T) (hV.base U)]
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    rw [← Category.assoc (V W₁ _ _) (V (trivialCylinder T) _ _), hV.comp_cylinder]
  map_cylinder S := by
    simp only [IsFoamSum.imageMap]
    rw [hV.baseIncl_cylinder_assoc, hV.baseIncl_baseProj]
  map_sum {S S' T T'} W W' := by
    have := hV.mono_triangulationIncl (T.sum T')
      (hV.unionTriangulation T T' (hV.base T) (hV.base T'))
    rw [← cancel_mono (hV.triangulationIncl (T.sum T')
      (hV.unionTriangulation T T' (hV.base T) (hV.base T')))]
    simp only [Category.assoc]
    rw [hV.imageMap_incl (W.sum W') (hV.unionTriangulation S S' (hV.base S) (hV.base S')) _,
      hV.imageTensor_incl, reassoc_of% (hV.imageTensor_incl S S' (hV.base S) (hV.base S')),
      IsFoamSum.unionIso, IsFoamSum.unionIso]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    rw [← hunion W W' _ _ _ _ _ _ (hV.isSum_unionTriangulation S S' _ _)
      (hV.isSum_unionTriangulation T T' _ _)
      (hV.dualSurface_unionTriangulation S S' _ _) (hV.dualSurface_unionTriangulation T T' _ _),
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, ← hV.imageMap_incl,
      ← hV.imageMap_incl]
  map_associator := hV.imageTensor_associator
  map_leftUnitor := hV.imageTensor_leftUnitor
  map_rightUnitor := hV.imageTensor_rightUnitor
  map_braiding := hV.imageTensor_braiding

end IsStateSum

end FieldTheoryResults.Orbifold

end
