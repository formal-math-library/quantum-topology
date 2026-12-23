import Canon.Lemmas.DouglasReutter.DeloopingTwist

/-!
# The duals of a delooping

Let a pivotal 2-category have a single object, identity folds and identity cusps, and let `F` be a
braided monoidal functor from a braided category with duals to the category of 1-endomorphisms
which takes an automorphism `θ` to the right-over twists.  Then `F` takes the dual of an object
to the chosen adjoint of its image, the coevaluation to the chosen unit, and the evaluation
twisted by `θ` and the braiding to the chosen counit.

## Main results

* `DouglasReutter.LoopTrace.counit_eq_curl`: a counit is determined by the curl.
* `DouglasReutter.exists_iso_endDual_of_rightOverTwist`: the duals.
-/

namespace DouglasReutter

open CategoryTheory MonoidalCategory

namespace LoopTrace

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X X' Z : C}
  {η : 𝟙_ C ⟶ X ⊗ X'} {ev : X' ⊗ X ⟶ 𝟙_ C}

/-- A morphism of the dual that fixes the unit of an exact pair is the identity. -/
theorem eq_id_of_unit_eq (hz : X' ◁ η ≫ (α_ X' X X').inv ≫ ev ▷ X' = (ρ_ X').hom ≫ (λ_ X').inv)
    (w : X' ⟶ X') (h : η ≫ X ◁ w = η) : w = 𝟙 X' := by
  calc w = (ρ_ X').inv ≫ ((ρ_ X').hom ≫ (λ_ X').inv) ≫ (λ_ X').hom ≫ w := by simp
    _ = (ρ_ X').inv ≫ (X' ◁ η ≫ (α_ X' X X').inv ≫ ev ▷ X') ≫ (λ_ X').hom ≫ w := by rw [hz]
    _ = (ρ_ X').inv ≫ X' ◁ (η ≫ X ◁ w) ≫ (α_ X' X X').inv ≫ ev ▷ X' ≫ (λ_ X').hom := by
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    _ = (ρ_ X').inv ≫ (X' ◁ η ≫ (α_ X' X X').inv ≫ ev ▷ X') ≫ (λ_ X').hom := by
      rw [h]; simp only [Category.assoc]
    _ = 𝟙 X' := by rw [hz]; simp

open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The first zigzag of the image of the dual of an object under a monoidal functor. -/
theorem map_zigzag {D : Type*} [Category D] [MonoidalCategory D] [RightRigidCategory C]
    (F : C ⥤ D) [F.Monoidal] (X : C) :
    (ε F ≫ F.map (η_ X (Xᘁ : C)) ≫ δ F X (Xᘁ : C)) ▷ F.obj X ≫ (α_ _ _ _).hom ≫
        F.obj X ◁ (μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ Functor.OplaxMonoidal.η F) =
      (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
  have h := congrArg F.map (ExactPairing.evaluation_coevaluation X (Xᘁ : C))
  simp only [F.map_comp, map_whiskerLeft, map_whiskerRight, map_associator, map_leftUnitor,
    map_rightUnitor_inv, Category.assoc, μ_δ_assoc] at h
  simp only [← Category.assoc, cancel_mono] at h
  simp only [Category.assoc, cancel_epi] at h
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h]
  simp [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]

open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The second zigzag of the image of the dual of an object under a monoidal functor. -/
theorem map_zigzag' {D : Type*} [Category D] [MonoidalCategory D] [RightRigidCategory C]
    (F : C ⥤ D) [F.Monoidal] (X : C) :
    F.obj (Xᘁ : C) ◁ (ε F ≫ F.map (η_ X (Xᘁ : C)) ≫ δ F X (Xᘁ : C)) ≫ (α_ _ _ _).inv ≫
        (μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ Functor.OplaxMonoidal.η F) ▷ F.obj (Xᘁ : C) =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  have h := congrArg F.map (ExactPairing.coevaluation_evaluation X (Xᘁ : C))
  simp only [F.map_comp, map_whiskerLeft, map_whiskerRight, map_associator_inv,
    map_rightUnitor, map_leftUnitor_inv, Category.assoc, μ_δ_assoc] at h
  simp only [← Category.assoc, cancel_mono] at h
  simp only [Category.assoc, cancel_epi] at h
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h]
  simp [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp_assoc]

variable [BraidedCategory C]

/-- The curl of a loop is the straightening of the counit read through the inverse braiding. -/
theorem curl_eq_straighten (ε : X ⊗ X' ⟶ 𝟙_ C) :
    curl η ε = (λ_ X).inv ≫ η ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ((β_ X X').inv ≫ ε) ≫ (ρ_ X).hom := by
  have h : X ◁ η ≫ (α_ X X X').inv ≫ (β_ X X).hom ▷ X' ≫ (α_ X X X').hom ≫ X ◁ (β_ X X').hom =
      (β_ X (𝟙_ C)).hom ≫ η ▷ X ≫ (α_ X X' X).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_tensor_right_hom]
    simp
  have h' := congrArg (fun q => q ≫ X ◁ ((β_ X X').inv ≫ ε)) h
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
    whiskerLeft_hom_inv_assoc] at h'
  rw [curl, loopTrace, reassoc_of% h']
  simp [braiding_tensorUnit_right]

/-- **The counit is determined by the curl.**  If `η` and `ev` form an exact pair, every counit
`ε` is the evaluation `ev` composed with the braiding and the curl of the loop of `η` and `ε`. -/
theorem counit_eq_curl (hz : X' ◁ η ≫ (α_ X' X X').inv ≫ ev ▷ X' = (ρ_ X').hom ≫ (λ_ X').inv)
    (ε : X ⊗ X' ⟶ 𝟙_ C) : ε = curl η ε ▷ X' ≫ (β_ X X').hom ≫ ev := by
  have key : ∀ e : X' ⊗ X ⟶ 𝟙_ C,
      e = X' ◁ ((λ_ X).inv ≫ η ▷ X ≫ (α_ X X' X).hom ≫ X ◁ e ≫ (ρ_ X).hom) ≫ ev := fun e => by
    calc e = 𝟙 _ ⊗≫ ((ρ_ X').hom ≫ (λ_ X').inv) ▷ X ⊗≫ 𝟙_ C ◁ e ⊗≫ 𝟙 (𝟙_ C) := by monoidal
      _ = 𝟙 _ ⊗≫ (X' ◁ η ≫ (α_ X' X X').inv ≫ ev ▷ X') ▷ X ⊗≫ 𝟙_ C ◁ e ⊗≫ 𝟙 (𝟙_ C) := by
        rw [hz]
      _ = 𝟙 _ ⊗≫ (X' ◁ η) ▷ X ⊗≫ (ev ▷ (X' ⊗ X) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 (𝟙_ C) := by monoidal
      _ = 𝟙 _ ⊗≫ (X' ◁ η) ▷ X ⊗≫ ((X' ⊗ X) ◁ e ≫ ev ▷ 𝟙_ C) ⊗≫ 𝟙 (𝟙_ C) := by
        rw [← whisker_exchange]
      _ = _ := by monoidal
  rw [BraidedCategory.braiding_naturality_left_assoc, curl_eq_straighten,
    ← key ((β_ X X').inv ≫ ε), Iso.hom_inv_id_assoc]

end LoopTrace

open Bicategory SemistrictMonoidal MonoidalOpposite

universe w v u v₁ u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  [Subsingleton B] {P : M.PlanarPivotal}

open MonoidalCategory in
/-- The chosen counit of the adjoint of a 1-endomorphism, as a morphism `X* ⊗ X ⟶ 𝟙`. -/
def endPairEval (P : M.PlanarPivotal) (X : EndUnit M) : endDual P X ⊗ X ⟶ 𝟙_ (EndUnit M) :=
  Quiver.Hom.mop (Y := 𝟙_ (EndMonoidal M.tensorUnit))
    (eqToHom (congrArg (· ≫ P.dual (X.unmop : M.tensorUnit ⟶ M.tensorUnit))
        (P.dual_dual _).symm) ≫
      (P.adj (P.dual (X.unmop : M.tensorUnit ⟶ M.tensorUnit))).counit)

open MonoidalCategory in
/-- The first zigzag of the chosen unit and counit of the adjoint. -/
theorem endPair_zigzag (P : M.PlanarPivotal) (X : EndUnit M) :
    endPairUnit P X ▷ X ≫ (MonoidalCategoryStruct.associator _ _ _).hom ≫ X ◁ endPairEval P X =
      (λ_ X).hom ≫ (ρ_ X).inv := by
  apply Quiver.Hom.unmop_inj
  obtain ⟨f⟩ := X
  have hd : HEq (f : M.tensorUnit ⟶ M.tensorUnit) (P.dual (P.dual f)) :=
    (heq_of_eq (P.dual_dual f)).symm
  have hzig : Bicategory.whiskerLeft (P.dual (P.dual f)) (P.adj (P.dual f)).unit ≫
      (Bicategory.associator (P.dual (P.dual f)) (P.dual f) (P.dual (P.dual f))).inv ≫
      Bicategory.whiskerRight (P.adj (P.dual f)).counit (P.dual (P.dual f)) =
      (Bicategory.rightUnitor _).hom ≫ (Bicategory.leftUnitor _).inv := by
    rw [← (P.adj (P.dual f)).right_triangle]
    dsimp only [rightZigzag]
    bicategory
  refine CellEq.eq ((CellEq.comp (CellEq.whiskerLeft hd (cellEq_endPairUnit P f))
    (CellEq.comp ((CellEq.associator_inv _ _ _).trans ((CellEq.id ?_).trans
      (CellEq.associator_inv _ _ _).symm))
      (CellEq.whiskerRight (CellEq.eqToHom_comp _ (CellEq.rfl' _)) hd))).trans
    ((CellEq.of_eq hzig).trans (CellEq.comp ((CellEq.unitors _).2.2.1.trans
      ((CellEq.id hd).symm.trans (CellEq.unitors _).2.2.1.symm))
      ((CellEq.unitors _).2.1.trans ((CellEq.id hd).symm.trans (CellEq.unitors _).2.1.symm)))))
  exact hom_comp_heq hd (hom_comp_heq HEq.rfl hd)

open MonoidalCategory in
/-- The second zigzag of the chosen unit and counit of the adjoint. -/
theorem endPair_zigzag' (P : M.PlanarPivotal) (X : EndUnit M) :
    endDual P X ◁ endPairUnit P X ≫ (MonoidalCategoryStruct.associator _ _ _).inv ≫
      endPairEval P X ▷ endDual P X = (ρ_ (endDual P X)).hom ≫ (λ_ (endDual P X)).inv := by
  apply Quiver.Hom.unmop_inj
  obtain ⟨f⟩ := X
  have hd : HEq (f : M.tensorUnit ⟶ M.tensorUnit) (P.dual (P.dual f)) :=
    (heq_of_eq (P.dual_dual f)).symm
  have hzig : Bicategory.whiskerRight (P.adj (P.dual f)).unit (P.dual f) ≫
      (Bicategory.associator (P.dual f) (P.dual (P.dual f)) (P.dual f)).hom ≫
      Bicategory.whiskerLeft (P.dual f) (P.adj (P.dual f)).counit =
      (Bicategory.leftUnitor _).hom ≫ (Bicategory.rightUnitor _).inv := by
    rw [← (P.adj (P.dual f)).left_triangle]
    dsimp only [leftZigzag]
    bicategory
  refine CellEq.eq ((CellEq.comp (CellEq.whiskerRight (cellEq_endPairUnit P f) HEq.rfl)
    (CellEq.comp ((CellEq.associator_hom _ _ _).trans ((CellEq.id ?_).trans
      (CellEq.associator_hom _ _ _).symm))
      (CellEq.whiskerLeft HEq.rfl (CellEq.eqToHom_comp _ (CellEq.rfl' _))))).trans
    (CellEq.of_eq hzig))
  exact hom_comp_heq HEq.rfl (hom_comp_heq hd HEq.rfl)

open MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal in
omit [Subsingleton B] in
/-- If an isomorphism carries the image of the coevaluation of `X` to the chosen unit and the
image of the evaluation, composed with the braiding and an endomorphism `t` of `X`, to the
chosen counit, then the curl of the image of `X` is the image of `t`. -/
theorem endCurl_eq_of_iso_endDual {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (F : C ⥤ EndUnit M)
    [hF : @Functor.Braided C _ _ _ (EndUnit M) _ _ M.toGrayMonoid.endUnitBraided F] (X : C)
    (t : X ⟶ X) (e : F.obj (Xᘁ : C) ≅ endDual P (F.obj X))
    (hu : ε F ≫ F.map (η_ X (Xᘁ : C)) ≫ δ F X (Xᘁ : C) ≫ F.obj X ◁ e.hom =
      endPairUnit P (F.obj X))
    (hc : F.obj X ◁ e.hom ≫ endPairCounit P (F.obj X) =
      μ F X (Xᘁ : C) ≫ F.map (t ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) ≫
        Functor.OplaxMonoidal.η F) :
    endCurl P (F.obj X) = F.map t := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  let η₀ := ε F ≫ F.map (η_ X (Xᘁ : C)) ≫ δ F X (Xᘁ : C)
  let ev₀ := μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ Functor.OplaxMonoidal.η F
  have hnat := LoopTrace.curl_naturality η₀ (F.obj X ◁ e.hom ≫ endPairCounit P (F.obj X))
    (endPairUnit P (F.obj X)) (endPairCounit P (F.obj X)) (𝟙 (F.obj X)) e.inv
    (by rw [← hu]; simp [η₀, ← MonoidalCategory.whiskerLeft_comp])
    (by simp [← MonoidalCategory.whiskerLeft_comp_assoc])
  have hk : F.obj X ◁ e.hom ≫ endPairCounit P (F.obj X) =
      F.map t ▷ F.obj (Xᘁ : C) ≫ (β_ _ _).hom ≫ ev₀ := by
    rw [hc]
    simp [ev₀, Functor.map_braiding]
  rw [hk] at hnat
  rw [endCurl, ← (Category.id_comp (LoopTrace.curl (endPairUnit P (F.obj X)) _)), ← hnat,
    Category.comp_id, LoopTrace.curl_eq_straighten, BraidedCategory.braiding_naturality_left_assoc,
    Iso.inv_hom_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (η₀ ▷ F.obj X ≫ (F.obj X ⊗ F.obj (Xᘁ : C)) ◁ F.map t) ⊗≫ F.obj X ◁ ev₀ ⊗≫ 𝟙 _ := by
      monoidal
    _ = F.map t ⊗≫ (η₀ ▷ F.obj X ≫ (MonoidalCategoryStruct.associator _ _ _).hom ≫
        F.obj X ◁ ev₀) ⊗≫ 𝟙 _ := by
      rw [← MonoidalCategory.whisker_exchange]
      monoidal
    _ = _ := by
      rw [LoopTrace.map_zigzag F X]
      monoidal

variable (S : Pivotal P)
  (hi : ∀ A : B, ∃ h : _ = _, S.coev A = eqToHom h) (he : ∀ A : B, ∃ h : _ = _, S.ev A = eqToHom h)
  (hC : ∀ A : B, ∃ h : _ = _, (S.cuspC A).hom = eqToHom h)
  (hD : ∀ A : B, ∃ h : _ = _, (S.cuspD A).hom = eqToHom h)
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C ⥤ EndUnit M}
  (hτ : ∀ X : C, ∃ τ : leftMate M S.dualObj S.coev S.ev S.dualObj_dualObj
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) ⟶
      rightMate M S.dualObj S.coev S.ev ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit),
    IsRightOverTwist M S.dualObj S.coev S.ev S.dualObj_dualObj P S.cuspC S.cuspD
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) τ ∧
      HEq τ (F.map (θ.hom.app X)).unmop)
  [hF : @Functor.Braided C _ _ _ (EndUnit M) _ _ M.toGrayMonoid.endUnitBraided F]

include hi he hC hD hτ hF

open MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- **The duals of a delooping.**  The chosen adjoint of `F X` is the image of the dual of `X`,
the chosen unit is the image of the coevaluation and the chosen counit is the image of the
evaluation composed with the braiding and the twist. -/
theorem exists_iso_endDual_of_rightOverTwist (X : C) :
    ∃ e : F.obj (Xᘁ : C) ≅ endDual P (F.obj X),
      ε F ≫ F.map (η_ X (Xᘁ : C)) ≫ δ F X (Xᘁ : C) ≫ F.obj X ◁ e.hom = endPairUnit P (F.obj X) ∧
      F.obj X ◁ e.hom ≫ endPairCounit P (F.obj X) =
        μ F X (Xᘁ : C) ≫
          F.map (θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) ≫
            Functor.OplaxMonoidal.η F := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  let η₀ := ε F ≫ F.map (η_ X (Xᘁ : C)) ≫ δ F X (Xᘁ : C)
  let ev₀ := μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ Functor.OplaxMonoidal.η F
  have hz₀ := LoopTrace.map_zigzag F X
  have hz₀' := LoopTrace.map_zigzag' F X
  let u : F.obj (Xᘁ : C) ⟶ endDual P (F.obj X) :=
    (MonoidalCategoryStruct.rightUnitor _).inv ≫ _ ◁ endPairUnit P (F.obj X) ≫
      (MonoidalCategoryStruct.associator _ _ _).inv ≫ ev₀ ▷ _ ≫
      (MonoidalCategoryStruct.leftUnitor _).hom
  let w : endDual P (F.obj X) ⟶ F.obj (Xᘁ : C) :=
    (MonoidalCategoryStruct.rightUnitor _).inv ≫ _ ◁ η₀ ≫
      (MonoidalCategoryStruct.associator _ _ _).inv ≫ endPairEval P (F.obj X) ▷ _ ≫
      (MonoidalCategoryStruct.leftUnitor _).hom
  have hu : η₀ ≫ F.obj X ◁ u = endPairUnit P (F.obj X) :=
    LoopTrace.unit_factor η₀ ev₀ hz₀ _
  have hw : endPairUnit P (F.obj X) ≫ F.obj X ◁ w = η₀ :=
    LoopTrace.unit_factor _ _ (endPair_zigzag P (F.obj X)) _
  have huw : u ≫ w = 𝟙 _ := LoopTrace.eq_id_of_unit_eq hz₀' _ (by
    rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% hu, hw])
  have hwu : w ≫ u = 𝟙 _ := LoopTrace.eq_id_of_unit_eq (endPair_zigzag' P (F.obj X)) _ (by
    rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% hw, hu])
  refine ⟨⟨u, w, huw, hwu⟩, by simpa [η₀] using hu, ?_⟩
  have hcurl : LoopTrace.curl η₀ (F.obj X ◁ u ≫ endPairCounit P (F.obj X)) =
      endCurl P (F.obj X) := by
    have h := LoopTrace.curl_naturality η₀ (F.obj X ◁ u ≫ endPairCounit P (F.obj X))
      (endPairUnit P (F.obj X)) (endPairCounit P (F.obj X)) (𝟙 (F.obj X)) w
      (by rw [hw]; simp) (by
        rw [MonoidalCategory.id_whiskerRight, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, hwu,
          MonoidalCategory.whiskerLeft_id, Category.id_comp])
    simpa [endCurl] using h
  have hk := LoopTrace.counit_eq_curl hz₀' (F.obj X ◁ u ≫ endPairCounit P (F.obj X))
  rw [hcurl, ← map_twist_eq_endCurl S hi he hC hD hτ X] at hk
  rw [hk]
  simp [Functor.map_braiding]

end DouglasReutter
