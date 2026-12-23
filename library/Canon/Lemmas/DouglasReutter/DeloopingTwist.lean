import Canon.Lemmas.DouglasReutter.RightOverTwist
import Canon.TensorCat.Ribbon

/-!
# The twists carried to the right-over twists form a ribbon structure

Let a pivotal 2-category have a single object, identity folds and identity cusps.  The curl of
a 1-endomorphism of the unit object is natural, it is multiplicative up to the double braiding,
and it is compatible with the chosen adjoints.  So if a braided monoidal equivalence from a
braided category with duals to the category of 1-endomorphisms takes an automorphism `θ` of the
identity functor to the right-over twists, then `θ` is a ribbon structure.

## Main results

* `DouglasReutter.map_twist_eq_endCurl`: the image of the twist is the curl.
* `DouglasReutter.isTwist_of_rightOverTwist`: the balancing axiom.
* `DouglasReutter.isRibbon_of_rightOverTwist`: the twist is a ribbon structure.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite

universe w v u v₁ u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}

section Curl

open MonoidalCategory

/-- The conjugate of a 2-morphism, as a morphism between the chosen adjoints. -/
def endDualMap (P : M.PlanarPivotal) {X Y : EndUnit M} (a : X ⟶ Y) :
    endDual P Y ⟶ endDual P X :=
  Quiver.Hom.mop (conjugateEquiv (P.adj (Y.unmop : M.tensorUnit ⟶ M.tensorUnit))
    (P.adj (X.unmop : M.tensorUnit ⟶ M.tensorUnit)) a.unmop)

/-- The chosen counits slide past every 2-morphism. -/
theorem endPairCounit_slide (P : M.PlanarPivotal) {X Y : EndUnit M} (a : X ⟶ Y) :
    a ▷ endDual P Y ≫ endPairCounit P Y = X ◁ endDualMap P a ≫ endPairCounit P X := by
  apply Quiver.Hom.unmop_inj
  exact (Adjunction.conjugateEquiv_counit _ _ a.unmop).symm

/-- The chosen units of the adjoints slide past every 2-morphism. -/
theorem endPairUnit_slide (P : M.PlanarPivotal) {X Y : EndUnit M} (a : X ⟶ Y) :
    endPairUnit P Y ≫ Y ◁ endDualMap P a = endPairUnit P X ≫ a ▷ endDual P X := by
  apply Quiver.Hom.unmop_inj
  obtain ⟨f⟩ := X
  obtain ⟨g⟩ := Y
  let α : (f : M.tensorUnit ⟶ M.tensorUnit) ⟶ g := a.unmop
  let β := conjugateEquiv (P.adj g) (P.adj f) α
  change ((P.adj (P.dual g)).unit ≫ eqToHom (congrArg (P.dual g ≫ ·) (P.dual_dual g))) ≫
      Bicategory.whiskerRight β g =
    ((P.adj (P.dual f)).unit ≫ eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual f))) ≫
      Bicategory.whiskerLeft (P.dual f) α
  have h : conjugateEquiv (P.adj (P.dual f)) (P.adj (P.dual g)) β =
      eqToHom (P.dual_dual f) ≫ α ≫ eqToHom (P.dual_dual g).symm := by
    rw [show β = _ from P.mate_eq α, Equiv.apply_symm_apply]
  have h' := Adjunction.unit_conjugateEquiv (P.adj (P.dual f)) (P.adj (P.dual g)) β
  rw [h] at h'
  simp only [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom] at h'
  have h'' := congrArg (fun t => t ≫ eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual g))) h'
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h''
  rw [Category.assoc, Category.assoc, h'']
  congr 1
  rw [← Bicategory.whiskerLeft_eqToHom (P.dual g) (P.dual_dual g),
    ← Bicategory.whiskerLeft_eqToHom (P.dual f) (P.dual_dual g), Bicategory.whisker_exchange]

/-- The curl commutes with every 2-morphism. -/
theorem endCurl_naturality (P : M.PlanarPivotal) {X Y : EndUnit M} (a : X ⟶ Y) :
    endCurl P X ≫ a = a ≫ endCurl P Y :=
  @LoopTrace.curl_naturality _ _ _ _ _ _ _ (endPairUnit P X) (endPairCounit P X)
    (endPairUnit P Y) (endPairCounit P Y) M.toGrayMonoid.endUnitBraided a (endDualMap P a)
    (endPairUnit_slide P a) (endPairCounit_slide P a)

end Curl

variable [Subsingleton B]

omit [Subsingleton B] in
/-- The chosen unit of the adjoint of a 1-endomorphism is the unit of the adjunction. -/
theorem cellEq_endPairUnit (P : M.PlanarPivotal) (f : M.tensorUnit ⟶ M.tensorUnit) :
    CellEq (endPairUnit P (mop f)).unmop (P.adj (P.dual f)).unit :=
  CellEq.comp_eqToHom _ (CellEq.rfl' _)

omit [Subsingleton B] in
/-- The adjoint of a composite is the composite of the adjoints, as objects. -/
theorem endDual_tensorObj (P : M.PlanarPivotal) (f g : M.tensorUnit ⟶ M.tensorUnit) :
    endDual P (mop (g ≫ f)) =
      MonoidalCategoryStruct.tensorObj (endDual P (mop g)) (endDual P (mop f)) :=
  congrArg mop (P.dual_comp g f)

omit [Subsingleton B] in
/-- An equality of objects of the category of 1-endomorphisms is an identity 2-morphism. -/
theorem cellEq_eqToHom_unmop {X Y : EndUnit M} (e : X = Y) :
    CellEq (B := B) (eqToHom e).unmop (𝟙 (Y.unmop : M.tensorUnit ⟶ M.tensorUnit)) := by
  subst e
  exact CellEq.rfl' _

/-- The unit of a composite adjunction in a strict 2-category. -/
theorem cellEq_comp_unit {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (A₁ : f₁ ⊣ g₁) (A₂ : f₂ ⊣ g₂) :
    CellEq (A₁.comp A₂).unit (A₁.unit ≫ eqToHom (congrArg (f₁ ≫ ·) (Strict.id_comp g₁).symm) ≫
      f₁ ◁ A₂.unit ▷ g₁) := by
  have h : (A₁.comp A₂).unit = A₁.unit ≫ (f₁ ◁ (λ_ g₁).inv ≫ f₁ ◁ A₂.unit ▷ g₁) ≫
      (f₁ ◁ (α_ f₂ g₂ g₁).hom ≫ (α_ f₁ f₂ (g₂ ≫ g₁)).inv) := by
    simp [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit, bicategoricalComp]
  rw [h]
  refine CellEq.comp (CellEq.rfl' _) (CellEq.comp_id ?_ ?_)
  · rw [Strict.leftUnitor_eqToIso, eqToIso.inv, Bicategory.whiskerLeft_eqToHom]
    exact CellEq.rfl' _
  · exact CellEq.id_comp (((CellEq.whiskerLeft HEq.rfl (CellEq.associator_hom _ _ _)).trans
      (CellEq.of_eq (Bicategory.whiskerLeft_id _ _))).trans (CellEq.id
        (hom_comp_heq (HEq.refl f₁) (heq_of_eq (Strict.assoc f₂ g₂ g₁).symm))))
      ((CellEq.associator_inv _ _ _).trans (CellEq.id
        (hom_comp_heq (HEq.refl f₁) (heq_of_eq (Strict.assoc f₂ g₂ g₁).symm))))

/-- The counit of a composite adjunction in a strict 2-category. -/
theorem cellEq_comp_counit {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (A₁ : f₁ ⊣ g₁) (A₂ : f₂ ⊣ g₂) :
    CellEq (A₁.comp A₂).counit (g₂ ◁ A₁.counit ▷ f₂ ≫
      eqToHom (congrArg (g₂ ≫ ·) (Strict.id_comp f₂)) ≫ A₂.counit) := by
  have h : (A₁.comp A₂).counit = ((α_ g₂ g₁ (f₁ ≫ f₂)).hom ≫ g₂ ◁ (α_ g₁ f₁ f₂).inv) ≫
      (g₂ ◁ A₁.counit ▷ f₂ ≫ g₂ ◁ (λ_ f₂).hom) ≫ A₂.counit := by
    simp [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, bicategoricalComp]
  rw [h, ← Category.assoc (g₂ ◁ A₁.counit ▷ f₂) _ A₂.counit]
  refine CellEq.id_comp (CellEq.id_comp ?_ ?_) (CellEq.comp (CellEq.comp (CellEq.rfl' _) ?_)
    (CellEq.rfl' _))
  · exact (CellEq.associator_hom _ _ _).trans (CellEq.id
      (hom_comp_heq (HEq.refl g₂) (heq_of_eq (Strict.assoc g₁ f₁ f₂).symm)))
  · exact (CellEq.whiskerLeft HEq.rfl (CellEq.associator_inv _ _ _)).trans
      ((CellEq.of_eq (Bicategory.whiskerLeft_id _ _)).trans (CellEq.id
        (hom_comp_heq (HEq.refl g₂) (heq_of_eq (Strict.assoc g₁ f₁ f₂).symm))))
  · rw [Strict.leftUnitor_eqToIso, eqToIso.hom, Bicategory.whiskerLeft_eqToHom]
    exact CellEq.rfl' _

section Tensor

open MonoidalCategory

/-- The loop of a tensor product is made of the loops of its factors: the unit. -/
theorem endPairUnit_tensor (P : M.PlanarPivotal) (f g : M.tensorUnit ⟶ M.tensorUnit) :
    endPairUnit P (mop f ⊗ mop g) ≫ (mop f ⊗ mop g) ◁ eqToHom (endDual_tensorObj P f g) =
      LoopTrace.tensorUnitPair (endPairUnit P (mop f)) (endPairUnit P (mop g)) := by
  apply Quiver.Hom.unmop_inj
  refine CellEq.eq (CellEq.trans (α' := ((P.adj (P.dual f)).unit ≫
    eqToHom (congrArg (P.dual f ≫ ·) (Strict.id_comp (P.dual (P.dual f))).symm) ≫
    Bicategory.whiskerLeft (P.dual f)
      (Bicategory.whiskerRight (P.adj (P.dual g)).unit (P.dual (P.dual f))))) ?_ ?_)
  · refine CellEq.comp_id (cellEq_endPairUnit P (g ≫ f)) ?_ |>.trans ?_
    · exact (CellEq.whiskerRight (cellEq_eqToHom_unmop (endDual_tensorObj P f g)) HEq.rfl).trans
        ((CellEq.of_eq (Bicategory.id_whiskerRight _ _)).trans (CellEq.id (hom_comp_heq
          (heq_of_eq (P.dual_comp g f).symm) (heq_of_eq (P.dual_dual (g ≫ f)).symm))))
    · refine ((cellEq_adj P (heq_of_eq (P.dual_comp g f))).1.trans ?_).trans
        (cellEq_comp_unit _ _)
      exact (CellEq.comp_eqToHom _ (CellEq.rfl' _)).symm.trans
        (CellEq.of_eq (P.unit_comp (P.dual f) (P.dual g)))
  · refine CellEq.comp (cellEq_endPairUnit P f).symm (CellEq.eqToHom_comp _ ?_)
    refine ((CellEq.whiskerLeft HEq.rfl (CellEq.whiskerRight
      (cellEq_endPairUnit P g).symm (heq_of_eq (P.dual_dual f)))).trans
        (CellEq.whisker_assoc_self _ _ _).symm).trans ?_
    refine CellEq.symm (CellEq.comp_id (CellEq.whiskerRight
      (CellEq.id_comp ((CellEq.unitors _).2.2.2.trans (CellEq.id ?_)) (CellEq.comp_id
        (CellEq.rfl' _) ((CellEq.associator_inv _ _ _).trans (CellEq.id ?_)))) HEq.rfl)
      ((CellEq.associator_hom _ _ _).trans (CellEq.id ?_)))
    · exact heq_of_eq (Strict.comp_id _).symm
    · exact HEq.rfl
    · exact heq_of_eq (show (P.dual f ≫ P.dual g) ≫ g ≫ f = (P.dual f ≫ P.dual g ≫ g) ≫ f by
        simp only [Strict.assoc])

/-- The loop of a tensor product is made of the loops of its factors: the counit. -/
theorem endPairCounit_tensor (P : M.PlanarPivotal) (f g : M.tensorUnit ⟶ M.tensorUnit) :
    endPairCounit P (mop f ⊗ mop g) = (mop f ⊗ mop g) ◁ eqToHom (endDual_tensorObj P f g) ≫
      LoopTrace.tensorCounitPair (endPairCounit P (mop f)) (endPairCounit P (mop g)) := by
  apply Quiver.Hom.unmop_inj
  refine CellEq.eq (CellEq.trans (α' := (Bicategory.whiskerLeft (P.dual f)
      (Bicategory.whiskerRight (P.adj g).counit f) ≫
    eqToHom (congrArg (P.dual f ≫ ·) (Strict.id_comp f)) ≫ (P.adj f).counit)) ?_ ?_)
  · exact ((CellEq.eqToHom_comp _ (CellEq.rfl' _)).symm.trans
      (CellEq.of_eq (P.counit_comp g f))).trans (cellEq_comp_counit _ _)
  · refine CellEq.symm (CellEq.id_comp ((CellEq.whiskerRight
      (cellEq_eqToHom_unmop (endDual_tensorObj P f g)) HEq.rfl).trans
        ((CellEq.of_eq (Bicategory.id_whiskerRight _ _)).trans (CellEq.id ?_))) ?_)
    · exact heq_of_eq (show (P.dual f ≫ P.dual g) ≫ g ≫ f = P.dual f ≫ (P.dual g ≫ g) ≫ f by
        simp only [Strict.assoc])
    refine CellEq.id_comp ((CellEq.associator_inv _ _ _).trans (CellEq.id ?_))
      (CellEq.comp ?_ (CellEq.eqToHom_comp _ (CellEq.rfl' _)).symm)
    · exact heq_of_eq (show (P.dual f ≫ P.dual g) ≫ g ≫ f = P.dual f ≫ (P.dual g ≫ g) ≫ f by
        simp only [Strict.assoc])
    refine (CellEq.whiskerRight (CellEq.id_comp ((CellEq.associator_hom _ _ _).trans
      (CellEq.id HEq.rfl)) (CellEq.comp_id (CellEq.rfl' _) ((CellEq.unitors _).2.2.1.trans
        (CellEq.id ?_)))) HEq.rfl).trans (CellEq.whisker_assoc_self _ _ _)
    exact (heq_of_eq (Strict.comp_id _)).symm

/-- The curl of a tensor product is the double braiding followed by the product of the curls. -/
theorem endCurl_tensor (P : M.PlanarPivotal) (X Y : EndUnit M) :
    letI := M.toGrayMonoid.endUnitBraided
    endCurl P (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (endCurl P X ⊗ₘ endCurl P Y) := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  obtain ⟨f⟩ := X
  obtain ⟨g⟩ := Y
  exact (LoopTrace.curl_congr _ _ (endDual_tensorObj P f g) _ _ (endPairUnit_tensor P f g)
    (endPairCounit_tensor P f g)).trans (LoopTrace.curl_tensor _ _ _ _)

end Tensor

section Delooping

variable {P : M.PlanarPivotal} (S : Pivotal P)
  (hi : ∀ A : B, ∃ h : _ = _, S.coev A = eqToHom h) (he : ∀ A : B, ∃ h : _ = _, S.ev A = eqToHom h)
  (hC : ∀ A : B, ∃ h : _ = _, (S.cuspC A).hom = eqToHom h)
  (hD : ∀ A : B, ∃ h : _ = _, (S.cuspD A).hom = eqToHom h)

include hi he hC hD

open MonoidalCategory in
/-- The curl of a 1-endomorphism and the curl of its adjoint agree on the chosen unit. -/
theorem endPairUnit_endCurl (X : EndUnit M) :
    endPairUnit P X ≫ endCurl P X ▷ endDual P X =
      endPairUnit P X ≫ X ◁ endCurl P (endDual P X) := by
  apply Quiver.Hom.unmop_inj
  obtain ⟨f⟩ := X
  obtain ⟨τ, τ', h₁, h₂, hτ, hτ', e⟩ := S.twist_eq (f : M.tensorUnit ⟶ M.tensorUnit)
  have c := cellEq_endCurl_of_isRightOverTwist _ _ _ hi he S.dualObj_dualObj P _ _ hC hD f f
    HEq.rfl hτ
  have c' := cellEq_endCurl_of_isRightOverTwist _ _ _ hi he S.dualObj_dualObj P _ _ hC hD
    (P.dual f) (P.dual f) HEq.rfl hτ'
  have hR := rightMate_heq (M := M) _ _ _ hi he (HEq.rfl : HEq (P.dual f) (P.dual f))
  have hL := leftMate_heq (M := M) _ _ _ hi he S.dualObj_dualObj
    (HEq.rfl : HEq (P.dual f) (P.dual f))
  let TF : P.dual f ⟶ P.dual f := (endCurl P (mop (P.dual f))).unmop
  let Tf : f ⟶ f := (endCurl P (mop f)).unmop
  have key : CellEq Tf (conjugateEquiv (P.adj (P.dual f)) (P.adj (P.dual f)) TF) :=
    c.symm.trans ((CellEq.of_eq e).trans (CellEq.eqToHom_comp _ (CellEq.comp_eqToHom _
      (CellEq.conjugateEquiv (dual_heq P hR) (dual_heq P hL) (cellEq_adj P hR) (cellEq_adj P hL)
        c'))))
  refine CellEq.eq ?_
  refine (CellEq.comp (cellEq_endPairUnit P f) (CellEq.whiskerLeft HEq.rfl key)).trans
    (((CellEq.of_eq (Adjunction.unit_conjugateEquiv _ _ TF))).trans
      (CellEq.comp (cellEq_endPairUnit P f).symm
        (CellEq.whiskerRight (CellEq.rfl' TF) (heq_of_eq (P.dual_dual f)))))

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C ⥤ EndUnit M}
  (hτ : ∀ X : C, ∃ τ : leftMate M S.dualObj S.coev S.ev S.dualObj_dualObj
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) ⟶
      rightMate M S.dualObj S.coev S.ev ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit),
    IsRightOverTwist M S.dualObj S.coev S.ev S.dualObj_dualObj P S.cuspC S.cuspD
        ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) τ ∧
      HEq τ (F.map (θ.hom.app X)).unmop)

include hτ

omit [MonoidalCategory C] [BraidedCategory C] in
/-- The twist is carried to the curl of the image. -/
theorem map_twist_eq_endCurl (X : C) : F.map (θ.hom.app X) = endCurl P (F.obj X) := by
  obtain ⟨τ, h, h'⟩ := hτ X
  have c := cellEq_endCurl_of_isRightOverTwist _ _ _ hi he S.dualObj_dualObj P _ _ hC hD
    ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit) _ HEq.rfl h
  exact Quiver.Hom.unmop_inj (eq_of_heq (h'.symm.trans c.2.2))

variable [hF : @Functor.Braided C _ _ _ (EndUnit M) _ _ M.toGrayMonoid.endUnitBraided F]
  [F.Faithful]

include hF

open MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- An automorphism of the identity functor that a faithful braided monoidal functor takes to
the right-over twists satisfies the balancing axiom. -/
theorem isTwist_of_rightOverTwist : TensorCat.IsTwist θ := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  intro X Y
  apply F.map_injective
  have hθ := map_twist_eq_endCurl S hi he hC hD hτ
  have hn := endCurl_naturality P (δ F X Y)
  rw [endCurl_tensor] at hn
  rw [hθ (X ⊗ Y), F.map_comp, F.map_comp, Functor.map_braiding, Functor.map_braiding,
    Functor.Monoidal.map_tensor, hθ X, hθ Y, ← cancel_mono (δ F X Y)]
  dsimp only [Functor.id_obj]
  simp only [Category.assoc, μ_δ, μ_δ_assoc, Category.comp_id]
  exact hn

open MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- An automorphism of the identity functor of a braided category with duals that a faithful
braided monoidal functor takes to the right-over twists is a ribbon structure. -/
theorem isRibbon_of_rightOverTwist [RightRigidCategory C] : TensorCat.IsRibbon θ := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  refine ⟨isTwist_of_rightOverTwist S hi he hC hD hτ, fun X => ?_⟩
  apply LoopTrace.rightAdjointMate_eq
  apply F.map_injective
  have hθ := map_twist_eq_endCurl S hi he hC hD hτ
  let ev' : endDual P (F.obj X) ⊗ F.obj X ⟶ 𝟙_ (EndUnit M) :=
    Quiver.Hom.mop (Y := 𝟙_ (EndMonoidal M.tensorUnit))
      (eqToHom (congrArg (· ≫ P.dual ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit))
          (P.dual_dual _).symm) ≫
        (P.adj (P.dual ((F.obj X).unmop : M.tensorUnit ⟶ M.tensorUnit))).counit)
  have hz : endPairUnit P (F.obj X) ▷ F.obj X ≫ (MonoidalCategoryStruct.associator _ _ _).hom ≫
      F.obj X ◁ ev' =
      (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
    apply Quiver.Hom.unmop_inj
    let f : M.tensorUnit ⟶ M.tensorUnit := (F.obj X).unmop
    have hd : HEq f (P.dual (P.dual f)) := (heq_of_eq (P.dual_dual f)).symm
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
  have h := LoopTrace.unit_slide (endPairUnit P (F.obj X)) ev' hz
    (ε F ≫ F.map (η_ X (Xᘁ : C)) ≫ δ F X (Xᘁ : C)) (endCurl P (F.obj X))
    (endCurl P (endDual P (F.obj X))) (endCurl P (F.obj (Xᘁ : C)))
    (endPairUnit_endCurl S hi he hC hD (F.obj X)) (fun u => endCurl_naturality P u)
  rw [F.map_comp, F.map_comp, map_whiskerRight, map_whiskerLeft, hθ X, hθ (Xᘁ : C),
    ← cancel_epi (ε F), ← cancel_mono (δ F X (Xᘁ : C))]
  dsimp only [Functor.id_obj]
  simpa only [Category.assoc, μ_δ, Category.comp_id] using h

end Delooping

end DouglasReutter
