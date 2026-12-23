import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Derived
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Functions
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Rules
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Twists
import Canon.Lemmas.LanglandsSatake.HolonomicOperations

/-!
# Twists of holonomic complexes by the exponentials of functions exist

The twists by the exponentials of functions act on the categories of holonomic complexes and have
all the expected rules. They commute with direct images because they commute with the adjoint
inverse images along closed immersions and along projections.

## Main results

* `SatakeTheory.nonempty_exponentialTwists`.
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace
open ClassicalLanglands ClassicalLanglands.ProperComparison DerivedCategory

namespace SatakeTheory

section

variable {C D E : Type*} [Category C] [Category D] [Category E] {T T' : C ⥤ C} {U U' : D ⥤ D}

/-- A functor commutes with left adjoints if its right adjoint commutes with the right adjoints. -/
def commIsoOfRightAdjoint {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (t : T ⊣ T') (u : U ⊣ U')
    (e : U' ⋙ R ≅ R ⋙ T') : T ⋙ L ≅ L ⋙ U :=
  (t.comp adj).leftAdjointUniq ((adj.comp u).ofNatIsoRight e)

/-- A functor commutes with right adjoints if its left adjoint, up to an equivalence, commutes with
the left adjoints. -/
def commIsoOfLeftAdjoint {L : D ⥤ C} {R : C ⥤ D} (S : C ≌ C) (adj : L ⊣ S.functor ⋙ R)
    (t : T' ⊣ T) (u : U' ⊣ U) (e : U' ⋙ L ≅ L ⋙ T') (s : S.functor ⋙ T ≅ T ⋙ S.functor) :
    T ⋙ R ≅ R ⋙ U :=
  (S.invFunIdAssoc (T ⋙ R)).symm ≪≫ Functor.isoWhiskerLeft S.inverse
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s R ≪≫ Functor.associator _ _ _ ≪≫
      ((u.comp adj).ofNatIsoLeft e |>.rightAdjointUniq (adj.comp t)).symm ≪≫
        Functor.associator _ _ _) ≪≫ S.invFunIdAssoc (R ⋙ U)

/-- Commuting with a composite. -/
def commIsoComp {V : E ⥤ E} {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (c : F ⋙ G ≅ H)
    (e₁ : T ⋙ F ≅ F ⋙ U) (e₂ : U ⋙ G ≅ G ⋙ V) : T ⋙ H ≅ H ⋙ V :=
  Functor.isoWhiskerLeft T c.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e₁ G ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F e₂ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight c V

end

variable {k : Type u} [Field k]

instance (X : SmoothVariety k) : NoetherianSpace X.obj.left := by
  have := compactSpace_of_quasiCompact X.obj
  have := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : IsNoetherian X.obj.left := {}
  infer_instance

theorem inverseFunction_eq_pullFunction {X Y : SmoothVariety k} (f : X ⟶ Y)
    (F : Γ(Y.obj.left, ⊤)) : inverseFunction f.hom F = pullFunction f F :=
  congrArg (fun φ => φ.hom F) (Scheme.Hom.appLE_eq_app (toSchemeHom f))

theorem pullFunction_comp {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Γ(Z.obj.left, ⊤)) : pullFunction (f ≫ g) F = pullFunction f (pullFunction g F) :=
  congrArg (fun φ => φ.hom F) (Scheme.Hom.comp_appTop (toSchemeHom f) (toSchemeHom g))

attribute [local instance] sectionsAlgebra in
/-- A function pulled back from the point is constant. -/
theorem exists_pullFunction_toPoint (X : SmoothVariety k)
    (F : Γ((point (k := k)).obj.left, ⊤)) :
    ∃ c : k, pullFunction (toPoint X) F = algebraMap k Γ(X.obj.left, ⊤) c := by
  obtain ⟨c, rfl⟩ : ∃ c : k, algebraMap k Γ((point (k := k)).obj.left, ⊤) c = F := by
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom F, ?_⟩
    have h : (Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (𝟙 (Spec (CommRingCat.of k)) : Spec (CommRingCat.of k) ⟶ _).appLE ⊤ ⊤ le_top = 𝟙 _ := by
      rw [Iso.hom_inv_id_assoc]
      exact (Scheme.Hom.appLE_eq_app _).trans (Scheme.Hom.id_app _)
    exact congrArg (fun φ => φ.hom F) h
  exact ⟨c, (inverseFunction_eq_pullFunction (toPoint X) _).symm.trans
    ((pullbackSections (toPoint X).hom _).commutes c)⟩

variable [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Twists of holonomic complexes by the exponential of a function. -/
abbrev holTwist (X : SmoothVariety k) (F : Γ(X.obj.left, ⊤)) : Hol.{w} X ⥤ Hol.{w} X :=
  (holonomicComplexes X.obj).lift ((holonomicComplexes X.obj).ι ⋙ (expTwist F).mapDerivedCategory)
    fun M => holonomicComplexes_expTwist F M.property

section

variable {X : SmoothVariety k}

/-- Twists compose. -/
def holTwistAddIso (F G : Γ(X.obj.left, ⊤)) :
    holTwist.{w} X F ⋙ holTwist X G ≅ holTwist X (F + G) :=
  Functor.fullyFaithfulCancelRight (holonomicComplexes X.obj).ι
    (Functor.isoWhiskerLeft (holonomicComplexes X.obj).ι (derivedExpTwistAddIso F G))

attribute [local instance] sectionsAlgebra in
/-- The exponential of a constant does not twist. -/
def holTwistConstantIso (c : k) : holTwist.{w} X (algebraMap k Γ(X.obj.left, ⊤) c) ≅ 𝟭 _ :=
  Functor.fullyFaithfulCancelRight (holonomicComplexes X.obj).ι
    (Functor.isoWhiskerLeft (holonomicComplexes X.obj).ι (derivedExpTwistConstantIso c))

attribute [local instance] sectionsAlgebra in
/-- Twists by opposite functions are adjoint. -/
def holTwistAdjunction (F G : Γ(X.obj.left, ⊤)) (h : F + G = 0) :
    holTwist.{w} X F ⊣ holTwist X G :=
  let z : ∀ F G : Γ(X.obj.left, ⊤), F + G = 0 → (holTwist.{w} X F ⋙ holTwist X G ≅ 𝟭 _) :=
    fun F G h => holTwistAddIso F G ≪≫ eqToIso (congrArg (holTwist.{w} X)
      (h.trans (map_zero (algebraMap k _)).symm)) ≪≫ holTwistConstantIso 0
  (CategoryTheory.Equivalence.mk _ _ (z F G h).symm (z G F ((add_comm _ _).trans h))).toAdjunction

end

variable (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k}

/-- Extraordinary inverse images commute with twists. -/
def holPullTwistIso (f : X ⟶ Y) (F : Γ(Y.obj.left, ⊤)) :
    holTwist Y F ⋙ P.holPull f ≅ P.holPull f ⋙ holTwist X (pullFunction f F) :=
  let e : holTwist Y F ⋙ P.holPull f ≅ P.holPull f ⋙ holTwist X (inverseFunction f.hom F) :=
    Functor.fullyFaithfulCancelRight (holonomicComplexes X.obj).ι
      (Functor.isoWhiskerLeft (holonomicComplexes Y.obj).ι (shriekPullbackExpTwistIso f.hom F))
  e ≪≫ Functor.isoWhiskerLeft _
    (eqToIso (congrArg (holTwist X) (inverseFunction_eq_pullFunction f F)))

/-- Shifts by the dimensions of a factor commute with twists. -/
def holFstShiftTwistIso (d : ℕ → ℤ)
    (F : Γ((pullbackVariety (toPoint X) (toPoint Y)).obj.left, ⊤)) :
    HolonomicPreservation.holFstShift.{w} X Y d ⋙ holTwist _ F ≅
      holTwist _ F ⋙ HolonomicPreservation.holFstShift X Y d :=
  haveI := compactSpace_of_quasiCompact (pullbackVariety (toPoint X) (toPoint Y)).obj
  Functor.fullyFaithfulCancelRight (holonomicComplexes _).ι
    (Functor.isoWhiskerLeft (holonomicComplexes _).ι
      (componentShiftExpTwistIso (pairwise_disjoint_fstDimensionLocus X Y)
        (iSup_fstDimensionLocus X Y) F d))

variable [IsAlgClosed k]

/-- **Direct images commute with twists.** -/
theorem nonempty_holPushTwistIso (f : X ⟶ Y) (F : Γ(Y.obj.left, ⊤)) :
    Nonempty (holTwist X (pullFunction f F) ⋙ P.holPush f ≅ P.holPush f ⋙ holTwist Y F) := by
  obtain ⟨I⟩ := LanglandsSatake.nonempty_holonomicInputs P
  obtain ⟨γ, hγ₁, rfl⟩ := exists_lift (toPoint X) (toPoint Y) (𝟙 X) f
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  obtain ⟨c⟩ := I.nonempty_pushComp γ (pullbackSnd (toPoint X) (toPoint Y))
  obtain ⟨a⟩ := P.nonempty_projectionPullAdjunction
    (P.nonempty_projectionDual X Y LanglandsSatake.nonempty_holDual_derivedInverseImage_iso)
    (I.starAdj X Y)
  have h {Z W : SmoothVariety k} (g : Z ⟶ W) (G : Γ(W.obj.left, ⊤)) :
      pullFunction g G + pullFunction g (-G) = 0 := by
    rw [← map_add, add_neg_cancel, map_zero]
  rw [pullFunction_comp]
  exact ⟨commIsoComp c
    (commIsoOfRightAdjoint (I.closedAdj γ (isClosedImmersion_of_comp_eq_id hγ₁)).choose
      (holTwistAdjunction _ _ (h _ _)) (holTwistAdjunction _ _ (add_neg_cancel _))
      (holPullTwistIso P γ _))
    (commIsoOfLeftAdjoint (HolonomicPreservation.holFstShiftEquivalence X Y _) a
      (holTwistAdjunction _ _ ((add_comm _ _).trans (h _ _)))
      (holTwistAdjunction _ _ (neg_add_cancel _))
      (holPullTwistIso P _ (-F)) (holFstShiftTwistIso _ _))⟩

/-- **Twists of holonomic complexes by the exponentials of functions exist.** -/
theorem nonempty_exponentialTwists : Nonempty (ExponentialTwists P) :=
  ⟨{ twist := holTwist
     commShift := inferInstance
     isTriangulated := inferInstance
     isGE {X} F K n h := by
       rw [isGE_iff] at h ⊢
       exact fun i hi => ((expTwist F).map_isZero (h i hi)).of_iso
         (((expTwist F).mapDerivedHomologyIso i).app K.obj)
     pull f F := ⟨holPullTwistIso P f F⟩
     push := nonempty_holPushTwistIso P
     add X F G := ⟨holTwistAddIso F G⟩
     constant X F := by
       obtain ⟨c, hc⟩ := exists_pullFunction_toPoint X F
       rw [hc]
       exact ⟨holTwistConstantIso c⟩
     functions {X} F K := fun ⟨e⟩ => ⟨(expTwist F).mapDerivedCategory.mapIso e ≪≫
       ((expTwist F).mapDerivedCategorySingleFunctor 0).app (structureModule X.obj) ≪≫
         (singleFunctor _ 0).mapIso (expTwistStructureModuleIso F)⟩ }⟩

end SatakeTheory

end
