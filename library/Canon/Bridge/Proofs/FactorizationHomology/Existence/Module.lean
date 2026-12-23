/-
Factorization homology of oriented surfaces with a module at a collar.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Existence.DiskAlgebra
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Gauge
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Strictified
import Canon.Bridge.Proofs.FactorizationHomology.Families.ExtensionSymMon
import Canon.Bridge.Proofs.FactorizationHomology.Families.KanExtension
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.StandardPlanes
import Canon.Bridge.Proofs.InfinityCat.LeftKanExtensionInvariant
import Canon.Lemmas.FactorizationHomology.PunctureLift
import Canon.Lemmas.FactorizationHomology.PunctureMonodromy

/-!
# Existence of factorization homology with a module at a collar

Coherent data on unions of planes extend to all families of surfaces.  When they are on the planes
a balanced braided monoidal category, the extended data with the standard readings of a collar as
values are a symmetric monoidal functor that is left Kan extended from the disks, has the action
of the discs on the value at the surface of the collar, the point objects as distinguished objects
and a monodromy around every puncture beside the collar.

* `FamPseudoOn.toFamPseudo_toMap`: data on all morphisms give the same map in both forms.
* `FamPseudo.exists_intervalModule_extension`: the module at a collar.
* `FamPseudo.exists_punctureModule_extension`: with the monodromy and the filled surface.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction Simplicial Opposite InfinityCat
open OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor

namespace FamPseudoOn

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {P : C → Prop}
  (X : FamPseudoOn k (allClass U hC) P)

/-- Data on all morphisms give the same map in both forms. -/
theorem toFamPseudo_toMap {K : SSet.{w + 2}} (j : K ⟶ OperadicNerve U hC)
    (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
      P ((OperadicNerve.family (j.app _ v)).2 l)) :
    X.toFamPseudo.toMap j hj = X.toMap j hj fun _ => trivial := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine congrArg OrderData.toFunctor (OrderData.ext_of_tri fun a b c hab hbc => ?_)
  let S : EnrichedFunctor SSet.{w + 1}
    (SimplicialThickening (ULift.{w + 1} (Fin (d.unop.len + 1)))) (OperadicNerve.Fam U hC) :=
      j.app _ σ
  exact tri_of_class (X' := FamPseudoOn.vertexFam S (FamPseudo.mem_simplex j hj σ) a)
    (Y' := FamPseudoOn.vertexFam S (FamPseudo.mem_simplex j hj σ) b)
    (Z' := FamPseudoOn.vertexFam S (FamPseudo.mem_simplex j hj σ) c)
    (FamClass.class_ext ((valClass_map (FamPseudo.triangleClass S hab hbc)).trans
      (FamClass.valClass_liftClass
        (F := FamPseudoOn.edgeHom S (FamPseudo.mem_simplex j hj σ) (fun _ => trivial)
          (hab.trans hbc))
        (G := FamPseudoOn.edgeHom S (FamPseudo.mem_simplex j hj σ) (fun _ => trivial) hab ≫
          FamPseudoOn.edgeHom S (FamPseudo.mem_simplex j hj σ) (fun _ => trivial) hbc)
        (FamPseudo.triangleClass S hab hbc)).symm))
where
  valClass_map {F G : OperadicNerve.Fam U hC} {f g : F ⟶ G} {hF : ∀ i, P (F.2 i)}
      {hG : ∀ i, P (G.2 i)} (c : Path.Homotopic.Quotient f g) :
      FamClass.valClass (Q := allClass U hC) (X := ⟨F⟩) (Y := ⟨G⟩) (F := ⟨f, trivial⟩)
        (G := ⟨g, trivial⟩) (c.map (inAllClass ⟨F, hF⟩ ⟨G, hG⟩)) = c := by
    induction c using Quotient.ind with | _ γ =>
    exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)
  tri_of_class {X' Y' Z' : (allClass U hC).In P} {f : X'.1 ⟶ Y'.1} {g : Y'.1 ⟶ Z'.1}
      {e : X'.1 ⟶ Z'.1} {c c' : Path.Homotopic.Quotient e (f ≫ g)} (hc : c = c') :
      (⟨_, _, _, (X.val X' Y').obj ⟨f⟩, (X.val Y' Z').obj ⟨g⟩, (X.val X' Z').obj ⟨e⟩,
          X.triangleCell c⟩ : Tri k) =
        ⟨_, _, _, (X.val X' Y').obj ⟨f⟩, (X.val Y' Z').obj ⟨g⟩, (X.val X' Z').obj ⟨e⟩,
          X.triangleCell c'⟩ := by
    rw [hc]

end FamPseudoOn

namespace FamPseudo

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k} (hV : V.HasProjections)

/-- The extended data on all morphisms of families of surfaces. -/
abbrev extendedData :
    FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)
      fun _ => True :=
  (extension hV).toFamPseudo

/-- With any gauge the extended data are left Kan extended from the disks. -/
theorem isLeftKanExtendedFromDisk2_strictify (G : (extendedData hV).Gauge) :
    IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj.{w} k)
      ((strictify G).toMap (𝟙 (Mfld2Op.{w + 1} false).1) fun _ _ => trivial) := by
  intro M hM
  have := isSymmetricMonoidal_proj k
  refine IsLeftKanExtendedAt.of_areNaturallyEquivalentOver
    ((toMap_proj _ _ _).trans (Category.id_comp _))
    (G.areNaturallyEquivalentOver_toMap (𝟙 _) fun _ _ => trivial) ?_
  rw [FamPseudoOn.toFamPseudo_toMap]
  exact isLeftKanExtendedFromDisk2_extension hV M hM

/-- With any gauge the extended data are a symmetric monoidal functor. -/
theorem isSymMonFunctor_strictify_extension (hF : V.IsFusing) (G : (extendedData hV).Gauge) :
    IsSymMonFunctor (Mfld2Op.{w + 1} false).2 (PrOp.proj k)
      ((strictify G).toMap (𝟙 (Mfld2Op.{w + 1} false).1) fun _ _ => trivial) :=
  isSymMonFunctor_strictify G fun _ _ F hc => isUniversalHom_extension hV hF F hc

variable (hF : V.IsFusing) {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
  (Γ : (extendedData hV).PlaneMul A) (ι : (extendedData hV).InertIso) (hΓ : Γ.IsAlgebra ι)
  (hb : Γ.IsBalanced ι θ) {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c)

/-- The category at a surface. -/
abbrev moduleValue (S : Surface.{w + 1} false) : Pr.{w, w, w + 1} k :=
  (extendedData hV).value S trivial

/-- The value at a surface is the category there. -/
theorem hasValue_moduleValue (S : Surface.{w + 1} false) :
    (extendedData hV).HasValue S (moduleValue hV S) :=
  ⟨trivial, rfl⟩

/-- The functor with the standard readings of a collar. -/
abbrev moduleMap : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k :=
  standardMap Γ ι (hasValue_moduleValue hV S) hc fun _ => trivial

omit [BraidedCategory A.carrier] in
include hF in
theorem isSymMonFunctor_moduleMap :
    IsSymMonFunctor (Mfld2Op.{w + 1} false).2 (PrOp.proj k) (moduleMap hV Γ ι hc) :=
  isSymMonFunctor_strictify_extension hV hF _

include hF hθ hΓ hb in
/-- The restriction to the disks is the balanced braided monoidal category. -/
theorem isDiskAlgebraOf_moduleMap :
    IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ moduleMap hV Γ ι hc) A θ :=
  have := isSymmetricMonoidal_proj k
  ⟨isDiskAlgebra_restrict (isSymMonFunctor_moduleMap hV hF Γ ι hc),
    isBalancedBraidedImage_standardMap Γ ι _ hc _ hθ hΓ hb⟩

omit [BraidedCategory A.carrier] in
include hF in
/-- Every surface has its point object as distinguished object. -/
theorem isDistinguishedObject_moduleMap (T : Surface.{w + 1} false) :
    IsDistinguishedObject (moduleMap hV Γ ι hc) T (moduleValue hV T)
      (pointObj Γ (hasValue_moduleValue hV T)) :=
  have := isSymmetricMonoidal_proj k
  ⟨⟨isDiskAlgebra_restrict (isSymMonFunctor_moduleMap hV hF Γ ι hc),
      isSymMonFunctor_moduleMap hV hF Γ ι hc, isLeftKanExtendedFromDisk2_strictify hV _⟩,
    sendsEmptyTo_standardMap Γ ι _ hc _ _⟩

include hF hθ hb in
/-- The value at the surface of the collar is its module. -/
theorem isIntervalModuleOf_moduleMap [Small.{w} S] :
    letI := intervalAction Γ ι (hasValue_moduleValue hV S) hc hΓ
    IsIntervalModuleOf (moduleMap hV Γ ι hc) c A θ (moduleValue hV S) :=
  ⟨⟨isDiskAlgebraOf_moduleMap hV hF hθ Γ ι hΓ hb hc, isSymMonFunctor_moduleMap hV hF Γ ι hc,
      isLeftKanExtendedFromDisk2_strictify hV _⟩,
    sendsAttachmentsTo_standardMap Γ ι _ hc _ hΓ, inferInstance⟩

include hF hθ hΓ hb hc in
/-- A functor with a module at the collar and a distinguished object. -/
theorem exists_intervalModule_extension [Small.{w} S] :
    ∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w + 1} k)
      (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier),
      IsIntervalModuleOf 𝔽 c A θ M ∧ IsDistinguishedObject 𝔽 S M O :=
  ⟨moduleMap hV Γ ι hc, moduleValue hV S, intervalAction Γ ι _ hc hΓ, _,
    isIntervalModuleOf_moduleMap hV hF hθ Γ ι hΓ hb hc,
    isDistinguishedObject_moduleMap hV hF Γ ι hc S⟩

include hF hθ hΓ hb in
/-- A functor with the module of a punctured surface, its monodromy and the distinguished objects
of the punctured and of the filled surface. -/
theorem exists_punctureModule_extension [Small.{w} S] {S₀ : Surface.{w + 1} false}
    {e : Surface.plane.{w + 1} false ⟶ S₀} {j : S ⟶ S₀}
    (h : Surface.IsPlaneBesidePuncture e j c) :
    ∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w + 1} k)
      (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier)
      (Γ' : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a) (D : Pr.{w, w, w + 1} k)
      (OS : D.carrier),
      IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ ∧
        IsIntervalModuleOf 𝔽 c A θ M ∧ IsDistinguishedObject 𝔽 S M O ∧
        IsPunctureMonodromyOf 𝔽 e j c A M Γ' ∧ IsDistinguishedObject 𝔽 S₀ D OS := by
  have hc : Surface.IsProperAtEnd c := Surface.isProperAtEnd_of_comp_eq h.1 h.2
  let _ := intervalAction Γ ι (hasValue_moduleValue hV S) hc hΓ
  have hM := isIntervalModuleOf_moduleMap hV hF hθ Γ ι hΓ hb hc
  obtain ⟨Γ', hΓ'⟩ := exists_isPunctureMonodromyOf hM h
  exact ⟨moduleMap hV Γ ι hc, moduleValue hV S, intervalAction Γ ι _ hc hΓ, _, Γ',
    moduleValue hV S₀, _, isDiskAlgebraOf_moduleMap hV hF hθ Γ ι hΓ hb hc,
    hM,
    isDistinguishedObject_moduleMap hV hF Γ ι hc S, hΓ',
    isDistinguishedObject_moduleMap hV hF Γ ι hc S₀⟩

end FamPseudo

end FactorizationHomology.Bridge

end
