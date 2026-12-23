/-
Tests for derived pullback along equivariant morphisms.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pullback
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.LineModel
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.DerivedFree

/-!
# Tests for derived pullback

The identity keeps the twisted structure sheaves.  Along the origin of the line on which the
coordinate has weight one the structure sheaf in weight `w` becomes the scalars in weight `w`, and
the sheaf of the origin, which is not flat, gains the part of weight one in degree `-1`.  Along the
map of the line to a point the scalars become all polynomials, in the nonnegative weights.
-/

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.PullbackSanity

open CategoryTheory Limits CategoryTheory.Linear DerivedCategory

/-- The part of weight `B.wt` over `B.pos` of the homology in degree `n`. -/
abbrev weightPart {P : Type} [Preorder P] {X : GradedRingDiagram P} (n : ℤ) (B : X.Site)
    (A : DerivedCategory X.Modules) : ModuleCat.{0} ℂ :=
  (RightModule.valueAt ℂ B).obj ((homologyFunctor X.Modules n).obj A)

/-- The free module on an open and weight, in degree zero. -/
abbrev freeObject {P : Type} [Preorder P] {X : GradedRingDiagram P} (A : X.Site) :
    DerivedCategory X.Modules :=
  (singleFunctor X.Modules 0).obj (RightModule.corep ℂ A)

/-- The degree zero homology of the pullback of a free module is the bimodule at its generator. -/
theorem weightPart_pullback_free {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
    {Y : GradedRingDiagram Q} (φ : Map X Y) (A : Y.Site) (B : X.Site) :
    IsZero (weightPart 0 B ((derivedPullback φ).obj (freeObject A))) ↔
      Subsingleton (φ.homTo A B) :=
  (((RightModule.valueAt ℂ B).mapIso
    ((homologyFunctor X.Modules 0).mapIso (RightModule.derivedFreeIso φ.bimodule A) ≪≫
      (singleFunctorCompHomologyFunctorIso X.Modules 0).app _)).isZero_iff).trans
    ModuleCat.isZero_iff_subsingleton

/-- The identity pulls a free module back to itself. -/
def idFreeIso {P : Type} [Preorder P] (X : GradedRingDiagram P) (A : X.Site) :
    (Map.id X).bimoduleObj A ≅ RightModule.corep ℂ A :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _) fun {B B'} g =>
    ModuleCat.hom_ext <| LinearMap.ext fun f => Subtype.ext <| by
      show Map.resMul g f.1 = Site.compVal A f.1 g.1
      by_cases h : B.pos ≤ B'.pos
      · rw [Map.resMul_apply g h, Site.compVal_eq f.2.2 g.1 h]
      · rw [Map.resMul, dif_neg h, Site.compVal_of_not_le f.1 g h]
        rfl)

/-- **The identity keeps the twisted structure sheaves.** -/
theorem pullback_id_free {P : Type} [Preorder P] (X : GradedRingDiagram P) (A : X.Site) :
    Nonempty ((derivedPullback (Map.id X)).obj (freeObject A) ≅ freeObject A) :=
  ⟨RightModule.derivedFreeIso (Map.id X).bimodule A ≪≫
    (singleFunctor X.Modules 0).mapIso (idFreeIso X A)⟩

/-- Two weights of a point are joined only if they are equal. -/
theorem subsingleton_homTo_origin_iff (w e : ℤ) :
    Subsingleton (weightOneLineOrigin.homTo (lineAt w) (⟨PUnit.unit, e⟩ : point.Site)) ↔ e ≠ w := by
  constructor
  · rintro h rfl
    have h1 : (1 : ℂ) ∈ point.piece PUnit.unit (e - e) := by
      rw [sub_self]; exact one_mem_piece _
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (congrArg Subtype.val (Subsingleton.elim
      (⟨(1 : ℂ), h1, fun hn => absurd le_rfl hn⟩ :
        weightOneLineOrigin.homTo (lineAt e) (⟨PUnit.unit, e⟩ : point.Site)) 0))
  · intro h
    refine ⟨fun f g => Subtype.ext ?_⟩
    have hz (f : weightOneLineOrigin.homTo (lineAt w) (⟨PUnit.unit, e⟩ : point.Site)) :
        (f.1 : ℂ) = 0 :=
      pointScalar_eq_zero (A := ⟨PUnit.unit, w⟩) (B := ⟨PUnit.unit, e⟩) (Ne.symm h)
        ⟨f.1, f.2.1, fun hn => absurd le_rfl hn⟩
    exact (hz f).trans (hz g).symm

/-- **At the origin the structure sheaf in weight `w` becomes the scalars in weight `w`.** -/
theorem pullback_origin_free_iff (w e : ℤ) :
    IsZero (weightPart 0 (⟨PUnit.unit, e⟩ : point.Site)
      ((derivedPullback weightOneLineOrigin).obj (freeObject (lineAt w)))) ↔ e ≠ w :=
  (weightPart_pullback_free _ _ _).trans (subsingleton_homTo_origin_iff w e)

/-- The pullback of a free module has no other homology. -/
theorem pullback_origin_free_degree (w n : ℤ) (hn : n ≠ 0) :
    IsZero ((homologyFunctor point.Modules n).obj
      ((derivedPullback weightOneLineOrigin).obj (freeObject (lineAt w)))) :=
  RightModule.isZero_homology_derived_free (K := weightOneLineOrigin.bimodule) (lineAt w) hn

/-- The coordinate vanishes at the origin. -/
theorem bimodule_map_coordHom : weightOneLineOrigin.bimodule.map (coordHom 0).op = 0 :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B => ModuleCat.hom_ext <|
    LinearMap.ext fun f => Subtype.ext <| by
      show weightOneLineOrigin.pullFun (coordHom 0) B.pos * f.1 = 0
      rw [Map.pullFun_of_le _ _ le_rfl,
        show weightOneLineOrigin.app B.pos (weightOneLine.res le_rfl (coordHom 0).1) = 0 from
          Polynomial.aeval_X (0 : ℂ), zero_mul]

/-- The pullback of the sheaf of the origin. -/
abbrev originPulled : DerivedCategory point.Modules :=
  (derivedPullback weightOneLineOrigin).obj
    ((singleFunctor weightOneLine.Modules 0).obj originSheaf)

/-- **The sheaf of the origin is not flat: weight one appears in degree `-1`.** -/
theorem pullback_originSheaf_neg_one (e : ℤ) :
    IsZero (weightPart (-1) (⟨PUnit.unit, e⟩ : point.Site) originPulled) ↔ e ≠ 1 := by
  obtain ⟨⟨i⟩, -⟩ := RightModule.nonempty_homology_derived_cokernel
    (K := weightOneLineOrigin.bimodule) (coordHom 0) _ _ shortExact_originSheaf
    bimodule_map_coordHom
  exact (((RightModule.valueAt ℂ (⟨PUnit.unit, e⟩ : point.Site)).mapIso i).isZero_iff.trans
    ModuleCat.isZero_iff_subsingleton).trans (subsingleton_homTo_origin_iff 1 e)

/-- In degree zero it is the scalars in weight zero. -/
theorem pullback_originSheaf_zero (e : ℤ) :
    IsZero (weightPart 0 (⟨PUnit.unit, e⟩ : point.Site) originPulled) ↔ e ≠ 0 := by
  obtain ⟨-, ⟨i⟩⟩ := RightModule.nonempty_homology_derived_cokernel
    (K := weightOneLineOrigin.bimodule) (coordHom 0) _ _ shortExact_originSheaf
    bimodule_map_coordHom
  exact (((RightModule.valueAt ℂ (⟨PUnit.unit, e⟩ : point.Site)).mapIso i).isZero_iff.trans
    ModuleCat.isZero_iff_subsingleton).trans (subsingleton_homTo_origin_iff 0 e)

/-- **From a point to the line the scalars become the polynomials, of nonnegative weights.** -/
theorem pullback_toPoint_free_iff (w e : ℤ) :
    IsZero (weightPart 0 (lineAt e)
      ((derivedPullback weightOneLineToPoint).obj (freeObject (⟨PUnit.unit, w⟩ : point.Site)))) ↔
      e < w := by
  refine (weightPart_pullback_free _ _ _).trans ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    have hm : (Polynomial.monomial (e - w).toNat (1 : ℂ) : Polynomial ℂ) ∈
        LaurentCoaction.piece weightOneCoaction (e - w) := by
      refine mem_piece_weightOneLine.2 ?_
      rw [if_pos (by omega)]
      simp
    refine (fun hh : Polynomial.monomial (e - w).toNat (1 : ℂ) = 0 =>
      (one_ne_zero : (1 : ℂ) ≠ 0) ((Polynomial.monomial_eq_zero_iff _ _).1 hh))
      (congrArg Subtype.val (Subsingleton.elim
        (⟨Polynomial.monomial (e - w).toNat (1 : ℂ), hm, fun hn => absurd le_rfl hn⟩ :
          weightOneLineToPoint.homTo (⟨PUnit.unit, w⟩ : point.Site) (lineAt e)) 0))
  · refine ⟨fun f g => Subtype.ext ?_⟩
    have hz (f : weightOneLineToPoint.homTo (⟨PUnit.unit, w⟩ : point.Site) (lineAt e)) :
        (f.1 : Polynomial ℂ) = 0 := by
      rw [mem_piece_weightOneLine.1 f.2.1, if_neg (by show ¬(0 ≤ e - w); omega)]
    exact (hz f).trans (hz g).symm

/-- **The bimodule of the identity is that of the morphisms between opens with weights.** -/
theorem bimodule_id_obj {P : Type} [Preorder P] (X : GradedRingDiagram P) (A : X.Site) :
    Nonempty ((Map.id X).bimodule.obj (Opposite.op A) ≅ RightModule.corep ℂ A) :=
  ⟨idFreeIso X A⟩

/-- Between opens the second of which is not inside the preimage of the first it has nothing. -/
theorem bimodule_obj_subsingleton {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
    {Y : GradedRingDiagram Q} (φ : Map X Y) {A : Y.Site} {B : X.Site}
    (h : ¬A.pos ≤ φ.base B.pos) :
    Subsingleton ((φ.bimodule.obj (Opposite.op A)).obj.obj B) :=
  ⟨fun f g => Subtype.ext ((f.2.2 h).trans (g.2.2 h).symm)⟩

/-- Over the origin the weight `w` gives the scalars in weight `w` alone. -/
theorem bimodule_origin_subsingleton_iff (w e : ℤ) :
    Subsingleton ((weightOneLineOrigin.bimodule.obj (Opposite.op (lineAt w))).obj.obj
      (⟨PUnit.unit, e⟩ : point.Site)) ↔ e ≠ w :=
  subsingleton_homTo_origin_iff w e

/-- On the line the coordinate acts by multiplication. -/
theorem bimodule_id_map_coordHom (a b : ℤ)
    (f : ((Map.id weightOneLine).bimodule.obj (Opposite.op (lineAt (a + 1)))).obj.obj (lineAt b)) :
    (((Map.id weightOneLine).bimodule.map (coordHom a).op).hom.app (lineAt b) f).1 =
      (Polynomial.X * f.1 : Polynomial ℂ) := by
  show (Map.id weightOneLine).pullFun (coordHom a) PUnit.unit * f.1 = _
  rw [Map.pullFun_of_le _ _ le_rfl]
  rfl

end AlgebraicGeometry.GradedRingDiagram.PullbackSanity
end
