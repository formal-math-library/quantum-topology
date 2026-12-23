import Canon.ClassicalLanglands.Picard.Prestack
import Canon.ClassicalLanglands.Picard.Degree.Sanity
import Canon.ClassicalLanglands.Picard.Stack.Sanity
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.CharP.Algebra
import Mathlib.AlgebraicGeometry.Properties

/-!
# Tests of the Picard stack on algebras

* The trivial bundle is a point over every algebra, and its automorphisms are the invertible
  functions on `X_R`.
* A morphism over `R ⟶ S` is an isomorphism from the inverse image on `X_S`, so two line bundles
  on `X_R` give isomorphic points exactly when the bundles are isomorphic.
* A curve has points over the ground field of every degree, not isomorphic to each other.
* Over the zero algebra there is one point up to a unique isomorphism.
* For the empty scheme the points over an algebra have no non-trivial automorphisms, and for a
  scheme with a point the sign is one.
-/

noncomputable section

namespace ClassicalLanglands.PicardPrestackTests

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Limits
open scoped CategoryTheory.Bicategory

variable {k : CommRingCat.{u}} (X : Over (Spec k)) (R : CommAlgCat.{u} k)

/-- The scheme `X_R`. -/
abbrev baseChange : Scheme.{u} :=
  (X ⊗ (algSpec k).obj (op R)).left

/-- The point over `R` given by a line bundle on `X_R`. -/
def pointOf (L : (baseChange X R).LineBundle) : (picardPrestack X).obj :=
  (⟨R, ⟨⟨L.1, L.2⟩⟩⟩ : Pseudofunctor.Grothendieck (picardPoints X))

/-- The trivial bundle gives a point over every algebra. -/
theorem exists_point : ∃ a : (picardPrestack X).obj, (picardPrestack X).p.obj a = R :=
  ⟨pointOf X R (Scheme.LineBundle.trivial _), rfl⟩

/-- Isomorphic bundles give isomorphic points, and only they do. -/
theorem hom_over_id_iff (L M : (baseChange X R).LineBundle) :
    (∃ φ : pointOf X R L ⟶ pointOf X R M, (picardPrestack X).p.map φ = 𝟙 R) ↔
      Nonempty (L.1 ≅ M.1) := by
  let F := picardPoints X
  let x : F.obj ⟨R⟩ := ⟨⟨L.1, L.2⟩⟩
  constructor
  · rintro ⟨⟨f, χ⟩, hφ⟩
    obtain rfl : f = 𝟙 R := hφ
    let g : x ⟶ (⟨⟨M.1, M.2⟩⟩ : F.obj ⟨R⟩) := (F.mapId ⟨R⟩).inv.toNatTrans.app x ≫ χ
    exact ⟨(ObjectProperty.ι _).mapIso g.iso⟩
  · rintro ⟨e⟩
    let g : x ⟶ (⟨⟨M.1, M.2⟩⟩ : F.obj ⟨R⟩) := ⟨ObjectProperty.isoMk _ e⟩
    exact ⟨{ base := 𝟙 R, fiber := (F.mapId ⟨R⟩).hom.toNatTrans.app x ≫ g }, rfl⟩

/-- A morphism over `f : R ⟶ S` from the point of `L` to the point of `M` is an isomorphism from
the inverse image of `L` on `X_S` to `M`. -/
theorem nonempty_hom_over_equiv {S : CommAlgCat.{u} k} (f : R ⟶ S) (L : (baseChange X R).LineBundle)
    (M : (baseChange X S).LineBundle) :
    Nonempty ({φ : pointOf X R L ⟶ pointOf X S M // (picardPrestack X).p.map φ = f} ≃
      ((Scheme.Modules.pullback (X ◁ (algSpec k).map f.op).left).obj L.1 ≅ M.1)) :=
  ⟨{
    toFun := fun ⟨⟨g, χ⟩, hg⟩ => by
      obtain rfl : g = f := hg
      exact (ObjectProperty.ι _).mapIso χ.iso
    invFun := fun e => ⟨{ base := f, fiber := ⟨ObjectProperty.isoMk _ e⟩ }, rfl⟩
    left_inv := fun ⟨⟨g, χ⟩, hg⟩ => by
      obtain rfl : g = f := hg
      rfl
    right_inv := fun _ => rfl }⟩

/-- Over each algebra there is a point whose automorphisms are the invertible functions on
`X_R`: the trivial bundle. -/
theorem exists_point_automorphisms :
    ∃ a : (picardPrestack X).obj, (picardPrestack X).p.obj a = R ∧
      Nonempty ({φ : a ⟶ a // (picardPrestack X).p.map φ = 𝟙 _} ≃ (Γ(baseChange X R, ⊤))ˣ) := by
  let O := Scheme.LineBundle.trivial (baseChange X R)
  obtain ⟨g⟩ := LineBundleStackSanity.nonempty_aut_unit_equiv (baseChange X R)
  obtain ⟨h⟩ := nonempty_hom_over_equiv X R (𝟙 R) O O
  let i := Scheme.Modules.pullbackUnitIso (X ◁ (algSpec k).map (𝟙 R).op).left
  let t : ((Scheme.Modules.pullback (X ◁ (algSpec k).map (𝟙 R).op).left).obj O.1 ≅ O.1) ≃
      (O.1 ≅ O.1) :=
    ⟨fun e => i.symm ≪≫ e, fun e => i ≪≫ e, fun e => i.self_symm_id_assoc e,
      fun e => i.symm_self_id_assoc e⟩
  exact ⟨pointOf X R O, rfl, ⟨h.trans (t.trans g)⟩⟩

/-- Over the zero algebra there is one point, up to a unique isomorphism: from every point there is
exactly one morphism to it. -/
theorem unique_hom_of_subsingleton (a b : (picardPrestack X).obj)
    (h : Subsingleton ((picardPrestack X).p.obj b)) : Nonempty (Unique (a ⟶ b)) := by
  obtain ⟨R, x⟩ := a
  obtain ⟨S, y⟩ := b
  have : Subsingleton S := h
  let f : R ⟶ S := CommAlgCat.ofHom
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _
      commutes' := fun _ => Subsingleton.elim _ _ }
  have hf : ∀ g : R ⟶ S, g = f := fun g => by
    ext r
    exact Subsingleton.elim _ _
  have : IsEmpty ((algSpec k).obj (op S)).left := inferInstanceAs (IsEmpty (PrimeSpectrum S))
  obtain ⟨u⟩ := LineBundleStackSanity.picardStack_over_empty X ((algSpec k).obj (op S))
    (((picardPoints X).map f.toLoc).toFunctor.obj x) y
  refine ⟨⟨⟨{ base := f, fiber := u.default }⟩, fun φ => ?_⟩⟩
  obtain ⟨g, χ⟩ := φ
  obtain rfl := hf g
  exact Pseudofunctor.Grothendieck.Hom.ext _ _ rfl (by
    simpa using (show χ = u.default from u.uniq χ))

/-- A curve has line bundles of every degree over each algebra, and between points of different
degrees there are no morphisms. -/
theorem exists_points_curve {K : Type u} [Field K] [IsAlgClosed K]
    (X : Over (Spec (CommRingCat.of K))) [IsSmoothProjectiveCurve X.hom]
    (R : CommAlgCat.{u} (CommRingCat.of K)) [Nontrivial R] :
    ∃ a : ℤ → (picardPrestack X).obj, (∀ d, (picardPrestack X).p.obj (a d) = R) ∧
      Pairwise fun d e => IsEmpty (a d ⟶ a e) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  choose L L' hL hL' hLL using C.exists_hasFibreDegree (X := X)
  let T := (algSpec (CommRingCat.of K)).obj (op R)
  let M : ℤ → (baseChange X R).LineBundle := fun d =>
    (Scheme.LineBundle.pullback (X ◁ CartesianMonoidalCategory.toUnit T).left).obj (L d)
  have hM : ∀ d, HasFibreDegree (S := T) (M d).1 d := fun d => (hL d).pullback _
  refine ⟨fun d => pointOf X R (M d), fun _ => rfl, fun d e hde => ⟨fun φ => hde ?_⟩⟩
  obtain ⟨h⟩ := nonempty_hom_over_equiv X R ((picardPrestack X).p.map φ) (M d) (M e)
  have q : T.left := (⟨_, (Ideal.exists_maximal R).choose_spec.isPrime⟩ : PrimeSpectrum R)
  exact HasFibreDegree.eq (M e).2 q (((hM d).pullback _).of_iso (h ⟨φ, rfl⟩)) (hM e)

/-- Over an empty scheme a point has no non-trivial automorphisms. -/
theorem automorphism_unique_of_isEmpty [IsEmpty X.left] (a : (picardPrestack X).obj)
    (φ ψ : a ⟶ a) (h : (picardPrestack X).p.map φ = (picardPrestack X).p.map ψ) : φ = ψ := by
  obtain ⟨f, χ⟩ := φ
  obtain ⟨g, χ'⟩ := ψ
  obtain rfl : f = g := h
  have he : IsEmpty (baseChange X a.base) :=
    Function.isEmpty (CartesianMonoidalCategory.fst X ((algSpec k).obj (op a.base))).left.base
  have key : ∀ (M N : (baseChange X a.base).Modules) (u v : M ⟶ N), u = v := fun M N u v => by
    refine Scheme.Modules.hom_ext u v fun U => ?_
    have hU : U = ⊥ := by ext x; exact he.elim x
    subst hU
    exact (TopCat.Sheaf.isTerminalOfEmpty
      (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} _)).hom_ext _ _
  exact congrArg (Pseudofunctor.Grothendieck.Hom.mk f)
    (Core.hom_ext (ObjectProperty.hom_ext _ (key _ _ _ _)))

/-- The rationals, in any universe. -/
abbrev rationals : CommRingCat.{u} :=
  CommRingCat.of (ULift.{u} ℚ)

/-- A non-trivial automorphism in a groupoid of a pseudofunctor gives one of a point. -/
theorem exists_automorphism_of_ne (F : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ R, IsGroupoid (F.obj R)) {R : CommAlgCat.{u} k} {x : F.obj ⟨R⟩} (g : x ⟶ x)
    (hg : g ≠ 𝟙 x) :
    ∃ (a : (DerivedGeometry.ClassicalPrestack.ofPseudofunctor F hF).obj) (φ : a ⟶ a),
      (DerivedGeometry.ClassicalPrestack.ofPseudofunctor F hF).p.map φ = 𝟙 _ ∧ φ ≠ 𝟙 a := by
  refine ⟨(⟨R, x⟩ : Pseudofunctor.Grothendieck F),
    { base := 𝟙 R, fiber := (F.mapId ⟨R⟩).hom.toNatTrans.app x ≫ g }, rfl, fun e => hg ?_⟩
  have e1 := Pseudofunctor.Grothendieck.Hom.congr e
  have e2 : (F.mapId ⟨R⟩).hom.toNatTrans.app x ≫ g =
      (F.mapId ⟨R⟩).hom.toNatTrans.app x ≫ 𝟙 x :=
    e1.trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact ((Cat.Hom.toNatIso (F.mapId ⟨R⟩)).app x).cancel_iso_hom_left _ _ |>.1 e2

/-- On a non-empty scheme on which two is a unit the sign of the structure sheaf is not one. -/
theorem sign_ne_one (Y : Scheme.{u}) [Nonempty Y] (h2 : IsUnit (2 : Γ(Y, ⊤))) :
    (-𝟙 (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)) ≠ 𝟙 _ := by
  intro e
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  have : Nontrivial Γ(Y, ⊤) := Scheme.component_nontrivial Y ⊤
  have e5 : (-1 : Γ(Y, ⊤)) = 1 :=
    congrArg (fun h : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ _ =>
      (Scheme.Modules.Hom.app h ⊤).hom (show Γ((SheafOfModules.unit Y.ringCatSheaf : Y.Modules), ⊤) from
        (1 : Γ(Y, ⊤)))) e
  refine h2.ne_zero ?_
  rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]
  exact e5

/-- For `X` the point over the rationals the sign is a non-trivial automorphism of a point. -/
theorem exists_nontrivial_automorphism :
    ∃ (a : (picardPrestack (𝟙_ (Over (Spec rationals.{u})))).obj) (φ : a ⟶ a),
      (picardPrestack (𝟙_ (Over (Spec rationals.{u})))).p.map φ = 𝟙 _ ∧ φ ≠ 𝟙 a := by
  let X : Over (Spec rationals.{u}) := 𝟙_ _
  let R : CommAlgCat.{u} rationals.{u} := CommAlgCat.of rationals rationals
  let L := Scheme.LineBundle.trivial (baseChange X R)
  let x : (picardPoints X).obj ⟨R⟩ := ⟨⟨L.1, L.2⟩⟩
  have hn : (-𝟙 L.1) ≫ (-𝟙 L.1) = 𝟙 L.1 := by
    rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.comp_id]
  let n : L.1 ≅ L.1 := ⟨-𝟙 _, -𝟙 _, hn, hn⟩
  let g : x ⟶ x := ⟨ObjectProperty.isoMk _ n⟩
  refine exists_automorphism_of_ne (picardPoints X) (isGroupoid_picardPoints X) g fun e3 => ?_
  have e4 : (-𝟙 L.1 : L.1 ⟶ L.1) = 𝟙 L.1 :=
    congrArg (fun h : x ⟶ x => (h.iso.hom.hom : L.1 ⟶ L.1)) e3
  have : Nonempty (baseChange X R) :=
    ⟨(CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit _)
      (𝟙 ((algSpec rationals.{u}).obj (op R)))).left.base
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ULift.{u} ℚ))⟩
  let ι : rationals.{u} →+* Γ(baseChange X R, ⊤) :=
    ((Scheme.ΓSpecIso _).inv ≫ (X ⊗ (algSpec rationals.{u}).obj (op R)).hom.appTop).hom
  have : CharZero (ULift.{u} ℚ) :=
    charZero_of_injective_ringHom (f := (ULift.ringEquiv (R := ℚ)).symm.toRingHom)
      (ULift.ringEquiv (R := ℚ)).symm.injective
  have h2 : IsUnit (2 : Γ(baseChange X R, ⊤)) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.2 (two_ne_zero' (ULift.{u} ℚ))).map ι
  exact sign_ne_one _ h2 e4

end ClassicalLanglands.PicardPrestackTests

end
