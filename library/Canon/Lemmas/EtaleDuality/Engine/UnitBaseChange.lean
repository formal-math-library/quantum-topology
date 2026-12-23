import Canon.Lemmas.EtaleDuality.Engine.SmoothVanishing
import Canon.Lemmas.EtaleDuality.Engine.StrictComparison
import Canon.Lemmas.EtaleDuality.Engine.UnitContinuity
import Canon.Lemmas.EtaleDuality.Engine.UnitPull
import Canon.Lemmas.EtaleDuality.EtaleBaseChange

/-!
# Smooth base change for the sheaf of units

Let `A'` be a smooth algebra over `A`, and `C` any algebra over `A`. The direct image of the sheaf
of the additive maps from `κ` to the units along `Spec C ⟶ Spec A` commutes with the base change to
`Spec A'`: both sides have the same values at the strict localisations of `A'`.

## Main results

* `EtaleDuality.isIso_baseChange_unitSheaf`: a criterion for cartesian squares of schemes.
* `EtaleDuality.isIso_baseChange_unitSheaf_of_smooth`: smooth base change.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
open ComparisonTheorems.GeometricCanonicalBasis StatementNotions StatementNotions.EtaleCohomology

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] {X X' Y Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X}
  {f' : Y' ⟶ X'} {g : X' ⟶ X}

/-- The base change map, composed with an adjoint of a map to a direct image. -/
theorem EtaleSheaf.baseChange_app_comp_map (w : g' ≫ f = f' ≫ g) {F : EtaleSheaf κ Y}
    {G : EtaleSheaf κ Y'} (φ : F ⟶ (push κ g').obj G) :
    (baseChange w).app F ≫ (push κ f').map (((pullPushAdj κ g').homEquiv F G).symm φ) =
      ((pullPushAdj κ g).homEquiv _ _).symm
        ((push κ f).map φ ≫ (pushSquareIso w).hom.app G) := by
  let θ := ((pullPushAdj κ g').homEquiv F G).symm φ
  have h₁ := unit_app_comp_map_mate_app (pullPushAdj κ g') (pullPushAdj κ g) (pushSquareIso w).hom F
  have h₂ : φ = (pullPushAdj κ g').unit.app F ≫ (push κ g').map θ :=
    (Equiv.apply_symm_apply _ _).symm.trans ((pullPushAdj κ g').homEquiv_unit ..)
  have h₃ := (congrArg (push κ f).map h₂).trans (Functor.map_comp _ _ _)
  refine (Equiv.eq_symm_apply _).2 (((pullPushAdj κ g).homEquiv_unit ..).trans ?_)
  refine (congrArg ((pullPushAdj κ g).unit.app _ ≫ ·) ((push κ g).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((pushSquareIso w).hom.naturality θ).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃.symm)

section Square

/-- The projection between the base changes of a scheme for a commutative square. -/
def squareProjection (w : g' ≫ f = f' ≫ g) {V : Scheme.{u}} (v : V ⟶ X) :
    pullback (pullback.snd v g) f' ⟶ pullback v f :=
  pullback.lift (pullback.fst _ f' ≫ pullback.fst v g) (pullback.snd _ f' ≫ g') <| by
    rw [Category.assoc, Category.assoc, w, pullback.condition, pullback.condition_assoc]

/-- The restriction of units along the first side of a square, seen on the second one. -/
theorem map_unitRestriction_comp_pushSquareIso (w : g' ≫ f = f' ≫ g) (V : X.Etale) :
    ((EtaleSheaf.push κ f).map (unitRestriction κ g') ≫
        (EtaleSheaf.pushSquareIso w).hom.app (unitSheaf κ Y')).hom.app (op V) =
      (unitFunctor κ).map (Scheme.Γ.map (squareProjection w V.hom).op) := by
  let e : f'.etaleBaseChange.obj (g.etaleBaseChange.obj V) ⟶
      g'.etaleBaseChange.obj (f.etaleBaseChange.obj V) :=
    (ComplementaryLemmas.etaleBaseChangeComp f' g _ rfl).hom.app V ≫
      (ComplementaryLemmas.etaleBaseChangeComp g' f _ w).inv.app V
  have h : e.left ≫ pullback.fst _ g' = squareProjection w V.hom := by
    refine pullback.hom_ext ?_ ?_
    · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      refine Eq.trans ?_ (etaleBaseChangeComp_hom_app_left rfl V)
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (etaleBaseChangeComp_inv_app_left w V))
      exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
    · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g') (MorphismProperty.Over.w e))
  rw [← h]
  refine Eq.trans ?_ (congrArg (unitFunctor κ).map (Scheme.Γ.map_comp _ _).symm)
  refine Eq.trans ?_ ((unitFunctor κ).map_comp _ _).symm
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg (unitFunctor κ).map (Scheme.Γ.map_comp _ _).symm))
  exact ((unitFunctor κ).map_comp _ _).symm

end Square

section Pullback

variable (sq : IsPullback g' f' f g)

/-- The base changes of a scheme over `X'` along the two sides of a cartesian square. -/
def squareIso (U : X'.Etale) : (f'.etaleBaseChange.obj U).left ≅ pullback (U.hom ≫ g) f :=
  ((IsPullback.of_hasPullback U.hom f').paste_vert sq.flip).isoPullback

theorem squareIso_hom_fst (U : X'.Etale) :
    (squareIso sq U).hom ≫ pullback.fst (U.hom ≫ g) f = pullback.fst U.hom f' :=
  IsPullback.isoPullback_hom_fst _

theorem squareIso_hom_snd (U : X'.Etale) :
    (squareIso sq U).hom ≫ pullback.snd (U.hom ≫ g) f = pullback.snd U.hom f' ≫ g' :=
  IsPullback.isoPullback_hom_snd _

theorem squareIso_naturality {U V : X'.Etale} (a : U ⟶ V) :
    (squareIso sq U).hom ≫
        ((Over.pullback f).map ((Over.map g).map ((Etale.forget X').map a))).left =
      (f'.etaleBaseChange.map a).left ≫ (squareIso sq V).hom := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (squareIso_hom_fst sq U)).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (pullback.lift_fst _ _ _).symm.trans (congrArg (_ ≫ ·) (squareIso_hom_fst sq V).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (squareIso_hom_snd sq U).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (squareIso_hom_snd sq V).symm)
    exact (congrArg (· ≫ g') (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _)

variable (κ) in
/-- The units on the base changes along `f`, restricted to the étale schemes over `X'`, are the
direct image of the units. -/
def restrictUnitIso :
    restrictEtale (unitPresheaf κ f) g ≅ ((EtaleSheaf.push κ f').obj (unitSheaf κ Y')).obj :=
  NatIso.ofComponents (fun U ↦ (unitFunctor κ).mapIso (Scheme.Γ.mapIso (squareIso sq U.unop).op))
    fun {U V} a ↦ by
      refine ((unitFunctor κ).map_comp _ _).symm.trans
        (Eq.trans (congrArg (unitFunctor κ).map ?_) ((unitFunctor κ).map_comp _ _))
      refine (Scheme.Γ.map_comp _ _).symm.trans (Eq.trans ?_ (Scheme.Γ.map_comp _ _))
      exact congrArg Scheme.Γ.map (Quiver.Hom.unop_inj (squareIso_naturality sq a.unop))

theorem isSheaf_unitPresheaf (f : Y ⟶ X) :
    Presheaf.IsSheaf X.smallEtaleTopology ((Etale.forget X).op ⋙ unitPresheaf κ f) :=
  ((EtaleSheaf.push κ f).obj (unitSheaf κ Y)).property

include sq in
theorem isSheaf_restrictEtale :
    Presheaf.IsSheaf X'.smallEtaleTopology (restrictEtale (unitPresheaf κ f) g) :=
  (Presheaf.isSheaf_of_iso_iff (restrictUnitIso κ sq)).2
    ((EtaleSheaf.push κ f').obj (unitSheaf κ Y')).property

theorem squareIso_hom_comp_map (V : X.Etale) :
    (squareIso sq (g.etaleBaseChange.obj V)).hom ≫ ((Over.pullback f).map
      (Over.homMk (V := (Etale.forget X).obj V) (pullback.fst V.hom g) pullback.condition :
        (Over.map g).obj ((Etale.forget X').obj (g.etaleBaseChange.obj V)) ⟶
          (Etale.forget X).obj V)).left = squareProjection sq.w V.hom := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (squareIso_hom_fst sq _)).trans ?_)
    exact (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (squareIso_hom_snd sq _).trans (pullback.lift_snd _ _ _).symm

theorem restrictHom_comp_restrictUnitIso :
    (restrictHom g (isSheaf_unitPresheaf f) (isSheaf_restrictEtale sq) :
      (EtaleSheaf.push κ f).obj (unitSheaf κ Y) ⟶ _) ≫ (EtaleSheaf.push κ g).map
        (⟨(restrictUnitIso κ sq).hom⟩ : _ ⟶ (EtaleSheaf.push κ f').obj (unitSheaf κ Y')) =
      (EtaleSheaf.push κ f).map (unitRestriction κ g') ≫
        (EtaleSheaf.pushSquareIso sq.w).hom.app (unitSheaf κ Y') := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun V ↦ ?_))
  refine Eq.trans ?_ (map_unitRestriction_comp_pushSquareIso sq.w V.unop).symm
  refine ((unitFunctor κ).map_comp _ _).symm.trans (congrArg (unitFunctor κ).map ?_)
  refine (Scheme.Γ.map_comp _ _).symm.trans (congrArg Scheme.Γ.map ?_)
  exact Quiver.Hom.unop_inj (squareIso_hom_comp_map sq V.unop)

/-- The direct image of the sheaf of units commutes with a base change, if the inverse image of the
units on the base changes is given by the units on the base changes. -/
theorem isIso_baseChange_unitSheaf
    (h₁ : IsIso (((EtaleSheaf.pullPushAdj κ g').homEquiv _ _).symm (unitRestriction κ g')))
    (h₂ : IsIso (((EtaleSheaf.pullPushAdj κ g).homEquiv _ _).symm
      (restrictHom g (isSheaf_unitPresheaf f) (isSheaf_restrictEtale sq)))) :
    IsIso ((EtaleSheaf.baseChange sq.w).app (unitSheaf κ Y)) := by
  let ε : (⟨_, isSheaf_restrictEtale sq⟩ : EtaleSheaf κ X') ≅
    (EtaleSheaf.push κ f').obj (unitSheaf κ Y') := ObjectProperty.isoMk _ (restrictUnitIso κ sq)
  have h := ((EtaleSheaf.pullPushAdj κ g).homEquiv_naturality_right_symm _ ε.hom).symm.trans
    ((congrArg _ (restrictHom_comp_restrictUnitIso sq)).trans
      (EtaleSheaf.baseChange_app_comp_map sq.w (unitRestriction κ g')).symm)
  have : IsIso ((EtaleSheaf.baseChange sq.w).app (unitSheaf κ Y) ≫ (EtaleSheaf.push κ f').map
      (((EtaleSheaf.pullPushAdj κ g').homEquiv _ _).symm (unitRestriction κ g'))) :=
    h ▸ IsIso.comp_isIso' h₂ inferInstance
  exact IsIso.of_isIso_comp_right _ ((EtaleSheaf.push κ f').map
    (((EtaleSheaf.pullPushAdj κ g').homEquiv _ _).symm (unitRestriction κ g')))

end Pullback

/-- An equivalence of torsion cohomology is bijective on the additive maps from `κ` to the units. -/
theorem bijective_unitFunctor_map {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (J : UnitsResolution.{u, u} k) {ℓ : ℕ} [Fact ℓ.Prime] (κ : Type u)
    [CommRing κ] [Algebra (ZMod ℓ) κ] {f : R →ₐ[k] S} (hf : J.IsTorsionEquiv ℓ f) :
    Function.Bijective ((unitFunctor κ).map (CommRingCat.ofHom f.toRingHom)) := by
  let φ : Additive Rˣ →+ Additive Sˣ := MonoidHom.toAdditive (Units.map (f : R →* S))
  have hφ (a : Additive Rˣ) : J.map 0 f (J.ε R a) = J.ε S (φ a) := J.map_ε f a.toMul
  constructor
  · intro x y h
    let x' : HomModule κ (Additive Rˣ) := x
    let y' : HomModule κ (Additive Rˣ) := y
    refine HomModule.ext fun a ↦ sub_eq_zero.1 (J.ε_injective R ?_)
    have h' : φ (x' a - y' a) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun z : HomModule κ (Additive Sˣ) ↦ z a) h
    rw [map_zero]
    refine hf.injective 0 _ ?_ ((J.d_eq_zero_iff _).2 ⟨_, rfl⟩) ?_
    · rw [← map_nsmul, nsmul_sub, x'.nsmul_apply ℓ, y'.nsmul_apply ℓ, sub_zero, map_zero]
    · refine (hφ _).trans ?_
      rw [h', map_zero]
  · intro y
    let y' : HomModule κ (Additive Sˣ) := y
    obtain ⟨x, hx⟩ := exists_addMonoidHom_comp_eq (ℓ := ℓ) φ (y' : κ →+ _) fun a ↦ by
      have hy : ℓ • y' a = 0 := y'.nsmul_apply ℓ a
      obtain ⟨x, hNx, hx, h⟩ := hf.surjective 0 (J.ε S (y' a)) (by rw [← map_nsmul, hy, map_zero])
        ((J.d_eq_zero_iff _).2 ⟨_, rfl⟩)
      obtain ⟨u, hu, rfl⟩ := J.exists_ε_eq_of_nsmul_eq_zero hNx hx
      refine ⟨.ofMul u, hu, J.ε_injective S ?_⟩
      rw [← hφ]
      exact (sub_eq_zero.1 h).symm
    exact ⟨x, hx⟩

/-- **Smooth base change** for the direct images of the sheaf of units on affine schemes. -/
theorem isIso_baseChange_unitSheaf_of_smooth {k A A' C : Type u} [Field k] [IsAlgClosed k]
    [CommRing A] [CommRing A'] [CommRing C] [Algebra k A] [Algebra A A'] [Algebra.Smooth A A']
    [Algebra A C] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (κ : Type u) [CommRing κ] [Finite κ]
    [Algebra (ZMod ℓ) κ] {Z : Scheme.{u}} {h : Z ⟶ Spec (.of C)} {q : Z ⟶ Spec (.of A')}
    (sq : IsPullback h q (specMap A C) (specMap A A')) :
    IsIso ((EtaleSheaf.baseChange sq.w).app (unitSheaf κ (Spec (.of C)))) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  refine isIso_baseChange_unitSheaf sq
    (isIso_homEquiv_symm_unitRestriction κ hℓ (specMap A C ≫ specMap k A) h)
    (isIso_restrictHom _ _ fun B B' _ _ _ _ _ _ f _ hB hB' ↦ ?_)
  refine (ConcreteCategory.isIso_iff_bijective _).1 ((NatIso.isIso_map_iff
    (unitPresheafIso κ A C) _).2 ((ConcreteCategory.isIso_iff_bijective _).2 ?_))
  let : Algebra B B' := f.toRingHom.toAlgebra
  have : IsScalarTower A B B' := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  have : IsLocalHom (algebraMap B B') := ⟨fun b hb ↦ isUnit_of_map_unit f b hb⟩
  let : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq' rfl
  let : Algebra k B' := ((algebraMap A B').comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B' := .of_algebraMap_eq' rfl
  have key := bijective_unitFunctor_map J κ (isTorsionEquiv_map_tensorProduct J hℓ C hB hB')
  rwa [show IsScalarTower.toAlgHom A B B' = f from AlgHom.ext fun _ ↦ rfl] at key

end EtaleDuality
