import Canon.ClassicalLanglands.WeilPairing
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedDualPullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedTorsor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTwistMap
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackTwist
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TwistedDual

/-!
# The twisted bundle of a dual representation

For families of `G`-bundles `P`, representations `V'`, `V` with an invariant perfect pairing and
`θ ⊗ θ ≅ ω` on the curve, `(V'_P ⊗ θ) ≅ (V_P ⊗ θ)^∨ ⊗ ω`, compatibly with the comparison maps
along maps of families.

## Main definitions

* `ClassicalLanglands.Bun.dualTwistIso`.
* `ClassicalLanglands.Bun.IsDualSquare`: maps to duals commute with comparison maps.

## Main results

* `ClassicalLanglands.Bun.dualTwistIso_natural`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TensorProduct

namespace ClassicalLanglands.Bun

open CurveBridge (exists_frame_of_isVectorBundle)
open Scheme.Modules (tensorPullback tensorMap dualPullback dualMap)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}
  {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

/-- The map `V'_P → (V_P)^∨` of an invariant pairing, for a family `P`. -/
def toDualMap (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    a.torsor.associatedBundle V' ⟶
      Scheme.Modules.dual (X := DetCohomology.Total C.hom a.base) (a.torsor.associatedBundle V) :=
  SquareRoot.toDual (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
    a.torsor.schemeAct_proj (isTorsorAction a).existsUnique_toTotal B hB

/-- Maps to duals commute with the comparison maps along `q`. -/
structure IsDualSquare {X Y : Scheme.{u}} (q : X ⟶ Y) {M N : Y.Modules} {M' N' : X.Modules}
    (d : M ⟶ Scheme.Modules.dual N) (d' : M' ⟶ Scheme.Modules.dual N')
    (m : (Scheme.Modules.pullback q).obj M ⟶ M') (n : (Scheme.Modules.pullback q).obj N ⟶ N') :
    Prop where
  w : (Scheme.Modules.pullback q).map d ≫ dualPullback q N = m ≫ d' ≫ dualMap n

/-- The map of an invariant pairing commutes with the comparison maps of families. -/
theorem toDualMap_natural (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (toDualMap B hB b) ≫
        dualPullback (totalMap C.hom φ.base) _ =
      associatedBundleMap V' φ ≫ toDualMap B hB a ≫
        dualMap (X := DetCohomology.Total C.hom a.base) (associatedBundleMap V φ) := by
  let c : ∀ W : FDComod.{u, u} k H, (Scheme.Modules.pullback (C ◁ φ.base).left).obj
      (b.torsor.associatedBundle W) ⟶ a.torsor.associatedBundle W := fun W =>
    ((Scheme.Modules.pullbackPushforwardAdjunction (C ◁ φ.base).left).homEquiv _ _).symm
      ((associatedBundleComparison (C ⊗ b.base).hom (C ⊗ a.base).hom b.torsor.proj.left
        a.torsor.proj.left b.torsor.schemeAct b.torsor.schemeAct_proj a.torsor.schemeAct
        a.torsor.schemeAct_proj (C ◁ φ.base).left (Over.w _) φ.map.hom.left
        (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ)).app W)
  have key : ∀ {q : (C ⊗ a.base).left ⟶ (C ⊗ b.base).left} (e : (C ◁ φ.base).left = q),
      IsDualSquare q (toDualMap B hB b) (toDualMap B hB a)
        ((Scheme.Modules.pullbackCongr e).inv.app _ ≫ c V')
        ((Scheme.Modules.pullbackCongr e).inv.app _ ≫ c V) := by
    rintro q rfl
    have hc (W : FDComod.{u, u} k H) :
        (Scheme.Modules.pullbackCongr (rfl : (C ◁ φ.base).left = _)).inv.app
          (b.torsor.associatedBundle W) ≫ c W = c W := by
      simp -implicitDefEqProofs only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv,
        NatTrans.id_app]
      exact Category.id_comp _
    rw [hc, hc]
    have h := IsDualSquare.mk (SquareRoot.toDual_comparison (C ⊗ b.base).hom (C ⊗ a.base).hom
      b.torsor.proj.left a.torsor.proj.left b.torsor.schemeAct b.torsor.schemeAct_proj
      a.torsor.schemeAct a.torsor.schemeAct_proj (C ◁ φ.base).left (Over.w _) φ.map.hom.left
      (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ)
      (isTorsorAction b).existsUnique_toTotal (isTorsorAction a).existsUnique_toTotal B hB)
    exact h
  have h : IsDualSquare (totalMap C.hom φ.base) (toDualMap B hB b) (toDualMap B hB a)
      (associatedBundleMap V' φ) (associatedBundleMap V φ) :=
    key (whiskerLeft_left_eq_totalMap φ.base)
  exact h.w

/-- The map of a perfect invariant pairing is an isomorphism. -/
theorem isIso_toDualMap (hperf : Function.Bijective B)
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    IsIso (toDualMap B hB a) :=
  (isTorsorAction a).isIso_toDual B hB hperf

variable {θ ω : C.left.Modules} (eθ : Scheme.Modules.tensorObj θ θ ≅ ω)

/-- The pullbacks of a map `ω → θ ⊗ θ` along two maps agree along a map over `Z`, with objects and
maps that are variables, equal to the standard ones by hypothesis. -/
theorem map_sqrt_of_eq {X' X Z : Scheme.{u}} {g : X' ⟶ X} {p : X ⟶ Z} {p' : X' ⟶ Z}
    (h : g ≫ p = p') {θ ω : Z.Modules} (e : Scheme.Modules.tensorObj θ θ ≅ ω) {L Ω : X.Modules}
    {L' Ω' : X'.Modules} (hL : L = (Scheme.Modules.pullback p).obj θ)
    (hΩ : Ω = (Scheme.Modules.pullback p).obj ω) (hL' : L' = (Scheme.Modules.pullback p').obj θ)
    (hΩ' : Ω' = (Scheme.Modules.pullback p').obj ω) {ε : Ω ⟶ Scheme.Modules.tensorObj L L}
    (hε : HEq ε ((Scheme.Modules.pullback p).map e.inv ≫ tensorPullback p θ θ))
    {ε' : Ω' ⟶ Scheme.Modules.tensorObj L' L'}
    (hε' : HEq ε' ((Scheme.Modules.pullback p').map e.inv ≫ tensorPullback p' θ θ))
    {b : (Scheme.Modules.pullback g).obj L ⟶ L'}
    (hb : HEq b (Scheme.Modules.pullbackCompCongrIso h θ).hom)
    {c : (Scheme.Modules.pullback g).obj Ω ⟶ Ω'}
    (hc : HEq c (Scheme.Modules.pullbackCompCongrIso h ω).hom) :
    (Scheme.Modules.pullback g).map ε ≫ tensorPullback g L L ≫ tensorMap b b = c ≫ ε' := by
  subst hL hΩ hL' hΩ'
  obtain rfl := eq_of_heq hε
  obtain rfl := eq_of_heq hε'
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hc
  have nat : (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback p).map e.inv) ≫
      (Scheme.Modules.pullbackCompCongrIso h _).hom =
        (Scheme.Modules.pullbackCompCongrIso h _).hom ≫ (Scheme.Modules.pullback p').map e.inv := by
    simp -implicitDefEqProofs only [Scheme.Modules.pullbackCompCongrIso, Iso.trans_hom,
      Iso.app_hom, Category.assoc]
    rw [← NatTrans.naturality, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) ((Scheme.Modules.pullbackComp g p).hom.naturality e.inv)
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) (Scheme.Modules.tensorPullback_comp g p h θ θ)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) nat).trans (Category.assoc _ _ _))

/-- The map `ω → θ ⊗ θ` pulled back to `C × S`. -/
def fromCurveSqrt (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    fromCurve C.hom a.base ω ⟶
      Scheme.Modules.tensorObj (fromCurve C.hom a.base θ) (fromCurve C.hom a.base θ) :=
  (Scheme.Modules.pullback (pullback.fst C.hom a.base.hom)).map eθ.inv ≫
    tensorPullback (pullback.fst C.hom a.base.hom) θ θ

/-- The map `ω → θ ⊗ θ` commutes with the comparison maps of families. -/
theorem fromCurveSqrt_natural (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (fromCurveSqrt eθ b) ≫
        tensorPullback (totalMap C.hom φ.base) (fromCurve C.hom b.base θ)
            (fromCurve C.hom b.base θ) ≫
          tensorMap (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ.base) θ).hom
            (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ.base) θ).hom =
      (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ.base) ω).hom ≫
        fromCurveSqrt eθ a :=
  map_sqrt_of_eq (L := fromCurve C.hom b.base θ) (Ω := fromCurve C.hom b.base ω)
    (L' := fromCurve C.hom a.base θ) (Ω' := fromCurve C.hom a.base ω) (totalMap_fst φ.base) eθ
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

variable (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ) (hperf : Function.Bijective B)

/-- `(V_P ⊗ θ)^∨ ⊗ ω ≅ V'_P ⊗ θ`, for a family `P`. -/
def dualTwistIso (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Scheme.Modules.tensorObj (Scheme.Modules.dual (twistedBundle V θ a))
        (fromCurve C.hom a.base ω) ≅ twistedBundle V' θ a :=
  haveI : IsIso (fromCurveSqrt eθ a) :=
    IsIso.comp_isIso' inferInstance (hθ.isVectorBundle.isIso_tensorPullback _ hθ.isVectorBundle)
  haveI h := Scheme.Modules.isIso_dualTwistHom (isVectorBundle_associatedBundle a V)
    (fun x =>
      have := hθ.isVectorBundle.isQuasicoherent
      have ⟨_, hx, _, he⟩ :=
        ClassicalLanglands.CurveBridge.exists_frame_fin hθ (pullback.fst C.hom a.base.hom x)
      ⟨_, hx, _, Scheme.Modules.isFrame_pullbackSec _ he⟩)
    (exists_frame_of_isVectorBundle (isVectorBundle_associatedBundle a V))
    (exists_frame_of_isVectorBundle (hθ.isVectorBundle.pullback _)) (fromCurveSqrt eθ a)
  haveI : IsIso (toDualMap B hB a) := (isTorsorAction a).isIso_toDual B hB hperf
  @asIso _ _ _ _ (Scheme.Modules.dualTwistHom
    (exists_frame_of_isVectorBundle (isVectorBundle_associatedBundle a V))
    (exists_frame_of_isVectorBundle (hθ.isVectorBundle.pullback _)) (fromCurveSqrt eθ a)) h ≪≫
    Scheme.Modules.tensorMapIso (asIso (toDualMap B hB a)).symm (Iso.refl _)

/-- An isomorphism with a tensor product followed by one of the first factor, as a map. -/
private theorem asIso_trans_tensorMapIso_hom {X : Scheme.{u}} {M N L A : X.Modules}
    (f : A ⟶ Scheme.Modules.tensorObj M L) (hf : IsIso f) (D : N ≅ M) :
    (asIso f ≪≫ Scheme.Modules.tensorMapIso D.symm (Iso.refl L)).hom =
      f ≫ tensorMap D.inv (𝟙 L) := by
  rw [Iso.trans_hom, asIso_hom, Scheme.Modules.tensorMapIso_hom, Iso.symm_hom, Iso.refl_hom]

/-- The identification `(V_P ⊗ θ)^∨ ⊗ ω ≅ V'_P ⊗ θ` as a map. -/
theorem dualTwistIso_hom
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (D : a.torsor.associatedBundle V' ≅
      Scheme.Modules.dual (X := DetCohomology.Total C.hom a.base) (a.torsor.associatedBundle V))
    (hD : D.hom = toDualMap B hB a) :
    (dualTwistIso B hB eθ hθ hperf a).hom =
      Scheme.Modules.dualTwistHom (X := DetCohomology.Total C.hom a.base)
          (M := a.torsor.associatedBundle V) (L := fromCurve C.hom a.base θ)
          (exists_frame_of_isVectorBundle (isVectorBundle_associatedBundle a V))
          (exists_frame_of_isVectorBundle (hθ.isVectorBundle.pullback _)) (fromCurveSqrt eθ a) ≫
        tensorMap (X := DetCohomology.Total C.hom a.base) D.inv
          (𝟙 (fromCurve C.hom a.base θ)) := by
  have : IsIso (toDualMap B hB a) := (isTorsorAction a).isIso_toDual B hB hperf
  obtain rfl : asIso (toDualMap B hB a) = D := Iso.ext hD.symm
  exact Eq.symm (comp_eq_of_heq (asIso_trans_tensorMapIso_hom _ _ _).symm rfl rfl rfl HEq.rfl
    HEq.rfl (heq_of_eq (congrArg Iso.hom (rfl : dualTwistIso B hB eθ hθ hperf a = _))))

/-- `(V_P ⊗ θ)^∨ ⊗ ω ≅ V'_P ⊗ θ` commutes with the comparison maps of families. -/
theorem dualTwistIso_natural (φ : a ⟶ b)
    (F : (Scheme.Modules.pullback (totalMap C.hom φ.base)).obj (twistedBundle V θ b) ≅
      twistedBundle V θ a) (hF : F.hom = twistedBundleComparison V θ φ) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map
        (dualTwistIso B hB eθ hθ hperf b).hom ≫ twistedBundleComparison V' θ φ =
      tensorPullback (totalMap C.hom φ.base) (Scheme.Modules.dual (twistedBundle V θ b))
          (fromCurve C.hom b.base ω) ≫
        tensorMap (dualPullback (totalMap C.hom φ.base) (twistedBundle V θ b) ≫ dualMap F.inv)
          (fromCurvePullback φ.base ω) ≫ (dualTwistIso B hB eθ hθ hperf a).hom := by
  have := isIso_associatedBundleMap V φ
  obtain ⟨Da, hDa⟩ : ∃ D : a.torsor.associatedBundle V' ≅
      Scheme.Modules.dual (X := DetCohomology.Total C.hom a.base) (a.torsor.associatedBundle V),
      D.hom = toDualMap B hB a :=
    have := isIso_toDualMap B hB hperf a
    ⟨asIso (toDualMap B hB a), rfl⟩
  obtain ⟨Db, hDb⟩ : ∃ D : b.torsor.associatedBundle V' ≅
      Scheme.Modules.dual (X := DetCohomology.Total C.hom b.base) (b.torsor.associatedBundle V),
      D.hom = toDualMap B hB b :=
    have := isIso_toDualMap B hB hperf b
    ⟨asIso (toDualMap B hB b), rfl⟩
  have hD := toDualMap_natural B hB φ
  rw [← hDa, ← hDb] at hD
  exact Scheme.Modules.map_dualTwistHom_of_eq (M := b.torsor.associatedBundle V)
    (N := b.torsor.associatedBundle V') (L := fromCurve C.hom b.base θ)
    (Ω := fromCurve C.hom b.base ω) (M' := a.torsor.associatedBundle V)
    (N' := a.torsor.associatedBundle V') (L' := fromCurve C.hom a.base θ)
    (Ω' := fromCurve C.hom a.base ω) (T := twistedBundle V θ b) (S := twistedBundle V' θ b)
    (T' := twistedBundle V θ a) (S' := twistedBundle V' θ a) (totalMap C.hom φ.base)
    (exists_frame_of_isVectorBundle (isVectorBundle_associatedBundle b V))
    (exists_frame_of_isVectorBundle (hθ.isVectorBundle.pullback _))
    (exists_frame_of_isVectorBundle (isVectorBundle_associatedBundle a V))
    (exists_frame_of_isVectorBundle (hθ.isVectorBundle.pullback _))
    (fromCurveSqrt eθ b) (fromCurveSqrt eθ a) (associatedBundleMap V φ)
    (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ.base) θ).hom
    (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ.base) ω).hom
    (fromCurveSqrt_natural eθ φ) Db Da (associatedBundleMap V' φ) hD rfl rfl rfl rfl
    _ (heq_of_eq (dualTwistIso_hom B hB eθ hθ hperf b Db hDb))
    _ (heq_of_eq (dualTwistIso_hom B hB eθ hθ hperf a Da hDa))
    _ (heq_of_eq (twistedBundleComparison_eq_fromCurve V' θ φ))
    F (heq_of_eq (hF.trans (twistedBundleComparison_eq_fromCurve V θ φ)))
    _ (fromCurvePullback_eq φ.base ω)

end ClassicalLanglands.Bun
