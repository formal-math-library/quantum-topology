/-
Existence of universal functors of several variables.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.Copower
import Canon.Bridge.Proofs.FactorizationHomology.Products.Finite
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Existence

/-!
# Universal functors of several variables

Every finite family of locally presentable linear categories has a universal functor
of several variables, cocontinuous and linear in each: the category of modules for the empty
family, and iterated Deligne–Kelly products otherwise.  A Deligne–Kelly product is the case of two
variables.

## Main results

* `FactorizationHomology.Bridge.isUniversal_uncurry`, `exists_isUniversal_pair`: the
  case of two variables.
* `FactorizationHomology.Bridge.exists_isUniversal`: every finite family.
-/

universe w

open CategoryTheory CategoryTheory.Limits PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k]

section Pair

/-- An uncurried functor along its first axis. -/
theorem uncurry_map_sectL {A B C : Type*} [Category A] [Category B] [Category C]
    (S : A ⥤ B ⥤ C) (b : B) {a a' : A} (f : a ⟶ a') :
    (Functor.uncurry.obj S).map ((Prod.sectL A b).map f) = (S.map f).app b := by
  change (S.map f).app b ≫ (S.obj a').map (𝟙 b) = _
  simp

/-- An uncurried functor along its second axis. -/
theorem uncurry_map_sectR {A B C : Type*} [Category A] [Category B] [Category C]
    (S : A ⥤ B ⥤ C) (a : A) {b b' : B} (f : b ⟶ b') :
    (Functor.uncurry.obj S).map ((Prod.sectR a B).map f) = (S.obj a).map f := by
  change (S.map (𝟙 a)).app b ≫ (S.obj a).map f = _
  simp

/-- Two variables: the tested functors are the bifunctors cocontinuous and linear in each
variable. -/
theorem isTested_pair_iff {A B D : Pr.{w, w, w+1} k} {F : A.carrier × B.carrier ⥤ D.carrier} :
    IsTested (prodTests (idTests A) (idTests B)) F ↔
      Canon.IsCocontinuousBilinear k (Functor.curry.obj F) := by
  simp only [isTested_prod_iff, isTested_id_iff]
  exact ⟨fun h => ⟨fun a => isCocontinuousLinear_of_iso (NatIso.ofComponents fun _ => Iso.refl _)
      (h.2 a), fun b => isCocontinuousLinear_of_iso (NatIso.ofComponents fun _ => Iso.refl _)
      (h.1 b)⟩,
    fun h => ⟨fun b => isCocontinuousLinear_of_iso (NatIso.ofComponents fun _ => Iso.refl _)
      (h.cocontinuousLinear_right b), fun a => isCocontinuousLinear_of_iso
      (NatIso.ofComponents fun _ => Iso.refl _) (h.cocontinuousLinear_left a)⟩⟩

/-- A bifunctor, composition with which identifies the cocontinuous linear functors with the
bifunctors cocontinuous and linear in each variable, is universal. -/
theorem isUniversal_uncurry {A B P : Pr.{w, w, w+1} k} {S : A.carrier ⥤ B.carrier ⥤ P.carrier}
    (hS : Canon.IsCocontinuousBilinear k S)
    (hE : ∀ D : Pr.{w, w, w+1} k, (hS.postcomp k D.carrier).IsEquivalence) :
    IsUniversal (prodTests (idTests A) (idTests B)) (idTests P) (Functor.uncurry.obj S) := by
  refine ⟨fun {D G} hG => ?_, fun {D G G'} hG hG' => ?_, fun {D F} hF => ?_⟩
  · obtain ⟨hl, hr⟩ := hS.comp k (isTested_id_iff.1 hG)
    refine isTested_prod_iff.2 ⟨fun b => isTested_id_iff.2 ?_, fun a => isTested_id_iff.2 ?_⟩
    · refine isCocontinuousLinear_of_iso ?_ (hr b)
      exact NatIso.ofComponents (fun _ => Iso.refl _) fun f => (Category.comp_id _).trans
        ((congrArg G.map (uncurry_map_sectL S b f).symm).trans (Category.id_comp _).symm)
    · refine isCocontinuousLinear_of_iso ?_ (hl a)
      exact NatIso.ofComponents (fun _ => Iso.refl _) fun f => (Category.comp_id _).trans
        ((congrArg G.map (uncurry_map_sectR S a f).symm).trans (Category.id_comp _).symm)
  · have := hasColimitsOfSize_carrier D
    let E := hS.postcomp k D.carrier
    have : E.IsEquivalence := hE D
    let X : Canon.CocontinuousLinearFunctor k P.carrier D.carrier := ⟨G, isTested_id_iff.1 hG⟩
    let X' : Canon.CocontinuousLinearFunctor k P.carrier D.carrier := ⟨G', isTested_id_iff.1 hG'⟩
    refine ⟨fun η η' h => ?_, fun θ => ?_⟩
    · have he : E.map (ObjectProperty.homMk η : X ⟶ X') = E.map (ObjectProperty.homMk η') :=
        ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
          congr_app h (a, b))))
      exact congrArg (·.hom) (E.map_injective he)
    · let θ' : (E.obj X).obj ⟶ (E.obj X').obj :=
        { app := fun a =>
            { app := fun b => θ.app (a, b)
              naturality := fun b b' f => by
                have e := uncurry_map_sectR S a f
                have := θ.naturality ((Prod.sectR a B.carrier).map f)
                exact ((congrArg (· ≫ _) (congrArg G.map e.symm)).trans this).trans
                  (congrArg (_ ≫ ·) (congrArg G'.map e)) }
          naturality := fun a a' f => by
            ext b
            have e := uncurry_map_sectL S b f
            have := θ.naturality ((Prod.sectL A.carrier b).map f)
            exact ((congrArg (· ≫ _) (congrArg G.map e.symm)).trans this).trans
              (congrArg (_ ≫ ·) (congrArg G'.map e)) }
      obtain ⟨η, hη⟩ := E.map_surjective (ObjectProperty.homMk θ' : E.obj X ⟶ E.obj X')
      exact ⟨η.hom, NatTrans.ext (funext fun x =>
        congrArg (fun v : E.obj X ⟶ E.obj X' => (v.hom.app x.1).app x.2) hη)⟩
  · have := hasColimitsOfSize_carrier D
    let E := hS.postcomp k D.carrier
    have : E.IsEquivalence := hE D
    let Y : Canon.CocontinuousBilinearFunctor k A.carrier B.carrier D.carrier :=
      ⟨_, isTested_pair_iff.1 hF⟩
    have e : (E.obj (E.objPreimage Y)).obj ≅ Functor.curry.obj F :=
      (ObjectProperty.ι _).mapIso (E.objObjPreimageIso Y)
    refine ⟨(E.objPreimage Y).obj, isTested_id_iff.2 (E.objPreimage Y).property,
      ⟨NatIso.ofComponents (fun x => (e.app x.1).app x.2) fun {x y} f => ?_⟩⟩
    have h₁ := congr_app (e.hom.naturality f.1) x.2
    have h₂ := (e.hom.app y.1).naturality f.2
    simp only [E, Canon.IsCocontinuousBilinear.postcomp] at h₁ h₂
    simp [map_eq_map_sectL_comp_map_sectR F f] at h₁ h₂ ⊢
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ((reassoc_of% h₁) _)))

/-- **Two locally presentable linear categories have a universal bifunctor.** -/
theorem exists_isUniversal_pair (A B : Pr.{w, w, w+1} k) :
    ∃ (P : Pr.{w, w, w+1} k) (T : A.carrier × B.carrier ⥤ P.carrier),
      IsUniversal (prodTests (idTests A) (idTests B)) (idTests P) T := by
  obtain ⟨P, _, _, _, _, S, hS, hE⟩ := Canon.exists_isDeligneKellyProduct.{w} k A.carrier B.carrier
  exact ⟨⟨P⟩, _, isUniversal_uncurry hS.isCocontinuousBilinear fun D =>
    have := hasColimitsOfSize_carrier D
    hE D.carrier⟩

end Pair

/-- The empty family: modules, with the ring. -/
theorem isUniversal_const_moduleCat (J : Type) [DecidableEq J] [IsEmpty J]
    (C : J → Pr.{w, w, w+1} k) [IsLocallyPresentable.{w} (ModuleCat.{w} k)] :
    IsUniversal (piTests fun j => idTests (C j))
      (idTests (⟨ModuleCat.{w} k⟩ : Pr.{w, w, w+1} k))
      ((Functor.const (∀ j, (C j).carrier)).obj (ModuleCat.of k k)) := by
  refine ⟨fun {D G} _ => isTested_pi_iff.2 isEmptyElim, fun {D G G'} hG hG' => ?_,
    fun {D F} _ => ?_⟩
  · obtain ⟨_, _, _⟩ := isTested_id_iff.1 hG
    obtain ⟨_, _, _⟩ := isTested_id_iff.1 hG'
    refine ⟨fun η η' h => natTrans_ext_of_app_ring (congr_app h isEmptyElim),
      fun θ => ?_⟩
    obtain ⟨α, hα⟩ := exists_natTrans_app_ring G G' (θ.app isEmptyElim)
    exact ⟨α, NatTrans.ext (funext fun x => by
      rw [Subsingleton.elim x isEmptyElim]
      exact hα)⟩
  · have := hasColimitsOfSize_carrier D
    obtain ⟨G, h₁, h₂, h₃, ⟨e⟩⟩ := exists_copower k (F.obj isEmptyElim)
    refine ⟨G, isTested_id_iff.2 ⟨h₁, h₂, h₃⟩, ⟨NatIso.ofComponents (fun x =>
      e ≪≫ eqToIso (congrArg F.obj (Subsingleton.elim _ x))) fun {x y} f => ?_⟩⟩
    obtain rfl := Subsingleton.elim x y
    obtain rfl : f = 𝟙 x := funext fun j => isEmptyElim j
    simp

/-- The empty family has a universal functor. -/
theorem exists_isUniversal_empty (J : Type) [DecidableEq J] [IsEmpty J] (C : J → Pr.{w, w, w+1} k) :
    ∃ (P : Pr.{w, w, w+1} k) (T : (∀ j, (C j).carrier) ⥤ P.carrier),
      IsUniversal (piTests fun j => idTests (C j)) (idTests P) T :=
  have := isLocallyPresentable_moduleCat k
  ⟨_, _, isUniversal_const_moduleCat J C⟩

/-- **Every finite family of locally presentable linear categories has a universal functor of
several variables.** -/
theorem exists_isUniversal (J : Type) [Finite J] [DecidableEq J] (C : J → Pr.{w, w, w+1} k) :
    ∃ (P : Pr.{w, w, w+1} k) (T : (∀ j, (C j).carrier) ⥤ P.carrier),
      IsUniversal (piTests fun j => idTests (C j)) (idTests P) T := by
  revert C
  rename DecidableEq J => hdec
  revert hdec
  induction J using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    intro _ C
    classical
    obtain ⟨P, T, hT⟩ := ih fun a => C (e a)
    exact ⟨P, _, (IsUniversal.of_equivalence
      (Pi.equivalenceOfEquiv (fun b => (C b).carrier) e).symm
      fun D G => isTested_comap_iff e fun b => idTests (C b)).comp hT⟩
  | h_empty => intro _ C; exact exists_isUniversal_empty PEmpty C
  | @h_option α _ ih =>
    intro hdec C
    classical
    obtain rfl : hdec = fun a b => a.instDecidableEq b := Subsingleton.elim _ _
    obtain ⟨Q, T, hT⟩ := ih fun i => C (some i)
    obtain ⟨P, S, hS⟩ := exists_isUniversal_pair (C none) Q
    exact ⟨P, _, ((IsUniversal.of_equivalence (Pi.optionEquivalence fun o => (C o).carrier)
      fun D G => isTested_option_iff fun o => idTests (C o)).comp
        ((IsUniversal.id _).prod hT)).comp hS⟩

end FactorizationHomology.Bridge
