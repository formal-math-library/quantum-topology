import Canon.Lemmas.Links2.PseudoColimit.Total
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# The colimit of a directed system of categories

Let `F` be a diagram of categories over a directed preorder, with coherent transition functors.  Its
colimit `Published2.PseudoColimit F` is described by the members of the system: each object comes
from a member, each morphism between objects that come from members is a morphism of a later member,
and two morphisms of a member become equal in the colimit if and only if they are equal in a later
member.

## Main definitions and results

* `ComplementaryLemmas.DirectedPseudoColimit.level F i`: the functor from a member to the colimit.
* `ComplementaryLemmas.DirectedPseudoColimit.pushIso F h`: its compatibility with the transitions.
* `ComplementaryLemmas.DirectedPseudoColimit.pushIso_trans`: the compatibility respects composition.
* `ComplementaryLemmas.DirectedPseudoColimit.exists_iso_level`: each object comes from a member.
* `ComplementaryLemmas.DirectedPseudoColimit.exists_map_level`: each morphism comes from a later member.
* `ComplementaryLemmas.DirectedPseudoColimit.map_level_eq_iff`: when two morphisms become equal.
-/

noncomputable section

universe w v u

open CategoryTheory Bicategory Published2 Published2.PseudoColimit Pseudofunctor.Grothendieck

namespace ComplementaryLemmas.DirectedPseudoColimit

variable {I : Type w} [Preorder I] (F : LocallyDiscrete I ⥤ᵖ Cat.{v, u})

/-- The transition functor of a system of categories. -/
abbrev push {i j : I} (h : i ≤ j) : F.obj ⟨i⟩ ⥤ F.obj ⟨j⟩ :=
  (F.map (homOfLE h).toLoc).toFunctor

/-- The functor from the total category to the colimit. -/
abbrev toColimit : ∫ F ⥤ PseudoColimit F :=
  (cocartesian (forget F)).Q

instance : (toColimit F).IsLocalization (cocartesian (forget F)) :=
  inferInstanceAs ((cocartesian (forget F)).Q.IsLocalization _)

/-- The functor from a member of the system to the colimit. -/
abbrev level (i : I) : F.obj ⟨i⟩ ⥤ PseudoColimit F :=
  inclusion F i ⋙ toColimit F

/-- The functors from the members to the colimit are compatible with the transitions. -/
def pushIso {i j : I} (h : i ≤ j) : push F h ⋙ level F j ≅ level F i :=
  (NatIso.ofComponents (F := level F i) (G := push F h ⋙ level F j) (fun x => @asIso _ _ _ _
      ((toColimit F).map (PseudoColimit.lift (homOfLE h) x))
      ((cocartesian (forget F)).Q_inverts _ (cocartesian_lift _ x)))
    fun k => ((toColimit F).map_comp _ _).symm.trans
      ((congrArg (toColimit F).map (vertical_comp_lift (homOfLE h) k)).trans
        ((toColimit F).map_comp _ _))).symm

theorem pushIso_inv_app {i j : I} (h : i ≤ j) (x : F.obj ⟨i⟩) :
    (pushIso F h).inv.app x = (toColimit F).map (PseudoColimit.lift (homOfLE h) x) :=
  rfl

/-- The comparison of an identity transition is the image of the unit of the system. -/
theorem pushIso_refl (i : I) (x : F.obj ⟨i⟩) :
    (pushIso F (le_refl i)).hom.app x =
      (level F i).map ((F.mapId ⟨i⟩).hom.toNatTrans.app x) := by
  rw [← cancel_epi ((pushIso F (le_refl i)).inv.app x), Iso.inv_hom_id_app, pushIso_inv_app]
  exact ((congrArg (toColimit F).map (lift_id i x)).trans ((toColimit F).map_id _)).symm.trans
    ((toColimit F).map_comp _ _)

/-- The comparison of a composite transition is the composite of the comparisons. -/
theorem pushIso_trans {i j k : I} (h : i ≤ j) (h' : j ≤ k) (x : F.obj ⟨i⟩) :
    (pushIso F (h.trans h')).hom.app x =
      (level F k).map ((F.mapComp (homOfLE h).toLoc (homOfLE h').toLoc).hom.toNatTrans.app x) ≫
        (pushIso F h').hom.app ((push F h).obj x) ≫ (pushIso F h).hom.app x := by
  have e : (pushIso F (h.trans h')).inv.app x ≫
      (level F k).map ((F.mapComp (homOfLE h).toLoc (homOfLE h').toLoc).hom.toNatTrans.app x) =
        (pushIso F h).inv.app x ≫ (pushIso F h').inv.app ((push F h).obj x) :=
    ((toColimit F).map_comp _ _).symm.trans
      ((congrArg (toColimit F).map (lift_comp (homOfLE h) (homOfLE h') x)).trans
        ((toColimit F).map_comp _ _))
  rw [← cancel_epi ((pushIso F (h.trans h')).inv.app x), Iso.inv_hom_id_app,
    ← Category.assoc, e]
  simp

section Fractions

variable {F}

/-- A morphism from the source of a cocartesian one to a later member factors through it. -/
theorem exists_factor {a b c : ∫ F} {φ : a ⟶ b} (h : cocartesian (forget F) φ) (ψ : a ⟶ c)
    (hbc : b.base ≤ c.base) : ∃ χ : b ⟶ c, φ ≫ χ = ψ := by
  have : (forget F).IsStronglyCocartesian φ.base φ := h
  have : (forget F).IsHomLift ψ.base ψ := IsHomLift.map (forget F) ψ
  obtain ⟨χ, ⟨_, hχ⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property (forget F) φ.base φ
    (homOfLE hbc) ψ.base (Subsingleton.elim _ _) ψ
  exact ⟨χ, hχ⟩

/-- It does so in one way. -/
theorem factor_ext {a b c : ∫ F} {φ : a ⟶ b} (h : cocartesian (forget F) φ) {χ χ' : b ⟶ c}
    (e : φ ≫ χ = φ ≫ χ') : χ = χ' := by
  have : (forget F).IsStronglyCocartesian φ.base φ := h
  have : (forget F).IsHomLift χ.base χ := IsHomLift.map (forget F) χ
  have : (forget F).IsHomLift χ.base χ' := by
    rw [Subsingleton.elim χ.base χ'.base]
    exact IsHomLift.map (forget F) χ'
  exact Functor.IsStronglyCocartesian.ext (forget F) φ.base φ χ.base e

variable [IsDirected I (· ≤ ·)]

instance : (cocartesian (forget F)).HasLeftCalculusOfFractions where
  id_mem a := by
    have := IsHomLift.map (forget F) (𝟙 a)
    exact Functor.IsStronglyCocartesian.of_isIso (forget F) _ _
  comp_mem φ ψ hφ hψ := by
    have : (forget F).IsStronglyCocartesian ((forget F).map φ) φ := hφ
    have : (forget F).IsStronglyCocartesian ((forget F).map ψ) ψ := hψ
    change (forget F).IsStronglyCocartesian ((forget F).map (φ ≫ ψ)) (φ ≫ ψ)
    rw [Functor.map_comp]
    infer_instance
  exists_leftFraction {a b} φ := by
    obtain ⟨m, ha, hb⟩ := directed_of (· ≤ ·) a.base b.base
    obtain ⟨χ, hχ⟩ := exists_factor φ.hs (φ.f ≫ PseudoColimit.lift (homOfLE hb) b.fiber) ha
    exact ⟨⟨χ, PseudoColimit.lift (homOfLE hb) b.fiber, cocartesian_lift _ b.fiber⟩, hχ.symm⟩
  ext _ _ c _ _ s hs e := ⟨c, 𝟙 c, by
    have := IsHomLift.map (forget F) (𝟙 c)
    exact Functor.IsStronglyCocartesian.of_isIso (forget F) _ _, by rw [factor_ext hs e]⟩

end Fractions

variable {F} in
/-- A morphism of the total category from an object of a member is the transition to the target's
member, followed by a morphism of that member; it is cocartesian exactly when the second is an
isomorphism. -/
theorem exists_fac {i j : I} {x : F.obj ⟨i⟩} {z : F.obj ⟨j⟩} (φ : (⟨i, x⟩ : ∫ F) ⟶ ⟨j, z⟩) :
    ∃ (h : i ≤ j) (k : (push F h).obj x ⟶ z),
      PseudoColimit.lift (homOfLE h) x ≫ vertical j k = φ ∧
        (cocartesian (forget F) φ → IsIso k) :=
  ⟨leOfHom φ.base, φ.fiber, lift_comp_vertical φ, fun h => (cocartesian_iff φ).1 h⟩

/-- Each object of the colimit comes from a member of the system. -/
theorem exists_iso_level (X : PseudoColimit F) :
    ∃ (i : I) (x : F.obj ⟨i⟩), Nonempty ((level F i).obj x ≅ X) :=
  have := Localization.essSurj (toColimit F) (cocartesian (forget F))
  ⟨_, _, ⟨(toColimit F).objObjPreimageIso X⟩⟩

variable [IsDirected I (· ≤ ·)]

/-- Each morphism of the colimit between objects that come from members of the system is a morphism
of a later member. -/
theorem exists_map_level {i j : I} {x : F.obj ⟨i⟩} {y : F.obj ⟨j⟩}
    (f : (level F i).obj x ⟶ (level F j).obj y) :
    ∃ (k : I) (h : i ≤ k) (h' : j ≤ k) (g : (push F h).obj x ⟶ (push F h').obj y),
      f = (pushIso F h).inv.app x ≫ (level F k).map g ≫ (pushIso F h').hom.app y := by
  obtain ⟨⟨φ, s, hs⟩, rfl⟩ :=
    Localization.exists_leftFraction (toColimit F) (cocartesian (forget F)) f
  rename_i c
  obtain ⟨h, a, rfl, -⟩ := exists_fac φ
  obtain ⟨h', b, rfl, hb⟩ := exists_fac s
  have := hb hs
  refine ⟨c.base, h, h', a ≫ inv b, ?_⟩
  have := Localization.inverts (toColimit F) (cocartesian (forget F)) _ hs
  refine (IsIso.comp_inv_eq _).2 ?_
  have e₁ : (toColimit F).map (PseudoColimit.lift (homOfLE h) x ≫ vertical c.base a) =
    (pushIso F h).inv.app x ≫ (level F c.base).map a := (toColimit F).map_comp _ _
  have e₂ : (toColimit F).map (PseudoColimit.lift (homOfLE h') y ≫ vertical c.base b) =
    (pushIso F h').inv.app y ≫ (level F c.base).map b := (toColimit F).map_comp _ _
  have e₃ : (level F c.base).map (a ≫ inv b) ≫ (level F c.base).map b = (level F c.base).map a := by
    rw [← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have e {X₀ X₁ X₂ X₃ X₄ : PseudoColimit F} {p : X₀ ⟶ X₁} {a : X₁ ⟶ X₄} {m : X₁ ⟶ X₂} {q : X₂ ⟶ X₃}
      {q' : X₃ ⟶ X₂} {b : X₂ ⟶ X₄} (hq : q ≫ q' = 𝟙 _) (hm : m ≫ b = a) :
      p ≫ a = (p ≫ m ≫ q) ≫ q' ≫ b := by
    simp [reassoc_of% hq, hm]
  exact e₁.trans ((e ((pushIso F h').hom_inv_id_app y) e₃).trans (congrArg (_ ≫ ·) e₂).symm)

/-- Two morphisms of a member of the system become equal in the colimit if and only if they become
equal in a later member. -/
theorem map_level_eq_iff {i : I} {x y : F.obj ⟨i⟩} (g g' : x ⟶ y) :
    (level F i).map g = (level F i).map g' ↔
      ∃ (j : I) (h : i ≤ j), (push F h).map g = (push F h).map g' := by
  refine ⟨fun e => ?_, fun ⟨j, h, e⟩ => ?_⟩
  · obtain ⟨⟨j, z⟩, s, hs, e⟩ := (MorphismProperty.map_eq_iff_postcomp (toColimit F)
      (cocartesian (forget F)) _ _).1 e
    obtain ⟨h, a, rfl, ha⟩ := exists_fac s
    have := ha hs
    refine ⟨j, h, (cancel_mono a).1 ?_⟩
    have e' (k : x ⟶ y) : vertical i k ≫ PseudoColimit.lift (homOfLE h) y ≫ vertical j a =
        PseudoColimit.lift (homOfLE h) x ≫ vertical j ((push F h).map k ≫ a) :=
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ vertical j a) (vertical_comp_lift (homOfLE h) k))).trans
        ((Category.assoc _ _ _).trans (congrArg (PseudoColimit.lift (homOfLE h) x ≫ ·)
          ((inclusion F j).map_comp _ _).symm))
    exact (existsUnique_vertical _ rfl).unique rfl
      (factor_ext (cocartesian_lift _ x) ((e' g).symm.trans (e.trans (e' g')))).symm
  · rw [← cancel_epi ((pushIso F h).hom.app x)]
    exact ((pushIso F h).hom.naturality g).symm.trans
      ((congrArg (fun m => (level F j).map m ≫ (pushIso F h).hom.app y) e).trans
        ((pushIso F h).hom.naturality g'))

end ComplementaryLemmas.DirectedPseudoColimit
