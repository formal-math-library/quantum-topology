/-
Cocones that see only some of the variables, through products of bicolimits.
-/
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.ProductCocones
import Canon.Bridge.Proofs.FactorizationHomology.Products.SplitVariables

/-!
# Cocones that see some of the variables

On diagrams of presentable linear categories over cofiltered indices, a cocone at the tuples of
indices whose functors invert the tuples of morphisms that are invertible at the variables with a
property factors through the product of the bicolimits of these variables.

* `FactorizationHomology.Bridge.MultiCocone.exists_lift_seen`
* `FactorizationHomology.Bridge.existsUnique_natTrans_of_seen_restrictions`
-/

open CategoryTheory Limits Bicategory PrTensor
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon Canon.PresentableLinearCategory

variable {k : Type w} [CommRing k]

section Fibres

variable {J : Type w} [SmallCategory J]
  {F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}

/-- The arrow with vertical part zero. -/
abbrev zeroArrow {i j : J} (f : i ⟶ j) (x : (F.obj ⟨i⟩).carrier) (y : (F.obj ⟨j⟩).carrier) :
    point i x ⟶ point j y :=
  arrow f 0

theorem zeroArrow_comp {i j l : J} (f : i ⟶ j) (g : j ⟶ l) (x : (F.obj ⟨i⟩).carrier)
    {y : (F.obj ⟨j⟩).carrier} {z : (F.obj ⟨l⟩).carrier} (v : (push F g).obj y ⟶ z) :
    zeroArrow f x y ≫ arrow g v = zeroArrow (f ≫ g) x z := by
  have : (push F g).Additive := (F.map g.toLoc).additive
  rw [arrow_comp_arrow, Functor.map_zero, zero_comp, comp_zero]

/-- The Grothendieck construction over cofiltered indices is cofiltered: zero morphisms make
parallel arrows equal. -/
instance [IsCofilteredOrEmpty J] : IsCofilteredOrEmpty (Fibres F) where
  cone_objs := fun ⟨i, x⟩ ⟨j, y⟩ => by
    obtain ⟨z⟩ := nonempty_carrier (toPr (F.obj ⟨IsCofiltered.min i j⟩))
    exact ⟨point _ z, zeroArrow (IsCofiltered.minToLeft i j) z x,
      zeroArrow (IsCofiltered.minToRight i j) z y, trivial⟩
  cone_maps := fun ⟨i, x⟩ ⟨j, y⟩ ⟨f, u⟩ ⟨g, v⟩ => by
    obtain ⟨z⟩ := nonempty_carrier (toPr (F.obj ⟨IsCofiltered.eq f g⟩))
    refine ⟨point _ z, zeroArrow (IsCofiltered.eqHom f g) z x, ?_⟩
    exact (zeroArrow_comp _ f z u).trans ((congrArg (fun h => zeroArrow h z y)
      (IsCofiltered.eq_condition f g)).trans (zeroArrow_comp _ g z v).symm)

theorem nonempty_fibres [IsCofiltered J] : Nonempty (Fibres F) := by
  obtain ⟨j⟩ := IsCofiltered.nonempty (C := J)
  obtain ⟨x⟩ := nonempty_carrier (toPr (F.obj ⟨j⟩))
  exact ⟨point j x⟩

/-- Any two objects of the glued category receive morphisms from one. -/
theorem exists_span_glued [IsCofilteredOrEmpty J] (a b : Glued F) :
    ∃ l : Glued F, Nonempty (l ⟶ a) ∧ Nonempty (l ⟶ b) := by
  obtain ⟨p, rfl⟩ := (Localization.Construction.objEquiv (invertedArrows F)).surjective a
  obtain ⟨q, rfl⟩ := (Localization.Construction.objEquiv (invertedArrows F)).surjective b
  exact ⟨(invertedArrows F).Q.obj (IsCofiltered.min p q),
    ⟨(invertedArrows F).Q.map (IsCofiltered.minToLeft p q)⟩,
    ⟨(invertedArrows F).Q.map (IsCofiltered.minToRight p q)⟩⟩

end Fibres

variable {I : Type} [DecidableEq I] [Finite I] {J : I → Type w} [∀ i, SmallCategory (J i)]
  [∀ i, IsCofiltered (J i)]
  {F : ∀ i, LocallyDiscrete (J i) ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}
  {D : I → PresentableLinearCategory.{w, w, w + 1} k}
  {σ : ∀ i, F i ⟶ constPseudofunctor _ (D i)} (hσ : ∀ i, Canon.IsBicolimit (σ i))
  {E : Pr.{w, w, w + 1} k} (p : I → Prop)

/-- The product of the legs at a tuple, read on the variables with the property. -/
abbrev legPiSeen (σ : ∀ i, F i ⟶ constPseudofunctor _ (D i)) (j : ∀ i, J i) :
    (∀ i, ((F i).obj ⟨j i⟩).carrier) ⥤ ∀ i : {i // p i}, (D i.1).carrier :=
  legPi σ j ⋙ Pi.comap (fun i => (D i).carrier) Subtype.val

include hσ in
/-- A cocone that sees the variables with the property, cocontinuous linear in each of them,
factors through the product of their bicolimits. -/
theorem MultiCocone.exists_lift_seen (c : MultiCocone F E)
    (hlin : ∀ i, p i → ∀ (j : ∀ l, J l) (z : ∀ l, ((F l).obj ⟨j l⟩).carrier),
      Canon.IsCocontinuousLinear k (PrTensor.single z i ⋙ c.app j))
    (hseen : ∀ (j : ∀ l, J l) {x y : ∀ l, ((F l).obj ⟨j l⟩).carrier} (u : x ⟶ y),
      (∀ i, p i → IsIso (u i)) → IsIso ((c.app j).map u)) :
    ∃ Φ : (∀ i : {i // p i}, (D i.1).carrier) ⥤ E.carrier,
      IsCocontinuousMultilinear k (C := fun i : {i // p i} => (toPr (D i.1)).carrier) Φ ∧
        ∃ e : ∀ j, legPiSeen p σ j ⋙ Φ ≅ c.app j, ∀ {j l : ∀ i, J i} (f : ∀ i, j i ⟶ l i)
          (x : ∀ i, ((F i).obj ⟨j i⟩).carrier),
          (e l).hom.app ((pushPi (j := j) (l := l) F f).obj x) ≫ (c.iso f).hom.app x =
            (Pi.comap (fun i => (D i).carrier) Subtype.val ⋙ Φ).map
              (fun i => (natIso (σ i) (f i)).hom.app (x i)) ≫ (e j).hom.app x := by
  classical
  let G (i : I) := Glued (F i)
  have hinv : ∀ {x y : ∀ i, Fibres (F i)} (a : x ⟶ y), (∀ i, p i → invertedArrows (F i) (a i)) →
      IsIso (c.descend.map a) := fun {x y} a ha =>
    IsIso.comp_isIso' ((c.iso fun i => (a i).base).app _).isIso_inv (hseen _ _ ha)
  let T := joinVars (C := fun i => Fibres (F i)) p ⋙ c.descend
  have hT : ∀ a {b b'} (g : b ⟶ b'), IsIso (T.map (𝟙 a ×ₘ g)) := fun a b b' g =>
    hinv _ fun i hi => joinVars_map_mem (C := fun i => Fibres (F i)) p hi (invertedArrows (F i))
      (x := (a, b)) (y := (a, b')) (𝟙 a ×ₘ g)
      (MorphismProperty.id_mem (invertedArrows (F i)) (a ⟨i, hi⟩))
  obtain ⟨b₀⟩ : Nonempty (∀ i : {i // ¬ p i}, Fibres (F i.1)) :=
    Classical.nonempty_pi.2 fun i => nonempty_fibres
  let H := CategoryTheory.Prod.sectL (∀ i : {i // p i}, Fibres (F i.1)) b₀ ⋙ T
  have hH : (invertedTuples (F := fun i : {i // p i} => F i.1)).IsInvertedBy H :=
    fun x y a ha => hinv _ fun i hi => joinVars_map_mem (C := fun i => Fibres (F i)) p hi (invertedArrows (F i)) _ (ha ⟨i, hi⟩)
  let L := Functor.pi fun i : {i // p i} => (invertedArrows (F i.1)).Q
  let Hg : (∀ i : {i // p i}, Glued (F i.1)) ⥤ E.carrier := Localization.lift H hH L
  let eg : L ⋙ Hg ≅ H := Localization.fac H hH L
  let LI := Functor.pi fun i => (invertedArrows (F i)).Q
  let eI : c.descend ≅ LI ⋙ Pi.comap G (Subtype.val (p := p)) ⋙ Hg :=
    Functor.isoWhiskerRight (eqToIso (splitVars_joinVars (C := fun i => Fibres (F i)) p).symm)
        c.descend ≪≫
      Functor.associator (splitVars (C := fun i => Fibres (F i)) p)
        (joinVars (C := fun i => Fibres (F i)) p) c.descend ≪≫
      Functor.isoWhiskerLeft (splitVars (C := fun i => Fibres (F i)) p) (fstIso T hT b₀) ≪≫
      Functor.isoWhiskerLeft (Pi.comap (fun i => Fibres (F i)) (Subtype.val (p := p))) eg.symm
  let : Localization.Lifting LI invertedTuples c.descend (Pi.comap G Subtype.val ⋙ Hg) := ⟨eI.symm⟩
  let : Localization.Lifting LI invertedTuples c.descend c.descendGlued := ⟨c.descendGluedIso⟩
  let e' : Pi.comap G Subtype.val ⋙ Hg ≅ c.descendGlued :=
    Localization.liftNatIso LI invertedTuples c.descend c.descend _ _ (Iso.refl _)
  have htest : IsTested (piTests fun i : {i // p i} => glueTests (F i.1)) Hg := by
    refine isTested_pi_iff.2 fun i x => ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨g₀⟩ : Nonempty (∀ i : {i // ¬ p i}, Glued (F i.1)) := Classical.nonempty_pi.2 fun i =>
      nonempty_fibres.map fun q => (invertedArrows (F i.1)).Q.obj q
    let z := (joinVars (C := G) p).obj (x, g₀)
    have hz : (fun l : {i // p i} => z l.1) = x :=
      Functor.congr_obj (joinVars_comap (C := G) p) (x, g₀)
    have hs : PrTensor.single z i.1 ⋙ Pi.comap G Subtype.val = PrTensor.single x i :=
      (single_comp_comap z Subtype.val_injective i).trans
        (congrArg (fun t => PrTensor.single t i) hz)
    refine isCocontinuousLinear_of_iso ?_
      (c.isCocontinuousLinear_descendGlued i.1 (fun j' z' => hlin i.1 i.2 j' z') z j)
    exact Functor.isoWhiskerLeft (glue (F i.1) j)
      (Functor.isoWhiskerLeft (PrTensor.single z i.1) e'.symm ≪≫
        Functor.isoWhiskerRight (eqToIso hs) Hg)
  obtain ⟨Φ, hΦ, ⟨e₀⟩⟩ :=
    (isUniversal_pi_glueDescend fun i : {i // p i} => hσ i.1).exists_factor htest
  exact ⟨Φ, isTested_multi_iff.1 hΦ,
    c.exists_compatible (Pi.comap (fun i => (D i).carrier) Subtype.val ⋙ Φ)
      (Functor.isoWhiskerLeft (Pi.comap G Subtype.val) e₀ ≪≫ e')⟩

include hσ in
/-- Compatible transformations of the restrictions of two functors of the variables with the
property come from exactly one transformation. -/
theorem existsUnique_natTrans_of_seen_restrictions
    {Φ Ψ : (∀ i : {i // p i}, (D i.1).carrier) ⥤ E.carrier} [DecidablePred p]
    (hΦ : IsCocontinuousMultilinear k (C := fun i : {i // p i} => (toPr (D i.1)).carrier) Φ)
    (hΨ : IsCocontinuousMultilinear k (C := fun i : {i // p i} => (toPr (D i.1)).carrier) Ψ)
    (θ : ∀ j, legPiSeen p σ j ⋙ Φ ⟶ legPiSeen p σ j ⋙ Ψ)
    (hθ : ∀ {j l : ∀ i, J i} (f : ∀ i, j i ⟶ l i) (x : ∀ i, ((F i).obj ⟨j i⟩).carrier),
      (θ l).app ((pushPi (j := j) (l := l) F f).obj x) ≫
          (Pi.comap (fun i => (D i).carrier) Subtype.val ⋙ Ψ).map
            (fun i => (natIso (σ i) (f i)).hom.app (x i)) =
        (Pi.comap (fun i => (D i).carrier) Subtype.val ⋙ Φ).map
            (fun i => (natIso (σ i) (f i)).hom.app (x i)) ≫ (θ j).app x) :
    ∃! η : Φ ⟶ Ψ, ∀ j x, η.app ((legPiSeen p σ j).obj x) = (θ j).app x := by
  let T := Functor.pi fun i : {i // p i} => glueDescend (σ i.1)
  let Φ' := Pi.comap (fun i => (D i).carrier) (Subtype.val (p := p)) ⋙ Φ
  let Ψ' := Pi.comap (fun i => (D i).carrier) (Subtype.val (p := p)) ⋙ Ψ
  obtain ⟨τ, hτ, hτu⟩ := existsUnique_natTrans_glued (Φ := Φ') (Ψ := Ψ') θ hθ
  obtain ⟨ν, hν, hνu⟩ := existsUnique_natTrans_comap (C := fun i => Glued (F i)) p
    (fun i => nonempty_fibres.map fun q => (invertedArrows (F i)).Q.obj q)
    (fun i => exists_span_glued) (G := T ⋙ Φ) (G' := T ⋙ Ψ) τ
  have hb := (isUniversal_pi_glueDescend fun i : {i // p i} => hσ i.1).bijective
    (isTested_multi_iff.2 hΦ) (isTested_multi_iff.2 hΨ)
  obtain ⟨η, hη⟩ := hb.2 ν
  refine ⟨η, fun j x => ?_, fun η' hη' => hb.1 ?_⟩
  · exact (congr_app hη _).trans
      ((hν ((Functor.pi fun i => glue (F i) (j i)).obj x)).trans (hτ j x))
  · refine (hνu (Functor.whiskerLeft T η') fun x => ?_).trans hη.symm
    exact congr_app (hτu
      (Functor.whiskerLeft (Pi.comap (fun i => Glued (F i)) Subtype.val) (Functor.whiskerLeft T η'))
      fun j y => hη' j y) x

end FactorizationHomology.Bridge

end
