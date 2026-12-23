/-
Prescribed values with cocones for the extension of a functor on disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Universal
import Canon.PrTensor.OperadCells
import Canon.Lemmas.FactorizationHomology.ZeroAlgebra

/-!
# Values of an extension

* `asPr`, `asPresentable`: the two forms of a presentable linear category.
* `DiskFunctor.tautCocone`: the cocone on the objects over an object with the property.
* `DiskFunctor.LinearStructure.Pick`: a value at an object with a cocone through which the
  considered cocones factor, with unique comparisons.
* `Pick.taut`, `Pick.ofUniversal`, `Pick.zero`: the value at an object with the property, the
  value of a universal cocone and the zero category.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor

variable {k : Type w} [CommRing k]

/-- A presentable linear category in the form of the objects of `Pr k`. -/
abbrev asPr (D : Canon.PresentableLinearCategory.{w, w, w + 1} k) : Pr.{w, w, w + 1} k where
  carrier := D.carrier
  isLocallyPresentable := D.isLocallyPresentable

/-- An object of `Pr k` as a presentable linear category. -/
abbrev asPresentable (D : Pr.{w, w, w + 1} k) :
    Canon.PresentableLinearCategory.{w, w, w + 1} k where
  carrier := D.carrier

/-- A functor is cocontinuous and linear. -/
abbrev IsCocontinuousLinear {D E : Pr.{w, w, w + 1} k} (Φ : D.carrier ⥤ E.carrier) : Prop :=
  Φ.Additive ∧ Φ.Linear k ∧ PreservesColimitsOfSize.{w, w} Φ

theorem isCocontinuousLinear_id (D : Pr.{w, w, w + 1} k) :
    IsCocontinuousLinear (𝟭 D.carrier) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem IsCocontinuousLinear.comp {D E E' : Pr.{w, w, w + 1} k} {Φ : D.carrier ⥤ E.carrier}
    {Ψ : E.carrier ⥤ E'.carrier} (h : IsCocontinuousLinear Φ) (h' : IsCocontinuousLinear Ψ) :
    IsCocontinuousLinear (Φ ⋙ Ψ) := by
  obtain ⟨_, _, _⟩ := h
  obtain ⟨_, _, _⟩ := h'
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A category has at most one object and at most one morphism between two objects. -/
structure IsZeroCat (E : Type (w + 1)) [Category.{w} E] : Prop where
  subsingleton : Subsingleton E
  subsingleton_hom : ∀ x y : E, Subsingleton (x ⟶ y)

theorem isZeroCat_zero : IsZeroCat (PrCat.zero.{w} k).carrier :=
  ⟨inferInstance, fun _ _ => inferInstance⟩

namespace IsZeroCat

variable {A : Type*} [Category A] {E : Type (w + 1)} [Category.{w} E] (hE : IsZeroCat E)

include hE

theorem functor_eq (Φ Ψ : A ⥤ E) : Φ = Ψ :=
  CategoryTheory.Functor.ext (fun _ => hE.subsingleton.elim _ _) fun _ _ _ =>
    (hE.subsingleton_hom _ _).elim _ _

theorem natTrans_eq {Φ Ψ : A ⥤ E} (a b : Φ ⟶ Ψ) : a = b :=
  NatTrans.ext (funext fun _ => (hE.subsingleton_hom _ _).elim _ _)

theorem preservesColimits (Φ : A ⥤ E) : PreservesColimitsOfSize.{w, w} Φ :=
  { preservesColimitsOfShape := fun {_ _} =>
    { preservesColimit := fun {_} =>
      { preserves := fun {c} _ => ⟨{
          desc := fun t => eqToHom (hE.subsingleton.elim (Φ.mapCocone c).pt t.pt)
          fac := fun _ _ => (hE.subsingleton_hom _ _).elim _ _
          uniq := fun _ _ _ => (hE.subsingleton_hom _ _).elim _ _ }⟩ } } }

theorem additive [Preadditive A] [Preadditive E] (Φ : A ⥤ E) : Φ.Additive :=
  ⟨fun {_ _ _ _} => (hE.subsingleton_hom _ _).elim _ _⟩

theorem linear [Preadditive A] [Preadditive E] [Linear k A] [Linear k E] (Φ : A ⥤ E)
    [Φ.Additive] : Φ.Linear k :=
  ⟨fun {_ _} _ _ => (hE.subsingleton_hom _ _).elim _ _⟩

end IsZeroCat

namespace DiskFunctor

universe v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop}

section Taut

variable (F : DiskFunctor.{v, u} hC P)

/-- The cocone of the functors of the morphisms to an object with the property. -/
def tautSliceCocone (D : {D : C // P D}) : F.SliceCocone D.1 (F.obj D) where
  leg X f := (F.map X D).obj ⟨f⟩
  cell a f' f w := F.mapComp a f' f w
  cell_comp a b c f'' f' f hc h' h h'' x := (F.mapComp_assoc a b f'' c f' f hc h' h'' h x).symm

/-- The action of the paths on the functors of the morphisms. -/
def tautPathAction (D : {D : C // P D}) : (F.tautSliceCocone D).PathAction where
  move X _ _ γ := (F.map X D).map (Path.Homotopic.Quotient.mk γ)
  move_congr _ _ _ _ _ h := congrArg _ (Path.Homotopic.Quotient.eq.2 h)
  move_refl X f := (F.map X D).map_id ⟨f⟩
  move_trans X {f g h} γ γ' :=
    (congrArg _ (Path.Homotopic.Quotient.mk_trans γ γ')).trans
      ((F.map X D).map_comp (X := ⟨f⟩) (Y := ⟨g⟩) (Z := ⟨h⟩) _ _)
  move_postcomp {X D' a a'} α f {h h'} w w' := by
    ext x
    rw [SliceCocone.act_app]
    refine ((cancel_mono ((F.mapComp a' f h' w').hom.app x)).1 ?_)
    refine (F.mapComp_left α f w w' x).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans (congrArg _ ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg _ (Iso.inv_hom_id_app _ _)).trans (Category.comp_id _))
  move_precomp {X D'} a {f f'} γ {h h'} w w' := by
    ext x
    change _ = (F.mapComp a f h w).hom.app x ≫
      ((F.map D' D).map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk γ)).app
        (((F.map X D').obj ⟨a⟩).obj x) ≫ (F.mapComp a f' h' w').inv.app x
    refine ((cancel_mono ((F.mapComp a f' h' w').hom.app x)).1 ?_)
    refine (F.mapComp_right a γ w w' x).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans (congrArg _ ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg _ (Iso.inv_hom_id_app _ _)).trans (Category.comp_id _))

/-- The cocone, with the action of paths, at an object with the property. -/
def tautCocone (D : {D : C // P D}) : F.PathCocone D.1 (F.obj D) :=
  ⟨F.tautSliceCocone D, F.tautPathAction D⟩

variable {F} {D : {D : C // P D}} {E : Type*} [Category E]

/-- A cocone at an object with the property is the taut cocone composed with its leg at the
identity. -/
def tautFiller (G : F.PathCocone D.1 E) :
    (F.tautCocone D).postcomp (G.cocone.leg D (𝟙 D.1)) ≅ G :=
  PathCocone.isoMk (fun X f => (G.cocone.cell f (𝟙 D.1) f (Category.comp_id f)).symm)
    (fun {X X'} a f' f w => by
      ext x
      have key := G.cocone.cell_comp a f' f (𝟙 D.1) f' f w (Category.comp_id f') w
        (Category.comp_id f) x
      refine (Iso.inv_comp_eq ((G.cocone.cell f (𝟙 D.1) f (Category.comp_id f)).app x)).2 ?_
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine (Iso.eq_comp_inv
        ((G.cocone.cell f' (𝟙 D.1) f' (Category.comp_id f')).app _)).2 ?_
      exact key.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
    (fun X {f g} γ => by
      ext x
      have key := NatTrans.congr_app (G.action.move_postcomp γ (𝟙 D.1)
        (Category.comp_id f) (Category.comp_id g)) x
      rw [SliceCocone.act_app,
        show pathPostcomp hC γ (𝟙 D.1) (Category.comp_id f) (Category.comp_id g) = γ from
          Path.ext (funext fun t => Category.comp_id _)] at key
      rw [NatTrans.comp_app, NatTrans.comp_app, key]
      exact (Iso.inv_hom_id_app_assoc _ _ _).symm)

/-- An isomorphism of composites with the taut cocone comes from a unique isomorphism of
functors. -/
theorem tautCocone_existsUnique {Φ Ψ : F.obj D ⥤ E}
    (e : (F.tautCocone D).postcomp Φ ≅ (F.tautCocone D).postcomp Ψ) :
    ∃! θ : Φ ≅ Ψ, ∀ X f x,
      θ.hom.app (((F.tautCocone D).cocone.leg X f).obj x) = (e.hom.hom.app X f).app x := by
  let i : (F.map D D).obj ⟨𝟙 D.1⟩ ≅ 𝟭 (F.obj D) := F.mapId D
  have hval : ∀ y, Φ.map (i.inv.app y) ≫ (e.hom.hom.app D (𝟙 D.1)).app y ≫ Ψ.map (i.hom.app y) =
      (((Functor.leftUnitor Φ).symm ≪≫ Functor.isoWhiskerRight i.symm Φ ≪≫
        PathCocone.appIso e D (𝟙 D.1) ≪≫ Functor.isoWhiskerRight i Ψ ≪≫
          Functor.leftUnitor Ψ).hom.app y) := fun y => by
    change _ = 𝟙 _ ≫ Φ.map (i.inv.app y) ≫ (e.hom.hom.app D (𝟙 D.1)).app y ≫
      Ψ.map (i.hom.app y) ≫ 𝟙 _
    exact ((Category.id_comp _).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (Category.comp_id _)))).symm
  refine ⟨_, fun X f x => (hval _).symm.trans ?_, fun θ hθ => ?_⟩
  · have hc := NatTrans.congr_app (e.hom.hom.comm f (𝟙 D.1) f (Category.comp_id f)) x
    have hm : (F.mapComp f (𝟙 D.1) f (Category.comp_id f)).hom.app x =
        i.inv.app (((F.map X D).obj ⟨f⟩).obj x) := by
      rw [← cancel_mono (i.hom.app (((F.map X D).obj ⟨f⟩).obj x)), Iso.inv_hom_id_app]
      exact F.mapComp_id f x
    change (e.hom.hom.app X f).app x ≫ Ψ.map ((F.mapComp f (𝟙 D.1) f _).hom.app x) ≫ 𝟙 _ =
      (Φ.map ((F.mapComp f (𝟙 D.1) f _).hom.app x) ≫ 𝟙 _) ≫
        (e.hom.hom.app D (𝟙 D.1)).app (((F.map X D).obj ⟨f⟩).obj x) at hc
    rw [hm] at hc
    refine ((congrArg (· ≫ _) (Category.comp_id _).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    refine (congrArg (· ≫ _) (Category.comp_id _)).trans ?_
    exact (Ψ.map_comp _ _).symm.trans
      ((congrArg Ψ.map (i.inv_hom_id_app _)).trans (Ψ.map_id _))
  · refine Iso.ext (NatTrans.ext (funext fun y => ?_))
    refine Eq.trans ?_ (hval y)
    rw [← hθ D (𝟙 D.1) y]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (θ.hom.naturality (i.inv.app y)).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact ((congrArg (_ ≫ ·) ((Ψ.map_comp _ _).symm.trans
      ((congrArg Ψ.map (i.inv_hom_id_app y)).trans (Ψ.map_id _)))).trans (Category.comp_id _)).symm

end Taut

namespace LinearStructure

variable {F : DiskFunctor.{w, w + 1} hC P} (L : F.LinearStructure k) (Large : C → Prop)

/-- A factorisation of a cocone through another by a cocontinuous linear functor. -/
structure Factor {M : C} {D : Pr.{w, w, w + 1} k} (col : F.PathCocone M D.carrier)
    {E : Pr.{w, w, w + 1} k} (G : F.PathCocone M E.carrier) where
  /-- The functor. -/
  fn : D.carrier ⥤ E.carrier
  good : IsCocontinuousLinear fn
  /-- The isomorphism with the cocone. -/
  filler : col.postcomp fn ≅ G

/-- A value at `M` with a cocone: every cocone with cocontinuous linear legs factors through it,
and the isomorphisms of functors are determined on the legs; at a large `M` only zero categories
are considered as targets, and the value is one. -/
structure Pick (M : C) where
  /-- The category. -/
  value : Pr.{w, w, w + 1} k
  /-- The cocone. -/
  col : F.PathCocone M value.carrier
  isLinearLeg : ∀ X f, L.IsLinearLeg (E := asPresentable value) (col.cocone.leg X f)
  /-- A factorisation of a cocone. -/
  out : ∀ (E : Pr.{w, w, w + 1} k) (G : F.PathCocone M E.carrier),
    (∀ X f, L.IsLinearLeg (E := asPresentable E) (G.cocone.leg X f)) →
      (Large M → IsZeroCat E.carrier) → Factor col G
  existsUnique : ∀ (E : Pr.{w, w, w + 1} k), (Large M → IsZeroCat E.carrier) →
    ∀ {Φ Ψ : value.carrier ⥤ E.carrier}, IsCocontinuousLinear Φ → IsCocontinuousLinear Ψ →
      ∀ e : col.postcomp Φ ≅ col.postcomp Ψ, ∃! θ : Φ ≅ Ψ, ∀ X f x,
        θ.hom.app ((col.cocone.leg X f).obj x) = (e.hom.hom.app X f).app x
  isZeroCat : Large M → IsZeroCat value.carrier

variable {L} {Large}

/-- The value at an object with the property. -/
def Pick.taut (D : {D : C // P D}) (hD : ¬ Large D.1) : L.Pick Large D.1 where
  value := asPr (L.value D)
  col := F.tautCocone D
  isLinearLeg _ f := ⟨L.map_additive f, L.map_linear f, L.map_preservesColimits f⟩
  out _ G hG _ := ⟨G.cocone.leg D (𝟙 D.1),
    ⟨(hG D _).additive, (hG D _).linear, (hG D _).preservesColimits⟩, tautFiller G⟩
  existsUnique _ _ _ _ _ _ e := tautCocone_existsUnique e
  isZeroCat h := absurd h hD

/-- The value of a universal cocone. -/
def Pick.ofUniversal {M : C} (hM : ¬ Large M) {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    (G : F.PathCocone M D.carrier) (hG : L.IsUniversal G) : L.Pick Large M where
  value := asPr D
  col := G
  isLinearLeg := hG.isLinearLeg
  out E G' hG' _ := ⟨(hG.exists_factor (asPresentable E) G' hG').choose.functor,
    ⟨(hG.exists_factor (asPresentable E) G' hG').choose.additive,
      (hG.exists_factor (asPresentable E) G' hG').choose.linear,
      (hG.exists_factor (asPresentable E) G' hG').choose.preservesColimits⟩,
    (hG.exists_factor (asPresentable E) G' hG').choose_spec.some⟩
  existsUnique E _ Φ Ψ hΦ hΨ e := hG.existsUnique (asPresentable E)
    { functor := Φ, additive := hΦ.1, linear := hΦ.2.1, preservesColimits := hΦ.2.2 }
    { functor := Ψ, additive := hΨ.1, linear := hΨ.2.1, preservesColimits := hΨ.2.2 } e
  isZeroCat h := absurd h hM

variable (F) in
/-- The cocone at the zero category. -/
def zeroCocone (M : C) : F.PathCocone M (PrCat.zero.{w} k).carrier where
  cocone :=
    { leg := fun _ _ => (Functor.const _).obj (Functor.empty _ : PrCat.ZeroCat.{w} k)
      cell := fun _ _ _ _ => eqToIso (isZeroCat_zero.functor_eq _ _)
      cell_comp := fun _ _ _ _ _ _ _ _ _ _ _ => (isZeroCat_zero.subsingleton_hom _ _).elim _ _ }
  action :=
    { move := fun _ _ _ _ => 𝟙 _
      move_congr := fun _ _ _ _ _ _ => rfl
      move_refl := fun _ _ => rfl
      move_trans := fun _ _ _ _ _ _ => isZeroCat_zero.natTrans_eq _ _
      move_postcomp := fun {_ _ _ _} _ _ {_ _} _ _ => isZeroCat_zero.natTrans_eq _ _
      move_precomp := fun {_ _} _ {_ _} _ {_ _} _ _ => isZeroCat_zero.natTrans_eq _ _ }

/-- The zero category as the value at a large object. -/
def Pick.zero {M : C} (hM : Large M) : L.Pick Large M where
  value := PrCat.zero k
  col := zeroCocone F M
  isLinearLeg X f := by
    let := L.preadditive X
    let := L.linear X
    have hA := isZeroCat_zero.additive ((zeroCocone (k := k) F M).cocone.leg X f)
    exact ⟨hA, isZeroCat_zero.linear _, isZeroCat_zero.preservesColimits _⟩
  out E G _ hE := by
    have hz := hE hM
    have hG : ∀ Φ : (PrCat.zero.{w} k).carrier ⥤ E.carrier,
        IsCocontinuousLinear Φ := fun Φ => by
      have := hz.additive Φ
      exact ⟨this, hz.linear Φ, hz.preservesColimits Φ⟩
    have hne : Nonempty E.carrier := by
      obtain ⟨κ, hκ, h⟩ := IsLocallyPresentable.exists_cardinal.{w} E.carrier
      exact ⟨colimit (Functor.empty.{w} E.carrier)⟩
    exact ⟨(Functor.const _).obj hne.some, hG _, PathCocone.isoMk
      (fun _ _ => eqToIso (hz.functor_eq _ _)) (fun _ _ _ _ => hz.natTrans_eq _ _)
      (fun _ _ _ _ => hz.natTrans_eq _ _)⟩
  existsUnique E hE Φ Ψ _ _ _ := ⟨eqToIso ((hE hM).functor_eq _ _),
    fun _ _ _ => ((hE hM).subsingleton_hom _ _).elim _ _,
    fun _ _ => Iso.ext ((hE hM).natTrans_eq _ _)⟩
  isZeroCat _ := isZeroCat_zero

end LinearStructure

end DiskFunctor

end FactorizationHomology.Bridge

end
