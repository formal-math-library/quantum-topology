import Canon.AlgebraicTopology.KTheory.Waldhausen.Fissile
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.WeakEquivalence
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Tests for fissile presheaves

An extension of a presheaf to all Waldhausen quasi-categories is unique up to weak equivalence, and
whether a presheaf is fissile depends only on its class up to weak equivalence.
-/

noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace AdditionalLemmas.Fissile

open SSet

/-! ### Weak equivalences and the category in which they are inverted -/

/-- The class of weak equivalences of simplicial sets. -/
def weqs : MorphismProperty SSet.{u} := fun _ _ f => IsWeakEquivalence f

/-- Homotopy classes of maps to a fixed simplicial set, as a functor. -/
def classesTo (W : SSet.{u}) : SSet.{u} ⥤ (Type u)ᵒᵖ where
  obj X := op (HigherCat.HomotopyClass X W)
  map f := Quiver.Hom.op (↾(HigherCat.HomotopyClass.precomp f W))
  map_id X := Quiver.Hom.unop_inj (by
    ext c
    obtain ⟨g, rfl⟩ := HigherCat.HomotopyClass.mk_surjective c
    exact congrArg HigherCat.HomotopyClass.mk (Category.id_comp g))
  map_comp f f' := Quiver.Hom.unop_inj (by
    ext c
    obtain ⟨g, rfl⟩ := HigherCat.HomotopyClass.mk_surjective c
    exact congrArg HigherCat.HomotopyClass.mk (Category.assoc f f' g))

theorem isIso_classesTo_map_iff (W : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsIso ((classesTo W).map f) ↔ Function.Bijective (HigherCat.HomotopyClass.precomp f W) := by
  rw [← isIso_unop_iff]
  exact isIso_iff_bijective _

/-- A map of simplicial sets that becomes invertible once weak equivalences are inverted is a weak
equivalence. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) (h : IsIso (weqs.Q.map f)) :
    IsWeakEquivalence f := by
  refine (SSet.Ulift.isWeakEquivalence_iff_higherCat f).2 fun W _ => ?_
  have hW : weqs.IsInvertedBy (classesTo W) := fun X Y g hg =>
    (isIso_classesTo_map_iff W g).2 ((SSet.Ulift.isWeakEquivalence_iff_higherCat g).1 hg W)
  rw [← isIso_classesTo_map_iff]
  have := Localization.Construction.fac (classesTo W) hW
  rw [← this]
  exact inferInstanceAs (IsIso ((Localization.Construction.lift (classesTo W) hW).map (weqs.Q.map f)))

/-- Let `A` and `B` be functors to simplicial sets that take the maps of a class `W` to weak
equivalences, and `τ` a natural map between them. Whether `τ` is a weak equivalence at an object
depends only on the object up to isomorphism once `W` is inverted. -/
theorem isWeakEquivalence_app_iff {C : Type*} [Category C] {W : MorphismProperty C}
    {A B : C ⥤ SSet.{u}} (τ : A ⟶ B) (hA : ∀ ⦃X Y⦄ (f : X ⟶ Y), W f → IsWeakEquivalence (A.map f))
    (hB : ∀ ⦃X Y⦄ (f : X ⟶ Y), W f → IsWeakEquivalence (B.map f)) {E E' : C}
    (e : W.Q.obj E ≅ W.Q.obj E') : IsWeakEquivalence (τ.app E) ↔ IsWeakEquivalence (τ.app E') := by
  have hA' : W.IsInvertedBy (A ⋙ weqs.Q) := fun _ _ f hf => weqs.Q_inverts _ (hA f hf)
  have hB' : W.IsInvertedBy (B ⋙ weqs.Q) := fun _ _ f hf => weqs.Q_inverts _ (hB f hf)
  let τ' := Localization.liftNatTrans W.Q W (A ⋙ weqs.Q) (B ⋙ weqs.Q)
    (Localization.lift _ hA' W.Q) (Localization.lift _ hB' W.Q) (Functor.whiskerRight τ weqs.Q)
  have key (X : C) : IsWeakEquivalence (τ.app X) ↔ IsIso (τ'.app (W.Q.obj X)) := by
    rw [Localization.liftNatTrans_app]
    constructor
    · intro h
      have : IsIso (weqs.Q.map (τ.app X)) := weqs.Q_inverts _ h
      have : IsIso ((Functor.whiskerRight τ weqs.Q).app X) := this
      infer_instance
    · intro h
      refine isWeakEquivalence_of_isIso _ ?_
      rw [isIso_comp_left_iff, isIso_comp_right_iff] at h
      exact h
  rw [key, key]
  exact NatTrans.isIso_app_iff_of_iso τ' e

/-- Weak equivalences are closed under products of two maps. -/
theorem isWeakEquivalence_tensorHom {X X' Y Y' : SSet.{u}} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) : IsWeakEquivalence (f ⊗ₘ g) := by
  rw [SSet.Ulift.isWeakEquivalence_iff_higherCat] at hf hg ⊢
  exact FurtherTheory.FusionLoops.HigherCat.isWeakEquivalence_tensorHom hf hg

/-- For maps `p : c ⟶ f` and `q : t ⟶ f` of Waldhausen quasi-categories, whether
`X(f) ⟶ X(c) × X(t)` is a weak equivalence depends only on the presheaf `X` up to weak
equivalence. -/
theorem isWeakEquivalence_lift_iff {D : Type*} [Category D] {ι : D ⥤ WaldhausenQCat.{u}}
    {X X' : HomotopicalPresheaf ι}
    (e : (presheafEquivalences ι).Q.obj X ≅ (presheafEquivalences ι).Q.obj X') {c f t : D}
    (p : c ⟶ f) (q : t ⟶ f) :
    IsWeakEquivalence (lift (X.obj.map p.op) (X.obj.map q.op)) ↔
      IsWeakEquivalence (lift (X'.obj.map p.op) (X'.obj.map q.op)) := by
  let A : HomotopicalPresheaf ι ⥤ SSet.{u} := ObjectProperty.ι _ ⋙ (evaluation _ _).obj (op f)
  let B : HomotopicalPresheaf ι ⥤ SSet.{u} :=
    { obj := fun X => X.obj.obj (op c) ⊗ X.obj.obj (op t)
      map := fun g => g.hom.app (op c) ⊗ₘ g.hom.app (op t) }
  let τ : A ⟶ B :=
    { app := fun X => lift (X.obj.map p.op) (X.obj.map q.op)
      naturality := fun X Y g => by
        change g.hom.app (op f) ≫ lift (Y.obj.map p.op) (Y.obj.map q.op) =
          lift (X.obj.map p.op) (X.obj.map q.op) ≫ (g.hom.app (op c) ⊗ₘ g.hom.app (op t))
        rw [comp_lift, lift_map, g.hom.naturality, g.hom.naturality] }
  exact isWeakEquivalence_app_iff (W := presheafEquivalences ι) τ (fun _ _ g hg => hg (op f))
    (fun _ _ g hg => isWeakEquivalence_tensorHom (hg (op c)) (hg (op t))) e

/-- A terminal object stays terminal when a class of maps is inverted. -/
def isTerminalQ {C : Type*} [Category C] (W : MorphismProperty C) {T : C} (hT : IsTerminal T) :
    IsTerminal (W.Q.obj T) := by
  let τ : 𝟭 W.Localization ⟶ (Functor.const _).obj (W.Q.obj T) :=
    Localization.Construction.natTransExtension
      { app := fun X => W.Q.map (hT.from X)
        naturality := fun X Y f => by
          dsimp
          rw [← Functor.map_comp, hT.hom_ext (f ≫ hT.from Y) (hT.from X), Category.comp_id] }
  refine IsTerminal.ofUniqueHom (fun X => τ.app X) fun X g => ?_
  have h := τ.naturality g
  have hτ : τ.app (W.Q.obj T) = 𝟙 _ := by
    refine (Localization.Construction.NatTransExtension.app_eq _ T).trans ?_
    dsimp
    rw [hT.hom_ext (hT.from T) (𝟙 T), CategoryTheory.Functor.map_id]
  rw [hτ] at h
  simpa using h

/-- The presheaf with the value a point. -/
def point {D : Type*} [Category D] (ι : D ⥤ WaldhausenQCat.{u}) : HomotopicalPresheaf ι :=
  ⟨(Functor.const _).obj (𝟙_ SSet.{u}), fun _ _ _ _ =>
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (HigherCat.isWeakEquivalence_id _)⟩

/-- Every presheaf has one map to the point. -/
def isTerminalPoint {D : Type*} [Category D] (ι : D ⥤ WaldhausenQCat.{u}) :
    IsTerminal (point ι) :=
  IsTerminal.ofUniqueHom (fun X => ObjectProperty.homMk { app := fun d => toUnit _ })
    fun X f => by
      ext : 3
      exact toUnit_unique _ _

end AdditionalLemmas.Fissile

namespace SSet

open AdditionalLemmas.Fissile

variable {K : ObjectProperty WaldhausenQCat.{u}} {X X' : HomotopicalPresheaf K.ι}

/-- An extension of a presheaf is one of every weakly equivalent presheaf. -/
def PresheafExtension.ofIso (E : PresheafExtension K X)
    (e : (presheafEquivalences K.ι).Q.obj X ≅ (presheafEquivalences K.ι).Q.obj X') :
    PresheafExtension K X' where
  ext := E.ext
  restrict := E.restrict ≪≫ e
  bijective Y := by
    have h : Function.Bijective fun g : (presheafRestriction K).obj
        ((presheafEquivalences (𝟭 WaldhausenQCat.{u})).Q.obj Y) ⟶
          (presheafEquivalences K.ι).Q.obj X => g ≫ e.hom :=
      ⟨fun _ _ h => (cancel_mono e.hom).1 h, fun g => ⟨g ≫ e.inv, by simp⟩⟩
    simpa [Function.comp_def] using h.comp (E.bijective Y)

/-- Two extensions of a presheaf are isomorphic once weak equivalences are inverted. -/
theorem PresheafExtension.nonempty_iso (E E' : PresheafExtension K X) :
    Nonempty ((presheafEquivalences (𝟭 WaldhausenQCat.{u})).Q.obj E.ext ≅
      (presheafEquivalences (𝟭 WaldhausenQCat.{u})).Q.obj E'.ext) := by
  obtain ⟨f, hf⟩ := (E'.bijective E.ext).2 E.restrict.hom
  obtain ⟨g, hg⟩ := (E.bijective E'.ext).2 E'.restrict.hom
  dsimp only at hf hg
  refine ⟨⟨f, g, (E.bijective E.ext).1 ?_, (E'.bijective E'.ext).1 ?_⟩⟩
  · simp [hf, hg]
  · simp [hf, hg]

/-- Whether an extension of `X` is fissile does not depend on the extension. -/
theorem PresheafExtension.isFissile_iff (E E' : PresheafExtension K X) :
    IsFissile E.ext.obj ↔ IsFissile E'.ext.obj := by
  obtain ⟨e⟩ := E.nonempty_iso E'
  exact and_congr (iff_of_true E.ext.property E'.ext.property) (forall₃_congr fun C m M =>
    isWeakEquivalence_lift_iff e M.constant M.inclusion)

/-- Weakly equivalent presheaves are fissile together. -/
theorem fissileDerived_iff_of_isWeakEquivalence {X X' : (virtualWaldhausen K).FullSubcategory}
    (f : X ⟶ X') (hf : ∀ c, IsWeakEquivalence (f.hom.app c)) :
    fissileDerived K X ↔ fissileDerived K X' := by
  let e : (presheafEquivalences K.ι).Q.obj ⟨X.obj, X.property.2.2.2⟩ ≅
      (presheafEquivalences K.ι).Q.obj ⟨X'.obj, X'.property.2.2.2⟩ :=
    Localization.Construction.wIso (W := presheafEquivalences K.ι) (ObjectProperty.homMk f.hom) hf
  exact ⟨fun ⟨E, hE⟩ => ⟨E.ofIso e, hE⟩, fun ⟨E, hE⟩ => ⟨E.ofIso e.symm, hE⟩⟩

/-- A virtual Waldhausen quasi-category with contractible values is fissile. -/
theorem fissileDerived_of_contractible {X : (virtualWaldhausen K).FullSubcategory}
    (hX : ∀ c, IsWeakEquivalence (toUnit (X.obj.obj c))) : fissileDerived K X := by
  let e : (presheafEquivalences K.ι).Q.obj ⟨X.obj, X.property.2.2.2⟩ ≅
      (presheafEquivalences K.ι).Q.obj (point K.ι) :=
    Localization.Construction.wIso (W := presheafEquivalences K.ι)
      ((isTerminalPoint K.ι).from _) hX
  have h₁ := isTerminalQ (presheafEquivalences (𝟭 WaldhausenQCat.{u})) (isTerminalPoint _)
  have h₂ := isTerminalQ (presheafEquivalences K.ι) (isTerminalPoint _)
  refine ⟨PresheafExtension.ofIso (X := point K.ι)
    { ext := point _
      restrict := Iso.refl _
      bijective := fun Y => ⟨fun _ _ _ => h₁.hom_ext _ _, fun g => ⟨h₁.from _, h₂.hom_ext _ _⟩⟩ }
    e.symm, (point (𝟭 WaldhausenQCat.{u})).property, fun C m M => ?_⟩
  have : IsIso (lift (𝟙 (𝟙_ SSet.{u})) (𝟙 (𝟙_ SSet.{u}))) :=
    ⟨toUnit _, toUnit_unique _ _, by ext : 1 <;> exact toUnit_unique _ _⟩
  exact (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (HigherCat.isWeakEquivalence_of_isIso
    (lift (𝟙 (𝟙_ SSet.{u})) (𝟙 (𝟙_ SSet.{u}))))

/-- On Waldhausen quasi-categories of the class `K`, a fissile `X` takes the filtered objects of `C`
to the product of its values at `C` and at the totally filtered objects. -/
theorem isWeakEquivalence_of_fissileDerived {X : (virtualWaldhausen K).FullSubcategory}
    (hX : fissileDerived K X) {C : WaldhausenQCat.{u}} {m : ℕ} (M : FilteredModel C m) (hC : K C)
    (hF : K M.filtered) (hT : K M.totally) :
    IsWeakEquivalence (lift
      (X.obj.map (ObjectProperty.homMk M.constant : (⟨C, hC⟩ : K.FullSubcategory) ⟶
        ⟨M.filtered, hF⟩).op)
      (X.obj.map (ObjectProperty.homMk M.inclusion : (⟨M.totally, hT⟩ : K.FullSubcategory) ⟶
        ⟨M.filtered, hF⟩).op)) := by
  obtain ⟨E, hE⟩ := hX
  exact (isWeakEquivalence_lift_iff E.restrict _ _).1 (hE.2 C m M)

end SSet

end
