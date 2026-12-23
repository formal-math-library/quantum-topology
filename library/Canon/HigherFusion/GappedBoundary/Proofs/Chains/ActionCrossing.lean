/-
The half-braidings of an action in terms of the interchange of lifted loops.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.MarkedMap
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreCrossing
import Canon.Lemmas.HigherFusion.GappedBoundary.LiftedInterchange
import Mathlib.CategoryTheory.Bicategory.EqToHom

/-!
# Interchange and half-braidings

Let an action `N` on the endomorphisms of `H x` be, monoidally, the third of three pseudofunctors
on the endomorphisms of `x`, read through the other two.  Then the half-braiding of the action at
the image of a lifted loop is the interchange of the loop, read downstairs.  The interchange with
a loop at a second object gives, between the two images, one that is compatible with it.

* `HigherFusion.eqEnd`: endomorphisms of equal objects.
* `HigherFusion.HasInterchange`: interchanges giving the half-braiding.
* `HigherFusion.exists_crossingData`: the half-braiding and the interchange.
-/

universe w v u w₀ w₁ w₂ w₃ v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

section EqEnd

variable {L : Type u} [Bicategory.{w, v} L] {m m' : L}

/-- Endomorphisms of equal objects. -/
def eqEnd (e : m = m') : (EndMonoidal m)ᴹᵒᵖ ⥤ (EndMonoidal m')ᴹᵒᵖ :=
  match m', e with
  | _, rfl => 𝟭 _

/-- Endomorphisms of equal objects compose alike. -/
instance eqEndMonoidal (e : m = m') : (eqEnd e).Monoidal := by
  subst e
  exact inferInstanceAs (𝟭 _ : (EndMonoidal m)ᴹᵒᵖ ⥤ _).Monoidal

/-- Endomorphisms of equal objects form equivalent categories. -/
instance isEquivalence_eqEnd (e : m = m') : (eqEnd e).IsEquivalence := by
  subst e
  exact inferInstanceAs (𝟭 _ : (EndMonoidal m)ᴹᵒᵖ ⥤ _).IsEquivalence

/-- The transport is conjugation by the equality. -/
theorem nonempty_eqEnd_obj (e : m = m') (g : m ⟶ m) :
    Nonempty (((eqEnd e).obj (MonoidalOpposite.mop (g : EndMonoidal m))).unmop ≅
      CategoryStruct.comp (eqToHom e.symm) (CategoryStruct.comp g (eqToHom e))) := by
  subst e
  exact ⟨((Bicategory.leftUnitor _) ≪≫ Bicategory.rightUnitor g).symm⟩

end EqEnd

section Crossing

variable {K : Type u₀} [Bicategory.{w₀, v₀} K] {K₁ : Type u₁} [Bicategory.{w₁, v₁} K₁]
  {K₂ : Type u₂} [Bicategory.{w₂, v₂} K₂] {F : Pseudofunctor K K₁} {G : Pseudofunctor K K₂}
  {x : K} {b : ∀ y, G.obj y ⟶ G.obj x} {ℓ : G.obj x ⟶ G.obj x}

/-- A crossing as a commutation in the endomorphisms. -/
abbrev endCross (hb : Lift.IsJointlyFullyFaithful F G b) (l : Lift.Loop F G b ℓ x)
    (h : Lift.Trivialised G b x x) :
    (MonoidalOpposite.mop (l.hom : EndMonoidal x)) ⊗ MonoidalOpposite.mop (h.hom : EndMonoidal x) ≅
      MonoidalOpposite.mop (h.hom : EndMonoidal x) ⊗ MonoidalOpposite.mop (l.hom : EndMonoidal x) :=
  (Lift.crossing hb l l h).symm.mop

/-- The first image of a crossing is trivial in the loop. -/
theorem imageCross_endCross_first (hb : Lift.IsJointlyFullyFaithful F G b)
    (l : Lift.Loop F G b ℓ x) (h : Lift.Trivialised G b x x) :
    let u : (mopEndFunctor F x).obj (MonoidalOpposite.mop (l.hom : EndMonoidal x)) ≅ 𝟙_ _ :=
      l.first.mop
    (imageCross (mopEndFunctor F x) (endCross hb l h)).hom =
      u.hom ▷ _ ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫ _ ◁ u.inv := by
  refine MonoidalOpposite.hom_ext ?_
  change (F.mapComp h.hom l.hom).inv ≫ F.map₂ (Lift.liftHom hb _ _) ≫
      (F.mapComp l.hom h.hom).hom = Bicategory.whiskerLeft (F.map h.hom) l.first.hom ≫
        (Bicategory.rightUnitor _).hom ≫ (Bicategory.leftUnitor _).inv ≫
          Bicategory.whiskerRight l.first.inv (F.map h.hom)
  simp [Lift.map₂_liftHom_first, Lift.crossFirst]

/-- A crossing trivial in the crossed morphism, over an endomorphism equal to the identity. -/
theorem crossing_conj_trivial {L : Type u} [Bicategory.{w, v} L] {a : L} {p q ℓ e : a ⟶ a}
    (he : e = 𝟙 a) (t : p ≫ e ≅ e) (s : q ≫ e ≅ e ≫ ℓ) :
    (Bicategory.rightUnitor (p ≫ q)).inv ≫ Bicategory.whiskerLeft (p ≫ q) (eqToIso he).inv ≫
        ((Bicategory.associator p q e).hom ≫ Bicategory.whiskerLeft p s.hom ≫
          (Bicategory.associator p e ℓ).inv ≫ Bicategory.whiskerRight t.hom ℓ ≫ s.inv ≫
            Bicategory.whiskerLeft q t.inv ≫ (Bicategory.associator q p e).inv) ≫
          Bicategory.whiskerLeft (q ≫ p) (eqToIso he).hom ≫
            (Bicategory.rightUnitor (q ≫ p)).hom =
      Bicategory.whiskerRight ((Bicategory.rightUnitor p).symm ≪≫
          Bicategory.whiskerLeftIso p (eqToIso he).symm ≪≫ t ≪≫ eqToIso he).hom q ≫
        (Bicategory.leftUnitor q).hom ≫ (Bicategory.rightUnitor q).inv ≫
          Bicategory.whiskerLeft q ((Bicategory.rightUnitor p).symm ≪≫
            Bicategory.whiskerLeftIso p (eqToIso he).symm ≪≫ t ≪≫ eqToIso he).inv := by
  subst he
  obtain ⟨t', rfl⟩ : ∃ t' : p ≅ 𝟙 a, t = Bicategory.rightUnitor p ≪≫ t' :=
    ⟨(Bicategory.rightUnitor p).symm ≪≫ t, by ext; simp⟩
  obtain ⟨s', rfl⟩ : ∃ s' : q ≅ ℓ,
      s = Bicategory.rightUnitor q ≪≫ s' ≪≫ (Bicategory.leftUnitor ℓ).symm :=
    ⟨(Bicategory.rightUnitor q).symm ≪≫ s ≪≫ Bicategory.leftUnitor ℓ, by ext; simp⟩
  simp only [eqToIso_refl, Iso.refl_inv, Bicategory.whiskerLeft_id, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_rightUnitor, Category.assoc,
    Bicategory.comp_whiskerRight, Iso.trans_inv, Iso.symm_inv,
    Bicategory.whiskerLeft_rightUnitor_inv, Iso.hom_inv_id, Category.comp_id,
    Bicategory.triangle_assoc_comp_right_assoc, Bicategory.whiskerLeft_inv_hom_assoc,
    Iso.hom_inv_id_assoc, Iso.refl_hom, Category.id_comp, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv]
  rw [Bicategory.whisker_exchange_assoc]
  simp

/-- The second image of a crossing is trivial in the crossed morphism. -/
theorem imageCross_endCross_second (hb : Lift.IsJointlyFullyFaithful F G b) (hx : b x = 𝟙 _)
    (l : Lift.Loop F G b ℓ x) (h : Lift.Trivialised G b x x) :
    ∃ v : (mopEndFunctor G x).obj (MonoidalOpposite.mop (h.hom : EndMonoidal x)) ≅ 𝟙_ _,
      (imageCross (mopEndFunctor G x) (endCross hb l h)).hom =
        _ ◁ v.hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ v.inv ▷ _ := by
  let v := (Bicategory.rightUnitor (G.map h.hom)).symm ≪≫
    Bicategory.whiskerLeftIso _ (eqToIso hx).symm ≪≫ h.triv ≪≫ eqToIso hx
  refine ⟨v.mop, MonoidalOpposite.hom_ext ?_⟩
  change (G.mapComp h.hom l.hom).inv ≫ G.map₂ (Lift.liftHom hb _ _) ≫
      (G.mapComp l.hom h.hom).hom = Bicategory.whiskerRight v.hom (G.map l.hom) ≫
        (Bicategory.leftUnitor _).hom ≫ (Bicategory.rightUnitor _).inv ≫
          Bicategory.whiskerLeft (G.map l.hom) v.inv
  rw [← crossing_conj_trivial hx h.triv l.second]
  have e : ∀ {f g : G.obj x ⟶ G.obj x} (η : f ⟶ g), η =
      (Bicategory.rightUnitor f).inv ≫ Bicategory.whiskerLeft f (eqToIso hx).inv ≫
        Bicategory.whiskerRight η (b x) ≫ Bicategory.whiskerLeft g (eqToIso hx).hom ≫
          (Bicategory.rightUnitor g).hom := fun {f g} η => by
    rw [← Bicategory.whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id]
    simp
  rw [e ((G.mapComp h.hom l.hom).inv ≫ _ ≫ _), Bicategory.comp_whiskerRight,
    Bicategory.comp_whiskerRight, Lift.map₂_liftHom_second]
  generalize eqToIso hx = β
  simp [Lift.loopThen, Lift.thenLoop]

end Crossing

/-- A commutation moved along an isomorphism of the crossed object. -/
theorem cross_transport {D : Type u} [Category.{v} D] [MonoidalCategory D] {L a p q : D}
    {j : L ⟶ a} (ε : p ≅ q) {βp : a ⊗ p ⟶ p ⊗ a} {βq : a ⊗ q ⟶ q ⊗ a} {cp : L ⊗ p ⟶ p ⊗ L}
    (hp : j ▷ p ≫ βp = cp ≫ p ◁ j) (hn : a ◁ ε.hom ≫ βq = βp ≫ ε.hom ▷ a) :
    j ▷ q ≫ βq = (L ◁ ε.inv ≫ cp ≫ ε.hom ▷ L) ≫ q ◁ j := by
  rw [← cancel_epi (L ◁ ε.hom), whisker_exchange_assoc, hn, reassoc_of% hp, whisker_exchange]
  simp

section Data

variable {K : Type u₀} [Bicategory.{w₀, v₀} K] {K₁ : Type u₁} [Bicategory.{w₁, v₁} K₁]
  {K₂ : Type u₂} [Bicategory.{w₂, v₂} K₂] {K₃ : Type u₃} [Bicategory.{w₃, v₃} K₃]
  {F : Pseudofunctor K K₁} {G : Pseudofunctor K K₂} (H : Pseudofunctor K K₃)
  {x y : K} {r : K₂} {b : ∀ t, G.obj t ⟶ r} {ℓ : r ⟶ r}

/-- The images of the loop, as an endomorphism of a named object. -/
def loopImage {t : K} {a : K₃} (e : H.obj t = a) (l : t ⟶ t) : a ⟶ a :=
  ((eqEnd e).obj (MonoidalOpposite.mop (H.map l : EndMonoidal (H.obj t)))).unmop

/-- Interchanges with an endomorphism `L` of `a` and one `L'` of `a'` through which the object `z`
acting by `N` is `L`, its half-braiding being the interchange at `a`. -/
def HasInterchange {a a' : K₃} {B : Type u} [Category.{v} B] [MonoidalCategory B]
    (N : (EndMonoidal a)ᴹᵒᵖ × B ⥤ (EndMonoidal a)ᴹᵒᵖ) [N.Monoidal]
    (i : ∀ φ : (EndMonoidal a)ᴹᵒᵖ, N.obj (φ, 𝟙_ B) ≅ φ) (L : a ⟶ a) (L' : a' ⟶ a') (z : B) :
    Prop :=
  ∃ (j : MonoidalOpposite.mop (L : EndMonoidal a) ≅ actionObj N z)
    (ι : ∀ g : a ⟶ a', CategoryStruct.comp L g ≅ CategoryStruct.comp g L')
    (c : ∀ g : a ⟶ a, CategoryStruct.comp L g ≅ CategoryStruct.comp g L),
    (∀ {g g' : a ⟶ a'} (φ : g ⟶ g'),
      Bicategory.whiskerLeft L φ ≫ (ι g').hom = (ι g).hom ≫ Bicategory.whiskerRight φ L') ∧
    (∀ (g : a ⟶ a) (g' : a ⟶ a'), (ι (CategoryStruct.comp g g')).hom =
      (Bicategory.associator _ _ _).inv ≫ Bicategory.whiskerRight (c g).hom g' ≫
        (Bicategory.associator _ _ _).hom ≫ Bicategory.whiskerLeft g (ι g').hom ≫
          (Bicategory.associator _ _ _).inv) ∧
    ∀ g : a ⟶ a, j.hom ▷ MonoidalOpposite.mop (g : EndMonoidal a) ≫
        (actionBraiding N i z (MonoidalOpposite.mop (g : EndMonoidal a))).hom =
      (c g).inv.mop ≫ MonoidalOpposite.mop (g : EndMonoidal a) ◁ j.hom

/-- **The half-braiding of the action at a loop is its interchange.** -/
theorem exists_crossingData (hb : Lift.IsJointlyFullyFaithful F G b) (e : G.obj x = r)
    (hbx : b x = eqToHom e) (hxx : Lift.IsSurjectiveOnTrivialised G b H x x)
    (hxy : Lift.IsSurjectiveOnTrivialised G b H x y) {a a' : K₃} (ea : H.obj x = a)
    (eb : H.obj y = a') {B : Type u} [Category.{v} B] [MonoidalCategory B]
    {N : (EndMonoidal a)ᴹᵒᵖ × B ⥤ (EndMonoidal a)ᴹᵒᵖ} [N.Monoidal]
    {P : (EndMonoidal (F.obj x))ᴹᵒᵖ ⥤ (EndMonoidal a)ᴹᵒᵖ} [P.Monoidal]
    {Q : (EndMonoidal (G.obj x))ᴹᵒᵖ ⥤ B} [Q.Monoidal]
    (θ : (mopEndFunctor F x ⋙ P).prod' (mopEndFunctor G x ⋙ Q) ⋙ N ≅
      mopEndFunctor H x ⋙ eqEnd ea) [NatTrans.IsMonoidal θ.hom]
    (i : ∀ φ : (EndMonoidal a)ᴹᵒᵖ, N.obj (φ, 𝟙_ B) ≅ φ)
    (hi : ∀ {φ ψ : (EndMonoidal a)ᴹᵒᵖ} (f : φ ⟶ ψ),
      actionMapLeft N f ≫ (i ψ).hom = (i φ).hom ≫ f)
    (l : Lift.Loop F G b ℓ x) (m : Lift.Loop F G b ℓ y) {z : B}
    (u : Q.obj ((mopEndFunctor G x).obj (MonoidalOpposite.mop (l.hom : EndMonoidal x))) ≅ z) :
    HasInterchange N i (loopImage H ea l.hom) (loopImage H eb m.hom) z := by
  subst e ea eb
  let lM := MonoidalOpposite.mop (l.hom : EndMonoidal x)
  let u₁ : (mopEndFunctor F x ⋙ P).obj lM ≅ 𝟙_ _ :=
    P.mapIso l.first.mop ≪≫ (Functor.Monoidal.εIso P).symm
  let u₂ : (mopEndFunctor G x ⋙ Q).obj lM ≅ z := u
  let j := crossComparison θ u₁ u₂
  refine ⟨j, fun g => Lift.interchange H hb l m hxy g, fun g => Lift.interchange H hb l l hxx g,
    fun φ => Lift.interchange_naturality H hb l m hxy φ,
    fun g g' => Lift.interchange_comp H hb l l hxx m hxy hxy g g', fun g => ?_⟩
  obtain ⟨h, ⟨e⟩⟩ := hxx.exists_hom g
  let hM := MonoidalOpposite.mop (h.hom : EndMonoidal x)
  let S := mopEndFunctor H x ⋙ eqEnd (rfl : H.obj x = H.obj x)
  obtain ⟨v, hv⟩ := imageCross_endCross_second hb (by simpa using hbx) l h
  have key := crossComparison_actionBraiding θ hi u₁ u₂
    (Q.mapIso v ≪≫ (Functor.Monoidal.εIso Q).symm) (endCross hb l h)
    (imageCross_comp_first (mopEndFunctor F x) P _ (imageCross_endCross_first hb l h))
    (imageCross_comp_second (mopEndFunctor G x) Q v hv)
  have hS : (imageCross S (endCross hb l h)).hom =
      (Lift.imageCrossing H hb l l h).inv.mop := by
    apply MonoidalOpposite.hom_ext
    change (𝟙 _ ≫ (H.mapComp h.hom l.hom).inv) ≫ H.map₂ (Lift.crossing hb l l h).inv ≫
      ((H.mapComp l.hom h.hom).hom ≫ 𝟙 _) = _
    simp [Lift.imageCrossing]
    rfl
  have hn := actionBraiding_natural hi z (φ := MonoidalOpposite.mop (H.map h.hom : EndMonoidal _))
    (ψ := MonoidalOpposite.mop (g : EndMonoidal _)) e.hom.mop
  change j.hom ▷ S.obj hM ≫ (actionBraiding N i z (S.obj hM)).hom =
    (imageCross S (endCross hb l h)).hom ≫ S.obj hM ◁ j.hom at key
  change j.hom ▷ MonoidalOpposite.mop (g : EndMonoidal (H.obj x)) ≫ _ =
    (Lift.interchange H hb l l hxx g).inv.mop ≫ _
  rw [Lift.interchange_eq H hb l l hxx h e]
  rw [hS] at key
  refine (cross_transport (e.mop : S.obj hM ≅ MonoidalOpposite.mop (g : EndMonoidal (H.obj x)))
    key hn).trans ?_
  refine congrArg (· ≫ _) (MonoidalOpposite.hom_ext ?_)
  simp
  rfl

end Data

end HigherFusion
