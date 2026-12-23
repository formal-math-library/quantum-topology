import Canon.AlgebraicGeometry.IndCoh.Correspondence.Proper
import Canon.AlgebraicGeometry.IndCoh.Pushforward.Sanity
import Canon.Lemmas.RefinedNotions.Bicategory.Equalities

/-!
# Tests for ind-coherent sheaves as a functor out of correspondences

The ind-coherent sheaves on the origin and on the line have a functor out of the correspondences
with legs in `K`, for every `K` whose fibre products are the derived ones.  These are the classes
that do not allow the inclusion of the origin on both sides.
-/

namespace RefinedNotions.IndCohTheory

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry SSet
open ComplementaryLemmas ComplementaryLemmas.IndCohTheory

universe w u v₁ u₁ u₂

noncomputable section

/-! ### Equalities of functors -/

/-- The compositor of a functor out of correspondences, made of equalities. -/
theorem isEquality_compositor {D : Type*} [Bicategory D] [Bicategory.Strict D]
    {X X' Y Y' Z Z' A A' A'' : D} {iX : X ⟶ X'} {oY : Y' ⟶ Y} {iY : Y ⟶ Y'} {oZ : Z' ⟶ Z}
    {m : X' ⟶ Y'} {n : Y' ⟶ Z'} {k : X' ⟶ Z'} {gs : X ⟶ A} {fs : A ⟶ Y} {gt : Y ⟶ A'} {ft : A' ⟶ Z}
    {g' : A ⟶ A''} {f' : A'' ⟶ A'} {r : X ⟶ Z} {c : k ≅ m ≫ n} {η : 𝟙 Y' ≅ oY ≫ iY}
    {μs : iX ≫ m ≫ oY ≅ gs ≫ fs} {μt : iY ≫ n ≫ oZ ≅ gt ≫ ft} {β : fs ≫ gt ≅ g' ≫ f'}
    (hc : IsEquality c) (hη : IsEquality η) (hs : IsEquality μs) (ht : IsEquality μt)
    (hβ : IsEquality β) (e : gs ≫ (g' ≫ f') ≫ ft = r) : IsEquality
      (whiskerLeftIso iX (whiskerRightIso c oZ) ≪≫ whiskerLeftIso iX (α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso η _) ≪≫
        whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _) _ ≪≫
        whiskerRightIso μs _ ≪≫ whiskerLeftIso (gs ≫ fs) μt ≪≫ α_ gs fs (gt ≫ ft) ≪≫
        whiskerLeftIso gs (α_ fs gt ft).symm ≪≫ whiskerLeftIso gs (whiskerRightIso β ft) ≪≫
        eqToIso e) :=
  .trans (.whiskerLeft _ (hc.whiskerRight _)) <| .trans (.whiskerLeft _ (.associator _ _ _)) <|
    .trans (.symm (.associator _ _ _)) <|
    .trans (.whiskerLeft _ (.trans (.symm (.leftUnitor _)) (hη.whiskerRight _))) <|
    .trans (.whiskerLeft _ (.associator _ _ _)) <| .trans (.symm (.associator _ _ _)) <|
    .trans (.whiskerRight (.associator _ _ _) _) <| .trans (hs.whiskerRight _) <|
    .trans (.whiskerLeft _ ht) <| .trans (.associator _ _ _) <|
    .trans (.whiskerLeft _ (.symm (.associator _ _ _))) <|
    .trans (.whiskerLeft _ (hβ.whiskerRight _)) (.eqToIso _)

/-- The counit of a functor out of correspondences, made of equalities. -/
theorem counit_eq_eqToHom {D : Type*} [Bicategory D] [Bicategory.Strict D] {Y Y' : D} {iY : Y ⟶ Y'}
    {oY : Y' ⟶ Y} {m i : Y' ⟶ Y'} {r : Y ⟶ Y} {μ : iY ≫ m ≫ oY ≅ r} {κ : m ⟶ i} {ι : i ≅ 𝟙 Y'}
    {ε : iY ≫ oY ≅ 𝟙 Y} (hμ : IsEquality μ) (hmi : m = i) (hκ : κ = eqToHom hmi)
    (hι : IsEquality ι) (hε : IsEquality ε) (h : r = 𝟙 Y) :
    μ.inv ≫ iY ◁ ((κ ≫ ι.hom) ▷ oY) ≫ iY ◁ (λ_ _).hom ≫ ε.hom = eqToHom h := by
  subst hκ
  exact congrArg Iso.hom (IsEquality.ext (.trans hμ.symm <| .trans (.whiskerLeft iY
    (.whiskerRight (.trans (.eqToIso hmi) hι) oY)) <| .trans (.whiskerLeft iY (.leftUnitor oY)) hε)
    (.eqToIso h))

/-- The counit of an adjunction between identities. -/
theorem counit_adjunctionOfEqId {D : Type*} [Bicategory D] [Bicategory.Strict D] {a : D}
    {l r : a ⟶ a} (hl : l = 𝟙 a) (hr : r = 𝟙 a) (h : r ≫ l = 𝟙 a) :
    (adjunctionOfEqId hl hr).counit = eqToHom h := by
  subst hl hr
  exact congrArg Iso.hom (Strict.rightUnitor_eqToIso (𝟙 a))

section Functors

variable {S : Type u₁} [Category.{v₁} S] (P : IndCohTheory.{w, u} S)

/-- `(g ∘ f)^! = f^! ∘ g^!`. -/
theorem shriek_comp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.shriek (f ≫ g) = P.shriek g ≫ P.shriek f :=
  congrArg ObjectProperty.homMk (P.indCoh.map_comp g.op f.op)

/-- `(g ∘ f)_* = g_* ∘ f_*`. -/
theorem push_comp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : P.push (f ≫ g) = P.push f ≫ P.push g :=
  ObjectProperty.hom_ext _ (show P.pushMap (f ≫ g) = P.pushMap f ≫ P.pushMap g by
    simp only [IndCohTheory.pushMap, Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp])

variable {K : CorrespondenceClasses S}

/-- `f_* ∘ g^!` for a correspondence `X ←g A →f Y`. -/
def corrMap {X Y : S} (s : CorrAdm.Hom₁ K X Y) : P.indCohQCat X ⟶ P.indCohQCat Y :=
  P.shriek s.l ≫ P.push s.r

/-- The identity correspondence gives the identity. -/
theorem corrMap_id (X : S) : corrMap P (Span.id X : CorrAdm.Hom₁ K X X) = 𝟙 _ :=
  (congrArg₂ (fun f g => f ≫ g) (shriek_id X) (push_id X)).trans (Category.comp_id _)

/-- Where base change is an equality, `f_* ∘ g^!` is compatible with composition. -/
theorem corrMap_comp {X Y Z : S} (s : CorrAdm.Hom₁ K X Y) (t : CorrAdm.Hom₁ K Y Z)
    {u : CorrAdm.Hom₁ K X Z} {fst : u.apex ⟶ s.apex} {snd : u.apex ⟶ t.apex}
    (hl : fst ≫ s.l = u.l) (hr : snd ≫ t.r = u.r)
    (e : P.push s.r ≫ P.shriek t.l = P.shriek fst ≫ P.push snd) :
    corrMap P u = corrMap P s ≫ corrMap P t := by
  have e' := congrArg (fun k => P.shriek s.l ≫ k ≫ P.push t.r) e
  unfold corrMap
  rw [← hl, ← hr, shriek_comp, push_comp]
  exact e'.symm

variable (cl : S ⥤ Scheme.{u₂}) [PreservesLimitsOfShape WalkingCospan cl]
  (B : P.PushforwardBaseChange cl) (hK : HasDerivedPullbacks K P)

/-- If base change is an equality, the functor out of correspondences consists of
equalities. -/
def corrProperFunctorOfEq
    (h₂ : ∀ {X Y : S} {s t : CorrAdm.Hom₁ K X Y}, (s ⟶ t) → corrMap P s = corrMap P t)
    (hbc : ∀ {X' X Y' Y : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {gY : Y' ⟶ Y}
      (sq : IsPullback gX f' f gY) (hf : K.vert f) (hg : K.horiz gY),
      ∃ e : P.push f ≫ P.shriek gY = P.shriek gX ≫ P.push f',
        (B.bc sq (hK sq hf hg)).hom = eqToHom e)
    (hid : ∀ {X Y : S} (f : X ⟶ Y), K.horiz f → K.vert f → ∃ h : X = Y, f = eqToHom h) :
    P.CorrProperFunctor K cl B hK where
  functor := pseudofunctorOfEq (B := CorrProper K cl) (fun X => P.indCohQCat X.obj)
    (fun s => corrMap P s.obj) (fun η => h₂ η.hom) (fun X => corrMap_id P X.obj)
    (fun s t => corrMap_comp P s.obj t.obj rfl rfl
      (hbc (IsPullback.of_hasPullback s.obj.r t.obj.l) s.obj.wr t.obj.wl).choose)
  objEquiv X := Bicategory.Equivalence.id _
  mapIso s := eqToIso (id_comp_comp_id _)
  counit {X Y} f hl hr hf := by
    obtain ⟨rfl, rfl⟩ := hid f hl hr
    have h : P.shriek (𝟙 X) ≫ P.push (𝟙 X) = 𝟙 _ := corrMap_id (K := K) P X
    exact ⟨adjunctionOfEqId (push_id X) (shriek_id X), (counit_adjunctionOfEqId _ _ h).trans
      (counit_eq_eqToHom (.eqToIso _) (h₂ (properCounit cl (𝟙 X) hl hr hf).hom) rfl (.eqToIso _)
        (.rightUnitor _) h).symm⟩
  mapIso_comp s t u fst snd h hl hr := by
    have hB : IsEquality (B.bc h (hK h s.wr t.wl)) :=
      (hbc h s.wr t.wl).elim fun e he => ⟨e, Iso.ext he⟩
    exact IsEquality.ext (.eqToIso _) (isEquality_compositor
      (.trans ⟨h₂ (Corr.compIsoOfIsPullback u h hl hr).inv, Iso.ext rfl⟩ (.eqToIso _))
      (.symm (.rightUnitor _)) (.eqToIso _) (.eqToIso _) hB _)

end Functors

/-! ### The origin and the line -/

/-- Base change on a square with identities for two opposite sides is an equality. -/
theorem exists_bc_hom_eq {S : Type u₁} [Category.{v₁} S] [Quiver.IsThin S]
    {P : IndCohTheory.{w, u} S} {cl : S ⥤ Scheme.{u₂}} (B : P.PushforwardBaseChange cl)
    {X' X Y' Y : S} {gX : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {gY : Y' ⟶ Y}
    (sq : IsPullback gX f' f gY) (h : IsTorIndependent P sq)
    (hs : X' = X ∧ Y' = Y ∨ X' = Y' ∧ X = Y) :
    ∃ e : P.push f ≫ P.shriek gY = P.shriek gX ≫ P.push f', (B.bc sq h).hom = eqToHom e := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hs
  · obtain rfl := Subsingleton.elim (𝟙 _) gX
    obtain rfl := Subsingleton.elim (𝟙 _) gY
    obtain rfl := Subsingleton.elim f f'
    exact ⟨_, bc_id_horiz B f h⟩
  · obtain rfl := Subsingleton.elim (𝟙 _) f
    obtain rfl := Subsingleton.elim (𝟙 _) f'
    obtain rfl := Subsingleton.elim gX gY
    exact ⟨_, bc_id_vert B gX h⟩

namespace OriginOfLine

open ComplementaryLemmas.IndCohTheory.OriginOfLine

/-- A monomorphism takes the fibre products of `0` and `1` to fibre products. -/
theorem preservesLimitsOfShape_of_mono {C : Type*} [Category C] (F : Fin 2 ⥤ C)
    [∀ (X Y : Fin 2) (f : X ⟶ Y), Mono (F.map f)] : PreservesLimitsOfShape WalkingCospan F := by
  refine preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun X Y Z f g _ => ?_
  obtain rfl | rfl | rfl : X = Y ∨ Y = Z ∨ X = Z := by lia
  · obtain rfl := Subsingleton.elim f g
    exact ⟨X, 𝟙 X, 𝟙 X, IsKernelPair.id_of_mono f,
      (F.map_id X).symm ▸ IsKernelPair.id_of_mono (F.map f)⟩
  · obtain rfl := Subsingleton.elim (𝟙 Y) g
    exact ⟨X, 𝟙 X, f, IsPullback.id_horiz f, IsPullback.of_horiz_isIso ⟨by simp⟩⟩
  · obtain rfl := Subsingleton.elim (𝟙 X) f
    exact ⟨Y, g, 𝟙 Y, IsPullback.id_vert g, IsPullback.of_vert_isIso ⟨by simp⟩⟩

/-- A fibre product of the origin and the line is one of schemes. -/
instance preservesLimitsOfShape_schemes : PreservesLimitsOfShape WalkingCospan schemes :=
  have : IsClosedImmersion (schemes.map incl) :=
    IsClosedImmersion.spec_of_surjective _ fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩
  have (X Y : Fin 2) (f : X ⟶ Y) : Mono (schemes.map f) := match X, Y, f with
    | 0, 0, _ => inferInstanceAs (Mono (𝟙 _))
    | 0, 1, _ => inferInstanceAs (Mono (schemes.map incl))
    | 1, 1, _ => inferInstanceAs (Mono (𝟙 _))
    | 1, 0, f => absurd (leOfHom f) (by decide)
  preservesLimitsOfShape_of_mono schemes

/-- The fibre products of correspondences with legs in `K` are the derived ones if and only if `K`
does not allow the inclusion of the origin on both sides.
Catalogue: ht-con-indcoh-as-a-functor-out-of-the-plain-category-of-corresponde. -/
theorem hasDerivedPullbacks_iff {K : CorrespondenceClasses (Fin 2)} :
    HasDerivedPullbacks K theory ↔ ¬ (K.vert incl ∧ K.horiz incl) := by
  refine ⟨fun h hi => not_isTorIndependent_incl (h isPullback_incl hi.1 hi.2), fun hK => ?_⟩
  intro X' X Y' Y gX f' f gY sq hf hg
  obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl, rfl, rfl⟩ := cases_of_isPullback sq
  · obtain rfl := Subsingleton.elim (𝟙 _) gX
    obtain rfl := Subsingleton.elim (𝟙 _) gY
    obtain rfl := Subsingleton.elim f f'
    exact isTorIndependent_id_horiz theory f
  · obtain rfl := Subsingleton.elim (𝟙 _) f
    obtain rfl := Subsingleton.elim (𝟙 _) f'
    obtain rfl := Subsingleton.elim gX gY
    exact isTorIndependent_id_vert theory gX
  · exact absurd ⟨hf, hg⟩ hK

/-- All correspondences do not have derived fibre products.
Catalogue: ht-con-indcoh-as-a-functor-out-of-the-plain-category-of-corresponde. -/
theorem not_hasDerivedPullbacks_top :
    ¬ HasDerivedPullbacks (CorrespondenceClasses.top (Fin 2)) theory :=
  fun h => hasDerivedPullbacks_iff.1 h ⟨trivial, trivial⟩

/-- All maps are allowed on the left if the maps on the right are isomorphisms.
Catalogue: ht-con-indcoh-as-a-functor-out-of-the-plain-category-of-corresponde. -/
theorem hasDerivedPullbacks_isomorphisms :
    HasDerivedPullbacks (S := Fin 2) ⟨.isomorphisms _, ⊤⟩ theory :=
  hasDerivedPullbacks_iff.2 fun h =>
    absurd (leOfHom (@inv _ _ _ _ incl h.1)) (by decide)

/-- Without the inclusion on both sides, maps of correspondences are equalities. -/
theorem corrMap_eq {K : CorrespondenceClasses (Fin 2)} (hK : ¬ (K.vert incl ∧ K.horiz incl))
    {X Y : Fin 2} {s t : CorrAdm.Hom₁ K X Y} (η : s ⟶ t) :
    corrMap theory s = corrMap theory t := by
  obtain ⟨a, l, r, hl, hr⟩ := s
  obtain ⟨b, l', r', hl', hr'⟩ := t
  have h : (a = b) ∨ (a = 0 ∧ X = 1 ∧ Y = 1) := by
    have h₁ : a ≤ b := leOfHom η.hom
    have h₂ := leOfHom l'
    have h₃ := leOfHom r'
    clear η hl hl' hr hr' l l' r r' hK
    revert a b X Y
    decide
  obtain rfl | ⟨rfl, rfl, rfl⟩ := h
  · obtain rfl := Subsingleton.elim l l'
    obtain rfl := Subsingleton.elim r r'
    rfl
  · exact absurd ⟨hr, hl⟩ hK

/-- The ind-coherent sheaves on the origin and on the line are a functor out of the correspondences
with legs in `K`, for all `K` with derived fibre products.
Catalogue: ht-con-indcoh-as-a-functor-out-of-the-2-category-of-correspondences. -/
theorem nonempty_corrProperFunctor (K : CorrespondenceClasses (Fin 2))
    (B : theory.PushforwardBaseChange schemes) (hK : HasDerivedPullbacks K theory) :
    Nonempty (theory.CorrProperFunctor K schemes B hK) := by
  have hK' := hasDerivedPullbacks_iff.1 hK
  refine ⟨corrProperFunctorOfEq theory schemes B hK (corrMap_eq hK') (fun sq hf hg =>
    exists_bc_hom_eq B sq _ ((cases_of_isPullback sq).resolve_right ?_)) ?_⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact hK' ⟨hf, hg⟩
  · intro X Y f hl hr
    match X, Y, f, hl, hr with
    | 0, 0, _, _, _ => exact ⟨rfl, rfl⟩
    | 0, 1, _, hl, hr => exact absurd ⟨hr, hl⟩ hK'
    | 1, 1, _, _, _ => exact ⟨rfl, rfl⟩
    | 1, 0, f, _, _ => exact absurd (leOfHom f) (by decide)

end OriginOfLine

end

end RefinedNotions.IndCohTheory
