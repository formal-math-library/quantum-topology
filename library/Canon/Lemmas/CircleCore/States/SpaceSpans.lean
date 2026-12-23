import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.Calculus
import Canon.Lemmas.CircleCore.Scalars.PairSpans

/-!
# Products with scalars through spaces of pairs

The 2-morphisms of a symmetric monoidal higher category and those over `⟨2⟩` form a category of
pairs for which the products are those with endomorphisms of the unit. Maps of spaces that extend to
pairs keep these products.

## Main definitions

* `AdditionalLemmas.CircleCore.SpaceSpan`, `AdditionalLemmas.CircleCore.SpaceSpan.Map`
* `AdditionalLemmas.CircleCore.PairMaps`, `AdditionalLemmas.CircleCore.PairMaps.homSpan`

## Main results

* `AdditionalLemmas.CircleCore.SpaceSpan.Map.isMultiple`
* `AdditionalLemmas.CircleCore.isUnitMultiple_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

open FurtherTheory.FusionLoops.HigherFusion (hoCat_side_comp hoCat_retract_comp
  subsingleton_hom_closedTwoZero)

namespace AdditionalLemmas.CircleCore

/-- Spaces of pairs over a space `A`. Their homotopy categories form a `PairSpan`. -/
structure SpaceSpan (A P K : NUpleSimplicialSpace.{0} 1) where
  /-- The pairs with trivial second part. -/
  incl : A ⟶ P
  /-- The first part of a pair. -/
  first : P ⟶ A
  /-- The fold of a pair. -/
  fold : P ⟶ A
  /-- The second part of a pair. -/
  side : P ⟶ K
  incl_first : incl ≫ first = 𝟙 A
  incl_fold : incl ≫ fold = 𝟙 A

namespace SpaceSpan

variable {A P K B Q : NUpleSimplicialSpace.{0} 1}

/-- Functors of homotopy categories around a commuting square of maps. -/
def hoSquare {A B C D : NUpleSimplicialSpace.{0} 1} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C}
    {g' : C ⟶ D} (h : f ≫ g = f' ≫ g') :
    hoCat.map f ⋙ hoCat.map g ≅ hoCat.map f' ⋙ hoCat.map g' :=
  eqToIso (by rw [← hoCat.map_comp, h, hoCat.map_comp])

/-- Functors of homotopy categories for a composite of two maps. -/
def hoTriangle {A B C : NUpleSimplicialSpace.{0} 1} {f : A ⟶ B} {g : B ⟶ C} {k : A ⟶ C}
    (h : f ≫ g = k) : hoCat.map f ⋙ hoCat.map g ≅ hoCat.map k :=
  eqToIso (by rw [← hoCat.map_comp, h])

/-- The homotopy categories. -/
@[simps]
def ho (S : SpaceSpan A P K) : PairSpan (hoCat A) (hoCat P) (hoCat K) where
  incl := hoCat.map S.incl
  first := hoCat.map S.first
  fold := hoCat.map S.fold
  side := hoCat.map S.side
  inclFirst := eqToIso (by rw [← hoCat.map_comp, S.incl_first, hoCat.map_id])
  inclFold := eqToIso (by rw [← hoCat.map_comp, S.incl_fold, hoCat.map_id])

variable (S : SpaceSpan A P K) (T : SpaceSpan B Q K)

/-- A map of spaces that extends to pairs. -/
structure Map where
  /-- The map. -/
  base : A ⟶ B
  /-- The map of pairs. -/
  pair : P ⟶ Q
  incl : S.incl ≫ pair = base ≫ T.incl
  first : pair ≫ T.first = S.first ≫ base
  fold : pair ≫ T.fold = S.fold ≫ base
  side : pair ≫ T.side = S.side

variable {S T} (f : S.Map T) {a : hoCat K} {φ : a ⟶ a} {v w : hoCat A} {η θ : v ⟶ w}

/-- Maps that extend to pairs keep products. -/
theorem Map.isMultiple (h : S.ho.IsMultiple φ η θ) :
    T.ho.IsMultiple φ ((hoCat.map f.base).map η) ((hoCat.map f.base).map θ) :=
  PairSpan.IsMultiple.map (S := S.ho) (T := T.ho) (hoCat.map f.base) (hoCat.map f.pair)
    (hoSquare f.incl) (hoSquare f.first) (hoSquare f.fold) (hoTriangle f.side) h

/-- Full and faithful ones reflect them. -/
theorem Map.isMultiple_iff [(hoCat.map f.base).Faithful] [(hoCat.map f.pair).Full] :
    T.ho.IsMultiple φ ((hoCat.map f.base).map η) ((hoCat.map f.base).map θ) ↔
      S.ho.IsMultiple φ η θ :=
  ⟨PairSpan.IsMultiple.of_map (S := S.ho) (T := T.ho) (hoCat.map f.base) (hoCat.map f.pair)
    (hoSquare f.incl) (hoSquare f.first) (hoSquare f.fold) (hoTriangle f.side), f.isMultiple⟩

end SpaceSpan

/-- A conjugate followed by a morphism, with the ends written out. -/
theorem eqToHom_conj_comp {K : Type*} [Category K] {A A' B B' c : K} (e : A = B) (e' : A' = B')
    {m : B ⟶ B'} {s t : A ⟶ A'} (h : s = eqToHom e ≫ m ≫ eqToHom e'.symm) (φ : c ⟶ c) :
    (∃ i : B ≅ c, t = eqToHom e ≫ (i.hom ≫ φ ≫ i.inv) ≫ m ≫ eqToHom e'.symm) ↔
      ∃ i : A ≅ c, t = (i.hom ≫ φ ≫ i.inv) ≫ s := by
  subst e e' h
  simp

/-- Retractions of morphisms, with the ends written out. -/
theorem retractMap_eqToIso_iff {A P : Type*} [Category A] [Category P] {I : A ⥤ P} {F : P ⥤ A}
    (e : I ⋙ F = 𝟭 A) {v w : A} {η : v ⟶ w} (t : I.obj v ⟶ I.obj w) :
    retractMap (eqToIso e) t = η ↔ F.map t =
      eqToHom (Functor.congr_obj e v) ≫ η ≫ eqToHom (Functor.congr_obj e w).symm := by
  constructor
  · rintro rfl
    simp [retractMap, eqToHom_app]
  · intro h
    simp [retractMap, h, eqToHom_app]

section Ends

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{0} (n + 1)} {p : X ⟶ Y} {g : Y ⟶ Z} {q : X ⟶ Z}
  (h : p ≫ g = q) {a b : X.Obj} {a' b' : Y.Obj} {a'' b'' : Z.Obj}

include h in
/-- The image of an object under the second of two maps. -/
theorem objMap_of_comp (ha : objMap p a = a') (ha' : objMap q a = a'') : objMap g a' = a'' := by
  subst ha h
  exact ha'

/-- The image of an arrow under the second of two maps. -/
theorem objMap_homSpaceMapOfEq_of_comp (ha : objMap p a = a') (hb : objMap p b = b')
    (ha' : objMap q a = a'') (hb' : objMap q b = b'') {f : (X.homSpace a b).Obj}
    {k : (Y.homSpace a' b').Obj} {l : (Z.homSpace a'' b'').Obj}
    (hf : objMap (homSpaceMapOfEq p ha hb) f = k) (hf' : objMap (homSpaceMapOfEq q ha' hb') f = l) :
    objMap (homSpaceMapOfEq g (objMap_of_comp h ha ha') (objMap_of_comp h hb hb')) k = l := by
  subst h
  rw [homSpaceMapOfEq_comp p g ha hb (objMap_of_comp rfl ha ha') (objMap_of_comp rfl hb hb')] at hf'
  subst hf
  exact hf'

end Ends

section Squares

variable {X Y Y' Z : NUpleSimplicialSpace.{0} 3}

/-- Maps of 2-morphisms along two maps, with any names of the ends. -/
theorem twoHomMap_comp_eq {g : X ⟶ Y} {g' : Y ⟶ Z} {l : X ⟶ Z} (h : g ≫ g' = l)
    {a b : X.Obj} {a₁ b₁ : Y.Obj} {a₂ b₂ : Z.Obj} {f f' : (X.homSpace a b).Obj}
    {f₁ f₁' : (Y.homSpace a₁ b₁).Obj} {f₂ f₂' : (Z.homSpace a₂ b₂).Obj}
    (ha hb hf hf' ha' hb' hk hk' ia ib jf jf') :
    twoHomMap g (a' := a₁) (b' := b₁) (f := f) (f' := f') (h := f₁) (h' := f₁') ha hb hf hf' ≫
        twoHomMap g' (a' := a₂) (b' := b₂) (h := f₂) (h' := f₂') ha' hb' hk hk' =
      twoHomMap l ia ib jf jf' :=
  (twoHomMap_comp _ _ _ _ _ _ _ _ _ _).trans (twoHomMap_congr h _ _ _ _)

end Squares

/-- Maps between a space `X` and a space `Y` of pairs of its cells. -/
structure PairMaps {U X : NUpleSimplicialSpace.{0} 3} (zero : X ⟶ U) (unit : U ⟶ X)
    (Y : NUpleSimplicialSpace.{0} 3) where
  /-- The pairs with trivial second part. -/
  incl : X ⟶ Y
  /-- The first part of a pair. -/
  first : Y ⟶ X
  /-- The fold of a pair. -/
  fold : Y ⟶ X
  /-- The second part of a pair. -/
  side : Y ⟶ X
  incl_first : incl ≫ first = 𝟙 X
  incl_fold : incl ≫ fold = 𝟙 X
  incl_side : incl ≫ side = zero ≫ unit

namespace PairMaps

variable {U X Y Z : NUpleSimplicialSpace.{0} 3} {zero : X ⟶ U} {unit : U ⟶ X}
  (p : PairMaps zero unit Y) {a b : X.Obj} {a' b' : Y.Obj} (ha : objMap p.incl a = a')
  (hb : objMap p.incl b = b') {f f' : (X.homSpace a b).Obj} {k k' : (Y.homSpace a' b').Obj}
  (hf : objMap (homSpaceMapOfEq p.incl ha hb) f = k)
  (hf' : objMap (homSpaceMapOfEq p.incl ha hb) f' = k')

/-- The second parts of 2-morphisms of pairs between 1-morphisms with trivial second part. -/
def homSide : (Y.homSpace a' b').homSpace k k' ⟶
    (X.homSpace (objMap unit (objMap zero a)) (objMap unit (objMap zero b))).homSpace
      (objMap (homSpaceMap unit _ _) (objMap (homSpaceMap zero a b) f))
      (objMap (homSpaceMap unit _ _) (objMap (homSpaceMap zero a b) f')) :=
  have h (f : (X.homSpace a b).Obj) := congrArg (fun t => objMap t f)
    (homSpaceMapOfEq_comp zero unit rfl rfl rfl rfl rfl rfl)
  twoHomMap p.side (objMap_of_comp p.incl_side ha rfl) (objMap_of_comp p.incl_side hb rfl)
    (objMap_homSpaceMapOfEq_of_comp p.incl_side ha hb rfl rfl hf (h f))
    (objMap_homSpaceMapOfEq_of_comp p.incl_side ha hb rfl rfl hf' (h f'))

/-- Retractions of the inclusion, on 2-morphisms. -/
def homRetract {g : Y ⟶ X} (h : p.incl ≫ g = 𝟙 X) :
    (Y.homSpace a' b').homSpace k k' ⟶ (X.homSpace a b).homSpace f f' :=
  have h' (f : (X.homSpace a b).Obj) := congrArg (fun t => objMap t f)
    (homSpaceMapOfEq_id a b rfl rfl)
  twoHomMap g (a' := a) (b' := b) (objMap_of_comp h ha rfl) (objMap_of_comp h hb rfl)
    (objMap_homSpaceMapOfEq_of_comp h ha hb rfl rfl hf (h' f))
    (objMap_homSpaceMapOfEq_of_comp h ha hb rfl rfl hf' (h' f'))

/-- The spaces of 2-morphisms between given 1-morphisms and between their images among pairs. -/
def homSpan : SpaceSpan ((X.homSpace a b).homSpace f f') ((Y.homSpace a' b').homSpace k k')
    (closedTwo unit) where
  incl := twoHomMap p.incl ha hb hf hf'
  first := p.homRetract ha hb hf hf' p.incl_first
  fold := p.homRetract ha hb hf hf' p.incl_fold
  side := p.homSide ha hb hf hf' ≫
    toClosedTwo unit (objMap (homSpaceMap zero a b) f) (objMap (homSpaceMap zero a b) f')
  incl_first := (twoHomMap_comp _ _ _ _ _ _ _ _ _ _).trans (twoHomMap_eq_id p.incl_first _ _ _ _)
  incl_fold := (twoHomMap_comp _ _ _ _ _ _ _ _ _ _).trans (twoHomMap_eq_id p.incl_fold _ _ _ _)

/-- The span of 2-morphisms between images. -/
theorem homSpan_rfl : p.homSpan rfl rfl (f := f) (f' := f') rfl rfl =
    { incl := twoHomImage p.incl f f'
      first := twoHomRetract p.incl_first
      fold := twoHomRetract p.incl_fold
      side := sideFactor p.incl_side
      incl_first := twoHomImage_comp_twoHomRetract _
      incl_fold := twoHomImage_comp_twoHomRetract _ } :=
  rfl

variable {p} {q : PairMaps zero unit Z} {a'' b'' : Z.Obj} (κ : Y ⟶ Z)
  {l l' : (Z.homSpace a'' b'').Obj}

variable (h : p.incl ≫ κ = q.incl) (ga : objMap q.incl a = a'') (gb : objMap q.incl b = b'')
  (gf : objMap (homSpaceMapOfEq q.incl ga gb) f = l)
  (gf' : objMap (homSpaceMapOfEq q.incl ga gb) f' = l')

/-- A map of pairs on 2-morphisms. -/
def homPair : (Y.homSpace a' b').homSpace k k' ⟶ (Z.homSpace a'' b'').homSpace l l' :=
  twoHomMap κ (objMap_of_comp h ha ga) (objMap_of_comp h hb gb)
    (objMap_homSpaceMapOfEq_of_comp h ha hb ga gb hf gf)
    (objMap_homSpaceMapOfEq_of_comp h ha hb ga gb hf' gf')

/-- Maps of pairs that commute with retractions do so on 2-morphisms. -/
theorem homPair_comp_homRetract {g : Y ⟶ X} {g' : Z ⟶ X} (hg : p.incl ≫ g = 𝟙 X)
    (hg' : q.incl ≫ g' = 𝟙 X) (e : κ ≫ g' = g) :
    homPair ha hb hf hf' κ h ga gb gf gf' ≫ q.homRetract ga gb gf gf' hg' =
      p.homRetract ha hb hf hf' hg :=
  twoHomMap_comp_eq e _ _ _ _ _ _ _ _ _ _ _ _

/-- Maps of pairs that commute with the second parts do so on 2-morphisms. -/
theorem homPair_comp_homSide (e : κ ≫ q.side = p.side) :
    homPair ha hb hf hf' κ h ga gb gf gf' ≫ q.homSide ga gb gf gf' = p.homSide ha hb hf hf' :=
  twoHomMap_comp_eq e _ _ _ _ _ _ _ _ _ _ _ _

/-- Maps of pairs act on the spans of 2-morphisms. -/
def homSpanMap (h₁ : κ ≫ q.first = p.first) (h₂ : κ ≫ q.fold = p.fold)
    (h₃ : κ ≫ q.side = p.side) : (p.homSpan ha hb hf hf').Map (q.homSpan ga gb gf gf') where
  base := 𝟙 _
  pair := homPair ha hb hf hf' κ h ga gb gf gf'
  incl := (twoHomMap_comp_eq h ha hb hf hf' _ _ _ _ ga gb gf gf').trans (Category.id_comp _).symm
  first := (homPair_comp_homRetract ha hb hf hf' κ h ga gb gf gf' p.incl_first q.incl_first
    h₁).trans (Category.comp_id _).symm
  fold := (homPair_comp_homRetract ha hb hf hf' κ h ga gb gf gf' p.incl_fold q.incl_fold
    h₂).trans (Category.comp_id _).symm
  side := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toClosedTwo unit _ _)
    (homPair_comp_homSide _ _ _ _ _ _ _ _ _ _ h₃))

end PairMaps

section Gamma

variable (R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The pairs over `⟨2⟩`, with the second element as the first part. -/
abbrev gammaPairs : PairMaps (R.map toZeroHom) (R.map (SegalGamma.unitHom (1 : ℕ)))
    (R.obj (2 : ℕ)) where
  incl := R.map inclSecond
  first := R.map (SegalGamma.segalMorphism 2 1)
  fold := R.map TensorCat.foldMorphism
  side := R.map (SegalGamma.segalMorphism 2 0)
  incl_first := map_inclSecond_comp R inclSecond_comp_segalMorphism_one
  incl_fold := map_inclSecond_comp R inclSecond_comp_foldMorphism
  incl_side := map_inclSecond_comp_segalMorphism_zero R

variable {R} (hR : IsSymmetricMonoidalComplete R) {x y : (R.obj (1 : ℕ)).Obj}
  {f f' : ((R.obj (1 : ℕ)).homSpace x y).Obj}
  {g h : hoCat (((R.obj (1 : ℕ)).homSpace x y).homSpace f f')}
  {a : hoCat (closedTwo (R.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} {η θ : g ⟶ h}

include hR in
/-- Products with endomorphisms of the unit are folds of pairs. -/
theorem isUnitMultiple_iff : IsUnitMultiple φ η θ ↔
    ((gammaPairs R).homSpan rfl rfl (f := f) (f' := f') rfl rfl).ho.IsMultiple φ η θ := by
  rw [PairMaps.homSpan_rfl]
  have hs := Functor.congr_hom (hoCat_side_comp (f := f) (f' := f')) η
  have key (ρ : (hoCat.map (zeroFactor (R.map toZeroHom) f f')).obj g ⟶
      (hoCat.map (zeroFactor (R.map toZeroHom) f f')).obj h) :
      ρ = (hoCat.map (zeroFactor (R.map toZeroHom) f f')).map η :=
    (subsingleton_hom_closedTwoZero (hR.2 _).1 hR.1.isWeakEquivalence_toUnit_obj_zero _ _).elim _ _
  have key' {k : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (hk : inclSecond ≫ k = 𝟙 _)
      (t : (hoCat.map (twoHomImage (R.map inclSecond) f f')).obj g ⟶
        (hoCat.map (twoHomImage (R.map inclSecond) f f')).obj h) (η : g ⟶ h) :
      retractMap (eqToIso (hoCat_retract_comp (f := f) (f' := f') hk)) t = η ↔
        (hoCat.map (twoHomRetract (map_inclSecond_comp R hk))).map t =
          eqToHom (twoHomRetract_obj _ g) ≫ η ≫ eqToHom (twoHomRetract_obj _ h).symm :=
    retractMap_eqToIso_iff _ t
  have key'' (t : (hoCat.map (twoHomImage (R.map inclSecond) f f')).obj g ⟶
        (hoCat.map (twoHomImage (R.map inclSecond) f f')).obj h) :=
    eqToHom_conj_comp
      (t := (hoCat.map (sideFactor (map_inclSecond_comp_segalMorphism_zero R))).map t)
      (sideFactor_obj _ g) (sideFactor_obj _ h) hs φ
  constructor
  · rintro ⟨t, h₁, h₂, ρ, i, h₃⟩
    rw [key ρ] at h₃
    exact ⟨t, (key' inclSecond_comp_segalMorphism_one t η).2 h₁,
      (key' inclSecond_comp_foldMorphism t θ).2 h₂, (key'' t).1 ⟨i, h₃⟩⟩
  · rintro ⟨t, h₁, h₂, h₃⟩
    obtain ⟨i, h₃⟩ := (key'' t).2 h₃
    exact ⟨t, (key' inclSecond_comp_segalMorphism_one t η).1 h₁,
      (key' inclSecond_comp_foldMorphism t θ).1 h₂, _, i, h₃⟩

end Gamma

end AdditionalLemmas.CircleCore
