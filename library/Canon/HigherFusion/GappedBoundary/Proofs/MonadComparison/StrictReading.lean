import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.ArrowFrames
import Canon.Lemmas.HigherCat.PathArrow

/-!
# A map read in the homotopy bicategory

A map into a complete fold Segal space carries the arrows of its source to 1-morphisms of the
homotopy bicategory, its witnesses of composition to comparisons, naturally, and its composable
triples to instances of the associator.

## Main definitions

* `HigherFusion.readHom`, `HigherFusion.readPoint`, `HigherFusion.readIso`.

## Main results

* `HigherFusion.readHom_map_named`, `readIso_assoc`, `nonempty_readHom_idHom_iso`.
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {S X : NUpleSimplicialSpace.{v} (n + 3)} (hX : IsCompleteNFoldSegal X)
  (ρ : S ⟶ X) {x y z w : S.Obj}

/-- The arrows of the source as 1-morphisms of the homotopy bicategory of the target. -/
abbrev readHom (x y : S.Obj) : hoCat (S.homSpace x y) ⥤
    (markedObj (n := n + 1) hX (objMap ρ x) ⟶ markedObj (n := n + 1) hX (objMap ρ y)) :=
  hoCat.map (homSpaceMap ρ x y) ⋙ arrowHom hX _ _

/-- A commuting square at a point with a named value. -/
theorem objMap_eq_of_comm {m : ℕ} {A B P V : NUpleSimplicialSpace.{v} (m + 1)} {f : A ⟶ B}
    {g : B ⟶ V} {γ : A ⟶ P} {η : P ⟶ V} (h : f ≫ g = γ ≫ η) {t : A.Obj} {q : P.Obj}
    (e : objMap γ t = q) : objMap g (objMap f t) = objMap η q :=
  (congrArg (fun φ : A ⟶ V => objMap φ t) h).trans (congrArg (objMap η) e)

/-- The image of a witness with named sides. -/
def readPoint (t : (S.compSpace x y z).Obj) {A : (S.homSpace x y).Obj} {B : (S.homSpace y z).Obj}
    {D : (S.homSpace x z).Obj} (ha : objMap (S.compFirst x y z) t = A)
    (hb : objMap (S.compSecond x y z) t = B) (hd : objMap (S.compComposite x y z) t = D) :
    (arrowSpan hX (objMap ρ x) (objMap ρ y) (objMap ρ z)).Point (objMap (homSpaceMap ρ x y) A)
      (objMap (homSpaceMap ρ y z) B) (objMap (homSpaceMap ρ x z) D) where
  pt := objMap (compSpaceMap ρ x y z) t
  fst_eq := objMap_eq_of_comm (m := n + 1) (γ := S.compFirst x y z) (η := homSpaceMap ρ x y)
    (g := X.compFirst (objMap ρ x) (objMap ρ y) (objMap ρ z))
    (compSpaceMap_comp_compFirst ρ x y z) ha
  snd_eq := objMap_eq_of_comm (m := n + 1) (γ := S.compSecond x y z) (η := homSpaceMap ρ y z)
    (g := X.compSecond (objMap ρ x) (objMap ρ y) (objMap ρ z))
    (compSpaceMap_comp_compSecond ρ x y z) hb
  third_eq := objMap_eq_of_comm (m := n + 1) (γ := S.compComposite x y z) (η := homSpaceMap ρ x z)
    (g := X.compComposite (objMap ρ x) (objMap ρ y) (objMap ρ z))
    (compSpaceMap_comp_compComposite ρ x y z) hd

/-- The comparison at the image of a witness with named sides. -/
def readIso (t : (S.compSpace x y z).Obj) {A : (S.homSpace x y).Obj} {B : (S.homSpace y z).Obj}
    {D : (S.homSpace x z).Obj} (ha : objMap (S.compFirst x y z) t = A)
    (hb : objMap (S.compSecond x y z) t = B) (hd : objMap (S.compComposite x y z) t = D) :
    (readHom hX ρ x z).obj (hoCat.mk D) ≅
      (readHom hX ρ x y).obj (hoCat.mk A) ≫ (readHom hX ρ y z).obj (hoCat.mk B) :=
  (arrowFrame hX (objMap ρ x) (objMap ρ y) (objMap ρ z)).iso
    (x := objMap (homSpaceMap ρ x y) A) (y := objMap (homSpaceMap ρ y z) B)
    (z := objMap (homSpaceMap ρ x z) D) (readPoint hX ρ t ha hb hd)

/-- The image of the class of an arrow between two arrows. -/
theorem readHom_map_homMk {A A' : (S.homSpace x y).Obj}
    (a : ((S.homSpace x y).homSpace A A').Obj) :
    (readHom hX ρ x y).map (hoCat.homMk a) = (arrowHom hX _ _).map
      (hoCat.homMk (objMap (homSpaceMap (homSpaceMap ρ x y) A A') a)) :=
  congrArg ((arrowHom hX (objMap ρ x) (objMap ρ y)).map)
    (hoCat.map_map_homMk (homSpaceMap ρ x y) a)

/-- The image along a leg of an arrow between witnesses of the target, for the image of one of the
source. -/
theorem objMap_homSpaceMapOfEq_readPoint {P V : NUpleSimplicialSpace.{v} (n + 2)}
    {γ : S.compSpace x y z ⟶ P} {η : P ⟶ V}
    {γ' : X.compSpace (objMap ρ x) (objMap ρ y) (objMap ρ z) ⟶ V}
    (hc : compSpaceMap ρ x y z ≫ γ' = γ ≫ η) {t t' : (S.compSpace x y z).Obj} {q q' : P.Obj}
    (e : objMap γ t = q) (e' : objMap γ t' = q')
    (k : objMap γ' (objMap (compSpaceMap ρ x y z) t) = objMap η q)
    (k' : objMap γ' (objMap (compSpaceMap ρ x y z) t') = objMap η q')
    (u : ((S.compSpace x y z).homSpace t t').Obj) :
    objMap (homSpaceMapOfEq γ' k k') (objMap (homSpaceMap (compSpaceMap ρ x y z) t t') u) =
      objMap (homSpaceMap η q q') (objMap (homSpaceMapOfEq γ e e') u) := by
  subst e e'
  have congr' : ∀ {f f' : S.compSpace x y z ⟶ V} (_ : f = f') {a a' : V.Obj}
      (h₁ : objMap f t = a) (h₂ : objMap f t' = a') (h₁' : objMap f' t = a)
      (h₂' : objMap f' t' = a'), homSpaceMapOfEq f h₁ h₂ = homSpaceMapOfEq f' h₁' h₂' := by
    rintro f _ rfl _ _ _ _ _ _
    rfl
  change objMap (homSpaceMap (compSpaceMap ρ x y z) t t' ≫ homSpaceMapOfEq γ' k k') u =
    objMap (homSpaceMapOfEq γ rfl rfl ≫ homSpaceMap η (objMap γ t) (objMap γ t')) u
  rw [← homSpaceMapOfEq_rfl (compSpaceMap ρ x y z) t t', ← homSpaceMapOfEq_rfl η]
  rw [← homSpaceMapOfEq_comp (compSpaceMap ρ x y z) γ' rfl rfl k k' k k',
    ← homSpaceMapOfEq_comp γ η rfl rfl rfl rfl rfl rfl, congr' hc k k' rfl rfl]

/-- **Whiskering is horizontal composition.** -/
theorem readHom_map_named {t t' : (S.compSpace x y z).Obj} {A A' : (S.homSpace x y).Obj}
    {B B' : (S.homSpace y z).Obj} {D D' : (S.homSpace x z).Obj}
    (ha : objMap (S.compFirst x y z) t = A) (hb : objMap (S.compSecond x y z) t = B)
    (hd : objMap (S.compComposite x y z) t = D) (ha' : objMap (S.compFirst x y z) t' = A')
    (hb' : objMap (S.compSecond x y z) t' = B') (hd' : objMap (S.compComposite x y z) t' = D')
    (u : ((S.compSpace x y z).homSpace t t').Obj) :
    (readHom hX ρ x z).map
          (hoCat.homMk (objMap (homSpaceMapOfEq (S.compComposite x y z) hd hd') u)) ≫
        (readIso hX ρ t' ha' hb' hd').hom =
      (readIso hX ρ t ha hb hd).hom ≫
        (readHom hX ρ x y).map
            (hoCat.homMk (objMap (homSpaceMapOfEq (S.compFirst x y z) ha ha') u)) ▷
              (readHom hX ρ y z).obj (hoCat.mk B) ≫
          (readHom hX ρ x y).obj (hoCat.mk A') ◁ (readHom hX ρ y z).map
            (hoCat.homMk (objMap (homSpaceMapOfEq (S.compSecond x y z) hb hb') u)) := by
  have e₀ := fun k k' => objMap_homSpaceMapOfEq_readPoint ρ
    (compSpaceMap_comp_compComposite ρ x y z) hd hd' k k' u
  have e₁ := fun k k' => objMap_homSpaceMapOfEq_readPoint ρ
    (compSpaceMap_comp_compFirst ρ x y z) ha ha' k k' u
  have e₂ := fun k k' => objMap_homSpaceMapOfEq_readPoint ρ
    (compSpaceMap_comp_compSecond ρ x y z) hb hb' k k' u
  have p₁ : objMap (X.compFirst (objMap ρ x) (objMap ρ y) (objMap ρ z))
      (objMap (compSpaceMap ρ x y z) t) = objMap (homSpaceMap ρ x y) A :=
    (readPoint hX ρ t ha hb hd).fst_eq
  have p₂ : objMap (X.compSecond (objMap ρ x) (objMap ρ y) (objMap ρ z))
      (objMap (compSpaceMap ρ x y z) t) = objMap (homSpaceMap ρ y z) B :=
    (readPoint hX ρ t ha hb hd).snd_eq
  have p₀ : objMap (X.compComposite (objMap ρ x) (objMap ρ y) (objMap ρ z))
      (objMap (compSpaceMap ρ x y z) t) = objMap (homSpaceMap ρ x z) D :=
    (readPoint hX ρ t ha hb hd).third_eq
  have q₁ : objMap (X.compFirst (objMap ρ x) (objMap ρ y) (objMap ρ z))
      (objMap (compSpaceMap ρ x y z) t') = objMap (homSpaceMap ρ x y) A' :=
    (readPoint hX ρ t' ha' hb' hd').fst_eq
  have q₂ : objMap (X.compSecond (objMap ρ x) (objMap ρ y) (objMap ρ z))
      (objMap (compSpaceMap ρ x y z) t') = objMap (homSpaceMap ρ y z) B' :=
    (readPoint hX ρ t' ha' hb' hd').snd_eq
  have q₀ : objMap (X.compComposite (objMap ρ x) (objMap ρ y) (objMap ρ z))
      (objMap (compSpaceMap ρ x y z) t') = objMap (homSpaceMap ρ x z) D' :=
    (readPoint hX ρ t' ha' hb' hd').third_eq
  rw [readHom_map_homMk, readHom_map_homMk, readHom_map_homMk, ← e₀ p₀ q₀, ← e₁ p₁ q₁, ← e₂ p₂ q₂]
  with_reducible
    have h := markedHom_map_named (n := n + 1) (x := objMap ρ x) (y := objMap ρ y) (z := objMap ρ z)
      (t := objMap (compSpaceMap ρ x y z) t) (t' := objMap (compSpaceMap ρ x y z) t')
      (a := objMap (homSpaceMap ρ x y) A) (a' := objMap (homSpaceMap ρ x y) A')
      (b := objMap (homSpaceMap ρ y z) B) (b' := objMap (homSpaceMap ρ y z) B')
      (d := objMap (homSpaceMap ρ x z) D) (d' := objMap (homSpaceMap ρ x z) D') hX
      p₁ p₂ p₀ q₁ q₂ q₀
      (objMap (homSpaceMap (compSpaceMap ρ x y z) t t') u)
  dsimp only [readIso, readHom, readPoint, arrowFrame, CompSpan.Frame.ofWitness,
    CompSpan.Frame.ofNatural, Functor.comp_obj,
    hoCat.map_obj_mk, arrowHom]
  with_reducible exact h

/-- An arrow between witnesses that is an identity on the second sides is a whiskering. -/
theorem readHom_map_whiskerRight {t t' : (S.compSpace x y z).Obj} {A A' : (S.homSpace x y).Obj}
    {B : (S.homSpace y z).Obj} {D D' : (S.homSpace x z).Obj}
    (ha : objMap (S.compFirst x y z) t = A) (hb : objMap (S.compSecond x y z) t = B)
    (hd : objMap (S.compComposite x y z) t = D) (ha' : objMap (S.compFirst x y z) t' = A')
    (hb' : objMap (S.compSecond x y z) t' = B) (hd' : objMap (S.compComposite x y z) t' = D')
    {a : ((S.homSpace x y).homSpace A A').Obj} {d : ((S.homSpace x z).homSpace D D').Obj}
    (u : ((S.compSpace x y z).homSpace t t').Obj)
    (ua : objMap (homSpaceMapOfEq (S.compFirst x y z) ha ha') u = a)
    (ub : objMap (homSpaceMapOfEq (S.compSecond x y z) hb hb') u = (S.homSpace y z).idHom B)
    (ud : objMap (homSpaceMapOfEq (S.compComposite x y z) hd hd') u = d) :
    (readHom hX ρ x z).map (hoCat.homMk d) ≫ (readIso hX ρ t' ha' hb' hd').hom =
      (readIso hX ρ t ha hb hd).hom ≫
        (readHom hX ρ x y).map (hoCat.homMk a) ▷ (readHom hX ρ y z).obj (hoCat.mk B) := by
  have h := readHom_map_named hX ρ ha hb hd ha' hb' hd' u
  rwa [ua, ub, ud, hoCat.homMk_idHom, CategoryTheory.Functor.map_id, Bicategory.whiskerLeft_id,
    Category.comp_id] at h

/-- An arrow between witnesses that is an identity on the first sides is a whiskering. -/
theorem readHom_map_whiskerLeft {t t' : (S.compSpace x y z).Obj} {A : (S.homSpace x y).Obj}
    {B B' : (S.homSpace y z).Obj} {D D' : (S.homSpace x z).Obj}
    (ha : objMap (S.compFirst x y z) t = A) (hb : objMap (S.compSecond x y z) t = B)
    (hd : objMap (S.compComposite x y z) t = D) (ha' : objMap (S.compFirst x y z) t' = A)
    (hb' : objMap (S.compSecond x y z) t' = B') (hd' : objMap (S.compComposite x y z) t' = D')
    {b : ((S.homSpace y z).homSpace B B').Obj} {d : ((S.homSpace x z).homSpace D D').Obj}
    (u : ((S.compSpace x y z).homSpace t t').Obj)
    (ua : objMap (homSpaceMapOfEq (S.compFirst x y z) ha ha') u = (S.homSpace x y).idHom A)
    (ub : objMap (homSpaceMapOfEq (S.compSecond x y z) hb hb') u = b)
    (ud : objMap (homSpaceMapOfEq (S.compComposite x y z) hd hd') u = d) :
    (readHom hX ρ x z).map (hoCat.homMk d) ≫ (readIso hX ρ t' ha' hb' hd').hom =
      (readIso hX ρ t ha hb hd).hom ≫
        (readHom hX ρ x y).obj (hoCat.mk A) ◁ (readHom hX ρ y z).map (hoCat.homMk b) := by
  have h := readHom_map_named hX ρ ha hb hd ha' hb' hd' u
  rwa [ua, ub, ud, hoCat.homMk_idHom, CategoryTheory.Functor.map_id, Bicategory.id_whiskerRight,
    Category.id_comp] at h

/-- **A triple gives an instance of the associator.** -/
theorem readIso_assoc (T : (S.tripleSpace x y z w).Obj) {t₃ : (S.compSpace x y z).Obj}
    {t₂ : (S.compSpace x y w).Obj} {t₁ : (S.compSpace x z w).Obj} {t₀ : (S.compSpace y z w).Obj}
    (k₃ : objMap (S.tripleFace₃ x y z w) T = t₃) (k₂ : objMap (S.tripleFace₂ x y z w) T = t₂)
    (k₁ : objMap (S.tripleFace₁ x y z w) T = t₁) (k₀ : objMap (S.tripleFace₀ x y z w) T = t₀)
    {A : (S.homSpace x y).Obj} {B : (S.homSpace y z).Obj} {E : (S.homSpace z w).Obj}
    {P : (S.homSpace x z).Obj} {R : (S.homSpace y w).Obj} {D : (S.homSpace x w).Obj}
    (h₃a : objMap (S.compFirst x y z) t₃ = A) (h₃b : objMap (S.compSecond x y z) t₃ = B)
    (h₃p : objMap (S.compComposite x y z) t₃ = P)
    (h₂a : objMap (S.compFirst x y w) t₂ = A) (h₂r : objMap (S.compSecond x y w) t₂ = R)
    (h₂d : objMap (S.compComposite x y w) t₂ = D)
    (h₁p : objMap (S.compFirst x z w) t₁ = P) (h₁e : objMap (S.compSecond x z w) t₁ = E)
    (h₁d : objMap (S.compComposite x z w) t₁ = D)
    (h₀b : objMap (S.compFirst y z w) t₀ = B) (h₀e : objMap (S.compSecond y z w) t₀ = E)
    (h₀r : objMap (S.compComposite y z w) t₀ = R) :
    (readIso hX ρ t₁ h₁p h₁e h₁d).hom ≫
        (readIso hX ρ t₃ h₃a h₃b h₃p).hom ▷ (readHom hX ρ z w).obj (hoCat.mk E) ≫
          (α_ _ _ _).hom =
      (readIso hX ρ t₂ h₂a h₂r h₂d).hom ≫
        (readHom hX ρ x y).obj (hoCat.mk A) ◁ (readIso hX ρ t₀ h₀b h₀e h₀r).hom :=
  isFramed_tripleAssoc hX _ _ _ _ (objMap (tripleSpaceMap x y z w ρ) T)
    (readPoint hX ρ t₃ h₃a h₃b h₃p) (readPoint hX ρ t₂ h₂a h₂r h₂d)
    (readPoint hX ρ t₁ h₁p h₁e h₁d) (readPoint hX ρ t₀ h₀b h₀e h₀r)
    (objMap_eq_of_comm (tripleSpaceMap_comp_tripleFace₃ x y z w ρ) k₃)
    (objMap_eq_of_comm (tripleSpaceMap_comp_tripleFace₂ x y z w ρ) k₂)
    (objMap_eq_of_comm (tripleSpaceMap_comp_tripleFace₁ x y z w ρ) k₁)
    (objMap_eq_of_comm (tripleSpaceMap_comp_tripleFace₀ x y z w ρ) k₀)

/-- **An identity arrow is read as the identity.** -/
theorem nonempty_readHom_idHom_iso (x : S.Obj) :
    Nonempty ((readHom hX ρ x x).obj (hoCat.mk (S.idHom x)) ≅ 𝟙 _) := by
  obtain ⟨j⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX (objMap ρ x)
  dsimp only [readHom, Functor.comp_obj, hoCat.map_obj_mk, arrowHom]
  rw [objMap_homSpaceMap_idHom ρ x]
  exact ⟨j⟩

end HigherFusion
