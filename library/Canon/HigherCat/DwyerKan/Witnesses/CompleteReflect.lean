import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects

/-!
# Dwyer–Kan equivalences between complete n-fold Segal spaces and classes of objects

A Dwyer–Kan equivalence between complete n-fold Segal spaces reflects equivalence of objects:
two objects with equivalent images are equivalent.  Being essentially surjective, it induces a
bijection between the classes of objects up to equivalence of its source and of its target.  So
a classification of the objects of the source up to equivalence passes to the target, and in
particular to every completion of a complete n-fold Segal space.

The proof is by induction on `n`.  In a complete n-fold Segal space the classes of objects are
the path components of the space of objects; this is applied to the spaces of arrows.  Two
arrows between the images come from arrows of the source, by essential surjectivity on the
spaces of arrows; a composite of these in the source has, as image, a composite of the images;
composites are unique up to path components, so this image is equivalent to an identity arrow,
and by induction the composite in the source is equivalent to an identity arrow.

## Main statements

* `HigherCat.quot_mk_eq_iff_of_isCompleteNFoldSegal`
* `HigherCat.IsDwyerKanEquivalence.isEquivalentObj_of_map`
* `HigherCat.IsDwyerKanEquivalence.exists_classMap`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- In a complete n-fold Segal space, two objects have the same class up to equivalence exactly
when they lie in the same path component of the space of objects. -/
theorem quot_mk_eq_iff_of_isCompleteNFoldSegal {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (h : IsCompleteNFoldSegal X) (x y : X.Obj) :
    Quot.mk (IsEquivalentObj X) x = Quot.mk _ y ↔ SSet.π₀.mk x = SSet.π₀.mk y :=
  have ih := isEquivalentObj_iff_of_isCompleteNFoldSegal h
  ((⟨fun f => (ih f f).2 rfl, fun h => (ih _ _).2 ((ih _ _).1 h).symm,
    fun h h' => (ih _ _).2 (((ih _ _).1 h).trans ((ih _ _).1 h'))⟩ :
      Equivalence (IsEquivalentObj X)).quot_mk_eq_iff x y).trans (ih x y)

/-- A Dwyer–Kan equivalence between complete n-fold Segal spaces reflects equivalence of
objects: two objects with equivalent images are equivalent. -/
theorem IsDwyerKanEquivalence.isEquivalentObj_of_map :
    ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}, IsDwyerKanEquivalence f →
      IsCompleteNFoldSegal X → IsCompleteNFoldSegal Y → ∀ {x x' : X.Obj},
        IsEquivalentObj Y (objMap f x) (objMap f x') → IsEquivalentObj X x x'
  | 0, _, _, _, hf, _, _, _, _, h => (IsWeakEquivalence.bijective_mapπ₀ hf).1 h
  | n + 1, X, Y, f, hf, hX, hY, x, x', h => by
    have hqX : ∀ (a b : X.Obj) (p q : (X.homSpace a b).Obj),
        Quot.mk (IsEquivalentObj (X.homSpace a b)) p = Quot.mk _ q ↔
          SSet.π₀.mk p = SSet.π₀.mk q := fun a b =>
      quot_mk_eq_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX a b)
    have hqY : ∀ (a b : Y.Obj) (p q : (Y.homSpace a b).Obj),
        Quot.mk (IsEquivalentObj (Y.homSpace a b)) p = Quot.mk _ q ↔
          SSet.π₀.mk p = SSet.π₀.mk q := fun a b =>
      quot_mk_eq_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hY a b)
    -- composites in `Y` are unique up to path components
    have uY : ∀ (a b c : Y.Obj) (t t' : (Y.compSpace a b c).Obj),
        (SSet.π₀.mk (objMap (Y.compFirst a b c) t) :
          SSet.π₀ (mapSpace Y.zeroSlice (Y.objZero a) (Y.objZero b))) =
            SSet.π₀.mk (objMap (Y.compFirst a b c) t') →
        (SSet.π₀.mk (objMap (Y.compSecond a b c) t) :
          SSet.π₀ (mapSpace Y.zeroSlice (Y.objZero b) (Y.objZero c))) =
            SSet.π₀.mk (objMap (Y.compSecond a b c) t') →
        (SSet.π₀.mk (objMap (Y.compComposite a b c) t) :
          SSet.π₀ (mapSpace Y.zeroSlice (Y.objZero a) (Y.objZero c))) =
            SSet.π₀.mk (objMap (Y.compComposite a b c) t') := fun a b c t t' h1 h2 =>
      (existsUnique_isComposite_of_isSegalSpace Y.zeroSlice (isCompleteSegalSpace_zeroSlice hY).1
        (x := Y.objZero a) (y := Y.objZero b) (z := Y.objZero c)
        (SSet.π₀.mk (objMap (Y.compFirst a b c) t'))
        (SSet.π₀.mk (objMap (Y.compSecond a b c) t'))).unique ⟨t, h1, h2, rfl⟩
          ⟨t', rfl, rfl, rfl⟩
    -- a pair of arrows whose images compose to an identity composes to an identity
    have key : ∀ (a b : X.Obj) (p : (X.homSpace a b).Obj) (q : (X.homSpace b a).Obj)
        (t' : (Y.compSpace (objMap f a) (objMap f b) (objMap f a)).Obj),
        Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compFirst _ _ _) t') =
          Quot.mk _ (objMap (homSpaceMap f a b) p) →
        Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compSecond _ _ _) t') =
          Quot.mk _ (objMap (homSpaceMap f b a) q) →
        Quot.mk (IsEquivalentObj (Y.homSpace _ _)) (objMap (Y.compComposite _ _ _) t') =
          Quot.mk _ (Y.idHom (objMap f a)) →
        ∃ t : (X.compSpace a b a).Obj,
          Quot.mk (IsEquivalentObj (X.homSpace a b)) (objMap (X.compFirst a b a) t) =
            Quot.mk _ p ∧
          Quot.mk (IsEquivalentObj (X.homSpace b a)) (objMap (X.compSecond a b a) t) =
            Quot.mk _ q ∧
          Quot.mk (IsEquivalentObj (X.homSpace a a)) (objMap (X.compComposite a b a) t) =
            Quot.mk _ (X.idHom a) := by
      intro a b p q t' h1 h2 h3
      obtain ⟨w, ⟨t, e1, e2, -⟩, -⟩ := existsUnique_isComposite_of_isSegalSpace X.zeroSlice
        (isCompleteSegalSpace_zeroSlice hX).1 (x := X.objZero a) (y := X.objZero b)
        (z := X.objZero a) (SSet.π₀.mk p) (SSet.π₀.mk q)
      have e1' : Quot.mk (IsEquivalentObj (X.homSpace a b)) (objMap (X.compFirst a b a) t) =
          Quot.mk _ p := (hqX a b _ _).2 e1
      have e2' : Quot.mk (IsEquivalentObj (X.homSpace b a)) (objMap (X.compSecond a b a) t) =
          Quot.mk _ q := (hqX b a _ _).2 e2
      refine ⟨t, e1', e2', Quot.sound ?_⟩
      refine (hf.2 a a).isEquivalentObj_of_map (isCompleteNFoldSegal_homSpace hX a a)
        (isCompleteNFoldSegal_homSpace hY _ _) ?_
      refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_homSpace hY _ _) _ _).2 ?_
      rw [objMap_homSpaceMap_idHom]
      refine Eq.trans ?_ ((hqY _ _ _ _).1 h3)
      refine Eq.trans (congrArg SSet.π₀.mk (congrArg (fun g => objMap g t)
        (compSpaceMap_comp_compComposite f a b a)).symm) ?_
      refine uY (objMap f a) (objMap f b) (objMap f a) (objMap (compSpaceMap f a b a) t) t' ?_ ?_
      · have e := congrArg (fun g => objMap g t) (compSpaceMap_comp_compFirst f a b a)
        refine (congrArg SSet.π₀.mk e).trans (Eq.trans ?_ ((hqY _ _ _ _).1 h1).symm)
        exact (hqY _ _ _ _).1 (Quot.sound (IsEquivalentObj.map (homSpaceMap f a b)
          ((isEquivalentObj_iff_of_isCompleteNFoldSegal
            (isCompleteNFoldSegal_homSpace hX a b) _ _).2 e1)))
      · have e := congrArg (fun g => objMap g t) (compSpaceMap_comp_compSecond f a b a)
        refine (congrArg SSet.π₀.mk e).trans (Eq.trans ?_ ((hqY _ _ _ _).1 h2).symm)
        exact (hqY _ _ _ _).1 (Quot.sound (IsEquivalentObj.map (homSpaceMap f b a)
          ((isEquivalentObj_iff_of_isCompleteNFoldSegal
            (isCompleteNFoldSegal_homSpace hX b a) _ _).2 e2)))
    obtain ⟨u', v', ⟨t₁, h1, h2, h3⟩, ⟨t₂, h1', h2', h3'⟩⟩ := h
    obtain ⟨u, rfl⟩ := (hf.2 x x').surjective_quot_map u'
    obtain ⟨v, rfl⟩ := (hf.2 x' x).surjective_quot_map v'
    obtain ⟨p, rfl⟩ := Quot.exists_rep u
    obtain ⟨q, rfl⟩ := Quot.exists_rep v
    exact ⟨Quot.mk _ p, Quot.mk _ q, key x x' p q t₁ h1 h2 h3, key x' x q p t₂ h1' h2' h3'⟩

/-- Classes of objects pass along a Dwyer–Kan equivalence between complete n-fold Segal spaces.
If a function `t` on the objects of the source `W` classifies them up to equivalence, then some
function on the objects of the target `X` classifies these up to equivalence and restricts to
`t` along the map. -/
theorem IsDwyerKanEquivalence.exists_classMap {n : ℕ} {W X : NUpleSimplicialSpace.{u} n}
    {i : W ⟶ X} (hi : IsDwyerKanEquivalence i) (hW : IsCompleteNFoldSegal W)
    (hX : IsCompleteNFoldSegal X) {T : Type*} (t : W.Obj → T)
    (ht : ∀ a b : W.Obj, IsEquivalentObj W a b ↔ t a = t b) :
    ∃ t' : X.Obj → T, (∀ a : W.Obj, t' (objMap i a) = t a) ∧
      ∀ x y : X.Obj, IsEquivalentObj X x y ↔ t' x = t' y := by
  have hπ := isEquivalentObj_iff_of_isCompleteNFoldSegal hX
  have hs : ∀ x : X.Obj, ∃ a : W.Obj, SSet.π₀.mk (objMap i a) = SSet.π₀.mk x := fun x => by
    obtain ⟨q, hq⟩ := hi.surjective_quot_map (Quot.mk _ x)
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    exact ⟨a, (quot_mk_eq_iff_of_isCompleteNFoldSegal hX _ _).1 hq⟩
  choose a ha using hs
  have key : ∀ b c : W.Obj, SSet.π₀.mk (objMap i b) = SSet.π₀.mk (objMap i c) → t b = t c :=
    fun b c h => (ht b c).1 (hi.isEquivalentObj_of_map hW hX ((hπ _ _).2 h))
  refine ⟨fun x => t (a x), fun b => key _ _ (ha _), fun x y => ?_⟩
  rw [hπ]
  refine ⟨fun h => key _ _ ((ha x).trans (h.trans (ha y).symm)), fun h => ?_⟩
  exact (ha x).symm.trans (((hπ _ _).1 (IsEquivalentObj.map i ((ht _ _).2 h))).trans (ha y))

end HigherCat
