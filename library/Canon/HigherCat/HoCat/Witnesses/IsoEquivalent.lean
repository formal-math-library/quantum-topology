import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects

/-!
# Isomorphic objects of the homotopy category of a complete fold Segal space

In a complete (n+1)-fold Segal space the classes of arrows up to equivalence are the path
components of arrows, and composition of classes is associative and unital. So the homotopy
category acts on the classes of arrows out of an object, and two objects that are isomorphic in
the homotopy category are equivalent.

* `HigherCat.isEquivalentObj_of_hoCat_iso`.
-/

noncomputable section

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace HoCatSanity

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- In a complete fold Segal space two arrows have the same class exactly when they lie in one
path component. -/
theorem quot_mk_arrow_eq_iff (hX : IsCompleteNFoldSegal X) (a b : X.Obj)
    (f g : (X.homSpace a b).Obj) :
    (Quot.mk _ f : Quot (IsEquivalentObj (X.homSpace a b))) = Quot.mk _ g ↔
      (SSet.π₀.mk f : SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b))) =
        SSet.π₀.mk g := by
  have ih := fun p q =>
    isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX a b) p q
  exact ((⟨fun p => (ih p p).2 rfl, fun h => (ih _ _).2 ((ih _ _).1 h).symm,
    fun h h' => (ih _ _).2 (((ih _ _).1 h).trans ((ih _ _).1 h'))⟩ :
      Equivalence (IsEquivalentObj (X.homSpace a b))).quot_mk_eq_iff f g).trans (ih f g)

/-- The path component of a class of arrows. -/
def arrowClassComponent (hX : IsCompleteNFoldSegal X) {a b : X.Obj}
    (q : Quot (IsEquivalentObj (X.homSpace a b))) :
    SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b)) :=
  Quot.lift (fun f : (X.homSpace a b).Obj =>
      (SSet.π₀.mk f : SSet.π₀ (mapSpace X.zeroSlice (X.objZero a) (X.objZero b))))
    (fun f g h => (quot_mk_arrow_eq_iff hX a b f g).1 (Quot.sound h)) q

/-- The composite of two path components of arrows of a complete fold Segal space. -/
def componentComp (hX : IsCompleteNFoldSegal X) {p q r : X.Obj}
    (u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero q)))
    (v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero q) (X.objZero r))) :
    SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero r)) :=
  (existsUnique_isComposite_of_isSegalSpace X.zeroSlice
    (isCompleteSegalSpace_zeroSlice hX).1 u v).exists.choose

/-- A path component is the composite of two exactly when it is their chosen composite. -/
theorem isComposite_iff_eq_componentComp (hX : IsCompleteNFoldSegal X) {p q r : X.Obj}
    {u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero q))}
    {v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero q) (X.objZero r))}
    {w : SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero r))} :
    IsComposite X.zeroSlice u v w ↔ w = componentComp hX u v := by
  have h := existsUnique_isComposite_of_isSegalSpace X.zeroSlice
    (isCompleteSegalSpace_zeroSlice hX).1 u v
  exact ⟨fun hw => h.unique hw h.exists.choose_spec, fun hw => hw ▸ h.exists.choose_spec⟩

/-- The homotopy category of a complete fold Segal space acts by composition on the path
components of arrows out of an object. -/
def componentAction (hX : IsCompleteNFoldSegal X) (o : X.Obj) : hoCat X ⥤ Type u :=
  hoCat.lift (fun p => SSet.π₀ (mapSpace X.zeroSlice (X.objZero o) (X.objZero p)))
    (fun _ _ c => ↾(fun w => componentComp hX w (arrowClassComponent hX c)))
    (fun p => by
      refine ConcreteCategory.hom_ext _ _ fun w => ?_
      have hw := isComposite_idPoint_right X.zeroSlice
        ((isCompleteSegalSpace_zeroSlice hX).1.1 0) w
      rw [← idHom_eq_idPoint] at hw
      exact ((isComposite_iff_eq_componentComp hX).1 hw).symm)
    (fun p q r t => by
      refine ConcreteCategory.hom_ext _ _ fun w => ?_
      exact (isComposite_iff_eq_componentComp hX).1
        (isComposite_assoc_of_isSegalSpace X.zeroSlice (isCompleteSegalSpace_zeroSlice hX).1
          ((isComposite_iff_eq_componentComp hX).2 rfl)
          ((isComposite_iff_eq_componentComp hX).2 rfl) ⟨t, rfl, rfl, rfl⟩))

/-- In a complete fold Segal space two arrows with the same morphism in the homotopy category
lie in one path component. -/
theorem π₀_mk_eq_of_homMk_eq (hX : IsCompleteNFoldSegal X) {p q : X.Obj}
    {a b : (X.homSpace p q).Obj} (h : hoCat.homMk a = hoCat.homMk b) :
    (SSet.π₀.mk a : SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero q))) =
      SSet.π₀.mk b := by
  have key : ∀ c : (X.homSpace p q).Obj,
      componentComp hX (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero p)))
          (arrowClassComponent hX (Quot.mk _ c)) =
        (SSet.π₀.mk c : SSet.π₀ (mapSpace X.zeroSlice (X.objZero p) (X.objZero q))) := fun c =>
    ((isComposite_iff_eq_componentComp hX).1 (isComposite_idPoint_left X.zeroSlice
      ((isCompleteSegalSpace_zeroSlice hX).1.1 0) (SSet.π₀.mk c))).symm
  have h' := congrArg (componentAction hX p).map h
  refine (key a).symm.trans (Eq.trans ?_ (key b))
  have ea := (hoCat.lift_map_homMk (X := X) (D := Type u) _ _ _ _ a).symm.trans
    (h'.trans (hoCat.lift_map_homMk (X := X) (D := Type u) _ _ _ _ b))
  exact types_congr_hom ea _

/-- Objects that are isomorphic in the homotopy category of a complete fold Segal space are
equivalent. -/
theorem isEquivalentObj_of_hoCat_iso (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (i : hoCat.mk x ≅ hoCat.mk y) : IsEquivalentObj X x y := by
  have hS : IsSegalSpace X.zeroSlice := (isCompleteSegalSpace_zeroSlice hX).1
  have comp : ∀ {p q : X.Obj} (a : (X.homSpace p q).Obj) (b : (X.homSpace q p).Obj),
      hoCat.homMk a ≫ hoCat.homMk b = 𝟙 (hoCat.mk p) →
        IsComposite X.zeroSlice (x := X.objZero p) (y := X.objZero q) (z := X.objZero p)
          (SSet.π₀.mk a) (SSet.π₀.mk b)
          (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero p))) := by
    intro p q a b hab
    obtain ⟨c, hc, -⟩ := existsUnique_isComposite_of_isSegalSpace X.zeroSlice hS
      (x := X.objZero p) (y := X.objZero q) (z := X.objZero p) (SSet.π₀.mk a) (SSet.π₀.mk b)
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    have hid : hoCat.homMk c = hoCat.homMk (X.idHom p) :=
      (hoCat.homMk_comp_of_isComposite X a b c hc).symm.trans
        (hab.trans (hoCat.homMk_idHom p).symm)
    have e := (π₀_mk_eq_of_homMk_eq hX hid).trans (congrArg SSet.π₀.mk (X.idHom_eq_idPoint p))
    exact e ▸ hc
  obtain ⟨a, ha⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X hS i.hom
  obtain ⟨b, hb⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X hS i.inv
  exact (isEquivalentObj_iff_exists_isComposite_zeroSlice X (quot_mk_arrow_eq_iff hX) x y).2
    ⟨SSet.π₀.mk a, SSet.π₀.mk b, comp a b (by rw [← ha, ← hb, i.hom_inv_id]),
      comp b a (by rw [← ha, ← hb, i.inv_hom_id])⟩

end HigherCat

end
