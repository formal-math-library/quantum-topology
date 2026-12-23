/-
Tests of the category of framed curves.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Comparison
import Canon.Lemmas.FurtherTheorems.NormalTangle.FreeDiagrams
import Canon.Lemmas.FurtherTheorems.NormalTangle.PlaneModel
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Model
import Canon.FurtherTheorems.NormalTangle.Category
import Canon.FurtherTheorems.NormalTangle.Curves.Sanity
import Canon.FurtherTheorems.NormalTangle.Duals.Sanity

/-!
# Properties of the category of framed curves

In `Supplements.TangleCategory k`, where morphisms are isotopy classes of framed tangles,

* every stack of two tangles is their composite, and vertical lines are the identities,
* two tangles side by side are their tensor product, the first factor on the left,
* the mirror image of a tangle is its adjoint,
* a tangle without ends is the identity exactly if it is empty, and it is invertible only then, so a
  circle is not,
* no tangle joins a positive point to a negative one.

Framed tangles in the plane and in space are categories with duals, and these are free on a positive
point.  Let a category with duals be isomorphic to that of framed tangles.

* A stack of tangles of two morphisms is a tangle of the composite, and the same holds for tensor
  products and adjoints.
* Every cup and every crossing of two points is a tangle of the coevaluation or of the braiding, and
  in three and more dimensions any two points have a crossing.
* In three dimensions the braiding of two positive points is not its own inverse, and the mirror
  image of a crossing is no crossing.
* The category is equivalent to every other such category, and the equivalence keeps the tangles.
* The unit has an endomorphism that is not the identity, but only the identity is invertible.

Graded lines are not the category of framed curves.
-/

namespace Supplements.TangleCategory

open Set CategoryTheory MonoidalCategory FurtherTheorems FramedCurves TangleClass

variable {k : ℕ} {a b c d : List Bool}

/-- Every stack of two tangles is their composite. -/
theorem comp_of_isStack {L : FramedCurves k a c} {M : FramedCurves k a b} {N : FramedCurves k b c}
    (h : L.IsStack M N) : (classOf M ≫ classOf N : ofSigns k a ⟶ ofSigns k c) = classOf L :=
  stack_classOf h

/-- Vertical lines are the identity. -/
theorem id_of_isUpright {U : FramedCurves k a a} (h : U.framing.IsUpright univ) :
    𝟙 (ofSigns k a) = classOf U :=
  (classOf_of_isUpright h).symm

/-- Two tangles side by side are their tensor product. -/
theorem tensorHom_of_isBeside {L : FramedCurves k (a ++ c) (b ++ d)} {M : FramedCurves k a b}
    {N : FramedCurves k c d} (h : L.IsBeside M N) :
    (classOf M ⊗ₘ classOf N : ofSigns k a ⊗ ofSigns k c ⟶ ofSigns k b ⊗ ofSigns k d) = classOf L :=
  beside_classOf h

/-- The mirror image of a tangle is its adjoint. -/
theorem dagger_of_isMirror {M : FramedCurves k b a} {N : FramedCurves k a b} (h : M.IsMirror N) :
    ((classOf N)† : ofSigns k b ⟶ ofSigns k a) = classOf M :=
  mirror_classOf h

/-- The first factor of a tensor product stands on the left. -/
theorem point_tensor_point : ofSigns k [true] ⊗ ofSigns k [false] = ofSigns k [true, false] := rfl

/-- The composition is that of the isotopy classes of `FurtherTheorems.FramedCurves.category`. -/
theorem comp_eq_stackClass (x : ofSigns k a ⟶ ofSigns k b) (y : ofSigns k b ⟶ ofSigns k c) :
    x ≫ y = stackClass x y := by
  obtain ⟨-, L, M, N, -, rfl, rfl, h⟩ := (existsUnique_stack x y).exists
  exact (stack_classOf h).trans (stackClass_mk h).symm

/-- A tangle without ends is the identity of the empty row exactly if it is empty. -/
theorem classOf_eq_id_iff {M : FramedCurves k [] []} :
    (classOf M : ofSigns k [] ⟶ ofSigns k []) = 𝟙 (ofSigns k []) ↔ M.carrier = ∅ := by
  obtain ⟨U, hU⟩ := exists_isUpright k []
  have h : U.carrier = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (U.height_pos (hU ⟨x, hx⟩ trivial (-1) trivial).choose).not_ge (by simp)
  rw [id_of_isUpright hU, classOf_eq_iff]
  refine ⟨fun h' => ?_, fun h' => isIsotopic_of_isUpright (fun x => (h'.le x.2).elim) hU⟩
  rw [← not_nonempty_iff_eq_empty, h'.nonempty_iff, h]
  exact not_nonempty_empty

/-- A circle is not the identity of the empty row. -/
theorem classOf_circle_ne :
    (classOf (circle k) : ofSigns k [] ⟶ ofSigns k []) ≠ 𝟙 (ofSigns k []) := by
  rw [Ne, classOf_eq_id_iff]
  exact fun h => not_isIsotopic_circle h (isIsotopic_refl _)

/-- The only invertible tangle without ends is the empty one. -/
theorem eq_id_of_isIso (f : ofSigns k [] ⟶ ofSigns k []) [IsIso f] : f = 𝟙 (ofSigns k []) := by
  obtain ⟨-, L, M, N, -, rfl, hN, h⟩ := (existsUnique_stack f (inv f)).exists
  have hL := (comp_of_isStack h).symm.trans ((congrArg _ hN).trans (IsIso.hom_inv_id _))
  obtain ⟨t, ht, hM, -, h', -⟩ := h
  rw [classOf_eq_id_iff] at hL ⊢
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rcases le_total (x height) t with h1 | h1
  · exact (hL.le ((h' x h1).1.2 hx)).elim
  · exact (M.height_lt_one (hM ⟨x, hx⟩ h1 1 ht.2.le).choose).ne (by simp)

/-- No tangle joins a positive point to a negative one. -/
theorem isEmpty_hom (k : ℕ) : IsEmpty (ofSigns k [true] ⟶ ofSigns k [false]) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨M, -⟩ := exists_classOf f
  exact Bool.noConfusion M.sign_eq

end Supplements.TangleCategory

namespace Supplements.TangleModel

open CategoryTheory MonoidalCategory FurtherTheorems FramedCurves TangleClass TangleCategory

universe v u

variable {k : ℕ} {C : CategoryWithDuals.{v, u} k} {T : TangleModel C} {X Y Z W : C}

/-- Every stack of tangles of two morphisms is a tangle of the composite. -/
theorem map_comp_of_isStack {f : X ⟶ Y} {g : Y ⟶ Z}
    {L : FramedCurves k (T.tangles.obj X).signs (T.tangles.obj Z).signs}
    {M : FramedCurves k (T.tangles.obj X).signs (T.tangles.obj Y).signs}
    {N : FramedCurves k (T.tangles.obj Y).signs (T.tangles.obj Z).signs}
    (hf : T.tangles.map f = classOf M) (hg : T.tangles.map g = classOf N) (h : L.IsStack M N) :
    T.tangles.map (f ≫ g) = classOf L := by
  rw [T.tangles.map_comp, hf, hg]
  exact stack_classOf h

/-- Tangles of two morphisms, side by side, are a tangle of the tensor product. -/
theorem map_tensorHom_of_isBeside {f : X ⟶ Y} {g : Z ⟶ W}
    {L : FramedCurves k (T.tangles.obj (X ⊗ Z)).signs (T.tangles.obj (Y ⊗ W)).signs}
    {M : FramedCurves k (T.tangles.obj X).signs (T.tangles.obj Y).signs}
    {N : FramedCurves k (T.tangles.obj Z).signs (T.tangles.obj W).signs}
    (hf : T.tangles.map f = classOf M) (hg : T.tangles.map g = classOf N) (h : L.IsBeside M N) :
    T.tangles.map (f ⊗ₘ g) = classOf L := by
  let _ := T.monoidal
  obtain ⟨h1, -, h1'⟩ := exists_μ_δ_eq T X Z
  obtain ⟨h2, h2', -⟩ := exists_μ_δ_eq T Y W
  rw [Functor.Monoidal.map_tensor, h1', h2', hf, hg, classOf_tensorHom_comp h h1 h2,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The mirror image of a tangle of a morphism is a tangle of the adjoint. -/
theorem map_dagger_of_isMirror {f : X ⟶ Y}
    {M : FramedCurves k (T.tangles.obj Y).signs (T.tangles.obj X).signs}
    {N : FramedCurves k (T.tangles.obj X).signs (T.tangles.obj Y).signs}
    (hf : T.tangles.map f = classOf N) (h : M.IsMirror N) : T.tangles.map f† = classOf M := by
  rw [T.tangles_dagger, hf]
  exact mirror_classOf h

/-- Every cup with the right ends is a tangle of the coevaluation of a point. -/
theorem map_coevaluation_of_isCup (hX : (T.signs X).length = 1)
    {M : FramedCurves k (T.tangles.obj (𝟙_ C)).signs (T.tangles.obj ((ᘁX : C) ⊗ X)).signs}
    (h : M.IsCup) : T.tangles.map (η_ (ᘁX : C) X) = classOf M := by
  obtain ⟨N, hN, h'⟩ := T.tangles_coevaluation X hX
  have key : ∀ {a b : List Bool} {M N : FramedCurves k a b}, a = [] → M.IsCup → N.IsCup →
      M.IsIsotopic N := by
    rintro _ b M N rfl hM hN
    exact isIsotopic_of_isCup hM hN
  exact hN.trans (classOf_eq_iff.2 (key ((T.tangles_obj _).trans T.signs_tensorUnit) h' h))

/-- Every crossing of two points is a tangle of the braiding. -/
theorem map_braiding_of_isCrossing (hk : 0 < k) (hX : (T.signs X).length = 1)
    (hY : (T.signs Y).length = 1)
    {M : FramedCurves k (T.tangles.obj (X ⊗ Y)).signs (T.tangles.obj (Y ⊗ X)).signs}
    (h : M.IsCrossing) : let _ := C.braidedCategory hk
    T.tangles.map (β_ X Y).hom = classOf M := by
  obtain ⟨N, hN, h'⟩ := T.tangles_braiding hk X Y hX hY
  exact hN.trans (classOf_eq_iff.2 (h'.isIsotopic h))

theorem map_homOf (M : FramedCurves k (T.signs X) (T.signs Y)) :
    T.tangles.map (T.homOf M) ≍ classOf M := by
  have key : ∀ {A B A' B' : TangleCategory k} (hA : A = A') (hB : B = B') (f : A ⟶ B),
      eqToHom hA.symm ≫ f ≫ eqToHom hB ≍ f := by
    rintro A B _ _ rfl rfl f
    simp
  exact (key (T.tangles_obj X) (T.tangles_obj Y) _).symm.trans (heq_of_eq (classes_map_homOf M))

/-- The only invertible tangle without ends is the empty one. -/
theorem eq_id_of_isIso (T : TangleModel C) (f : 𝟙_ C ⟶ 𝟙_ C) (hf : IsIso f) : f = 𝟙 (𝟙_ C) := by
  have key : ∀ {A : TangleCategory k} (_ : A = ofSigns k []) (g : A ⟶ A), IsIso g → g = 𝟙 A := by
    rintro _ rfl g hg
    exact TangleCategory.eq_id_of_isIso g
  have := T.faithful
  exact T.tangles.map_injective ((key ((T.tangles_obj _).trans T.signs_tensorUnit) _
    inferInstance).trans (T.tangles.map_id _).symm)

/-- No morphism leads from a positive point to a negative one. -/
theorem isEmpty_hom (hX : T.signs X = [true]) (hY : T.signs Y = [false]) : IsEmpty (X ⟶ Y) := by
  have key : ∀ {A B : TangleCategory k} (_ : A = ofSigns k [true]) (_ : B = ofSigns k [false]),
      IsEmpty (A ⟶ B) := by
    rintro _ _ rfl rfl
    exact TangleCategory.isEmpty_hom k
  exact ⟨fun f => (key ((T.tangles_obj X).trans hX) ((T.tangles_obj Y).trans hY)).false
    (T.tangles.map f)⟩

end Supplements.TangleModel

namespace FurtherTheorems.TangleModel

open CategoryTheory MonoidalCategory Supplements TangleClass Supplements.TangleModel

universe v u v' u'

variable {k : ℕ} {a b c d : List Bool} {C : CategoryWithDuals.{v, u} k} (T : TangleModel C)

/-- The category of framed tangles is unique: two such categories are equivalent, and the
equivalence keeps the tangles. -/
theorem exists_equivalence {D : CategoryWithDuals.{v', u'} k} (S : TangleModel D) :
    ∃ (e : C ≌ D) (_ : e.functor.Monoidal), C.IsFunctor D e.functor ∧
      e.functor ⋙ S.tangles = T.tangles := by
  refine ⟨.mk (T.functor S) (S.functor T) (S.backIso T).symm (T.backIso S),
    (inferInstance : (T.functor S).Monoidal), T.isFunctor_functor S,
    Functor.hext (fun X => ?_) fun X Y f => ?_⟩
  · exact (S.tangles_obj _).trans ((signs_obj T S X).trans (T.tangles_obj X).symm)
  · obtain ⟨M, rfl⟩ := T.exists_hom rfl rfl f
    have h : (T.functor S).map (T.homOf M) = S.homOf (cast _ M) :=
      carry_homOf (signs_obj T S _) (signs_obj T S _) M
    have key : ∀ {a b a' b' : List Bool} (_ : a = a') (_ : b = b') {M : FramedCurves k a b}
        {N : FramedCurves k a' b'}, M ≍ N → classOf M ≍ classOf N := by
      rintro a b _ _ rfl rfl M _ ⟨⟩
      rfl
    exact ((heq_of_eq (congrArg S.tangles.map h)).trans (map_homOf _)).trans
      ((key (signs_obj T S X) (signs_obj T S Y) (cast_heq _ _)).trans (map_homOf M).symm)

/-- Two tangles can be stacked, and the stack represents the composite. -/
theorem exists_stack (M : FramedCurves k a b) (N : FramedCurves k b c) :
    ∃ L : FramedCurves k a c, (∃ M' N', M.IsIsotopic M' ∧ N.IsIsotopic N' ∧ L.IsStack M' N') ∧
      ∀ {C : CategoryWithDuals.{v, u} k} (T : TangleModel C) {X Y Z : C} (hX : T.signs X = a)
        (hY : T.signs Y = b) (hZ : T.signs Z = c),
        T.hom L hX hZ = T.hom M hX hY ≫ T.hom N hY hZ := by
  obtain ⟨L, M', N', hM, hN, h⟩ := FramedCurves.exists_isStack M N
  refine ⟨L, ⟨M', N', hM, hN, h⟩, fun T X Y Z hX hY hZ => ?_⟩
  rw [hom_eq_iff.2 hM, hom_eq_iff.2 hN, hom_of_isStack h]

/-- Two tangles can be placed side by side, and this represents the tensor product. -/
theorem exists_beside (M : FramedCurves k a b) (N : FramedCurves k c d) :
    ∃ L : FramedCurves k (a ++ c) (b ++ d),
      (∃ M' N', M.IsIsotopic M' ∧ N.IsIsotopic N' ∧ L.IsBeside M' N') ∧
      ∀ {C : CategoryWithDuals.{v, u} k} (T : TangleModel C) {X Y Z W : C} (hX : T.signs X = a)
        (hY : T.signs Y = b) (hZ : T.signs Z = c) (hW : T.signs W = d),
        T.hom L (by rw [T.signs_tensorObj, hX, hZ]) (by rw [T.signs_tensorObj, hY, hW]) =
          T.hom M hX hY ⊗ₘ T.hom N hZ hW := by
  obtain ⟨L, M', N', hM, hN, h⟩ := FramedCurves.exists_isBeside M N
  refine ⟨L, ⟨M', N', hM, hN, h⟩, fun T X Y Z W hX hY hZ hW => ?_⟩
  rw [hom_eq_iff.2 hM, hom_eq_iff.2 hN, hom_of_isBeside h]

/-- Every tangle has a mirror image, which represents the adjoint. -/
theorem exists_mirror (N : FramedCurves k a b) : ∃ M : FramedCurves k b a, M.IsMirror N ∧
    ∀ {C : CategoryWithDuals.{v, u} k} (T : TangleModel C) {X Y : C} (hX : T.signs X = a)
      (hY : T.signs Y = b), T.hom M hY hX = (T.hom N hX hY)† := by
  obtain ⟨M, h⟩ := FramedCurves.exists_isMirror N
  exact ⟨M, h, fun T X Y hX hY => hom_of_isMirror h⟩

/-- A point of any sign has a cup, which represents its coevaluation. -/
theorem exists_cup (k : ℕ) (s : Bool) : ∃ M : FramedCurves k [] [!s, s], M.IsCup ∧
    ∀ {C : CategoryWithDuals.{v, u} k} (T : TangleModel C) {X : C} (hX : T.signs X = [s]),
      T.hom M T.signs_tensorUnit (by simp [T.signs_tensorObj, T.signs_dual, hX]) =
        η_ (ᘁX : C) X := by
  obtain ⟨M, h⟩ : ∃ M : FramedCurves k [] [!s, s], M.IsCup := by
    cases s <;> exact FramedCurves.exists_isCup_not k _
  refine ⟨M, h, fun T X hX => ?_⟩
  obtain ⟨N, hN, h'⟩ := T.exists_isCup X (by simp [hX])
  exact (hom_eq_of_isCup h h' rfl).trans hN

/-- In at least three dimensions two points of any signs have a crossing, which represents their
braiding. -/
theorem exists_crossing (hk : 0 < k) (s t : Bool) : ∃ M : FramedCurves k [s, t] [t, s],
    M.IsCrossing ∧ ∀ {C : CategoryWithDuals.{v, u} k} (T : TangleModel C) {X Y : C}
      (hX : T.signs X = [s]) (hY : T.signs Y = [t]), let _ := C.braidedCategory hk
      T.hom M (by simp [T.signs_tensorObj, hX, hY]) (by simp [T.signs_tensorObj, hX, hY]) =
        (β_ X Y).hom := by
  obtain ⟨M, h⟩ := FramedCurves.exists_isCrossing_of_pos hk s t
  refine ⟨M, h, fun T X Y hX hY => ?_⟩
  obtain ⟨N, hN, h'⟩ := T.exists_isCrossing hk X Y (by simp [hX]) (by simp [hY])
  exact (hom_eq_of_isCrossing h h').trans hN

/-- Framed tangles in the plane are such a category. -/
theorem exists_tangleModel : ∃ C : CategoryWithDuals.{0, 0} 0, Nonempty (TangleModel C) :=
  ⟨plane, ⟨planeModel⟩⟩

/-- Framed tangles in space are such a category. -/
theorem exists_tangleModel_space : ∃ C : CategoryWithDuals.{0, 0} 1, Nonempty (TangleModel C) :=
  ⟨space, ⟨FramedCurves.spaceModel⟩⟩

/-- The category of framed tangles in the plane or in space is free on a positive point. -/
theorem isFreeOn_point (hk : k ≤ 1) : C.IsFreeOn.{v, u, v', u'} (T.signs.symm [true]) :=
  match k with
  | 0 => planeModel.isFreeOn T isFreeOn_plane
  | 1 => FramedCurves.spaceModel.isFreeOn T isFreeOn_space

open Functor.LaxMonoidal in
/-- In three dimensions the braiding of two positive points is not its own inverse. -/
theorem braiding_inv_ne {C : CategoryWithDuals.{v, u} 1} (T : TangleModel C) {X : C}
    (hX : T.signs X = [true]) : let _ := C.braidedCategory one_pos
    (β_ X X).inv ≠ (β_ X X).hom := by
  intro _ h
  obtain ⟨D, Y, hY⟩ := CategoryWithDuals.exists_braiding_ne
  let _ := D.braidedCategory one_pos
  obtain ⟨F, _, hF, e, -⟩ := (T.isFreeOn_point le_rfl D).1 Y
  rw [← hX, Equiv.symm_apply_apply] at e
  have h1 : μ F X X ≫ F.map (β_ X X).hom = (β_ (F.obj X) (F.obj X)).hom ≫ μ F X X :=
    hF.2.2.2.2 one_pos X X
  have h2 : (β_ X X).hom ≫ (β_ X X).hom = 𝟙 _ := by
    nth_rw 1 [← h]
    exact Iso.inv_hom_id _
  have h3 : (β_ (F.obj X) (F.obj X)).hom ≫ (β_ (F.obj X) (F.obj X)).hom = 𝟙 _ := by
    rw [← cancel_mono (μ F X X), Category.assoc, ← h1, ← Category.assoc, ← h1, Category.assoc,
      ← F.map_comp, h2, F.map_id, Category.comp_id, Category.id_comp]
  apply hY
  rw [← cancel_epi (e.hom ⊗ₘ e.hom), BraidedCategory.braiding_naturality_assoc,
    BraidedCategory.braiding_naturality, ← Category.assoc, h3, Category.id_comp, Category.comp_id]

/-- In three dimensions the mirror image of a crossing of two positive points is no crossing. -/
theorem not_isIsotopic_of_isMirror {M N L : FramedCurves 1 [true, true] [true, true]}
    (hM : M.IsCrossing) (h : N.IsMirror M) (hL : L.IsCrossing) : ¬ N.IsIsotopic L := by
  obtain ⟨C, ⟨T⟩⟩ := exists_tangleModel_space
  let _ := C.braidedCategory one_pos
  obtain ⟨X, hX⟩ := T.signs.surjective [true]
  have h1 : T.signs (X ⊗ X) = [true, true] := by simp [T.signs_tensorObj, hX]
  obtain ⟨M', hM', h2⟩ := T.exists_isCrossing one_pos X X (by simp [hX]) (by simp [hX])
  rw [← hom_eq_iff (hX := h1) (hY := h1), hom_of_isMirror (hX := h1) (hY := h1) h,
    hom_eq_of_isCrossing hM h2, hom_eq_of_isCrossing hL h2, hM',
    IsUnitary.dagger_hom (C.isUnitary_braiding one_pos X X)]
  exact T.braiding_inv_ne hX

/-- In three and more dimensions any two points have a crossing, and it is the braiding of these
points in every category of framed tangles. -/
theorem exists_isCrossing_and_forall_map_braiding (hk : 0 < k) (s t : Bool) :
    ∃ M : FramedCurves k [s, t] [t, s], M.IsCrossing ∧
      ∀ (D : CategoryWithDuals.{v, u} k) (T : TangleModel D) (X Y : D), T.signs X = [s] →
        T.signs Y = [t] → let _ := D.braidedCategory hk
        T.tangles.map (β_ X Y).hom ≍ classOf M := by
  refine ⟨_, FramedCurves.isCrossing_crossing (j := ⟨0, hk⟩) s t, fun D T X Y hX hY => ?_⟩
  obtain ⟨N, hN, h⟩ := T.tangles_braiding hk X Y (by simp [hX]) (by simp [hY])
  have key : ∀ {a b : List Bool} {N : FramedCurves k a b}, a = [s, t] → b = [t, s] →
      N.IsCrossing → classOf N ≍ classOf (FramedCurves.crossing ⟨0, hk⟩ true s t) := by
    rintro _ _ N rfl rfl hN
    exact heq_of_eq (classOf_eq_iff.2 (hN.isIsotopic (FramedCurves.isCrossing_crossing s t)))
  exact (heq_of_eq hN).trans (key ((T.tangles_obj _).trans ((T.signs_tensorObj X Y).trans
    (by rw [hX, hY]; rfl))) ((T.tangles_obj _).trans ((T.signs_tensorObj Y X).trans
      (by rw [hX, hY]; rfl))) h)

/-- Graded lines are not the category of framed curves, because their tensor product is
commutative. -/
theorem isEmpty_lines (k : ℕ) : IsEmpty (TangleModel (CategoryWithDuals.lines k)) := by
  refine ⟨fun T => ?_⟩
  let X : DaggerPivotalSanity.GL DaggerPivotalSanity.pOne := T.signs.symm [true]
  let Y : DaggerPivotalSanity.GL DaggerPivotalSanity.pOne := T.signs.symm [false]
  have h : T.signs (X ⊗ Y) = T.signs (Y ⊗ X) :=
    congrArg (fun n => T.signs (⟨n⟩ : DaggerPivotalSanity.GL DaggerPivotalSanity.pOne))
      (add_comm X.as Y.as)
  have h1 := (T.signs_tensorObj X Y).symm.trans (h.trans (T.signs_tensorObj Y X))
  simp [X, Y] at h1

end FurtherTheorems.TangleModel

namespace Supplements.TangleModel

open CategoryTheory MonoidalCategory FurtherTheorems TangleClass

/-- There is a category of framed tangles in the plane, and only the empty tangle without ends is
invertible there. -/
theorem exists_and_eq_id : (∃ C : CategoryWithDuals.{0, 0} 0, Nonempty (TangleModel C)) ∧
    ∀ (C : CategoryWithDuals.{0, 0} 0) (_ : TangleModel C) (f : 𝟙_ C ⟶ 𝟙_ C), IsIso f →
      f = 𝟙 (𝟙_ C) :=
  ⟨FurtherTheorems.TangleModel.exists_tangleModel, fun _ => eq_id_of_isIso⟩

/-- There is a category of framed tangles in the plane, and a tensor product has the points of the
factors there, from left to right. -/
theorem exists_and_signs_tensorObj :
    (∃ C : CategoryWithDuals.{0, 0} 0, Nonempty (TangleModel C)) ∧
      ∀ (C : CategoryWithDuals.{0, 0} 0) (T : TangleModel C) (X Y : C),
        T.signs (X ⊗ Y) = T.signs X ++ T.signs Y :=
  ⟨FurtherTheorems.TangleModel.exists_tangleModel, fun _ => TangleModel.signs_tensorObj⟩

/-- The same holds in space, where the points of a row can also change places. -/
theorem exists_and_signs_tensorObj_space :
    (∃ C : CategoryWithDuals.{0, 0} 1, Nonempty (TangleModel C)) ∧
      ∀ (C : CategoryWithDuals.{0, 0} 1) (T : TangleModel C) (X Y : C),
        T.signs (X ⊗ Y) = T.signs X ++ T.signs Y :=
  ⟨FurtherTheorems.TangleModel.exists_tangleModel_space, fun _ => TangleModel.signs_tensorObj⟩

/-- There is a category of framed tangles in space, and every crossing of two positive points is
their braiding there, but not the inverse of the braiding. -/
theorem exists_and_map_braiding :
    (∃ C : CategoryWithDuals.{0, 0} 1, Nonempty (TangleModel C)) ∧
      ∀ (C : CategoryWithDuals.{0, 0} 1) (T : TangleModel C) (X : C), T.signs X = [true] →
        ∀ M : FramedCurves 1 (T.tangles.obj (X ⊗ X)).signs (T.tangles.obj (X ⊗ X)).signs,
          M.IsCrossing → let _ := C.braidedCategory one_pos
          T.tangles.map (β_ X X).hom = classOf M ∧ T.tangles.map (β_ X X).inv ≠ classOf M := by
  refine ⟨FurtherTheorems.TangleModel.exists_tangleModel_space, fun C T X hX M hM => ?_⟩
  have h1 := congrArg List.length hX
  have h := map_braiding_of_isCrossing one_pos h1 h1 hM
  have := T.faithful
  exact ⟨h, fun h' => T.braiding_inv_ne hX (T.tangles.map_injective (h'.trans h.symm))⟩

end Supplements.TangleModel
