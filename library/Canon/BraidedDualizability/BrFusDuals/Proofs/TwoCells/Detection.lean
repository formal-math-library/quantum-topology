/-
Invertible 2-morphisms of the bicategory of labelled 2-morphisms, detected on objects.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Cover
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.ThreePoints

/-!
# Invertible endomorphisms of labelled 2-morphisms

An endomorphism of a labelled 2-morphism of `BrFus` is invertible as soon as its functor reaches
every simple object up to isomorphism. So it is when it has a section, when it is an endomorphism
of a loop at the product of the two objects through which all points factor, and when a covering
2-morphism factors through it.

* `TwoCells.isIso_threeMor_of_surjective`: the criterion on objects.
* `TwoCells.isIso_of_comp_eq_id`, `TwoCells.isIso_of_points`, `TwoCells.exists_cover_isIso`: its
  three forms.
-/

universe u v w w' u'

namespace BraidedDualizability.TwoCells

open CategoryTheory Bicategory MonoidalCategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace
open Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A} {X Y : S.Obj}
  {B : Type u'} [Bicategory.{w, w'} B] {K : Comparison (isComplete_oneHom P X Y) B}
  {i j : (twoLabels P X Y).Bicat K} {f g h : i ⟶ j}

/-- The classes of two functors compose to that of their composite. -/
theorem threeMor_comp (F : S.Three ((twoLabels P X Y).label K f) ((twoLabels P X Y).label K g))
    (G : S.Three ((twoLabels P X Y).label K g) ((twoLabels P X Y).label K h)) :
    threeMor P K F ≫ threeMor P K G =
      threeMor P K (f := f) (g := h) ⟨F.1 ≫ G.1, S.three_comp F.2 G.2⟩ :=
  (twoLabels P X Y).cellHom_injective K (threeClass_comp P F G)

/-- Two functors have one class exactly when they are isomorphic. -/
theorem threeMor_eq_iff
    (F G : S.Three ((twoLabels P X Y).label K f) ((twoLabels P X Y).label K g)) :
    threeMor P K F = threeMor P K G ↔ Nonempty (F.1 ≅ G.1) :=
  ⟨fun e => (threeClass_eq_iff P F G).1 (congrArg ((twoLabels P X Y).cellHom K) e),
    fun e => (twoLabels P X Y).cellHom_injective K ((threeClass_eq_iff P F G).2 e)⟩

/-- The class of the forward functor of an equivalence in `S` is invertible. -/
theorem isIso_threeMor_of_equivalence
    {F : S.Three ((twoLabels P X Y).label K f) ((twoLabels P X Y).label K g)}
    {e : Bicategory.Equivalence ((twoLabels P X Y).label K f).1 ((twoLabels P X Y).label K g).1}
    (he : e.hom = F.1) (hinv : S.three e.inv) : IsIso (threeMor P K F) := by
  refine ⟨threeMor P K (f := g) (g := f) ⟨e.inv, hinv⟩, ?_, ?_⟩
  · rw [threeMor_comp, ← threeMor_id, threeMor_eq_iff]
    exact ⟨eqToIso (by rw [he]) ≪≫ e.unit.symm⟩
  · rw [threeMor_comp, ← threeMor_id, threeMor_eq_iff]
    exact ⟨eqToIso (by rw [he]) ≪≫ e.counit⟩

variable (hS : S.IsBrFus)

include hS

/-- The class of an endofunctor that reaches every simple object up to isomorphism is
invertible. -/
theorem isIso_threeMor_of_surjective
    (F : S.Three ((twoLabels P X Y).label K f) ((twoLabels P X Y).label K f))
    (h : ∀ m, Simple m → ∃ x, Nonempty (F.1.toHom.toBimoduleFunctor.toFunctor.obj x ≅ m)) :
    IsIso (threeMor P K F) := by
  obtain ⟨e, he, hinv⟩ := exists_equivalence_of_surjective hS F h
  exact isIso_threeMor_of_equivalence he hinv

/-- An endomorphism with a section is invertible. -/
theorem isIso_of_comp_eq_id (s z : f ⟶ f) (h : s ≫ z = 𝟙 f) : IsIso z := by
  obtain ⟨G, rfl⟩ := exists_threeMor_eq s
  obtain ⟨F, rfl⟩ := exists_threeMor_eq z
  exact isIso_threeMor_of_surjective hS F fun y _ =>
    ⟨_, iso_obj_of_threeMor_comp (H := ⟨𝟙 _, S.three_id ((twoLabels P X Y).label K f).2⟩)
      (h.trans (threeMor_id f).symm) y⟩

variable {W : BrTensCat k} (π : BrTensCat.Product X.1 Y.1.bop W)

/-- An endomorphism of a loop at the product of the two objects through which all points factor
is invertible. -/
theorem isIso_of_points {f : base π hS K ⟶ base π hS K} (z : f ⟶ f)
    (h : ∀ t : 𝟙 (base π hS K) ⟶ f, ∃ l, l ≫ z = t) : IsIso z := by
  obtain ⟨F, rfl⟩ := exists_threeMor_eq z
  obtain ⟨e, he, hinv⟩ := exists_equivalence_of_lifts hS
    (M := (twoLabels P X Y).label K f) F fun t => by
    obtain ⟨l, hl⟩ := h (threeMor P K (f := 𝟙 (base π hS K)) (g := f) t)
    obtain ⟨L, rfl⟩ := exists_threeMor_eq l
    rw [threeMor_comp] at hl
    exact ⟨L, (threeMor_eq_iff (f := 𝟙 (base π hS K)) (g := f) _ t).1 hl⟩
  exact isIso_threeMor_of_equivalence he hinv

/-- Some 2-morphism out of the product of the two objects covers all 2-morphisms out of `D`: an
endomorphism through which its whiskered counit factors is invertible. -/
theorem exists_cover_isIso (D : (twoLabels P X Y).Bicat K) :
    ∃ Q : base π hS K ⟶ D, ∀ (G : D ⟶ base π hS K) (ε : G ≫ Q ⟶ 𝟙 D),
      (∃ s, s ≫ Q ◁ ε ≫ (Bicategory.rightUnitor Q).hom = 𝟙 Q) →
        ∀ {E : (twoLabels P X Y).Bicat K} {M : D ⟶ E} (z : M ⟶ M) (l : G ≫ Q ≫ M ⟶ M),
          l ≫ z = (Bicategory.associator G Q M).inv ≫ ε ▷ M ≫
            (Bicategory.leftUnitor M).hom → IsIso z := by
  obtain ⟨Q, hQ⟩ := exists_cover π hS D
  refine ⟨Q, fun G ε hs {E M} z l hl => ?_⟩
  obtain ⟨Z, rfl⟩ := exists_threeMor_eq z
  exact isIso_threeMor_of_surjective hS Z fun m _ => hQ G ε hs Z l hl m

end BraidedDualizability.TwoCells
