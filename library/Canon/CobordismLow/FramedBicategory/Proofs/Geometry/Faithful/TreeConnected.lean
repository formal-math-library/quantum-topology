import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ReachesAbove
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetSurface
import Canon.Lemmas.CobordismLow.FramedFrobenius
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Trees have connected surfaces

Let a monoidal functor read a rotating Frobenius structure in the endomorphisms of the empty
object of the framed bordism bicategory, so that the product, the unit and the pairs reach above
and the counit is connected. Then the value of each connected composite `FramedFrobenius.eval` has
a connected surface, which reaches below as soon as it has a point at the bottom.

## Main results

* `CobordismLow.FramedTwoCell.HasConnectedSurface.eval`
* `CobordismLow.FramedTwoBordism.reachesBelow_of_isPreconnected`
-/

open Set CategoryTheory MonoidalCategory

noncomputable section

namespace CobordismLow

namespace FramedTwoBordism

open FramedSurface

variable {X Y : FramedPoints} {M N P : FramedBordism X Y}

/-- A composite over a nonempty curve has points. -/
theorem IsVertComp.nonempty {S : FramedTwoBordism M N} {T : FramedTwoBordism N P}
    {U : FramedTwoBordism M P} (h : IsVertComp S T U) (hN : N.toSurface.carrier.Nonempty) :
    U.toSurface.carrier.Nonempty := by
  obtain ⟨c, k₁, k₂, hk, -, hTN, -, hUT⟩ := h
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hk
  obtain ⟨q, hq⟩ := hN
  exact ⟨(m, q.2), (hUT _ hm₁).1.2 ((hTN _ hm₂).1.2 ((N.isHeightInvariant.mem_iff m q).1 hq))⟩

/-- A connected 2-bordism with a point at the bottom reaches below. -/
theorem reachesBelow_of_isPreconnected (S : FramedTwoBordism M N)
    (hS : IsPreconnected S.toSurface.carrier) (hM : M.toSurface.carrier.Nonempty) :
    S.toSurface.ReachesBelow := by
  intro p hp a
  obtain ⟨b, hb⟩ := S.exists_bottom
  obtain ⟨q, hq⟩ := hM
  refine ⟨S.toSurface.carrier, subset_rfl, hS, hp, (min a b - 1, q.2), ?_,
    show min a b - 1 < a by linarith [min_le_left a b]⟩
  exact (hb _ (show min a b - 1 < b by linarith [min_le_right a b])).1.2
    ((M.isHeightInvariant.mem_iff _ q).1 hq)

/-- A connected nonempty framed surface is a connected space. -/
theorem connectedSpace_orientation (S : FramedTwoBordism M N)
    (hS : IsPreconnected S.toSurface.carrier) (hne : S.toSurface.carrier.Nonempty) :
    ConnectedSpace S.toSurface.orientation.Space :=
  isConnected_iff_connectedSpace.1 (⟨hne, hS⟩ : IsConnected S.toSurface.carrier)

end FramedTwoBordism

namespace FramedTwoCell

variable {X Y : FramedPoints} {M N P : FramedBordism X Y}

/-- The composite of two classes over a nonempty curve has points. -/
theorem nonempty_of_comp (hN : N.toSurface.carrier.Nonempty) (x : M ⟶ N) (y : N ⟶ P)
    {U : FramedTwoBordism M P} (hU : mk U = x ≫ y) : U.toSurface.carrier.Nonempty := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨T, rfl⟩ := FramedTwoCell.exists_rep y
  obtain ⟨V, hV⟩ := FramedTwoBordism.exists_isVertComp S T
  have h : mk V = mk U := (vcomp_mk hV).symm.trans hU.symm
  obtain ⟨K, -, f, -, ⟨hf, -⟩, -⟩ := mk_eq_mk_iff.1 h
  obtain ⟨q, hq⟩ := hV.nonempty hN
  exact ⟨f q, hf hq⟩

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C) (Φ : C ⥤ EndMonoidal FramedPoints.empty) [Φ.Monoidal]

omit [SymmetricCategory C] in
/-- Whiskering on the right by an object keeps reaching above. -/
theorem ReachesAbove.map_whiskerRight {A B : C} {f : A ⟶ B} (hf : ReachesAbove (Φ.map f))
    (Z : C) : ReachesAbove (Φ.map (f ▷ Z)) := by
  rw [Functor.Monoidal.map_whiskerRight]
  exact (reachesAbove_of_isIso _).comp ((hf.whiskerRight).comp (reachesAbove_of_isIso _))

omit [SymmetricCategory C] in
/-- Whiskering on the left by an object keeps reaching above. -/
theorem ReachesAbove.map_whiskerLeft {A B : C} {f : A ⟶ B} (hf : ReachesAbove (Φ.map f))
    (Z : C) : ReachesAbove (Φ.map (Z ◁ f)) := by
  rw [Functor.Monoidal.map_whiskerLeft]
  exact (reachesAbove_of_isIso _).comp ((hf.whiskerLeft).comp (reachesAbove_of_isIso _))

omit [MonoidalCategory C] [SymmetricCategory C] [Φ.Monoidal] in
/-- The image of an invertible morphism reaches above. -/
theorem reachesAbove_map_of_isIso {A B : C} (f : A ⟶ B) [IsIso f] :
    ReachesAbove (Φ.map f) :=
  reachesAbove_of_isIso _

omit [MonoidalCategory C] [SymmetricCategory C] [Φ.Monoidal] in
/-- Images of composites of morphisms reaching above reach above. -/
theorem ReachesAbove.map_comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : ReachesAbove (Φ.map f)) (hg : ReachesAbove (Φ.map g)) :
    ReachesAbove (Φ.map (f ≫ g)) := by
  rw [Φ.map_comp]
  exact hf.comp hg

variable {F Φ}
variable (hmul : ∀ {p q s : ℤ} (h : p + q = s), ReachesAbove (Φ.map (F.mul h)))
include hmul

/-- A handle reaches above. -/
theorem reachesAbove_handle
    (hpair : ∀ {p q : ℤ} (h : p + q = 2), ReachesAbove (Φ.map (F.pair h))) (a b : ℤ) :
    ReachesAbove (Φ.map (F.handle a b)) :=
  (hpair _).map_comp Φ
    (((reachesAbove_map_of_isIso Φ (F.spin _ _)).map_whiskerRight Φ _).map_comp Φ (hmul _))

/-- The product of handles reaches above. -/
theorem reachesAbove_handlesMul
    (hpair : ∀ {p q : ℤ} (h : p + q = 2), ReachesAbove (Φ.map (F.pair h))) :
    ∀ (l : List (ℤ × ℤ)) {s u : ℤ} (h : 2 * (l.length : ℤ) + s = u),
      ReachesAbove (Φ.map (F.handlesMul l h))
  | [], _, _, _ => reachesAbove_map_of_isIso Φ (eqToHom _)
  | x :: l, _, _, _ =>
    (reachesAbove_handlesMul hpair l rfl).map_comp Φ
      ((reachesAbove_map_of_isIso Φ (λ_ _).inv).map_comp Φ
        (((reachesAbove_handle hmul hpair x.1 x.2).map_whiskerRight Φ _).map_comp Φ (hmul _)))

/-- The rotated product of the legs reaches above. -/
theorem reachesAbove_legsMul (hone : ReachesAbove (Φ.map F.one)) :
    ∀ (ps : List ℤ) (t : Fin ps.length → ℤ), ReachesAbove (Φ.map (F.legsMul ps t))
  | [], _ => hone
  | p :: ps, t =>
    ((reachesAbove_map_of_isIso Φ (F.spin p (t 0))).map_whiskerRight Φ _).map_comp Φ
      (((reachesAbove_legsMul hone ps (t ∘ Fin.succ)).map_whiskerLeft Φ _).map_comp Φ (hmul _))

/-- The value of a connected composite has a connected surface. -/
theorem HasConnectedSurface.eval (hone : ReachesAbove (Φ.map F.one))
    (hpair : ∀ {p q : ℤ} (h : p + q = 2), ReachesAbove (Φ.map (F.pair h)))
    (hcounit : HasConnectedSurface (Φ.map F.counit)) (ps : List ℤ)
    (x : HandleMoves.Params (Fin ps.length)) (h : 2 * (x.handles.length : ℤ) + ps.sum = 2) :
    HasConnectedSurface (Φ.map (F.eval ps x h)) := by
  rw [FramedFrobenius.eval, ← Category.assoc, Φ.map_comp]
  exact ((reachesAbove_legsMul hmul hone ps x.shift).map_comp Φ
    (reachesAbove_handlesMul hmul hpair x.handles h)).comp_hasConnectedSurface hcounit

omit hmul [Φ.Monoidal] in
/-- The value of a connected composite has points, the circle of degree two having some. -/
theorem nonempty_eval (hX : (Φ.obj (F.X 2)).toSurface.carrier.Nonempty) (ps : List ℤ)
    (x : HandleMoves.Params (Fin ps.length)) (h : 2 * (x.handles.length : ℤ) + ps.sum = 2)
    {S : FramedTwoBordism (Φ.obj (F.legsObj ps)) (Φ.obj (𝟙_ C))}
    (hS : mk S = Φ.map (F.eval ps x h)) : S.toSurface.carrier.Nonempty := by
  refine nonempty_of_comp hX (Φ.map (F.legsMul ps x.shift ≫ F.handlesMul x.handles h))
    (Φ.map F.counit) ?_
  rw [hS, FramedFrobenius.eval, ← Category.assoc, Φ.map_comp]

end FramedTwoCell

end CobordismLow
