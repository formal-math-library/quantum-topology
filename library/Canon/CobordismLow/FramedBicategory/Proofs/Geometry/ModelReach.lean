import Canon.CobordismLow.Framed.TensorFunctor
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ObjectsReached
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Reach

/-!
# Values of words and sentences in the framed bordism bicategory

In a symmetric monoidal structure whose unit is the empty object and whose product is disjoint
union, the value of a word is the sum of standard points it names. An assignment of framed
bordisms to sentences which respects composition and disjoint union, sends the structure symbols
to arcs over the structural bijections and reaches the evaluation and every turned coevaluation
reaches every framed bordism out of the empty object.

## Main results

* `CobordismLow.FramedPoints.eval_eq_wordPoints`: values of words.
* `CobordismLow.FramedBordism.exists_sentence_iso`: values of sentences out of the unit.
-/

open CategoryTheory Bicategory Canon SymmetricMonoidalComputad
open Canon.Bord2.Oriented (Point)

noncomputable section

namespace CobordismLow

namespace FramedPoints

open SymmetricMonoidalBicategoryData in
/-- The value of a word is the sum of the standard points it names. -/
theorem eval_eq_wordPoints [SymmetricMonoidalBicategoryData FramedPoints]
    (hunit : (unit : FramedPoints) = empty)
    (htensor : ∀ X Y : FramedPoints, tensorObj X Y = X.disjUnion Y) {obj : Point → FramedPoints}
    (hobj : ∀ p, obj p = standardPoint p) : ∀ w : Word Point, w.eval obj = wordPoints w
  | .unit => hunit
  | .of p => hobj p
  | .tensor a b => (htensor _ _).trans (congrArg₂ disjUnion
      (eval_eq_wordPoints hunit htensor hobj a) (eval_eq_wordPoints hunit htensor hobj b))

end FramedPoints

namespace FramedBordism

variable {H : Word Point → Word Point → Type} {W : Word Point → FramedPoints}
  (V : ∀ {a b}, Sentence H a b → (W a ⟶ W b))

/-- An assignment of bordisms to sentences which respects composition and disjoint union, sends
the structure symbols to arcs over the structural bijections and reaches the elbows reaches every
bordism out of the unit. -/
theorem exists_sentence_iso (hW : ∀ w, W w = FramedPoints.wordPoints w)
    (hid : ∀ a, Nonempty (V (.id a) ≅ 𝟙 (W a)))
    (hcomp : ∀ {a b c} (f : Sentence H a b) (g : Sentence H b c),
      Nonempty (V (.comp f g) ≅ V f ≫ V g))
    (htensor : ∀ {a b a' b'} (f : Sentence H a a') (g : Sentence H b b'),
      HEq (V (.tensor f g)) (FramedPoints.sumHom (V f) (V g)))
    (hassoc : ∀ a b c, ∃ e : (W (.tensor (.tensor a b) c)).Bijection (W (.tensor a (.tensor b c))),
      (∀ u ∈ (W a).carrier, e.toFun (pointTag 0 (pointTag 0 u)) = pointTag 0 u) ∧
      (∀ u ∈ (W b).carrier, e.toFun (pointTag 0 (pointTag 1 u)) = pointTag 1 (pointTag 0 u)) ∧
      (∀ u ∈ (W c).carrier, e.toFun (pointTag 1 u) = pointTag 1 (pointTag 1 u)) ∧
      Nonempty (V (.assoc a b c) ≅ arcs e) ∧ Nonempty (V (.assocInv a b c) ≅ arcs e.symm))
    (hleft : ∀ a, ∃ e : (W (.tensor .unit a)).Bijection (W a),
      (∀ u ∈ (W a).carrier, e.toFun (pointTag 1 u) = u) ∧
      Nonempty (V (.leftUnitor a) ≅ arcs e) ∧ Nonempty (V (.leftUnitorInv a) ≅ arcs e.symm))
    (hright : ∀ a, ∃ e : (W a).Bijection (W (.tensor a .unit)),
      (∀ u ∈ (W a).carrier, e.toFun u = pointTag 0 u) ∧
      Nonempty (V (.rightUnitor a) ≅ arcs e) ∧ Nonempty (V (.rightUnitorInv a) ≅ arcs e.symm))
    (hbraid : ∀ a b, ∃ e : (W (.tensor a b)).Bijection (W (.tensor b a)),
      (∀ u ∈ (W a).carrier, e.toFun (pointTag 0 u) = pointTag 1 u) ∧
      (∀ u ∈ (W b).carrier, e.toFun (pointTag 1 u) = pointTag 0 u) ∧
      Nonempty (V (.braiding a b) ≅ arcs e))
    (hev : ∃ (s : Sentence H (.tensor (.of .plus) (.of .minus)) .unit)
      (N : FramedModel.pairEnd ⟶ FramedPoints.empty),
      HEq (V s) N ∧ Nonempty (N ≅ FramedModel.ev))
    (hstate : ∀ n : ℤ, ∃ (s : Sentence H .unit (.tensor (.of .plus) (.of .minus)))
      (N : FramedPoints.empty ⟶ FramedModel.pairEnd),
      HEq (V s) N ∧ Nonempty (N ≅ FramedModel.stateTurn n))
    {w : Word Point} (k : W .unit ⟶ W w) : ∃ s, Nonempty (V s ≅ k) := by
  obtain rfl : W = FramedPoints.wordPoints := funext hW
  refine IsReachClass.all_out_of_empty (R := fun {a b} M ↦ ∃ s : Sentence H a b,
    Nonempty (V s ≅ M)) ?_ k
  refine ⟨?_, ?_, ?_, fun a ↦ ⟨.id a, hid a⟩, ?_, ?_, ?_, ?_, fun n ↦ ?_, ?_⟩
  · rintro a b M N ⟨i⟩ ⟨s, ⟨j⟩⟩
    exact ⟨s, ⟨j ≪≫ i⟩⟩
  · rintro a b c M N ⟨s, ⟨i⟩⟩ ⟨t, ⟨j⟩⟩
    obtain ⟨h⟩ := hcomp s t
    exact ⟨.comp s t, ⟨h ≪≫ FramedPoints.horizIso i j⟩⟩
  · rintro a b a' b' M N ⟨s, ⟨i⟩⟩ ⟨t, ⟨j⟩⟩
    exact ⟨.tensor s t, ⟨eqToIso (eq_of_heq (htensor s t)) ≪≫
      FramedTwoCell.disjUnionIso i j⟩⟩
  · intro a b c e h₀ h₁ h₂
    obtain ⟨e', g₀, g₁, g₂, hi, hj⟩ := hassoc a b c
    obtain rfl : e = e' := FramedPoints.Bijection.ext_toFun fun x hx ↦ by
      rcases FramedPoints.mem_carrier_disjUnion.1 hx with ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
      · rcases FramedPoints.mem_carrier_disjUnion.1 hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · rw [h₀ u hu, g₀ u hu]
        · rw [h₁ u hu, g₁ u hu]
      · rw [h₂ u hu, g₂ u hu]
    exact ⟨⟨_, hi⟩, _, hj⟩
  · intro a e h
    obtain ⟨e', g, hi, hj⟩ := hleft a
    obtain rfl : e = e' := FramedPoints.Bijection.ext_toFun fun x hx ↦ by
      rcases FramedPoints.mem_carrier_disjUnion.1 hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact absurd hu (Finset.notMem_empty u)
      · rw [h u hu, g u hu]
    exact ⟨⟨_, hi⟩, _, hj⟩
  · intro a e h
    obtain ⟨e', g, hi, hj⟩ := hright a
    obtain rfl : e = e' := FramedPoints.Bijection.ext_toFun fun x hx ↦ by rw [h x hx, g x hx]
    exact ⟨⟨_, hi⟩, _, hj⟩
  · intro a b e h₀ h₁
    obtain ⟨e', g₀, g₁, hi⟩ := hbraid a b
    obtain ⟨e'', k₀, k₁, hj⟩ := hbraid b a
    obtain rfl : e = e' := FramedPoints.Bijection.ext_toFun fun x hx ↦ by
      rcases FramedPoints.mem_carrier_disjUnion.1 hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · rw [h₀ u hu, g₀ u hu]
      · rw [h₁ u hu, g₁ u hu]
    obtain rfl : e'' = e.symm := FramedPoints.Bijection.ext_toFun fun x hx ↦ by
      rcases FramedPoints.mem_carrier_disjUnion.1 hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · rw [k₀ u hu, ← h₁ u hu, e.symm_toFun_toFun
          (FramedPoints.pointTag_one_mem_iff.2 hu)]
      · rw [k₁ u hu, ← h₀ u hu, e.symm_toFun_toFun
          (FramedPoints.pointTag_zero_mem_iff.2 hu)]
    exact ⟨⟨_, hi⟩, _, hj⟩
  · obtain ⟨s, N, hs, ⟨i⟩⟩ := hstate n
    exact ⟨s, ⟨eqToIso (eq_of_heq hs) ≪≫ i⟩⟩
  · obtain ⟨s, N, hs, ⟨i⟩⟩ := hev
    exact ⟨s, ⟨eqToIso (eq_of_heq hs) ≪≫ i⟩⟩

end FramedBordism

end CobordismLow
