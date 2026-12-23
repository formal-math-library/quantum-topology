import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.Picard.RigidifiedKernel

/-!
# Families of line bundles of one degree modulo the line bundles of the base

For a scheme `X` over `B` with a section `x`, the functor `Pic^d` takes a `B`-scheme `S` to the
rigidified line bundles on `X ×_B S` that have degree `d` on each fibre.  These are the classes of
all line bundles of degree `d` on each fibre modulo the inverse images of the line bundles on `S`,
which is the form in Milne, *Abelian Varieties*, III.1.

## Main results

* `AlgebraicGeometry.HasFibreDegree.of_quotient_eq`: the degree depends only on the class.
* `AlgebraicGeometry.picardDegreeEquiv`: `Pic^d` as classes modulo those of the base.
* `AlgebraicGeometry.picardDegreeEquiv_map`: the bijection is natural.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace AlgebraicGeometry

open Scheme FurtherNotions

variable {B : Scheme.{u}} {X S T : Over B} {d : ℤ}

/-- The classes of line bundles on `X ×_B S` modulo the inverse images of those on `S`. -/
abbrev RelativeLineClass (X S : Over B) : Type (u + 1) :=
  (X ⊗ S).left.LineClass ⧸ (LineClass.pullback (snd X S).left).range

/-- Line bundles that differ by one of the base have the same degrees on the fibres. -/
theorem HasFibreDegree.of_quotient_eq {L M : (X ⊗ S).left.Modules} {hL : L.IsInvertible}
    {hM : M.IsInvertible} (h : (LineClass.mk L hL : RelativeLineClass X S) = LineClass.mk M hM)
    (hd : HasFibreDegree L d) : HasFibreDegree M d := fun K _ b s ↦ by
  obtain ⟨c, hc⟩ := QuotientGroup.eq.1 h
  have e : (X ◁ s).left ≫ (snd X S).left = (snd X (Over.mk b)).left ≫ s.left := by
    rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
  have h₀ : LineClass.pullback s.left c = 1 :=
    LineClass.eq_one_of_subsingleton (X := Spec (CommRingCat.of K)) _
  have h₁ := congrArg (LineClass.pullback (X ◁ s).left) hc
  rw [LineClass.pullback_pullback, e, ← LineClass.pullback_pullback, h₀, map_one, map_mul,
    map_inv] at h₁
  obtain ⟨i⟩ := LineClass.mk_eq_mk_iff.1 (inv_mul_eq_one.1 h₁.symm)
  exact (hd K b s).of_iso i

/-- A class modulo the base is restricted along a map of bases. -/
def RelativeLineClass.map (f : T ⟶ S) : RelativeLineClass X S →* RelativeLineClass X T :=
  QuotientGroup.map _ _ (LineClass.pullback (X ◁ f).left) (by
    rintro _ ⟨c, rfl⟩
    refine ⟨LineClass.pullback f.left c, ?_⟩
    rw [LineClass.pullback_pullback, LineClass.pullback_pullback, ← Over.comp_left,
      ← Over.comp_left, whiskerLeft_snd])

/-- The classes modulo the base that have degree `d` on each fibre. -/
def degreeClasses (X S : Over B) (d : ℤ) : Set (RelativeLineClass X S) :=
  {a | ∃ (L : (X ⊗ S).left.Modules) (hL : L.IsInvertible),
    (LineClass.mk L hL : RelativeLineClass X S) = a ∧ HasFibreDegree L d}

variable (x : 𝟙_ (Over B) ⟶ X)

/-- A rigidified class is determined by its class modulo the base. -/
theorem injective_lineClass_quotient : Function.Injective fun c : (rigidifiedPicard x).obj (op S) ↦
    (RigidifiedPicard.lineClass c : RelativeLineClass X S) := fun a b h ↦ by
  obtain ⟨c, hc⟩ := QuotientGroup.eq.1 h
  have h₁ := congrArg (LineClass.pullback (sectionAlong x S).left) hc
  have ha := (RigidifiedPicard.exists_lineClass_eq_iff _).1 ⟨a, rfl⟩
  have hb := (RigidifiedPicard.exists_lineClass_eq_iff _).1 ⟨b, rfl⟩
  rw [LineClass.pullback_pullback, sectionAlong_snd, LineClass.pullback_id, map_mul, map_inv, ha,
    hb, inv_one, one_mul] at h₁
  rw [h₁, map_one] at hc
  exact RigidifiedPicard.lineClass_injective (inv_mul_eq_one.1 hc.symm)

/-- Every class modulo the base has a rigidified representative. -/
theorem surjective_lineClass_quotient : Function.Surjective
    fun c : (rigidifiedPicard x).obj (op S) ↦
      (RigidifiedPicard.lineClass c : RelativeLineClass X S) := fun a ↦ by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  let b := LineClass.pullback (snd X S).left (LineClass.pullback (sectionAlong x S).left a)
  obtain ⟨c, hc⟩ := (RigidifiedPicard.exists_lineClass_eq_iff (x := x) (a * b⁻¹)).2 (by
    rw [map_mul, map_inv, LineClass.pullback_pullback (sectionAlong x S).left (snd X S).left,
      sectionAlong_snd, LineClass.pullback_id, mul_inv_cancel])
  refine ⟨c, QuotientGroup.eq.2 ⟨LineClass.pullback (sectionAlong x S).left a, ?_⟩⟩
  rw [hc, mul_inv_rev, inv_inv, inv_mul_cancel_right]

variable (S d)

/-- **`Pic^d` modulo the base.**  The rigidified line bundles of degree `d` on each fibre are the
classes of all line bundles of degree `d` on each fibre modulo those of the base. -/
def picardDegreeEquiv : (picardDegreeFunctor x d).obj (op S) ≃ degreeClasses X S d :=
  .ofBijective (fun c ↦ ⟨RigidifiedPicard.lineClass c.1, by
    obtain ⟨L, h, hL⟩ := c.2
    exact ⟨L.bundle.1, L.bundle.2, by rw [h]; rfl, hL⟩⟩)
    ⟨fun a b h ↦ Subtype.ext (injective_lineClass_quotient x (congrArg Subtype.val h)), by
      rintro ⟨_, L, hL, rfl, hd⟩
      obtain ⟨c, hc⟩ := surjective_lineClass_quotient x (LineClass.mk L hL : RelativeLineClass X S)
      obtain ⟨M, rfl⟩ := Quotient.exists_rep c
      exact ⟨⟨_, M, rfl, hd.of_quotient_eq hc.symm⟩, Subtype.ext hc⟩⟩

variable {S d}

/-- The bijection is natural in the base. -/
theorem picardDegreeEquiv_map (f : T ⟶ S) (c : (picardDegreeFunctor x d).obj (op S)) :
    (picardDegreeEquiv T d x ((picardDegreeFunctor x d).map f.op c) : RelativeLineClass X T) =
      RelativeLineClass.map f (picardDegreeEquiv S d x c) :=
  congrArg _ (RigidifiedPicard.lineClass_map f c.1)

end AlgebraicGeometry

end
