import Canon.Lemmas.FurtherNotions.DerivedSchemes.ElementsPrestack
import Canon.Lemmas.FurtherNotions.DerivedSchemes.FormalLineOpens
import Mathlib.Order.Filter.Germ.Basic

/-!
# Germs of sequences of functions

The sequences of elements of `π₀ A`, up to finitely many terms, are the points over `A` of a
derived stack.

## Main definitions and results

* `DerivedGeometry.sequenceGerms k`: the functor of germs of sequences.
* `DerivedGeometry.isDerivedStack_sequenceGerms`: they form a derived stack.
-/

universe u

open CategoryTheory SSet InfinityCat Filter

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The *germs of sequences* of elements of an algebra: the sequences, up to finitely many terms. -/
def sequenceGerms : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj R := ULift.{u + 1} (Germ (atTop : Filter ℕ) R)
  map φ := ↾fun g ↦ ⟨g.down.map φ.hom⟩
  map_comp f g := by
    ext x
    exact (Germ.map_map g.hom f.hom x.down).symm

variable {k} {R : CommAlgCat.{u} k}

/-- The germ of a sequence. -/
abbrev sequenceGerm (a : ℕ → R) : (sequenceGerms k).obj R :=
  ⟨(a : Germ atTop R)⟩

/-- Every germ is that of a sequence. -/
theorem exists_sequenceGerm (x : (sequenceGerms k).obj R) : ∃ a : ℕ → R, x = sequenceGerm a := by
  obtain ⟨x⟩ := x
  induction x using Germ.inductionOn with
  | _ a => exact ⟨a, rfl⟩

/-- Sequences have one germ when they agree from some term on. -/
theorem sequenceGerm_eq_iff {a b : ℕ → R} :
    sequenceGerm a = sequenceGerm b ↔ ∀ᶠ n in atTop, a n = b n :=
  ULift.down_injective.eq_iff.symm.trans Germ.coe_eq

/-- Maps of algebras act on the terms. -/
theorem map_sequenceGerm {S : CommAlgCat.{u} k} (φ : R ⟶ S) (a : ℕ → R) :
    (sequenceGerms k).map φ (sequenceGerm a) = sequenceGerm fun n ↦ φ.hom (a n) :=
  rfl

/-- **The germs of sequences form a derived stack.** -/
theorem isDerivedStack_sequenceGerms :
    IsDerivedStack (FurtherNotions.elementsPrestack (sequenceGerms k)).obj := by
  refine isDerivedStack_nerveElements (areNaturallyEquivalent_refl _)
    (fun n A B π hπ ↦ ⟨fun x y h ↦ ?_, fun b ↦ ?_⟩) fun G hG x hx ↦ ?_
  · obtain ⟨a, rfl⟩ := exists_sequenceGerm x
    obtain ⟨a', rfl⟩ := exists_sequenceGerm y
    refine sequenceGerm_eq_iff.2 ((eventually_all.2 fun i ↦
      sequenceGerm_eq_iff.1 (congrFun h i)).mono fun n hn ↦ hπ.1 (funext hn))
  · choose a ha using fun i ↦ exists_sequenceGerm (b i)
    choose c hc using fun n ↦ hπ.2 fun i ↦ a i n
    exact ⟨sequenceGerm c, funext fun i ↦ (sequenceGerm_eq_iff.2 (.of_forall fun n ↦
      congrFun (hc n) i)).trans (ha i).symm⟩
  · obtain ⟨b, rfl⟩ := exists_sequenceGerm x
    have hinj : Function.Injective (conerveAugmentation G).hom :=
      RingHom.FaithfullyFlat.injective hG.faithfullyFlat
    choose! a ha using fun n ↦ FurtherNotions.exists_of_isEtaleConerve hG (b n)
    refine ⟨sequenceGerm a, sequenceGerm_eq_iff.2 ((sequenceGerm_eq_iff.1 hx).mono ha),
      fun y hy ↦ ?_⟩
    obtain ⟨a', rfl⟩ := exists_sequenceGerm y
    exact sequenceGerm_eq_iff.2 (((sequenceGerm_eq_iff.1 hy).and (sequenceGerm_eq_iff.1 hx)).mono
      fun n hn ↦ hinj (hn.1.trans (ha n hn.2).symm))

end DerivedGeometry
