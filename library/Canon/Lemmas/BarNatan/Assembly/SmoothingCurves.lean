/-
The curves of a smoothing, and renamings of its loops seen on them.
-/
import Canon.Lemmas.BarNatan.Assembly.Curves
import Canon.Lemmas.BarNatan.MovieSameCurveNat

/-!
# The curves of a smoothing

The arcs and loops of a smoothing form a set of curves.  Two smoothings that differ by a renaming
of their loops have the same curves, and the renaming is determined by the bijection of the curves.
The curves of a smoothing composed by a planar arc diagram are those of the diagram and of the
smoothings in its holes, identified along the seams.

## Main definitions and results

* `BarNatan.Smoothing.Curve`: the curves of a smoothing.
* `BarNatan.Smoothing.Iso.curve`: a renaming of the loops on the curves.
* `BarNatan.Smoothing.exists_iso`: a bijection of the curves that keeps the ends is a renaming.
* `BarNatan.ArcDiagram.smoothingJoint`: the curves of a composed smoothing.
-/

namespace BarNatan

namespace Smoothing

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- The curves of a smoothing: its arcs, named by either end, and its loops. -/
abbrev Curve (O : Smoothing k) : Type := Curves O.toArcDiagram.pair O.Loop

/-- The curve of a smoothing that ends at a boundary point. -/
abbrev endCurve (O : Smoothing k) (q : Fin k) : O.Curve := Curves.thru (Sum.inl q)

theorem Curve.exists_rep (c : O.Curve) :
    (∃ q, O.endCurve q = c) ∨ ∃ l : O.Loop, Curves.closed l = c := by
  rcases Curves.exists_rep c with ⟨q | y, rfl⟩ | h
  · exact Or.inl ⟨q, rfl⟩
  · exact y.1.elim0
  · exact Or.inr h

/-- A renaming of the loops, on the curves. -/
def Iso.curve (a : O.Iso O') : O.Curve → O'.Curve :=
  Curves.lift Curves.thru (fun l => Curves.closed (a.loop l)) (by
    rintro (q | y)
    · exact (congrArg (fun q => O'.endCurve q) (a.pair_eq q)).trans
        (Curves.thru_apply (a := O'.toArcDiagram.pair) (Sum.inl q))
    · exact y.1.elim0)

@[simp] theorem Iso.curve_endCurve (a : O.Iso O') (q : Fin k) :
    a.curve (O.endCurve q) = O'.endCurve q := rfl

@[simp] theorem Iso.curve_closed (a : O.Iso O') (l : O.Loop) :
    a.curve (Curves.closed l) = Curves.closed (a.loop l) := rfl

theorem Iso.curve_refl (c : O.Curve) : (Iso.refl O).curve c = c := by
  rcases c.exists_rep with ⟨q, rfl⟩ | ⟨l, rfl⟩ <;> rfl

theorem Iso.curve_trans (a : O.Iso O') (b : O'.Iso O'') (c : O.Curve) :
    (a.trans b).curve c = b.curve (a.curve c) := by
  rcases c.exists_rep with ⟨q, rfl⟩ | ⟨l, rfl⟩ <;> rfl

theorem Iso.curve_symm_curve (a : O.Iso O') (c : O.Curve) : a.symm.curve (a.curve c) = c := by
  rcases c.exists_rep with ⟨q, rfl⟩ | ⟨l, rfl⟩
  · rfl
  · exact congrArg Curves.closed (a.loop.symm_apply_apply l)

/-- A renaming of the loops is determined by its effect on the curves. -/
theorem Iso.ext_curve {a b : O.Iso O'} (h : ∀ c, a.curve c = b.curve c) : a = b :=
  Iso.ext (Equiv.ext fun l => Curves.closed_injective (h (Curves.closed l)))

/-- **A bijection of the curves that keeps the ends is a renaming of the loops.** -/
theorem exists_iso (f : O.Curve → O'.Curve) (hf : Function.Bijective f)
    (hq : ∀ q, f (O.endCurve q) = O'.endCurve q) : ∃ a : O.Iso O', ∀ c, a.curve c = f c := by
  have hφ : ∀ x, f (Curves.thru x) = Curves.thru x := by
    rintro (q | y)
    · exact hq q
    · exact y.1.elim0
  obtain ⟨π, hπ⟩ := Curves.exists_equiv hf hφ Function.surjective_id
  refine ⟨⟨fun q => Sum.inl_injective (Curves.map_pair hφ O'.toArcDiagram.pair_pair
    Function.injective_id O.toArcDiagram.pair_ne (Sum.inl q)), π⟩, fun c => ?_⟩
  rcases c.exists_rep with ⟨q, rfl⟩ | ⟨l, rfl⟩
  · exact (hq q).symm
  · exact (hπ l).symm

end Smoothing

namespace ArcDiagram

variable {k : ℕ} {ι : Type} {ks : ι → ℕ} [Fintype ι] [DecidableEq ι]

/-- The curves of a smoothing composed by a planar arc diagram `D`: those of `D` and of the
smoothings in its holes. -/
def smoothingJoint (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (O : ∀ i, Smoothing (ks i)) :
    Joint D (fun i => (O i).toArcDiagram) (fun i => (O i).Loop) (D.smoothing O).toArcDiagram.pair
      (D.smoothing O).Loop where
  inc := Sum.elim (fun q => Sum.inl (Sum.inl q)) fun y => y.1.elim0
  inc_injective := by
    rintro (q | y) (q' | y') h
    · exact congrArg Sum.inl (Sum.inl_injective (Sum.inl_injective h))
    · exact y'.1.elim0
    · exact y.1.elim0
    · exact y.1.elim0
  seam_inc := by
    rintro (q | y)
    · rfl
    · exact y.1.elim0
  exists_inc := fun z hz => by
    obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq hz
    exact ⟨Sum.inl q, rfl⟩
  inc_pair := by
    rintro (q | y)
    · exact (congrArg (fun q => Sum.inl (Sum.inl q)) (hD.smoothing_pair O q)).trans
        (through_inl_inl D O q).symm
    · exact y.1.elim0
  label := Equiv.sumAssoc _ _ _

end ArcDiagram

end BarNatan
