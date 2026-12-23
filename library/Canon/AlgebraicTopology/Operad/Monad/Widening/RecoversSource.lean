import Canon.AlgebraicTopology.Operad.Monad.Sanity

universe u v
open scoped BigOperators
open scoped BigOperators Classical

namespace Operad.Data

/-- For an operad (the print's regime), `pointOrUnit` gives the entries of May's `sᵢ`: at `true`
the point `∗` of `C(0)`, at `false` a two-sided unit for `γ` (the unit of Definition 1.1).
See more: May, The Geometry of Iterated Loop Spaces, §2, Notations 2.3.
Catalogue: ht-not-basepoint-insertion-maps-of-an-operad. -/
theorem pointOrUnit_of_operad (C : Operad.{v}) :
    (∀ c : C.ops 0, C.pointOrUnit true = c) ∧
      (∀ {k : ℕ} (c : C.ops k), C.comp (fun _ => 1) c (fun _ => C.pointOrUnit false) =
        C.relabel ((Equiv.sigmaUnique (Fin k) fun _ => Fin 1).symm.trans finSigmaFinEquiv) c) ∧
      ∀ {j : ℕ} (c : C.ops j), C.comp (fun _ : Fin 1 => j) (C.pointOrUnit false) (fun _ => c) =
        C.relabel ((Equiv.uniqueSigma fun _ : Fin 1 => Fin j).symm.trans finSigmaFinEquiv) c :=
  ⟨fun c => Subsingleton.elim (α := C.ops 0) _ c, fun c => C.comp_one c, fun c => C.one_comp c⟩

/-- Raw operad data that is not an operad, on `C(j) = Fin (j + 1)` (discrete): relabelling is
the cast along `m = n`, `γ` is constantly `0`, and the field `one` is `1 ∈ C(1) = Fin 2`, which
is not a unit for this `γ`.
See more: May, The Geometry of Iterated Loop Spaces, §2, Notations 2.3.
Catalogue: ht-not-basepoint-insertion-maps-of-an-operad. -/
def unitlessData : Operad.Data.{0} where
  ops n := Fin (n + 1)
  top _ := ⊥
  uniqueZero := inferInstanceAs (Unique (Fin 1))
  one := ⟨1, Nat.one_lt_two⟩
  relabel e c := Fin.cast (congrArg (· + 1) (Fin.equiv_iff_eq.1 ⟨e⟩)) c
  comp _ _ _ := ⟨0, Nat.succ_pos _⟩
  continuous_relabel _ := continuous_bot
  continuous_comp _ := continuous_const

/-- Outside the setting of the source: on raw operad data `pointOrUnit false` is the field
`one`, whatever it is, and for `unitlessData` it is not a right unit: `γ(1; 1) ≠ 1`. The source
does not treat this case; for an operad, `pointOrUnit_of_operad` holds.
See more: May, The Geometry of Iterated Loop Spaces, §2, Notations 2.3.
Catalogue: ht-not-basepoint-insertion-maps-of-an-operad. -/
theorem unitlessData_comp_pointOrUnit_false :
    unitlessData.comp (fun _ : Fin 1 => 1) unitlessData.one
        (fun _ => unitlessData.pointOrUnit false) ≠
      unitlessData.relabel ((Equiv.sigmaUnique (Fin 1) fun _ => Fin 1).symm.trans
        finSigmaFinEquiv) unitlessData.one := by
  intro h
  exact Nat.zero_ne_one (congrArg Fin.val h)

end Operad.Data

namespace Operad

/-- In May's endomorphism operad `ε_X`, the entries that `pointOrUnit` gives are the print's: at
`true` the operation of `X⁰` at the basepoint `x₀`, at `false` the identity `1_X`.
Agrees with the source where `X` is locally compact (the library's `Operad.End` asks it); where it
fails: the Lean has no `ε_X`, while the print's `ε_X` stands for every based space.
See more: May, The Geometry of Iterated Loop Spaces, §2, Notations 2.3.
Catalogue: ht-not-basepoint-insertion-maps-of-an-operad. -/
theorem end_pointOrUnit_apply {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] (x₀ : X) :
    (∀ z : Fin 0 → X, ((Operad.End X x₀).pointOrUnit true).1 z = x₀) ∧
      ∀ z : Fin 1 → X, ((Operad.End X x₀).pointOrUnit false).1 z = z 0 :=
  ⟨fun z => (congrArg _ (funext fun r => Fin.elim0 r : z = fun _ => x₀)).trans
    ((Operad.End X x₀).pointOrUnit true).2, fun _ => rfl⟩

end Operad

