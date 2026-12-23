import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismProgram.Realisation

/-!
# Subdiagrams of realisations

The realisation, levelwise in `⟨m⟩`, takes a diagram on `Γ × (Δᵒᵖ)ⁿ` to a diagram on `Γ`, and a
subdiagram to a subdiagram, compatibly with inclusions, unions of families and intersections.

## Main definitions

* `CobordismProgram.Excision.realise n`: the realisation of diagrams.
* `CobordismProgram.Excision.realisedSub s`: the realisation of a subdiagram, as a subdiagram.

## Main results

* `CobordismProgram.Excision.realisedSubIso`, `realise_map_homOfLE`: the subdiagram is the
  realisation.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow

namespace CobordismProgram.Excision

variable {n : ℕ}

/-- The realisation of diagrams on `Γ × (Δᵒᵖ)ⁿ`, as diagrams on `Γ`. -/
def realise (n : ℕ) : Local.Diagram n ⥤ Local.Diagram 0 :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj (realisation n) ⋙
    (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.fst _ _)

variable {F G : Local.Diagram n}

/-- The realisation of a subdiagram. -/
def realisedSub (s : Local.Sub F) : Local.Sub ((realise n).obj F) :=
  Local.Sub.ofMem (fun {d l} z => s.Mem (d := (d.1, (diagonalIndex n).op.obj l)) z)
    (fun _ _ h => s.mem_app _ (s.mem_map _ h))
    fun _ _ _ h => s.mem_app _ h

/-- Realisation of subdiagrams is monotone. -/
theorem realisedSub_mono {s t : Local.Sub F} (h : s ≤ t) : realisedSub s ≤ realisedSub t :=
  fun _ _ z hz => h z hz

/-- The realisation of an intersection of two subdiagrams. -/
theorem realisedSub_inter (s t : Local.Sub F) :
    realisedSub (Local.Sub.inter s t) = Local.Sub.inter (realisedSub s) (realisedSub t) :=
  rfl

/-- The realisation of the union of a family of subdiagrams. -/
theorem realisedSub_iUnion {ι : Sort*} (s : ι → Local.Sub F) :
    realisedSub (Local.Sub.iUnion s) = Local.Sub.iUnion fun i => realisedSub (s i) :=
  rfl

/-- The realised subdiagram is the realisation of the subdiagram. -/
def realisedSubIso (s : Local.Sub F) :
    (realise n).obj s.toDiagram ≅ (realisedSub s).toDiagram :=
  NatIso.ofComponents fun _ => Iso.refl _

/-- The identification commutes with the inclusions. -/
theorem realisedSubIso_hom_ι (s : Local.Sub F) :
    (realisedSubIso s).hom ≫ (realisedSub s).ι = (realise n).map s.ι :=
  rfl

/-- The identification commutes with the inclusions of smaller subdiagrams. -/
theorem realise_map_homOfLE {s t : Local.Sub F} (h : s ≤ t) :
    (realise n).map (Local.Sub.homOfLE h) ≫ (realisedSubIso t).hom =
      (realisedSubIso s).hom ≫ Local.Sub.homOfLE (realisedSub_mono h) :=
  rfl

end CobordismProgram.Excision
