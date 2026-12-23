import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn

/-!
# Invertible edges, cores and full simplicial subsets in the two parts of the library

The forms of an invertible edge of a quasicategory are the edges with a two-sided inverse,
those with a left and a right inverse, and those whose class is an isomorphism of the homotopy
category. They all agree with the equivalence edges of the older part of the library; so the cores agree, as do
the full simplicial subsets on a set of vertices.
-/

universe u

open CategoryTheory Simplicial Opposite
open SSet.Truncated (HomotopyCategory₂)

namespace Export.Higher

variable {X : SSet.{u}} {x y : X _⦋0⦌}

/-- An edge with a two-sided inverse is an older equivalence edge, in any simplicial set. -/
theorem sSetIsInvertibleEdge_iff (e : SSet.Edge x y) :
    X.IsInvertibleEdge e.edge ↔ SSet.IsEquivalenceEdge_o e :=
  ⟨SSet.isEquivalenceEdge_of_edge_eq rfl, SSet.isEquivalenceEdge_of_edge_eq rfl⟩

/-- An edge of a quasicategory with a left and a right inverse is an equivalence edge. -/
theorem isInvertibleEdge_iff [SSet.Quasicategory X] (e : SSet.Edge x y) :
    InfinityCat.IsInvertibleEdge e ↔ SSet.IsEquivalenceEdge_o e := by
  refine ⟨?_, fun ⟨I⟩ => ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩⟩
  rintro ⟨g, l, ⟨c⟩, ⟨d⟩⟩
  rw [Canon.isEquivalenceEdge_iff_isIso_homMk]
  let f := HomotopyCategory₂.homMk e.toTruncated
  let g' := HomotopyCategory₂.homMk g.toTruncated
  let l' := HomotopyCategory₂.homMk l.toTruncated
  have hc : f ≫ g' = 𝟙 _ := c.toTruncated.homotopyCategory₂_fac
  have hd : l' ≫ f = 𝟙 _ := d.toTruncated.homotopyCategory₂_fac
  have := IsSplitMono.mk' ⟨g', hc⟩
  have := IsSplitEpi.mk' ⟨l', hd⟩
  exact isIso_of_mono_of_isSplitEpi f

/-- In a quasicategory the reviewed core is the older one. -/
theorem core_eq (X : SSet.{u}) [SSet.Quasicategory X] : InfinityCat.core X = SSet.core X :=
  Subfunctor.ext (funext fun _ => Set.ext fun _ => forall_congr' fun _ => isInvertibleEdge_iff _)

/-- The two definitions of the full simplicial subset agree. -/
theorem fullSubcomplex_eq (X : SSet.{u}) (P : Set (X _⦋0⦌)) :
    InfinityCat.fullSubcomplex X P = X.fullSubcomplex_o (fun v => v ∈ P) := by
  refine Subfunctor.ext (funext fun a => Set.ext fun σ => ⟨fun h i => h _, fun h v => ?_⟩)
  rw [SimplexCategory.eq_const_of_zero v]
  exact h _

/-- A full simplicial subset of a quasicategory is a quasicategory. -/
theorem quasicategory_fullSubcomplex [SSet.Quasicategory X] (P : Set (X _⦋0⦌)) :
    SSet.Quasicategory (InfinityCat.fullSubcomplex X P : SSet.{u}) := by
  rw [fullSubcomplex_eq]
  exact SSet.quasicategory_fullSubcomplex _

/-- A horn of index `0` of a quasicategory whose first edge has an isomorphism as class in the
homotopy category extends to the simplex. -/
theorem exists_extension_horn_zero [SSet.Quasicategory X] {n : ℕ}
    (f : (Λ[n + 2, 0] : SSet.{u}) ⟶ X)
    (hf : IsIso (SSet.Truncated.HomotopyCategory.homMk
      (SSet.Edge.mk' (f.app _ (SSet.hornFirstEdge n))).toTruncated)) :
    ∃ g : (Δ[n + 2] : SSet.{u}) ⟶ X,
      (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ g = f :=
  SSet.hasEquivalenceHornFillers f (SSet.nonempty_invStruct_of_isIso_homMk _ hf)

/-- The core of a quasicategory that extends horns of index `0` with an invertible first edge is a
Kan complex. -/
theorem kanComplex_core [SSet.Quasicategory X]
    (hX : ∀ (n : ℕ) (f : (Λ[n + 2, 0] : SSet.{u}) ⟶ X),
      IsIso (SSet.Truncated.HomotopyCategory.homMk
        (SSet.Edge.mk' (f.app _ (SSet.hornFirstEdge n))).toTruncated) →
      ∃ g : (Δ[n + 2] : SSet.{u}) ⟶ X,
        (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ g = f) :
    SSet.KanComplex (InfinityCat.core X : SSet.{u}) := by
  rw [core_eq]
  exact SSet.kanComplex_core fun n f ⟨I⟩ => hX n f (SSet.isIso_homMk_of_invStruct I)

end Export.Higher
