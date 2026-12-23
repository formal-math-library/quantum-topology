import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Common points of two affines

Let `a` and `y` be points of which the affine of `a` is affine over the stack, with base changes
in `S`.  A common point under both factors through the initial one, the fibre product of the two
affines, which is under `y` by an edge in `S`; when also `y` has base changes in `S` it is under
`a` by an edge in `S` up to an invertible one, the two fibre products being exchanged by the
symmetry.

## Main results

* `DerivedGeometry.exists_initial_edges`: common points factor through the fibre product.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

namespace DerivedGeometry

variable {B X : SSet.{u + 1}}

/-- Every edge is the edge of an object of the slice under its source. -/
theorem exists_slicePointEdge_eq {a z : X _⦋0⦌} (e : SSet.Edge a z) :
    ∃ x : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌,
      (altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ x = z ∧
        (slicePointEdge x).edge = e.edge := by
  have h : ∀ (E : X _⦋1⦌) (b : X _⦋0⦌), X.δ 1 E = b →
      ∃ x : (altSlice (SSet.const b : Δ[0] ⟶ X)) _⦋0⦌, (slicePointEdge x).edge = E := by
    rintro E _ rfl
    exact ⟨edgePoint E, slicePointEdge_edgePoint E⟩
  obtain ⟨x, hx⟩ := h e.edge a e.src_eq
  exact ⟨x, (slicePointEdge x).tgt_eq.symm.trans ((congrArg (X.δ 0) hx).trans e.tgt_eq), hx⟩

variable [Quasicategory X] {a : X _⦋0⦌}

/-- An edge of the slice under an object gives a triangle of the simplicial set. -/
theorem nonempty_compStruct_slicePointEdge
    {v v' : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌} (s : SSet.Edge v v') :
    Nonempty (SSet.Edge.CompStruct (slicePointEdge v) (forgetEdge s) (slicePointEdge v')) := by
  obtain ⟨D, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_compStruct_slicePointEdge s
  refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_
  rw [(TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c₁⟩,
    ← (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c₂⟩]
  exact (congrArg (fun t => t ≫ homMk (slicePointEdge v').toTruncated)
    (SSet.Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)

omit [Quasicategory X] in
/-- Exchanging the factors keeps the initial vertices of fibre products of affines. -/
theorem isStronglyInitial_swap {y : X _⦋0⦌}
    {c : (pointFibreProduct (altSlice.forget (SSet.const a : Δ[0] ⟶ X)) y : SSet.{u + 1}) _⦋0⦌}
    (hc : IsStronglyInitial c) :
    IsStronglyInitial
      (X := (pointFibreProduct (altSlice.forget (SSet.const y : Δ[0] ⟶ X)) a : SSet.{u + 1}))
      ⟨(c.1.2, c.1.1), c.2.symm⟩ := by
  let φ : (pointFibreProduct (altSlice.forget (SSet.const a : Δ[0] ⟶ X)) y : SSet.{u + 1}) ⟶
      (pointFibreProduct (altSlice.forget (SSet.const y : Δ[0] ⟶ X)) a : SSet.{u + 1}) :=
    { app := fun _ => ↾fun b => ⟨(b.1.2, b.1.1), b.2.symm⟩
      naturality := fun _ _ _ => rfl }
  have : ∀ m, IsIso (φ.app m) := fun m => (isIso_iff_bijective _).2
    ⟨fun b b' h => Subtype.ext (Prod.ext (congrArg (fun r => r.1.2) h)
        (congrArg (fun r => r.1.1) h)),
      fun b => ⟨⟨(b.1.2, b.1.1), b.2.symm⟩, rfl⟩⟩
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  exact (isStronglyInitial_app_iff_of_isIso φ c).2 hc

/-- **Common points factor through the fibre product.**  If the affine of `a` has base changes in
`S`, an edge from `y` and one from `a` to a common point factor through a point whose edge from
`y` is in `S`; if that of `y` has base changes in `S` as well, its edge from `a` is one in `S`
followed by an invertible one. -/
theorem exists_initial_edges (q : X ⟶ B) (S : Set (B _⦋1⦌)) {y z : X _⦋0⦌}
    (ha : IsAffineMorphismWith q S (altSlice.forget (SSet.const a : Δ[0] ⟶ X)))
    (e : SSet.Edge y z) (e' : SSet.Edge a z) :
    ∃ (z₀ : X _⦋0⦌) (f : SSet.Edge y z₀) (f' : SSet.Edge a z₀) (t : SSet.Edge z₀ z),
      q.app _ f.edge ∈ S ∧ Nonempty (SSet.Edge.CompStruct f t e) ∧
      Nonempty (SSet.Edge.CompStruct f' t e') ∧
      (IsAffineMorphismWith q S (altSlice.forget (SSet.const y : Δ[0] ⟶ X)) →
        ∃ (z₁ : X _⦋0⦌) (g : SSet.Edge a z₁) (j : SSet.Edge z₁ z₀), IsInvertibleEdge j ∧
          q.app _ g.edge ∈ S ∧ Nonempty (SSet.Edge.CompStruct g j f')) := by
  obtain ⟨c, hc, hcS⟩ := ha.exists_initial y
  obtain ⟨x, hx, hxe⟩ := exists_slicePointEdge_eq e'
  obtain ⟨w, hw, hwe⟩ := exists_slicePointEdge_eq e
  let F := pointFibreProduct (altSlice.forget (SSet.const a : Δ[0] ⟶ X)) y
  let d : (F : SSet.{u + 1}) _⦋0⦌ := ⟨(x, w), hx.trans hw.symm⟩
  obtain ⟨s⟩ := hc.nonempty_edge d
  obtain ⟨t₁⟩ := nonempty_compStruct_slicePointEdge (s.map (F.ι ≫ fst _ _))
  obtain ⟨t₂⟩ := nonempty_compStruct_slicePointEdge (s.map (F.ι ≫ snd _ _))
  have hs : (forgetEdge (s.map (F.ι ≫ fst _ _))).edge = (forgetEdge (s.map (F.ι ≫ snd _ _))).edge :=
    s.edge.2
  refine ⟨_, slicePointEdge c.1.2, (slicePointEdge c.1.1).ofEq rfl c.2,
    (forgetEdge (s.map (F.ι ≫ snd _ _))).ofEq rfl hw, hcS, ⟨t₂.ofEq rfl rfl hwe⟩,
    ⟨t₁.ofEq rfl hs hxe⟩, fun hy => ?_⟩
  obtain ⟨c', hc', hc'S⟩ := hy.exists_initial a
  let F' := pointFibreProduct (altSlice.forget (SSet.const y : Δ[0] ⟶ X)) a
  let c'' : (F' : SSet.{u + 1}) _⦋0⦌ := ⟨(c.1.2, c.1.1), c.2.symm⟩
  obtain ⟨j⟩ := hc'.nonempty_edge c''
  obtain ⟨t₃⟩ := nonempty_compStruct_slicePointEdge (j.map (F'.ι ≫ snd _ _))
  refine ⟨(altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ c'.1.2, slicePointEdge c'.1.2,
    (forgetEdge (j.map (F'.ι ≫ snd _ _))).ofEq rfl c.2, ?_, hc'S, ⟨t₃.ofEq rfl rfl rfl⟩⟩
  refine isInvertibleEdge_of_edge_eq ?_
    (((hc'.isInvertibleEdge (isStronglyInitial_swap hc) j).map (F'.ι ≫ snd _ _)).map
      (altSlice.forget (SSet.const a : Δ[0] ⟶ X)))
  rfl

end DerivedGeometry
