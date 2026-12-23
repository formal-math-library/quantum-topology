/-
The double cover of a space cut along a subset and reglued with its two sheets exchanged, built
from the ways of labelling the sheets near each point.
-/
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin

/-!
# The cover cut along a subset and reglued with the sheets exchanged

For a subset `C` of a space `S`, the circles along which a surface is cut in the application,
we build the double cover whose two sheets over the complement of `C` carry the labels `1` and
`-1` and change places across `C`.  A *sheet labelling* on an open set is a way of telling,
at each point off `C`, the label of one continuous sheet over that set: it is locally constant
off `C` and takes both values near every point of `C`.  A point of the cover is a point `s` of
`S` with the germ at `s`, off `C`, of a sheet labelling near `s`.  When `C` is locally a curve
with two sides, there are two germs at every point and the projection is a covering map.

## Main definitions

* `SingularInstanton.IsSheetLabelling C U η`: `η` is a sheet labelling on the open set `U`.
* `SingularInstanton.RegluedCover C`: the space of the germs of sheet labellings.
* `SingularInstanton.RegluedCover.proj` and `SingularInstanton.RegluedCover.sheet`: its projection
  to `S` and the labels of its points off `C`.
-/

open Filter Set Topology

namespace SingularInstanton

variable {S : Type} [TopologicalSpace S]

/-- The function `η` labels one sheet over the open set `U` of the cover cut along `C`: off `C` it
is locally constant on `U`, and near every point of `C` in `U` it takes both labels, as the
sheets are exchanged there. -/
def IsSheetLabelling (C U : Set S) (η : S → ℤˣ) : Prop :=
  IsOpen U ∧ (∀ x ∈ U \ C, ∀ᶠ y in 𝓝[Cᶜ] x, η y = η x) ∧
    ∀ c ∈ U ∩ C, ∀ i, c ∈ closure {x ∈ U \ C | η x = i}

namespace IsSheetLabelling

variable {C U : Set S} {η : S → ℤˣ}

/-- The set of a sheet labelling is open. -/
theorem isOpen (h : IsSheetLabelling C U η) : IsOpen U := h.1

/-- A sheet labelling is locally constant off the cut. -/
theorem eventually_eq (h : IsSheetLabelling C U η) :
    ∀ x ∈ U \ C, ∀ᶠ y in 𝓝[Cᶜ] x, η y = η x := h.2.1

/-- A sheet labelling takes both labels near every point of the cut. -/
theorem mem_closure (h : IsSheetLabelling C U η) :
    ∀ c ∈ U ∩ C, ∀ i, c ∈ closure {x ∈ U \ C | η x = i} := h.2.2

end IsSheetLabelling

/-- The double cover of `S` cut along `C` and reglued with the two sheets exchanged: the germs,
off `C`, of the sheet labellings at the points of `S`. -/
def RegluedCover (C : Set S) : Type :=
  Σ s : S, {g : Germ (𝓝[Cᶜ] s) ℤˣ // ∃ U η, IsSheetLabelling C U η ∧ s ∈ U ∧ ↑η = g}

namespace RegluedCover

variable {C : Set S}

/-- The sheet of a labelling `η` on `U`: the points given by the germs of `η` at the points
of `U`. -/
def sheetSet (C U : Set S) (η : S → ℤˣ) : Set (RegluedCover C) :=
  {y | y.1 ∈ U ∧ ↑η = y.2.1}

instance : TopologicalSpace (RegluedCover C) :=
  .generateFrom {T | ∃ U η, IsSheetLabelling C U η ∧ T = sheetSet C U η}

/-- The sheet of a labelling is open. -/
theorem isOpen_sheetSet {U : Set S} {η : S → ℤˣ} (h : IsSheetLabelling C U η) :
    IsOpen (sheetSet C U η) :=
  .basic _ ⟨U, η, h, rfl⟩

end RegluedCover

/-- A sheet labelling restricts to open subsets. -/
theorem IsSheetLabelling.inter {C U V : Set S} {η : S → ℤˣ} (h : IsSheetLabelling C U η)
    (hV : IsOpen V) : IsSheetLabelling C (U ∩ V) η :=
  ⟨h.isOpen.inter hV, fun x hx => h.eventually_eq x ⟨hx.1.1, hx.2⟩, fun c hc i => by
    refine closure_mono ?_ (hV.inter_closure ⟨hc.1.2, h.mem_closure c ⟨hc.1.1, hc.2⟩ i⟩)
    rintro x ⟨hxV, ⟨hxU, hxC⟩, hxi⟩
    exact ⟨⟨⟨hxU, hxV⟩, hxC⟩, hxi⟩⟩

namespace RegluedCover

/-- The projection of the cover, which forgets the germ. -/
def proj (C : Set S) : C(RegluedCover C, S) where
  toFun y := y.1
  continuous_toFun := continuous_def.2 fun V hV => isOpen_iff_forall_mem_open.2 fun y hy => by
    obtain ⟨U, η, h, hyU, hg⟩ := y.2.2
    exact ⟨sheetSet C (U ∩ V) η, fun z hz => hz.1.2, isOpen_sheetSet (h.inter hV),
      ⟨hyU, hy⟩, hg⟩

/-- The label of a point of the cover off the cut: the value of its germ at the point under
it. -/
def sheet (C : Set S) (y : proj C ⁻¹' Cᶜ) : ℤˣ :=
  Quotient.liftOn' y.1.2.1 (fun η => η y.1.1) fun _ _ h => Filter.EventuallyEq.eq_of_nhdsWithin h y.2

end RegluedCover

end SingularInstanton
