/-
The model marking of a Farey set: one universal cover for all its ideal triangulations.
-/
import Canon.Lemmas.FareySet.Marking
import Canon.Lemmas.FareySet.SurfaceUnique
import Mathlib.Algebra.Module.PUnit
import Mathlib.Topology.Homotopy.Contractible

/-!
# The model marking of a Farey set

An ideal triangulation `FareySet.IdealTriangulation G p cusp ι` records a triangulation of a
surface `S` by its lift to the universal cover `p : E → S`, whose cusps are the points of the
Farey set `C` with their neighbourhood filters `cusp`.  The surface, its universal cover and the
cusps do not depend on the triangulation: a universal cover that carries one ideal triangulation
with the Farey set `C` carries every family of labelled pairs of cusps of `C` that has the laws
of an ideal triangulation.

This file fixes one such universal cover for every Farey set, its *model marking*, so that all
the ideal triangulations of a given Farey set that are built from their labelled pairs are
triangulations of one and the same surface, lifted to one and the same universal cover.

## Main definitions and results

* `FareySet.IdealTriangulation.nonempty_homeomorph`: two surfaces with ideal triangulations
  that have the same Farey set are homeomorphic.
* `FareySet.Marking`: a surface with a universal cover on which the group acts, and a filter on
  the cover for every cusp.
* `FareySet.ModelSurface`, `FareySet.ModelCover`, `FareySet.modelProj`, `FareySet.modelCusp`:
  the model marking of a Farey set.
* `FareySet.ModelTriangulation`: the ideal triangulations of the model marking.
* `FareySet.ModelMarking.ofLaws`: the ideal triangulation of the model marking defined by a
  family of labelled pairs of cusps with the laws of an ideal triangulation.
-/

universe u v w

open Filter Topology

namespace FareySet

namespace IdealTriangulation

variable {S E S' E' : Type*} [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace S']
  [TopologicalSpace E'] {G : Type*} {C : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [MulAction G E] [MulAction G E'] [SimplyConnectedSpace E] [SimplyConnectedSpace E']
  {p : E → S} {cusp : C → Filter E} {p' : E' → S'} {cusp' : C → Filter E'} {ι : Type*}

/-- **The surface is determined by its Farey set.**  Two surfaces with ideal triangulations that
have the same Farey set, with the same group, and the same set of indices are homeomorphic: the
labelled pairs of the second triangulation are also the lifts of the edges of a triangulation of
the first surface, and a surface is glued from the faces of its triangulation. -/
theorem nonempty_homeomorph (T : IdealTriangulation G p cusp ι)
    (T' : IdealTriangulation G p' cusp' ι) : Nonempty (S ≃ₜ S') := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := T.isLiftOfSurface_of_laws T'.label T'.label_smul
    T'.exists_smul_eq T'.exists_label_eq T'.label_eq_none_of_isDiag T'.not_crosses
    T'.finite_crosses T'.exists_crosses
  obtain ⟨n', T₀', π', h1', h2', h3', h4', -⟩ := T'.exists_surface
  obtain ⟨-, Φ, -⟩ := exists_homeomorph_of_corner_maps T₀ T₀' π π' h1 h2 h3 h4 h1' h2' h3' h4'
  exact ⟨Φ⟩

end IdealTriangulation

open IdealTriangulation

/-- A *marking* for a Farey set `C` with the group `G`: a space `S`, a simply connected space `E`
on which `G` acts, a map `p` from `E` to `S`, and a filter on `E` for every point of `C`.  It is
the frame in which an ideal triangulation is recorded (`FareySet.IdealTriangulation`): there `S`
is the surface, `p` its universal cover, and the filters are the neighbourhoods of the cusps. -/
structure Marking (G : Type u) (C : Type v) [Group G] where
  /-- The surface. -/
  S : Type
  /-- The universal cover. -/
  E : Type u
  /-- The topology of the surface. -/
  [topS : TopologicalSpace S]
  /-- The topology of the universal cover. -/
  [topE : TopologicalSpace E]
  /-- The action of the group on the universal cover. -/
  [act : MulAction G E]
  /-- The universal cover is simply connected. -/
  [sc : SimplyConnectedSpace E]
  /-- The covering map. -/
  p : E → S
  /-- The neighbourhoods of the cusps. -/
  cusp : C → Filter E

/-- The surface of a marking is a topological space. -/
instance {G : Type u} {C : Type v} [Group G] (M : Marking G C) : TopologicalSpace M.S :=
  M.topS

/-- The universal cover of a marking is a topological space. -/
instance {G : Type u} {C : Type v} [Group G] (M : Marking G C) : TopologicalSpace M.E :=
  M.topE

/-- The group acts on the universal cover of a marking. -/
instance {G : Type u} {C : Type v} [Group G] (M : Marking G C) : MulAction G M.E :=
  M.act

/-- The universal cover of a marking is simply connected. -/
instance {G : Type u} {C : Type v} [Group G] (M : Marking G C) : SimplyConnectedSpace M.E :=
  M.sc

variable {G : Type u} {C : Type v} [Group G] [CircularOrder C] [MulAction G C] {ι : Type w}

open Classical in
/-- A marking that carries an ideal triangulation with the Farey set `C`, the group `G` and edges
indexed by `ι`, if there is one; a point over a point, with no cusp, otherwise. -/
noncomputable def modelMarking (G : Type u) (C : Type v) [Group G] [CircularOrder C]
    [MulAction G C] (ι : Type w) : Marking G C :=
  if h : ∃ M : Marking G C, Nonempty (IdealTriangulation G M.p M.cusp ι) then h.choose
  else { S := PUnit, E := PUnit, p := fun _ => PUnit.unit, cusp := fun _ => ⊥ }

/-- The *model surface* of the Farey set `C` with the group `G` and the set of indices `ι`: the
surface of a marking that carries an ideal triangulation with this Farey set and edges indexed
by `ι`.  There is one as soon as some family of labelled pairs of cusps has the laws of an ideal
triangulation; when there is none the model surface is a point. -/
def ModelSurface (G : Type u) (C : Type v) [Group G] [CircularOrder C] [MulAction G C]
    (ι : Type w) : Type :=
  (modelMarking G C ι).S

/-- The universal cover of the model surface of a Farey set. -/
def ModelCover (G : Type u) (C : Type v) [Group G] [CircularOrder C] [MulAction G C]
    (ι : Type w) : Type u :=
  (modelMarking G C ι).E

/-- The topology of the model surface. -/
noncomputable instance : TopologicalSpace (ModelSurface G C ι) :=
  (modelMarking G C ι).topS

/-- The topology of the universal cover of the model surface. -/
noncomputable instance : TopologicalSpace (ModelCover G C ι) :=
  (modelMarking G C ι).topE

/-- The group acts on the universal cover of the model surface by deck transformations. -/
noncomputable instance : MulAction G (ModelCover G C ι) :=
  (modelMarking G C ι).act

/-- The universal cover of the model surface is simply connected. -/
instance : SimplyConnectedSpace (ModelCover G C ι) :=
  (modelMarking G C ι).sc

/-- The covering map of the model surface of a Farey set. -/
noncomputable def modelProj (G : Type u) (C : Type v) [Group G] [CircularOrder C]
    [MulAction G C] (ι : Type w) : ModelCover G C ι → ModelSurface G C ι :=
  (modelMarking G C ι).p

/-- The neighbourhoods of the cusps in the universal cover of the model surface of a Farey
set. -/
noncomputable def modelCusp (G : Type u) (C : Type v) [Group G] [CircularOrder C]
    [MulAction G C] (ι : Type w) : C → Filter (ModelCover G C ι) :=
  (modelMarking G C ι).cusp

/-- The ideal triangulations of the model surface of the Farey set `C` with the group `G`, with
edges indexed by `ι`, recorded by their lifts to its universal cover. -/
abbrev ModelTriangulation (G : Type u) (C : Type v) [Group G] [CircularOrder C] [MulAction G C]
    (ι : Type w) : Type _ :=
  IdealTriangulation G (modelProj G C ι) (modelCusp G C ι) ι

/-- The model marking carries an ideal triangulation as soon as some marking does. -/
theorem nonempty_modelTriangulation {S : Type} {E : Type u} [TopologicalSpace S]
    [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
    {cusp : C → Filter E} (T : IdealTriangulation G p cusp ι) :
    Nonempty (ModelTriangulation G C ι) := by
  have h : ∃ M : Marking G C, Nonempty (IdealTriangulation G M.p M.cusp ι) :=
    ⟨{ S := S, E := E, p := p, cusp := cusp }, ⟨T⟩⟩
  have h1 : modelMarking G C ι = h.choose := dif_pos h
  have h2 : Nonempty (IdealTriangulation G (modelMarking G C ι).p (modelMarking G C ι).cusp ι) := by
    rw [h1]
    exact h.choose_spec
  exact h2

/-- The ideal triangulation of the model marking given by a family of labelled pairs of cusps
with the laws of the structure other than the last, when there are finitely many indices: the
surface, its universal cover and the cusps are those of the model marking of the Farey set, the
same for all such families. -/
noncomputable def ModelMarking.ofLaws [Finite ι] (label : Sym2 C → Option ι)
    (eq_one_of_smul_eq : ∀ (g : G) (a b : C), a ≠ b → g • a = a → g • b = b → g = 1)
    (eq_one_of_pow_eq_one : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1)
    (btw_smul : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c))
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) : ModelTriangulation G C ι :=
  have hM : Nonempty (ModelTriangulation G C ι) := by
    obtain ⟨S, E, _, _, _, _, p, cusp, T, -⟩ :=
      exists_marking_of_laws label eq_one_of_smul_eq eq_one_of_pow_eq_one btw_smul label_smul
        exists_smul_eq exists_label_eq label_eq_none_of_isDiag not_crosses finite_crosses
        exists_crosses exists_three
    exact nonempty_modelTriangulation T
  hM.some.ofLaws label label_smul exists_smul_eq exists_label_eq label_eq_none_of_isDiag
    not_crosses finite_crosses exists_crosses

/-- The labelled pairs of the ideal triangulation of the model marking given by a family of
labelled pairs are that family. -/
@[simp]
theorem ModelMarking.ofLaws_label [Finite ι] (label : Sym2 C → Option ι)
    (eq_one_of_smul_eq : ∀ (g : G) (a b : C), a ≠ b → g • a = a → g • b = b → g = 1)
    (eq_one_of_pow_eq_one : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1)
    (btw_smul : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c))
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    (ModelMarking.ofLaws label eq_one_of_smul_eq eq_one_of_pow_eq_one btw_smul label_smul
      exists_smul_eq exists_label_eq label_eq_none_of_isDiag not_crosses finite_crosses
      exists_crosses exists_three).label = label :=
  rfl

end FareySet
