import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.FareySet.LiftWitness
import Canon.Lemmas.FareySet.SurfaceLift

/-!
# The universal cover of a lifted triangulation, and all triangulations in one universal cover

The structure `FareySet.IdealTriangulation G p cusp ι` records an ideal triangulation of a
surface by the lifts of its edges to a given universal cover `p : E → S` with given cusps.  This
file shows that the universal cover is no restriction on the labelled pairs of cusps.

* A family of labelled pairs with the laws of the structure that do not mention the universal
  cover, and finitely many indices, is an ideal triangulation of some surface in some universal
  cover: the surface is glued from the lifted faces modulo the group, and the universal cover
  from the lifted faces.
* In the universal cover of one ideal triangulation, every family of labelled pairs with these
  laws is an ideal triangulation: it is reached from the given one by diagonal exchanges, which
  stay in the universal cover, and a re-indexing.

## Main results

* `FareySet.IdealTriangulation.exists_marking_of_laws`: a universal cover for a family of
  labelled pairs with the laws.
* `FareySet.IdealTriangulation.exists_label_eq_of_laws`: in the universal cover of an ideal
  triangulation, every family of labelled pairs with the laws is an ideal triangulation.
* `FareySet.IdealTriangulation.isLiftOfSurface_of_laws`: it has the last law of the structure.
* `FareySet.IdealTriangulation.ofLaws`: the ideal triangulation, in the universal cover of a
  given one, with a given family of labelled pairs.
-/

open Filter Topology

namespace FareySet

namespace IdealTriangulation

universe u

variable {G : Type u} {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {ι : Type*}

/-- **A universal cover for a lifted triangulation.**  Let `label` give indices in a finite set
to pairs of cusps, with the laws of an ideal triangulation that do not mention the universal
cover.  Then there are a space `S`, a simply connected space `E` with an action of the group, a
map `p : E → S` and filters `cusp c` on `E` such that `label` is the family of labelled pairs of
an ideal triangulation of `S` in the universal cover `p` with the cusps `cusp`. -/
theorem exists_marking_of_laws [Finite ι] (label : Sym2 C → Option ι)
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
    ∃ (S : Type) (E : Type u) (_ : TopologicalSpace S) (_ : TopologicalSpace E)
      (_ : MulAction G E) (_ : SimplyConnectedSpace E) (p : E → S) (cusp : C → Filter E)
      (T : IdealTriangulation G p cusp ι), T.label = label := by
  have : IsFareyAction G C := ⟨btw_smul, eq_one_of_smul_eq, eq_one_of_pow_eq_one⟩
  obtain ⟨S, _, n, T₀, π, h1, h2, h3, h4⟩ := exists_hasCornerMap_of_laws label eq_one_of_smul_eq
    eq_one_of_pow_eq_one btw_smul label_smul exists_smul_eq exists_label_eq
    label_eq_none_of_isDiag not_crosses finite_crosses exists_crosses exists_three
  obtain ⟨E, _, _, _, p, cusp, hp, hne, hdis, hsmul, htend, hend, hconn, hdisc, hlift⟩ :=
    exists_universalCover_of_corner_map label_smul exists_smul_eq label_eq_none_of_isDiag
      not_crosses finite_crosses exists_crosses exists_three T₀ π h1 h2 h3 h4
  exact ⟨S, E, _, _, _, _, p, cusp,
    { disjoint_cusp := hdis
      cusp_neBot := hne
      tendsto_cusp := htend
      exists_isPreconnected_cusp := hconn
      map_smul_cusp := hsmul
      exists_le_cusp := fun F hF ht hc => hend F hF hc ht
      isQuotientCoveringMap := hp
      exists_disc := hdisc
      eq_one_of_smul_eq := eq_one_of_smul_eq
      eq_one_of_pow_eq_one := eq_one_of_pow_eq_one
      btw_smul := btw_smul
      label := label
      label_smul := label_smul
      exists_smul_eq := exists_smul_eq
      exists_label_eq := exists_label_eq
      label_eq_none_of_isDiag := label_eq_none_of_isDiag
      not_crosses := not_crosses
      finite_crosses := finite_crosses
      exists_crosses := exists_crosses
      exists_three := exists_three
      exists_surface := ⟨n, T₀, π, h1, h2, h3, h4, hlift⟩ }, rfl⟩

variable {S : Type*} [TopologicalSpace S] {E : Type*} [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- **One universal cover serves all the triangulations of a Farey set.**  Let `T` be an ideal
triangulation of a surface, in the universal cover `p` with the cusps `cusp`.  Then every family
`label` of labelled pairs of cusps, with the same indices and with the laws of the structure
that do not mention the universal cover, is the family of labelled pairs of an ideal
triangulation of the same surface in the same universal cover. -/
theorem exists_label_eq_of_laws (T : IdealTriangulation G p cusp ι) (label : Sym2 C → Option ι)
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t) :
    ∃ U : IdealTriangulation G p cusp ι, U.label = label := by
  have := T.isFareyAction
  have := T.finite_index
  obtain ⟨S', E', _, _, _, _, p', cusp', T₀, hT₀⟩ := exists_marking_of_laws label
    T.eq_one_of_smul_eq T.eq_one_of_pow_eq_one T.btw_smul label_smul exists_smul_eq
    exists_label_eq label_eq_none_of_isDiag not_crosses finite_crosses exists_crosses
    T.exists_three
  obtain ⟨α, T', -, hl⟩ := exists_reflTransGen_isFlip_label T T₀
  refine ⟨T'.reindex α⁻¹, ?_⟩
  rw [← hT₀]
  funext s
  refine Option.ext fun l => ?_
  rw [label_reindex_eq_some_iff, hl, label_reindex_eq_some_iff]
  simp

/-- In the universal cover of an ideal triangulation, every family of labelled pairs of cusps
with the laws of the structure that do not mention the universal cover has its last law: it is
the lift of an ideal triangulation of the surface. -/
theorem isLiftOfSurface_of_laws (T : IdealTriangulation G p cusp ι) (label : Sym2 C → Option ι)
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t) :
    IsLiftOfSurface G p cusp label := by
  obtain ⟨U, rfl⟩ := T.exists_label_eq_of_laws label label_smul exists_smul_eq exists_label_eq
    label_eq_none_of_isDiag not_crosses finite_crosses exists_crosses
  exact U.exists_surface

/-- The ideal triangulation, in the universal cover of `T`, given by a family `label` of labelled
pairs of cusps with the laws of the structure that do not mention the universal cover: the laws
of the universal cover and of the action are those of `T`, and the labelled pairs are the lift
of an ideal triangulation of the surface by
`FareySet.IdealTriangulation.isLiftOfSurface_of_laws`. -/
def ofLaws (T : IdealTriangulation G p cusp ι) (label : Sym2 C → Option ι)
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t) : IdealTriangulation G p cusp ι :=
  T.withLabel label label_smul exists_smul_eq exists_label_eq label_eq_none_of_isDiag not_crosses
    finite_crosses exists_crosses
    (T.isLiftOfSurface_of_laws label label_smul exists_smul_eq exists_label_eq
      label_eq_none_of_isDiag not_crosses finite_crosses exists_crosses)

end IdealTriangulation

end FareySet
