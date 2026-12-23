/-
The canonical truncations of a complex whose graded pieces have cohomology in one degree.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Germs
import Canon.Lemmas.DeligneWeight.Comparison.Truncation

/-!
# Canonical truncations and the filtration by the number of poles

The logarithmic forms have two filtrations, that by the number of poles and that by the canonical
truncations.  A form of degree `n` has at most `n` poles, so the truncations are contained in the
steps of the other filtration.  If near each point the cohomology of the forms with `m` poles,
modulo those with fewer, is in degree `m` and given by closed forms, then both filtrations have the
same cohomology.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.unfiltered G`: the complex `G` without its filtration.
* `FurtherNotions.DeligneWeight.LocalComplex.IsPoleFiltration G`: elements of degree `n` belong to the
  step `n`, and the negative steps are zero.
* `FurtherNotions.DeligneWeight.LocalComplex.IsPure G`: near each point the cohomology of the graded
  piece of the step `m` is in degree `m` and given by closed elements.
* `FurtherNotions.DeligneWeight.LocalComplex.IsPoleFiltration.truncateHom`: the map from the complex `G`
  with the canonical truncations to `G`.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.IsPure.isLocalQuasiIso`: this map is a
  quasi-isomorphism near each point.
-/

open Topology

noncomputable section

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v

variable {X : Type u} (G : LocalComplex.{u, v} X)

/-- The complex `G` **without its filtration**: the step `0` has the elements with any number of
poles, which in degree `n` is at most `n`, and the step `-1` those that vanish. -/
abbrev unfiltered : LocalComplex X where
  A := G.A
  d := G.d
  P V n m := G.P V n (if m < 0 then -1 else max n 0)
  d_d := G.d_d
  anti h _ _ _ := G.anti h
  mono h _ := G.mono (by split_ifs <;> omega)
  d_mem h := G.mono (by split_ifs <;> omega) (G.d_mem h)
  mem_empty h _ := G.mem_empty h _

/-- The steps of the filtration of `G` are like those by the **number of poles** of a form: an
element of degree `n` belongs to the step `n`, and in the negative steps it vanishes. -/
structure IsPoleFiltration : Prop where
  le_self : ∀ {V n m}, n ≤ m → G.P V n m ≤ G.P V n n
  le_of_neg : ∀ {V n m}, G.P V n (-1) ≤ G.P V n m

variable {G}

namespace IsPoleFiltration

variable (hG : G.IsPoleFiltration)

include hG

theorem mem_truncate_unfiltered {V : Set X} {n m : ℤ} {a : G.A} :
    a ∈ G.unfiltered.truncate.P V n m ↔ a ∈ G.P V n n ∧ (m < n → a ∈ G.P V n (-1)) ∧
      (m ≤ n → G.d a ∈ G.P V (n + 1) (-1)) :=
  and_congr_left fun _ => ⟨fun h => hG.le_self (by simp) h, fun h => G.mono (by simp) h⟩

/-- The canonical truncations are contained in the steps of the filtration of `G`. -/
abbrev truncateHom : G.unfiltered.truncate.Hom G where
  f := AddMonoidHom.id _
  f_d _ := rfl
  f_mem {V n m a} h := by
    obtain ⟨h1, h2, -⟩ := hG.mem_truncate_unfiltered.1 h
    rcases le_or_gt n m with hn | hn
    · exact G.mono hn h1
    · exact hG.le_of_neg (h2 hn)

end IsPoleFiltration

variable [TopologicalSpace X]

variable (G) in
/-- The graded pieces of `G` are **pure** near each point: the cohomology of the germs of the step
`m`, modulo those of a step before, is in the degrees up to `m` and given by closed elements. -/
def IsPure : Prop :=
  ∀ (x : X) (n m l : ℤ), ∀ a ∈ (G.germComplex x).cocycles n m l,
    ∃ f ∈ (G.germComplex x).cocycles n m (-1), (m < n → f ∈ (G.germComplex x).weight n (-1)) ∧
      a - f ∈ (G.germComplex x).coboundaries n m l

namespace IsPoleFiltration

variable (hG : G.IsPoleFiltration) {x : X} {n m : ℤ} {a : G.A}

include hG

theorem germ_le_self (h : n ≤ m) : (G.germComplex x).weight n m ≤ (G.germComplex x).weight n n :=
  fun _ ⟨N, hN, ha⟩ => ⟨N, hN, hG.le_self h ha⟩

theorem germ_le_of_neg : (G.germComplex x).weight n (-1) ≤ (G.germComplex x).weight n m :=
  fun _ ⟨N, hN, ha⟩ => ⟨N, hN, hG.le_of_neg ha⟩

theorem mem_germ_truncate_unfiltered :
    a ∈ (G.unfiltered.truncate.germComplex x).weight n m ↔ a ∈ (G.germComplex x).weight n n ∧
      (m < n → a ∈ (G.germComplex x).weight n (-1)) ∧
        (m ≤ n → G.d a ∈ (G.germComplex x).weight (n + 1) (-1)) := by
  constructor
  · rintro ⟨N, hN, ha⟩
    obtain ⟨h1, h2, h3⟩ := hG.mem_truncate_unfiltered.1 ha
    exact ⟨⟨N, hN, h1⟩, fun h => ⟨N, hN, h2 h⟩, fun h => ⟨N, hN, h3 h⟩⟩
  · rintro ⟨⟨N, hN, h1⟩, h2, h3⟩
    rcases lt_or_ge n m with h | h
    · exact ⟨N, hN, hG.mem_truncate_unfiltered.2 ⟨h1, fun _ => by omega, fun _ => by omega⟩⟩
    obtain ⟨N', hN', h3⟩ := h3 h
    have h4 := G.anti (Set.inter_subset_left (t := N')) h1
    have h5 := G.anti (Set.inter_subset_right (s := N)) h3
    rcases h.eq_or_lt with rfl | h
    · exact ⟨N ∩ N', Filter.inter_mem hN hN', hG.mem_truncate_unfiltered.2
        ⟨h4, fun _ => by omega, fun _ => h5⟩⟩
    · obtain ⟨N'', hN'', h2⟩ := h2 h
      exact ⟨N ∩ N' ∩ N'', Filter.inter_mem (Filter.inter_mem hN hN') hN'',
        hG.mem_truncate_unfiltered.2 ⟨G.anti Set.inter_subset_left h4,
          fun _ => G.anti Set.inter_subset_right h2, fun _ => G.anti Set.inter_subset_left h5⟩⟩

end IsPoleFiltration

/-- **The canonical truncations of a complex with pure graded pieces** have the same cohomology as
the steps of its filtration. -/
theorem IsPure.isLocalQuasiIso (h : G.IsPure) (hG : G.IsPoleFiltration) (m : ℤ) :
    hG.truncateHom.IsLocalQuasiIso m := by
  refine Hom.isLocalQuasiIso_iff.2 fun x => ⟨fun n a ha hfa => ?_, fun n b hb => ?_⟩
  · have ha1 := hG.mem_germ_truncate_unfiltered.1 ha.1
    have ha2 := hG.mem_germ_truncate_unfiltered.1 ha.2
    rcases ne_or_eq n m with hn | rfl
    · exact FilteredComplex.mem_coboundaries_of_weight <| hG.mem_germ_truncate_unfiltered.2
        ⟨ha1.1, fun h => ha1.2.1 (by omega), fun h => (le_or_gt m n).elim ha1.2.2
          fun h' => ha2.2.1 (by omega)⟩
    · obtain ⟨b, hb, hab⟩ := FilteredComplex.mem_coboundaries.1 hfa
      obtain ⟨f, -, hf, h1⟩ := h x n (n - 1) (-1) (a - G.d b) ⟨hab, by
        simpa [G.d_d] using ha1.2.2 le_rfl⟩
      obtain ⟨u, hu, h2⟩ := FilteredComplex.mem_coboundaries.1 h1
      have h3 : a - G.d (b + u) ∈ (G.germComplex x).weight n (-1) := by
        convert add_mem h2 (hf (by omega)) using 1
        rw [map_add]
        abel
      refine FilteredComplex.mem_coboundaries.2 ⟨b + u, hG.mem_germ_truncate_unfiltered.2
        ⟨add_mem (hG.germ_le_self (by omega) hb) hu, fun _ => by omega, fun _ => by omega⟩,
        hG.mem_germ_truncate_unfiltered.2 ⟨hG.germ_le_of_neg h3, fun _ => h3, fun _ => ?_⟩⟩
      exact (G.germComplex x).d_mem h3
  · obtain ⟨f, hf, hf0, h1⟩ := h x n m (m - 1) b hb
    refine ⟨f, ⟨hG.mem_germ_truncate_unfiltered.2 ⟨?_, hf0, fun _ => hf.2⟩,
      hG.mem_germ_truncate_unfiltered.2 ⟨hG.germ_le_of_neg hf.2, fun _ => hf.2, fun _ => ?_⟩⟩, h1⟩
    · rcases le_or_gt n m with hn | hn
      · exact hG.germ_le_self hn hf.1
      · exact hG.germ_le_of_neg (hf0 hn)
    · exact (G.germComplex x).d_mem hf.2

end FurtherNotions.DeligneWeight.LocalComplex

end
