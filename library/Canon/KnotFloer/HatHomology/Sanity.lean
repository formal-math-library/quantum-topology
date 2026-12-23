/-
Tests for the hat knot Floer homology groups of the link of a grid diagram.
-/
import Canon.KnotFloer.HatHomology
import Canon.Algebra.GradedEulerChar.Sanity
import Canon.Grid.Homology.Witnesses.TrefoilFive
import Canon.Grid.Homology.Witnesses.UnknotTwo
import Canon.Lemmas.Algebra.DirectSumSingle
import Canon.Lemmas.Checks.KnotFloer.LinkSymmetry
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.ComponentEquiv
import Canon.Lemmas.Grid.EulerCharacteristic
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.Grid.HomologyModels
import Canon.Lemmas.Grid.HopfFour
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.RemarkMinusHat
import Canon.Lemmas.Grid.SignedTensorV
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.SymmetryHomology
import Canon.Lemmas.Grid.TrefoilFiveLink
import Canon.Lemmas.Grid.UnlinkFour
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Canon.Lemmas.Supplements.KnotFloer.LinkAlexander
import Canon.Lemmas.Supplements.KnotFloer.MirrorLink
import Canon.Lemmas.KnotFloer.EulerCharacteristic
import Canon.Lemmas.KnotFloer.HatInvariance
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith

/-!
# Tests for `KnotFloer.hatLinkHomology` and `KnotFloer.hatHomology`

* The link Floer groups `KnotFloer.hatLinkHomology` are the hat grid homology groups over the
  integers.  Each of them is finitely generated, finitely many of them are not zero, each of
  these lies in the bidegree of a grid state, and two sign assignments and two choices of one
  column on each component give isomorphic groups.  They determine the tilde version of grid
  homology, in which all variables are set to zero: it is their tensor product with `n_c - 1`
  copies of a module `V_c` of rank two for every component `c` with `n_c` columns.
  For the unknot, from its `2 × 2` grid diagram, the group is `ℤ` in bidegree `(0, 0)`
  and zero in every other bidegree, also in bidegree `(-1, -1)`, where the tilde version has a
  generator.  For the Hopf link, from its `4 × 4` grid diagram, among the Alexander
  multi-gradings whose entries add up to at least `1` the only non-zero group is a copy of `ℤ`
  in multi-grading `(1/2, 1/2)` and Maslov grading `1`; the groups in the multi-gradings
  `(1, 0)` and `(0, 1)` vanish.  For the unlink of two components, from a `4 × 4` grid diagram,
  among the multi-gradings whose entries add up to at least `0` the only non-zero groups are two
  copies of `ℤ`, in multi-grading `(0, 0)` and Maslov gradings `0` and `-1`.
* General properties of `KnotFloer.hatHomology`: the group vanishes unless the Maslov grading is
  an integer plus `(l - 1) / 2`, for a diagram of a knot it is the hat link Floer group of the
  same bidegree, and two sign assignments and two choices of one column on each component give
  isomorphic groups.  Each group is finitely generated, finitely many of them are not zero, and the
  reflection of the diagram in its diagonal, which reverses the orientation of all components,
  gives isomorphic groups.
* How the two families are related for a link with `l` components: the rank of
  `KnotFloer.hatHomology` in Maslov grading `m + (l - 1) / 2` and Alexander grading `i` is the sum
  of the ranks of the groups `KnotFloer.hatLinkHomology` in Maslov grading `m` over all
  multi-gradings whose entries add up to `i`, and each of these groups is given back as a direct
  summand.
* The unknot, from its `2 × 2` grid diagram: the group is `ℤ` in bidegree `(0, 0)` and zero in
  every other bidegree, so its graded Euler characteristic is `1`.
* A trefoil, from a `5 × 5` grid diagram: the groups vanish in Alexander gradings above `1`, and
  in Alexander grading `1` the only non-zero group is a copy of `ℤ`, in Maslov grading `2`.
* The Hopf link, from its `4 × 4` grid diagram: in Alexander gradings `i ≥ 1` the only non-zero
  group is a copy of `ℤ` in Alexander grading `1` and Maslov grading `3/2`, and the groups in
  integer Maslov gradings vanish.
* The unlink of two components, from a `4 × 4` grid diagram: in Alexander gradings `i ≥ 0` the
  only non-zero groups are two copies of `ℤ`, in Alexander grading `0` and Maslov gradings `1/2`
  and `-1/2`.  These are the groups of the split union of two unknots in the source (the groups
  of the unknot, doubled in the gradings `1/2` and `-1/2`), and they have no torsion: the two
  rectangles joining the two generators are counted with opposite signs.
* The graded Euler characteristics of the source: `T - 1 + T⁻¹` for the trefoil,
  `T - 2 + T⁻¹ = (T^(-1/2) - T^(1/2))²` for the Hopf link and zero for the unlink.
* These values hold for every sign assignment, and for the Hopf link and the unlink for every
  choice of one column on each component; sign assignments and such choices exist.
* The choices are harmless: two grid diagrams presenting one link give isomorphic groups
  `KnotFloer.hatHomology` in every bidegree, for all sign assignments and all choices of one
  column on each component, and isomorphic groups `KnotFloer.hatLinkHomology` in every Maslov
  grading and every Alexander multi-grading indexed by the components of the link.  So every
  grid diagram that presents the unknot, the left-handed trefoil or the Hopf link gives the
  groups found above from one diagram: these are values of the invariant of the link.
* The formulas (1) to (4) that the source states for the groups `HFK-hat_d(L, i)` of an oriented
  link `L` hold for the groups `KnotFloer.hatHomology` of every grid diagram of `L`: the Euler
  characteristic `(T^(-1/2) - T^(1/2)) ^ (l - 1) * Δ_L(T)`, the mirror image
  (`(d, i)` goes to `(-d, -i)`), the conjugation symmetry (`(d, i)` goes to `(d - 2 * i, -i)`) and
  the reversal of the orientation.  The groups `KnotFloer.hatLinkHomology`, with an Alexander
  multi-grading and an integer Maslov grading, are another family: for links they do not satisfy
  the second formula.
-/

namespace KnotFloer

namespace HatHomologySanity

open scoped DirectSum

section LinkHomology

variable {n : ℕ} (G : Grid.Diagram n) (S : Grid.SignAssignment n)
  (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})

/-- The group `HL-hat_d(L, s)` is the grid homology group of the same bidegree with integer
coefficients and the signs of the sign assignment, in which the variables of the chosen columns
are set to zero. -/
theorem hatLinkHomology_eq_gridHomology (d : ℤ) (s : G.Component → ℚ) :
    hatLinkHomology G S u d s = G.gridHomology ℤ S.sign (Finset.univ.image u.1) d s :=
  rfl

/-- Each group `HL-hat_d(L, s)` is a finitely generated abelian group. -/
theorem finite_hatLinkHomology (d : ℤ) (s : G.Component → ℚ) :
    Module.Finite ℤ (hatLinkHomology G S u d s) :=
  G.finite_gridHomology ℤ S.sign (Finset.univ.image u.1) d s

/-- The groups `HL-hat_d(L, s)` are not zero in finitely many bidegrees only. -/
theorem finite_setOf_nontrivial_hatLinkHomology :
    {p : ℤ × (G.Component → ℚ) | Nontrivial (hatLinkHomology G S u p.1 p.2)}.Finite :=
  G.finite_setOf_nontrivial_gridHomology ℤ (S.isSignFunction ℤ) (Finset.univ.image u.1)
    fun c => ⟨u.1 c, Finset.mem_image_of_mem _ (Finset.mem_univ c), u.2 c⟩

/-- The Euler characteristic of the groups `HL-hat_d(L, s)`, a Laurent polynomial with one
variable `t_c` for each component `c`: multiplied by `1 - t_c⁻¹` for every column that is not
chosen, with `c` the component of the column, it is the signed count
`∑ x, (-1) ^ M(x) * t ^ A(x)` of the grid states `x`. -/
theorem gradedEulerChar_hatLinkHomology_mul_prod :
    Module.gradedEulerChar ℤ (fun (d : ℤ) (s : G.Component → ℚ) => hatLinkHomology G S u d s) *
        ∏ j ∈ (Finset.univ.image u.1)ᶜ,
          (1 - AddMonoidAlgebra.single (-(Pi.single (G.comp j) 1 : G.Component → ℚ)) (1 : ℤ)) =
      ∑ x : Equiv.Perm (Fin n),
        AddMonoidAlgebra.single (G.alexander x) ((G.maslov x).negOnePow : ℤ) :=
  G.gradedEulerChar_gridHomology_mul_prod ℤ (S.isSignFunction ℤ) (Finset.univ.image u.1)
    fun c => ⟨u.1 c, Finset.mem_image_of_mem _ (Finset.mem_univ c), u.2 c⟩

/-- A bidegree in which the group `HL-hat_d(L, s)` is not zero is the bidegree of a grid state:
its Maslov grading and its Alexander multi-grading are those of one grid state. -/
theorem exists_state_of_nontrivial_hatLinkHomology (d : ℤ) (s : G.Component → ℚ)
    (h : Nontrivial (hatLinkHomology G S u d s)) :
    ∃ x : Equiv.Perm (Fin n), G.maslov x = d ∧ G.alexander x = s :=
  G.exists_state_of_nontrivial_gridHomology ℤ (S.isSignFunction ℤ) (Finset.univ.image u.1)
    (fun c => ⟨u.1 c, Finset.mem_image_of_mem _ (Finset.mem_univ c), u.2 c⟩) d s h

/-- The groups `HL-hat_d(L, s)` do not depend on the sign assignment: two sign assignments give
isomorphic groups in every bidegree. -/
theorem nonempty_hatLinkHomology_linearEquiv (S₁ S₂ : Grid.SignAssignment n) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (hatLinkHomology G S₁ u d s ≃ₗ[ℤ] hatLinkHomology G S₂ u d s) :=
  G.nonempty_gridHomology_linearEquiv_of_signAssignment (k := ℤ) S₁ S₂ (Finset.univ.image u.1)
    d s

/-- The groups `HL-hat_d(L, s)` do not depend on the chosen columns either: for every grid
diagram, two sign assignments and two choices of one column on each component give isomorphic
groups in every bidegree. -/
theorem nonempty_hatLinkHomology_linearEquiv_of_columns (S₁ S₂ : Grid.SignAssignment n)
    (u₁ u₂ : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (hatLinkHomology G S₁ u₁ d s ≃ₗ[ℤ] hatLinkHomology G S₂ u₂ d s) := by
  obtain ⟨e₁⟩ := nonempty_hatLinkHomology_linearEquiv G u₁ S₁ S₂ d s
  have hm : Function.Injective (G.comp ∘ u₁.1) := fun c c' h => by
    have h' : G.comp (u₁.1 c) = G.comp (u₁.1 c') := h
    rwa [u₁.2 c, u₁.2 c'] at h'
  obtain ⟨e₂⟩ := G.nonempty_blockedHomology_image_equiv_image (k := ℤ) (S₂.isSignFunction ℤ) hm
    (fun c => (u₁.2 c).trans (u₂.2 c).symm) d s
  rw [← G.gridHomology_eq ℤ S₂.sign _ (S₂.isSignFunction ℤ),
    ← G.gridHomology_eq ℤ S₂.sign _ (S₂.isSignFunction ℤ)] at e₂
  exact ⟨e₁.trans e₂⟩

/-- The groups `HL-hat_d(L, s)` determine the tilde version of grid homology, in which all
variables are set to zero: in every bidegree the tilde group is the summand of that bidegree of
the tensor product of the groups `HL-hat` with `n_c - 1` copies of the module `V_c` for every
component `c`, where `n_c` is the number of `O`s on `c` and `V_c` is free on two generators, one
of Maslov grading `0` and Alexander multi-grading `0`, the other of Maslov grading `-1` and
Alexander multi-grading minus the basis vector of `c`. -/
theorem nonempty_tilde_linearEquiv_tensorV_hatLinkHomology (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology ℤ S.sign Finset.univ d s ≃ₗ[ℤ]
      G.tensorV ℤ (fun (d : ℤ) (s : G.Component → ℚ) => hatLinkHomology G S u d s)
        (fun c => G.numO c - 1) d s) :=
  G.nonempty_gridHomology_univ_equiv_tensorV_of_isSignFunction ℤ (S.isSignFunction ℤ) u.1 u.2 d s

/-- The unknot, from the grid diagram of grid number two with the `O`s on the diagonal:
`HL-hat_0(U, 0)` is infinite cyclic. -/
theorem unknot_link_zero (S : Grid.SignAssignment 2) :
    Nonempty (hatLinkHomology (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) : Grid.Diagram 2) S
      ⟨fun _ => 0, by decide⟩ 0 (fun _ => 0) ≃ₗ[ℤ] ℤ) := by
  have hcard : Fintype.card (Grid.Diagram.unknotTwo).Component = 1 :=
    Grid.Diagram.unknotTwo_card_component
  have : Nonempty (Grid.Diagram.unknotTwo).Component := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨f⟩ := Grid.Diagram.unknotTwo_blockedHomology_hat ℤ S.sign
  have key : Nonempty (hatLinkHomology Grid.Diagram.unknotTwo S ⟨fun _ => 0, by decide⟩ 0
      (fun _ => 0) ≃ₗ[ℤ] ℤ) := by
    unfold hatLinkHomology
    dsimp only
    rw [Finset.image_const Finset.univ_nonempty,
      Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    exact ⟨f⟩
  exact key

/-- The unknot, from the same diagram: the groups `HL-hat_d(U, s)` with `(d, s) ≠ (0, 0)` vanish.
Among them is the group in bidegree `(-1, -1)`, which is not zero when the variables of all
columns are set to zero. -/
theorem unknot_link_subsingleton (S : Grid.SignAssignment 2) (d : ℤ)
    (s : (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) : Grid.Diagram 2).Component → ℚ)
    (h : (d, s) ≠ (0, fun _ => 0)) :
    Subsingleton (hatLinkHomology (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) :
      Grid.Diagram 2) S ⟨fun _ => 0, by decide⟩ d s) := by
  have hcard : Fintype.card (Grid.Diagram.unknotTwo).Component = 1 :=
    Grid.Diagram.unknotTwo_card_component
  have : Nonempty (Grid.Diagram.unknotTwo).Component := Fintype.card_pos_iff.1 (by omega)
  have key : ∀ s' : (Grid.Diagram.unknotTwo).Component → ℚ, (d, s') ≠ (0, fun _ => 0) →
      Subsingleton (hatLinkHomology Grid.Diagram.unknotTwo S ⟨fun _ => 0, by decide⟩ d s') := by
    intro s' h'
    unfold hatLinkHomology
    dsimp only
    rw [Finset.image_const Finset.univ_nonempty,
      Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    exact Grid.Diagram.unknotTwo_blockedHomology_hat_subsingleton ℤ S.sign d s' h'
  exact key s h

/-- The Hopf link, from the grid diagram of grid number four with the `O`s on the diagonal and
each `X` two rows higher: the group in Maslov grading `1` and Alexander multi-grading
`(1/2, 1/2)` is infinite cyclic, for every sign assignment and every choice of one column on each
component. -/
theorem hopf_link_top (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).comp
        (u c) = c}) :
    Nonempty (hatLinkHomology (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4)
      S u 1 (fun _ => 1 / 2) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨f⟩ := Grid.Diagram.hopfFour_blockedHomology_top ℤ S.sign (Finset.univ.image u.1)
  rw [← Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)] at f
  exact ⟨f⟩

/-- The Hopf link, from the same diagram: among the Alexander multi-gradings whose entries add
up to at least `1`, all groups other than the one in Maslov grading `1` and multi-grading
`(1/2, 1/2)` vanish.  The multi-gradings `(1, 0)` and `(0, 1)`, with the same sum of entries,
carry no homology: the multi-grading is finer than the sum of its entries. -/
theorem hopf_link_subsingleton (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).comp
        (u c) = c})
    (d : ℤ)
    (s : (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).Component → ℚ)
    (hs : 1 ≤ ∑ c, s c) (h : (d, s) ≠ (1, fun _ => 1 / 2)) :
    Subsingleton (hatLinkHomology (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) :
      Grid.Diagram 4) S u d s) := by
  unfold hatLinkHomology
  rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
  exact Grid.Diagram.hopfFour_blockedHomology_subsingleton ℤ S.sign (Finset.univ.image u.1) d s
    hs h

/-- The unlink of two components, from the grid diagram of grid number four with the `X`s on the
diagonal and the `O`s on the antidiagonal, which draws two nested squares: the groups in Alexander
multi-grading `(0, 0)` and Maslov gradings `0` and `-1` are infinite cyclic, for every sign
assignment and every choice of one column on each component.  In Maslov grading `0` the complex
has one generator, which two rectangles join to the generator of Maslov grading `-1`; the signs
of these two rectangles are opposite, so neither group has torsion. -/
theorem unlink_link_zero (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).comp (u c) = c}) :
    Nonempty (hatLinkHomology (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4)
      S u 0 (fun _ => 0) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (hatLinkHomology (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4)
        S u (-1) (fun _ => 0) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨f⟩ := Grid.Diagram.unlinkFour_blockedHomology_zero ℤ (Finset.univ.image u.1) S
  obtain ⟨g⟩ := Grid.Diagram.unlinkFour_blockedHomology_neg_one ℤ (Finset.univ.image u.1) S
  rw [← Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)] at f g
  exact ⟨⟨f⟩, ⟨g⟩⟩

/-- The unlink of two components, from the same diagram: among the Alexander multi-gradings whose
entries add up to at least `0`, all groups other than the two in multi-grading `(0, 0)` and
Maslov gradings `0` and `-1` vanish. -/
theorem unlink_link_subsingleton (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).comp (u c) = c})
    (d : ℤ)
    (s : (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).Component → ℚ)
    (hs : 0 ≤ ∑ c, s c) (h : (d, s) ≠ (0, fun _ => 0)) (h' : (d, s) ≠ (-1, fun _ => 0)) :
    Subsingleton (hatLinkHomology (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4)
      S u d s) := by
  unfold hatLinkHomology
  rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
  exact Grid.Diagram.unlinkFour_blockedHomology_subsingleton ℤ (Finset.univ.image u.1) S.sign d s
    hs h h'

end LinkHomology

section General

variable {n : ℕ} (G : Grid.Diagram n) (S : Grid.SignAssignment n)
  (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})

/-- The group `HFK-hat_d(L, i)` vanishes unless `d` is an integer plus `(l - 1) / 2`, where `l`
is the number of components. -/
theorem subsingleton_of_forall_ne (d : ℚ) (i : ℤ)
    (h : ∀ m : ℤ, (m : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 ≠ d) :
    Subsingleton (hatHomology G S u d i) := by
  have : IsEmpty {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)} :=
    ⟨fun p => h p.1.1 p.2.1⟩
  unfold hatHomology
  exact Unique.instSubsingleton

/-- For a grid diagram of a knot, the group `HFK-hat_d(K, i)` is the hat grid homology group in
Maslov grading `d` and Alexander grading `i`. -/
theorem nonempty_linearEquiv_gridHomology (h : Fintype.card G.Component = 1) (d i : ℤ) :
    Nonempty (hatHomology G S u d i ≃ₗ[ℤ]
      G.gridHomology ℤ S.sign (Finset.univ.image u.1) d (fun _ => (i : ℚ))) := by
  obtain ⟨c₀, hc₀⟩ := Fintype.card_eq_one_iff.1 h
  have hsum : ∀ s : G.Component → ℚ, ∑ c, s c = s c₀ := by
    intro s
    rw [Finset.sum_eq_single c₀ (fun c _ hc => absurd (hc₀ c) hc)
      (fun hc => absurd (Finset.mem_univ c₀) hc)]
  have hp : ((d : ℤ) : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = (d : ℚ) ∧
      ∑ _c : G.Component, (i : ℚ) = (i : ℚ) := by
    refine ⟨?_, hsum _⟩
    rw [h]
    norm_num
  unfold hatHomology
  refine DirectSum.nonempty_linearEquiv_of_subsingletonB ℤ
    (fun p : {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = (d : ℚ) ∧ ∑ c, p.2 c = (i : ℚ)} =>
        G.gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2)
    ⟨(d, fun _ => (i : ℚ)), hp⟩ fun j hj => absurd (Subtype.ext (Prod.ext ?_ ?_)) hj
  · have hc : (Fintype.card G.Component : ℚ) = 1 := by exact_mod_cast h
    have h2 : ((j.1.1 : ℤ) : ℚ) = (d : ℚ) := by linarith [j.2.1]
    exact_mod_cast h2
  · funext c
    have h2 := j.2.2
    rw [hsum] at h2
    rw [hc₀ c]
    exact h2

/-- For a grid diagram of a knot, the group `HFK-hat_d(K, i)` is the hat link Floer homology
group `HL-hat_d(K, i)`: the two families coincide for knots. -/
theorem nonempty_linearEquiv_hatLinkHomology (h : Fintype.card G.Component = 1) (d i : ℤ) :
    Nonempty (hatHomology G S u d i ≃ₗ[ℤ] hatLinkHomology G S u d (fun _ => (i : ℚ))) :=
  nonempty_linearEquiv_gridHomology G S u h d i

/-- For a grid diagram of a knot, the group `HFK-hat_d(K, i)` vanishes as soon as the hat grid
homology groups in Alexander grading `i` and in the integer Maslov gradings equal to `d` do. -/
theorem subsingleton_of_card_eq_one (h : Fintype.card G.Component = 1) (d : ℚ) (i : ℤ)
    (hz : ∀ m : ℤ, (m : ℚ) = d →
      Subsingleton (G.gridHomology ℤ S.sign (Finset.univ.image u.1) m (fun _ => (i : ℚ)))) :
    Subsingleton (hatHomology G S u d i) := by
  by_cases hd : ∃ m : ℤ, (m : ℚ) = d
  · obtain ⟨m, rfl⟩ := hd
    obtain ⟨e⟩ := nonempty_linearEquiv_gridHomology G S u h m i
    have := hz m rfl
    exact e.toEquiv.subsingleton
  · refine subsingleton_of_forall_ne G S u d i fun m hm => hd ⟨m, ?_⟩
    rw [h] at hm
    rw [← hm]
    norm_num

/-- The groups `HFK-hat_d(L, i)` do not depend on the sign assignment: two sign assignments give
isomorphic groups in every bidegree. -/
theorem nonempty_hatHomology_linearEquiv (S₁ S₂ : Grid.SignAssignment n) (d : ℚ) (i : ℤ) :
    Nonempty (hatHomology G S₁ u d i ≃ₗ[ℤ] hatHomology G S₂ u d i) := by
  unfold hatHomology
  exact ⟨DFinsupp.mapRange.linearEquiv fun p =>
    Classical.choice (nonempty_hatLinkHomology_linearEquiv G u S₁ S₂ p.1.1 p.1.2)⟩

/-- The groups `HFK-hat_d(L, i)` do not depend on the chosen columns either: for every grid
diagram, two sign assignments and two choices of one column on each component give isomorphic
groups in every bidegree. -/
theorem nonempty_hatHomology_linearEquiv_of_columns (S₁ S₂ : Grid.SignAssignment n)
    (u₁ u₂ : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (d : ℚ) (i : ℤ) :
    Nonempty (hatHomology G S₁ u₁ d i ≃ₗ[ℤ] hatHomology G S₂ u₂ d i) := by
  unfold hatHomology
  exact ⟨DFinsupp.mapRange.linearEquiv fun p =>
    Classical.choice (nonempty_hatLinkHomology_linearEquiv_of_columns G S₁ S₂ u₁ u₂ p.1.1 p.1.2)⟩

end General

section Collapse

variable {n : ℕ} (G : Grid.Diagram n) (S : Grid.SignAssignment n)
  (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})

/-- Each group `HFK-hat_d(L, i)` is a finitely generated abelian group. -/
theorem finite_hatHomology (d : ℚ) (i : ℤ) : Module.Finite ℤ (hatHomology G S u d i) :=
  KnotFloer.finite_hatHomology G S u d i

/-- The groups `HFK-hat_d(L, i)` are not zero in finitely many bidegrees only. -/
theorem finite_setOf_nontrivial_hatHomology :
    {p : ℚ × ℤ | Nontrivial (hatHomology G S u p.1 p.2)}.Finite :=
  KnotFloer.finite_setOf_nontrivial_hatHomology G S u

/-- The Alexander multi-grading collapses: for a link with `l` components the rank of
`HFK-hat_d(L, i)` with `d = m + (l - 1) / 2` is the sum of the ranks of the groups `HL-hat_m(L, s)`
over the Alexander multi-gradings `s` whose entries add up to `i`. -/
theorem finrank_hatHomology_add (m i : ℤ) :
    Module.finrank ℤ (hatHomology G S u (m + ((Fintype.card G.Component : ℚ) - 1) / 2) i) =
      ∑ᶠ (s : G.Component → ℚ) (_ : ∑ c, s c = i),
        Module.finrank ℤ (hatLinkHomology G S u m s) := by
  classical
  have hN := finite_setOf_nontrivial_hatLinkHomology G S u
  have hz : ∀ s, Module.finrank ℤ (hatLinkHomology G S u m s) ≠ 0 → (m, s) ∈ hN.toFinset := by
    intro s hs
    rw [Set.Finite.mem_toFinset]
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    exact hs Module.finrank_zero_of_subsingleton
  rw [KnotFloer.finrank_hatHomology G S u hN.toFinset fun p hp => hN.mem_toFinset.2 hp]
  symm
  have hF : ∀ p : ℤ × (G.Component → ℚ), p ∈ hN.toFinset.filter (fun p : ℤ × (G.Component → ℚ) =>
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 =
        m + ((Fintype.card G.Component : ℚ) - 1) / 2 ∧ ∑ c, p.2 c = (i : ℚ)) ↔
      p ∈ hN.toFinset ∧ p.1 = m ∧ ∑ c, p.2 c = (i : ℚ) := fun p => by
    rw [Finset.mem_filter, add_left_inj, Int.cast_inj]
  refine (finsum_mem_eq_sum_of_inter_support_eq (s := {s : G.Component → ℚ | ∑ c, s c = i})
    (t := (hN.toFinset.filter fun p : ℤ × (G.Component → ℚ) =>
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 =
        m + ((Fintype.card G.Component : ℚ) - 1) / 2 ∧ ∑ c, p.2 c = (i : ℚ)).image Prod.snd)
    _ ?_).trans ?_
  · ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, hF]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨(m, s), ⟨hz s h2, rfl, h1⟩, rfl⟩, h2⟩
    · rintro ⟨⟨p, ⟨-, -, h1⟩, rfl⟩, h2⟩
      exact ⟨h1, h2⟩
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [← ((hF p).1 hp).2.1]
      rfl
    · intro p hp q hq h
      exact Prod.ext (((hF p).1 hp).2.1.trans ((hF q).1 hq).2.1.symm) h

/-- The groups with an Alexander multi-grading are given back as direct summands: if the entries of
`s` add up to the integer `i`, then `HL-hat_m(L, s)` is a direct summand of the group
`HFK-hat_d(L, i)` with `d = m + (l - 1) / 2`. -/
theorem exists_comp_eq_id_hatLinkHomology (m : ℤ) (s : G.Component → ℚ) (i : ℤ)
    (hs : ∑ c, s c = i) :
    ∃ (f : hatLinkHomology G S u m s →ₗ[ℤ]
        hatHomology G S u (m + ((Fintype.card G.Component : ℚ) - 1) / 2) i)
      (g : hatHomology G S u (m + ((Fintype.card G.Component : ℚ) - 1) / 2) i →ₗ[ℤ]
        hatLinkHomology G S u m s), g ∘ₗ f = LinearMap.id := by
  classical
  let p : {p : ℤ × (G.Component → ℚ) // (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 =
    m + ((Fintype.card G.Component : ℚ) - 1) / 2 ∧ ∑ c, p.2 c = (i : ℚ)} := ⟨(m, s), rfl, hs⟩
  refine ⟨(DirectSum.of (fun p : {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 =
        m + ((Fintype.card G.Component : ℚ) - 1) / 2 ∧ ∑ c, p.2 c = (i : ℚ)} =>
      hatLinkHomology G S u p.1.1 p.1.2) p).toIntLinearMap,
    (DFinsupp.evalAddMonoidHom p).toIntLinearMap, ?_⟩
  ext x
  exact DirectSum.of_eq_same (β := fun p : {p : ℤ × (G.Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 =
        m + ((Fintype.card G.Component : ℚ) - 1) / 2 ∧ ∑ c, p.2 c = (i : ℚ)} =>
      hatLinkHomology G S u p.1.1 p.1.2) p x

end Collapse

section Transpose

/-- Direct sums of families of abelian groups that agree along a bijection of the indices are
isomorphic. -/
theorem nonempty_directSum_linearEquiv {R ι κ : Type*} [CommRing R] {M : ι → ModuleCat.{0} R}
    {N : κ → ModuleCat.{0} R} (e : ι ≃ κ) (h : ∀ i, Nonempty (M i ≃ₗ[R] N (e i))) :
    Nonempty ((⨁ i, M i) ≃ₗ[R] ⨁ k, N k) :=
  ⟨(DFinsupp.mapRange.linearEquiv fun i => Classical.choice (h i)).trans
    (DirectSum.lequivCongrLeft R e.symm (M := fun k => N k)).symm⟩

/-- The groups do not change when the grid diagram is reflected in its diagonal, which reverses the
orientation of every component of the link. -/
theorem nonempty_hatHomology_linearEquiv_transpose {n : ℕ} (G : Grid.Diagram n)
    (S S' : Grid.SignAssignment n) (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : G.transpose.Component → Fin n // ∀ c, G.transpose.comp (u c) = c}) (d : ℚ) (i : ℤ) :
    Nonempty (hatHomology G S u d i ≃ₗ[ℤ] hatHomology G.transpose S' u' d i) := by
  obtain ⟨ε, hε⟩ := G.exists_equiv_component_transpose
  -- the columns of the transpose through the chosen `O`s
  let v : {u : G.transpose.Component → Fin n // ∀ c, G.transpose.comp (u c) = c} :=
    ⟨fun c => G.O (u.1 (ε.symm c)), fun c => by rw [← hε, u.2, ε.apply_symm_apply]⟩
  have hv : (Finset.univ.image u.1).map G.O.toEmbedding = Finset.univ.image v.1 := by
    ext a
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨ε c, by simp [v]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨ε.symm c, rfl⟩, rfl⟩
  have key : ∀ (m : ℤ) (s : G.Component → ℚ), Nonempty (hatLinkHomology G S u m s ≃ₗ[ℤ]
      hatLinkHomology G.transpose S' u' m (s ∘ ε.symm)) := fun m s => by
    obtain ⟨φ⟩ := Grid.Diagram.nonempty_gridHomology_linearEquiv_of_inv (k := ℤ) (G := G)
      (G' := G.transpose) rfl rfl S S' (Finset.univ.image u.1) m (s := s) (s' := s ∘ ε.symm)
      fun a => by rw [← hε, Function.comp_apply, ε.symm_apply_apply]
    rw [hv] at φ
    obtain ⟨ψ⟩ := nonempty_hatLinkHomology_linearEquiv_of_columns G.transpose S' S' v u' m
      (s ∘ ε.symm)
    exact ⟨φ.trans ψ⟩
  let κ : {p : ℤ × (G.Component → ℚ) //
        (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)} ≃
      {p : ℤ × (G.transpose.Component → ℚ) //
        (p.1 : ℚ) + ((Fintype.card G.transpose.Component : ℚ) - 1) / 2 = d ∧
          ∑ c, p.2 c = (i : ℚ)} :=
    (Equiv.prodCongr (Equiv.refl ℤ) (ε.arrowCongr (Equiv.refl ℚ))).subtypeEquiv fun p => by
      rw [← Fintype.card_congr ε]
      refine and_congr Iff.rfl ?_
      rw [← ε.symm.sum_comp]
      rfl
  have hκ : ∀ p, Nonempty (hatLinkHomology G S u p.1.1 p.1.2 ≃ₗ[ℤ]
      hatLinkHomology G.transpose S' u' (κ p).1.1 (κ p).1.2) := fun p => key p.1.1 p.1.2
  unfold hatHomology
  exact nonempty_directSum_linearEquiv κ hκ

end Transpose

section Unknot

/-- The unknot, from the grid diagram of grid number two with the `O`s on the diagonal:
`HFK-hat_0(U, 0)` is infinite cyclic. -/
theorem unknot_zero (S : Grid.SignAssignment 2) :
    Nonempty (hatHomology (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) : Grid.Diagram 2) S
      ⟨fun _ => 0, by decide⟩ 0 0 ≃ₗ[ℤ] ℤ) := by
  have hcard : Fintype.card (Grid.Diagram.unknotTwo).Component = 1 :=
    Grid.Diagram.unknotTwo_card_component
  have : Nonempty (Grid.Diagram.unknotTwo).Component := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨e⟩ := nonempty_linearEquiv_gridHomology Grid.Diagram.unknotTwo S
    ⟨fun _ => 0, by decide⟩ hcard 0 0
  obtain ⟨f⟩ := Grid.Diagram.unknotTwo_blockedHomology_hat ℤ S.sign
  dsimp only at e
  rw [Finset.image_const Finset.univ_nonempty,
    Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)] at e
  exact ⟨e.trans f⟩

/-- The unknot, from the same diagram: the groups `HFK-hat_d(U, i)` with `(d, i) ≠ (0, 0)`
vanish. -/
theorem unknot_subsingleton (S : Grid.SignAssignment 2) (d : ℚ) (i : ℤ) (h : (d, i) ≠ (0, 0)) :
    Subsingleton (hatHomology (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) : Grid.Diagram 2)
      S ⟨fun _ => 0, by decide⟩ d i) := by
  have hcard : Fintype.card (Grid.Diagram.unknotTwo).Component = 1 :=
    Grid.Diagram.unknotTwo_card_component
  have : Nonempty (Grid.Diagram.unknotTwo).Component := Fintype.card_pos_iff.1 (by omega)
  refine subsingleton_of_card_eq_one Grid.Diagram.unknotTwo S ⟨fun _ => 0, by decide⟩ hcard d i
    fun m hm => ?_
  dsimp only
  rw [Finset.image_const Finset.univ_nonempty,
    Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
  refine Grid.Diagram.unknotTwo_blockedHomology_hat_subsingleton ℤ S.sign m (fun _ => (i : ℚ))
    fun hmi => ?_
  obtain ⟨hm0, hi⟩ := Prod.mk.inj hmi
  have hi' : (i : ℚ) = 0 := congrFun hi (Classical.arbitrary _)
  refine h (Prod.ext ?_ ?_)
  · rw [← hm, hm0]
    norm_num
  · exact_mod_cast hi'

/-- The graded Euler characteristic of the hat knot Floer homology of the unknot is `1`. -/
theorem gradedEulerChar_unknot (S : Grid.SignAssignment 2) :
    Module.gradedEulerChar ℤ (fun e i : ℤ =>
      hatHomology (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) : Grid.Diagram 2) S
        ⟨fun _ => 0, by decide⟩ (e : ℚ) i) = 1 := by
  rw [← Module.GradedEulerCharSanity.gradedEulerChar_single_zero]
  refine Module.GradedEulerCharSanity.gradedEulerChar_congr _ _ fun d s => ?_
  by_cases h : d = 0 ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩]
    exact (Classical.choice (unknot_zero S)).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  · rw [if_neg h]
    have hne : (((d : ℤ) : ℚ), s) ≠ (0, 0) := by
      intro hds
      obtain ⟨hd, hs⟩ := Prod.mk.inj hds
      exact h ⟨by exact_mod_cast hd, hs⟩
    have := unknot_subsingleton S (d : ℚ) s hne
    exact LinearEquiv.ofSubsingleton _ _

end Unknot

section Trefoil

/-- A trefoil, from the grid diagram of grid number five with the `O`s on the diagonal and each
`X` two rows higher: the group in Alexander grading `1` and Maslov grading `2` is infinite
cyclic. -/
theorem trefoil_top (S : Grid.SignAssignment 5) :
    Nonempty (hatHomology (Grid.Diagram.mk 1
      ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩ (by decide) : Grid.Diagram 5)
      S ⟨fun _ => 0, by decide⟩ 2 1 ≃ₗ[ℤ] ℤ) := by
  have := Grid.Diagram.trefoilFive_nonempty_component
  obtain ⟨e⟩ := nonempty_linearEquiv_gridHomology Grid.Diagram.trefoilFive S
    ⟨fun _ => 0, by decide⟩ Grid.Diagram.trefoilFive_card_component 2 1
  obtain ⟨f⟩ := Grid.Diagram.trefoilFive_blockedHomology_two_one ℤ S.sign
  dsimp only at e
  rw [Finset.image_const Finset.univ_nonempty,
    Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)] at e
  have hs : (fun _ : (Grid.Diagram.trefoilFive).Component => (((1 : ℤ)) : ℚ)) = fun _ => 1 := by
    funext c
    norm_num
  rw [hs] at e
  have h2 : (((2 : ℤ) : ℚ)) = 2 := by norm_num
  rw [h2] at e
  exact ⟨e.trans f⟩

/-- The same trefoil: in Alexander grading `1` the groups in Maslov gradings other than `2`
vanish. -/
theorem trefoil_one_subsingleton (S : Grid.SignAssignment 5) (d : ℚ) (hd : d ≠ 2) :
    Subsingleton (hatHomology (Grid.Diagram.mk 1
      ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩ (by decide) : Grid.Diagram 5)
      S ⟨fun _ => 0, by decide⟩ d 1) := by
  have := Grid.Diagram.trefoilFive_nonempty_component
  refine subsingleton_of_card_eq_one Grid.Diagram.trefoilFive S ⟨fun _ => 0, by decide⟩
    Grid.Diagram.trefoilFive_card_component d 1 fun m hm => ?_
  dsimp only
  rw [Finset.image_const Finset.univ_nonempty]
  have hs : (fun _ : (Grid.Diagram.trefoilFive).Component => (((1 : ℤ)) : ℚ)) = fun _ => 1 := by
    funext c
    norm_num
  rw [hs, Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
  refine Grid.Diagram.trefoilFive_blockedHomology_one_subsingleton ℤ S.sign m fun hm2 => hd ?_
  rw [← hm, hm2]
  norm_num

/-- The same trefoil: the groups in Alexander gradings above `1`, the genus of the trefoil,
vanish. -/
theorem trefoil_subsingleton_of_one_lt (S : Grid.SignAssignment 5) (d : ℚ) (i : ℤ) (hi : 1 < i) :
    Subsingleton (hatHomology (Grid.Diagram.mk 1
      ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩ (by decide) : Grid.Diagram 5)
      S ⟨fun _ => 0, by decide⟩ d i) := by
  have := Grid.Diagram.trefoilFive_nonempty_component
  refine subsingleton_of_card_eq_one Grid.Diagram.trefoilFive S ⟨fun _ => 0, by decide⟩
    Grid.Diagram.trefoilFive_card_component d i fun m _ => ?_
  dsimp only
  rw [Finset.image_const Finset.univ_nonempty,
    Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
  exact Grid.Diagram.trefoilFive_blockedHomology_subsingleton_of_lt ℤ S.sign m _
    fun _ => by exact_mod_cast hi

end Trefoil

section Hopf

/-- The Hopf link, from the grid diagram of grid number four with the `O`s on the diagonal and
each `X` two rows higher: the group in Alexander grading `1` and Maslov grading `3/2` is infinite
cyclic, for every sign assignment and every choice of one column on each component. -/
theorem hopf_top (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).comp
        (u c) = c}) :
    Nonempty (hatHomology (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4)
      S u (3 / 2) 1 ≃ₗ[ℤ] ℤ) := by
  have hcard : Fintype.card (Grid.Diagram.hopfFour).Component = 2 :=
    Grid.Diagram.hopfFour_card_component
  have hp : (((1 : ℤ) : ℚ)) + ((Fintype.card (Grid.Diagram.hopfFour).Component : ℚ) - 1) / 2 =
      3 / 2 ∧ ∑ _c : (Grid.Diagram.hopfFour).Component, (1 / 2 : ℚ) = ((1 : ℤ) : ℚ) := by
    rw [Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  obtain ⟨f⟩ := Grid.Diagram.hopfFour_blockedHomology_top ℤ S.sign (Finset.univ.image u.1)
  rw [← Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)] at f
  obtain ⟨e⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB ℤ
    (fun p : {p : ℤ × ((Grid.Diagram.hopfFour).Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card (Grid.Diagram.hopfFour).Component : ℚ) - 1) / 2 = 3 / 2 ∧
        ∑ c, p.2 c = ((1 : ℤ) : ℚ)} =>
        (Grid.Diagram.hopfFour).gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2)
    ⟨(1, fun _ => 1 / 2), hp⟩ fun j hj => by
      rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
      exact Grid.Diagram.hopfFour_blockedHomology_subsingleton ℤ S.sign (Finset.univ.image u.1)
        j.1.1 j.1.2 (by rw [j.2.2]; norm_num) fun hj' => hj (Subtype.ext hj')
  exact ⟨e.trans f⟩

/-- The Hopf link, from the same diagram: in Alexander gradings `i ≥ 1` all other groups
vanish. -/
theorem hopf_subsingleton_of_one_le (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).comp
        (u c) = c})
    (d : ℚ) (i : ℤ) (hi : 1 ≤ i) (h : (d, i) ≠ (3 / 2, 1)) :
    Subsingleton (hatHomology (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4)
      S u d i) := by
  have hcard : Fintype.card (Grid.Diagram.hopfFour).Component = 2 :=
    Grid.Diagram.hopfFour_card_component
  have : ∀ p : {p : ℤ × ((Grid.Diagram.hopfFour).Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card (Grid.Diagram.hopfFour).Component : ℚ) - 1) / 2 = d ∧
        ∑ c, p.2 c = (i : ℚ)},
      Subsingleton
        ((Grid.Diagram.hopfFour).gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2) := by
    intro p
    rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    refine Grid.Diagram.hopfFour_blockedHomology_subsingleton ℤ S.sign (Finset.univ.image u.1)
      p.1.1 p.1.2 ?_ fun hp => h ?_
    · rw [p.2.2]
      exact_mod_cast hi
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hp
      have hd := p.2.1
      have hs := p.2.2
      rw [h1, hcard] at hd
      rw [h2, Finset.sum_const, Finset.card_univ, hcard] at hs
      refine Prod.ext ?_ ?_
      · rw [← hd]
        norm_num
      · have hs' : ((1 : ℤ) : ℚ) = (i : ℚ) := by
          rw [← hs]
          norm_num
        exact_mod_cast hs'.symm
  change Subsingleton (ModuleCat.of ℤ (⨁ p : {p : ℤ × ((Grid.Diagram.hopfFour).Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card (Grid.Diagram.hopfFour).Component : ℚ) - 1) / 2 = d ∧
        ∑ c, p.2 c = (i : ℚ)},
      (Grid.Diagram.hopfFour).gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2))
  exact Unique.instSubsingleton

/-- The Maslov gradings of a link with two components are half-integers: the groups of the Hopf
link in integer Maslov gradings vanish. -/
theorem hopf_subsingleton_int (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).comp
        (u c) = c})
    (d i : ℤ) :
    Subsingleton (hatHomology (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4)
      S u (d : ℚ) i) := by
  refine subsingleton_of_forall_ne Grid.Diagram.hopfFour S u (d : ℚ) i fun m hm => ?_
  rw [Grid.Diagram.hopfFour_card_component] at hm
  have h2 : ((2 * m + 1 : ℤ) : ℚ) = ((2 * d : ℤ) : ℚ) := by
    push_cast
    linarith
  have h3 : 2 * m + 1 = 2 * d := by exact_mod_cast h2
  omega

/-- The statements above are not empty: sign assignments exist.  For some sign assignment the
group of the unknot in bidegree `(0, 0)` and the top group of the trefoil are infinite cyclic. -/
theorem exists_signAssignment_top :
    (∃ S : Grid.SignAssignment 2,
      Nonempty (hatHomology (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) : Grid.Diagram 2) S
        ⟨fun _ => 0, by decide⟩ 0 0 ≃ₗ[ℤ] ℤ)) ∧
    ∃ S : Grid.SignAssignment 5,
      Nonempty (hatHomology (Grid.Diagram.mk 1
        ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩ (by decide) : Grid.Diagram 5)
        S ⟨fun _ => 0, by decide⟩ 2 1 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨S₂⟩ := Grid.nonempty_signAssignment 2
  obtain ⟨S₅⟩ := Grid.nonempty_signAssignment 5
  exact ⟨⟨S₂, unknot_zero S₂⟩, S₅, trefoil_top S₅⟩

/-- Choices of one column on each component exist as well: for some sign assignment and some
choice of columns the top group of the Hopf link is infinite cyclic. -/
theorem exists_signAssignment_hopf_top :
    ∃ (S : Grid.SignAssignment 4)
      (u : {u : (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).Component →
        Fin 4 // ∀ c, (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).comp
          (u c) = c}),
      Nonempty (hatHomology (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4)
        S u (3 / 2) 1 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨S₄⟩ := Grid.nonempty_signAssignment 4
  exact ⟨S₄, ⟨fun c => if c = Grid.Diagram.comp _ 0 then 0 else 1, by decide⟩, hopf_top S₄ _⟩

end Hopf

section Unlink

/-- The unlink of two components, from the grid diagram of grid number four with the `X`s on the
diagonal and the `O`s on the antidiagonal, which draws two nested squares: the group in Alexander
grading `0` and Maslov grading `1/2` is infinite cyclic, for every sign assignment and every
choice of one column on each component. -/
theorem unlink_half (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).comp (u c) = c}) :
    Nonempty (hatHomology (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4)
      S u (1 / 2) 0 ≃ₗ[ℤ] ℤ) := by
  have hcard : Fintype.card (Grid.Diagram.unlinkFour).Component = 2 :=
    Grid.Diagram.unlinkFour_card_component
  have hp : (((0 : ℤ) : ℚ)) + ((Fintype.card (Grid.Diagram.unlinkFour).Component : ℚ) - 1) / 2 =
      1 / 2 ∧ ∑ _c : (Grid.Diagram.unlinkFour).Component, (0 : ℚ) = ((0 : ℤ) : ℚ) := by
    rw [hcard]
    norm_num
  obtain ⟨f⟩ := Grid.Diagram.unlinkFour_blockedHomology_zero ℤ (Finset.univ.image u.1) S
  rw [← Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)] at f
  obtain ⟨e⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB ℤ
    (fun p : {p : ℤ × ((Grid.Diagram.unlinkFour).Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card (Grid.Diagram.unlinkFour).Component : ℚ) - 1) / 2 = 1 / 2 ∧
        ∑ c, p.2 c = ((0 : ℤ) : ℚ)} =>
        (Grid.Diagram.unlinkFour).gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2)
    ⟨(0, fun _ => 0), hp⟩ fun j hj => by
      rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
      refine Grid.Diagram.unlinkFour_blockedHomology_subsingleton ℤ (Finset.univ.image u.1)
        S.sign j.1.1 j.1.2 (by rw [j.2.2]; norm_num) (fun hj' => hj (Subtype.ext hj')) fun hj' => ?_
      have h1 := j.2.1
      rw [(Prod.mk.inj hj').1, hcard] at h1
      norm_num at h1
  exact ⟨e.trans f⟩

/-- The unlink of two components, from the same diagram: the group in Alexander grading `0` and
Maslov grading `-1/2` is infinite cyclic as well.  These are the groups of the split union of two
unknots in the source: the groups of the unknot, tensored with a group of rank one in each of the
gradings `1/2` and `-1/2`. -/
theorem unlink_neg_half (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).comp (u c) = c}) :
    Nonempty (hatHomology (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4)
      S u (-1 / 2) 0 ≃ₗ[ℤ] ℤ) := by
  have hcard : Fintype.card (Grid.Diagram.unlinkFour).Component = 2 :=
    Grid.Diagram.unlinkFour_card_component
  have hp : (((-1 : ℤ) : ℚ)) + ((Fintype.card (Grid.Diagram.unlinkFour).Component : ℚ) - 1) / 2 =
      -1 / 2 ∧ ∑ _c : (Grid.Diagram.unlinkFour).Component, (0 : ℚ) = ((0 : ℤ) : ℚ) := by
    rw [hcard]
    norm_num
  obtain ⟨f⟩ := Grid.Diagram.unlinkFour_blockedHomology_neg_one ℤ (Finset.univ.image u.1) S
  rw [← Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)] at f
  obtain ⟨e⟩ := DirectSum.nonempty_linearEquiv_of_subsingletonB ℤ
    (fun p : {p : ℤ × ((Grid.Diagram.unlinkFour).Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card (Grid.Diagram.unlinkFour).Component : ℚ) - 1) / 2 = -1 / 2 ∧
        ∑ c, p.2 c = ((0 : ℤ) : ℚ)} =>
        (Grid.Diagram.unlinkFour).gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2)
    ⟨(-1, fun _ => 0), hp⟩ fun j hj => by
      rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
      refine Grid.Diagram.unlinkFour_blockedHomology_subsingleton ℤ (Finset.univ.image u.1)
        S.sign j.1.1 j.1.2 (by rw [j.2.2]; norm_num) (fun hj' => ?_) fun hj' => hj (Subtype.ext hj')
      have h1 := j.2.1
      rw [(Prod.mk.inj hj').1, hcard] at h1
      norm_num at h1
  exact ⟨e.trans f⟩

/-- The unlink of two components, from the same diagram: in Alexander gradings `i ≥ 0` all other
groups vanish. -/
theorem unlink_subsingleton_of_nonneg (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).comp (u c) = c})
    (d : ℚ) (i : ℤ) (hi : 0 ≤ i) (h : (d, i) ≠ (1 / 2, 0)) (h' : (d, i) ≠ (-1 / 2, 0)) :
    Subsingleton (hatHomology (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4)
      S u d i) := by
  have hcard : Fintype.card (Grid.Diagram.unlinkFour).Component = 2 :=
    Grid.Diagram.unlinkFour_card_component
  have key : ∀ (m : ℤ) (p : {p : ℤ × ((Grid.Diagram.unlinkFour).Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card (Grid.Diagram.unlinkFour).Component : ℚ) - 1) / 2 = d ∧
        ∑ c, p.2 c = (i : ℚ)}), (p.1.1, p.1.2) = (m, fun _ => 0) →
      (d, i) = ((m : ℚ) + 1 / 2, 0) := by
    intro m p hp
    obtain ⟨h1, h2⟩ := Prod.mk.inj hp
    have hd := p.2.1
    have hs := p.2.2
    rw [h1, hcard] at hd
    rw [h2, Finset.sum_const, smul_zero] at hs
    refine Prod.ext ?_ ?_
    · rw [← hd]
      norm_num
    · exact_mod_cast hs.symm
  have : ∀ p : {p : ℤ × ((Grid.Diagram.unlinkFour).Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card (Grid.Diagram.unlinkFour).Component : ℚ) - 1) / 2 = d ∧
        ∑ c, p.2 c = (i : ℚ)},
      Subsingleton
        ((Grid.Diagram.unlinkFour).gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2) := by
    intro p
    rw [Grid.Diagram.gridHomology_eq _ ℤ S.sign _ (S.isSignFunction ℤ)]
    refine Grid.Diagram.unlinkFour_blockedHomology_subsingleton ℤ (Finset.univ.image u.1) S.sign
      p.1.1 p.1.2 ?_ (fun hp => h ?_) fun hp => h' ?_
    · rw [p.2.2]
      exact_mod_cast hi
    · rw [key 0 p hp]
      norm_num
    · rw [key (-1) p hp]
      norm_num
  change Subsingleton (ModuleCat.of ℤ (⨁ p : {p : ℤ × ((Grid.Diagram.unlinkFour).Component → ℚ) //
      (p.1 : ℚ) + ((Fintype.card (Grid.Diagram.unlinkFour).Component : ℚ) - 1) / 2 = d ∧
        ∑ c, p.2 c = (i : ℚ)},
      (Grid.Diagram.unlinkFour).gridHomology ℤ S.sign (Finset.univ.image u.1) p.1.1 p.1.2))
  exact Unique.instSubsingleton

/-- The statements on the unlink are not empty: for some sign assignment and some choice of one
column on each component its two groups in Alexander grading `0` are infinite cyclic. -/
theorem exists_signAssignment_unlink :
    ∃ (S : Grid.SignAssignment 4)
      (u : {u : (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).Component →
        Fin 4 // ∀ c, (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).comp
          (u c) = c}),
      Nonempty (hatHomology (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4)
        S u (1 / 2) 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (hatHomology (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4)
        S u (-1 / 2) 0 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨S₄⟩ := Grid.nonempty_signAssignment 4
  exact ⟨S₄, ⟨fun c => if c = Grid.Diagram.comp _ 0 then 0 else 1, by decide⟩,
    unlink_half S₄ _, unlink_neg_half S₄ _⟩

end Unlink

section EulerCharacteristic

open LaurentPolynomial

variable {n : ℕ} (G : Grid.Diagram n) (S : Grid.SignAssignment n)
  (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})

/-- Sorting the grid states by their total Alexander grading. -/
theorem stateSum_eq_sum (N : ℕ) (a : ℤ) (c : Fin N → ℤ)
    (h : ∀ x, ∃ k : Fin N, ⌊∑ c, G.alexander x c⌋ = (k : ℤ) + a)
    (hc : ∀ k : Fin N, ∑ x with ⌊∑ c, G.alexander x c⌋ = (k : ℤ) + a,
      ((G.maslov x).negOnePow : ℤ) = c k) :
    G.stateSum = ∑ k : Fin N, c k • T ((k : ℤ) + a) := by
  choose f hf using h
  have hfk : ∀ x k, f x = k ↔ ⌊∑ c, G.alexander x c⌋ = (k : ℤ) + a := fun x k =>
    ⟨fun h => h ▸ hf x, fun h => Fin.ext (by have := (hf x).symm.trans h; omega)⟩
  unfold Grid.Diagram.stateSum
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hc k, Finset.sum_smul]
  refine Finset.sum_congr (Finset.filter_congr fun x _ => hfk x k) fun x hx => ?_
  rw [← (Finset.mem_filter.1 hx).2]
  rfl

/-- A Laurent polynomial is determined by its product with a power of `1 - T⁻¹`. -/
theorem eq_of_mul_pow (r : ℕ) {p q : ℤ[T;T⁻¹]}
    (h : p * (1 - T (-1)) ^ r = q * (1 - T (-1)) ^ r) : p = q := by
  refine mul_right_cancel₀ (pow_ne_zero r fun h0 => ?_) h
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1)) h0
  simp at h1


/-- The Hopf link: the graded Euler characteristic, in which the group of Maslov grading `d` counts
with the sign `(-1) ^ (d + 1 / 2)`, is `T - 2 + T⁻¹`, the product of `T^(-1/2) - T^(1/2)` with the
Alexander–Conway polynomial `T^(-1/2) - T^(1/2)` of the link. -/
theorem gradedEulerChar_hopf (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4).comp
        (u c) = c}) :
    Module.gradedEulerChar ℤ (fun e i : ℤ =>
      hatHomology (Grid.Diagram.mk 1 (finRotate 4 ^ 2) (by decide) : Grid.Diagram 4) S u
        ((e : ℚ) - 1 / 2) i) = (T 1 - 2 + T (-1) : ℤ[T;T⁻¹]) := by
  have h := (gradedEulerChar_hatHomology_mul_stateSum Grid.Diagram.hopfFour S u (by norm_num)).2.2
  have hs : (Grid.Diagram.hopfFour).stateSum =
      ∑ k : Fin 5, (![-1, 4, -6, 4, -1] k : ℤ) • T ((k : ℤ) + (-3)) :=
    stateSum_eq_sum _ 5 (-3) _ (by decide +kernel) (by decide +kernel)
  rw [hs, Grid.Diagram.hopfFour_card_component] at h
  have h2 : (((2 : ℕ) : ℚ) - 1) / 2 = 1 / 2 := by norm_num
  rw [h2] at h
  refine eq_of_mul_pow 2 (h.trans ?_)
  have e1 : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have e2 : (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 := by rw [T_pow]; norm_num
  have e3 : (T (-3) : ℤ[T;T⁻¹]) = T (-1) ^ 3 := by rw [T_pow]; norm_num
  have e : (∑ k : Fin 5, (![-1, 4, -6, 4, -1] k : ℤ) • T ((k : ℤ) + (-3)) : ℤ[T;T⁻¹]) =
      -T (-3) + 4 * T (-2) - 6 * T (-1) + 4 - T 1 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [e, e2, e3]
  linear_combination (2 - T (-1)) * e1


/-- The trefoil: the graded Euler characteristic is `T - 1 + T⁻¹`, its Alexander polynomial. -/
theorem gradedEulerChar_trefoil (S : Grid.SignAssignment 5) :
    Module.gradedEulerChar ℤ (fun e i : ℤ => hatHomology (Grid.Diagram.mk 1
      ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩ (by decide) : Grid.Diagram 5)
      S ⟨fun _ => 0, by decide⟩ (e : ℚ) i) = (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) := by
  have h := (gradedEulerChar_hatHomology_mul_stateSum Grid.Diagram.trefoilFive S
    ⟨fun _ => 0, by decide⟩ (by norm_num)).2.2
  have hs : (Grid.Diagram.trefoilFive).stateSum =
      ∑ k : Fin 7, (![1, -5, 11, -14, 11, -5, 1] k : ℤ) • T ((k : ℤ) + (-5)) :=
    stateSum_eq_sum _ 7 (-5) _ (by decide +kernel) (by decide +kernel)
  rw [hs, Grid.Diagram.trefoilFive_card_component] at h
  have hq : ∀ (q q' : ℚ) (i : ℤ), q = q' → Nonempty
      (hatHomology Grid.Diagram.trefoilFive S ⟨fun _ => 0, by decide⟩ q i ≃ₗ[ℤ]
        hatHomology Grid.Diagram.trefoilFive S ⟨fun _ => 0, by decide⟩ q' i) := by
    rintro q _ i rfl
    exact ⟨LinearEquiv.refl ℤ _⟩
  have key : Module.gradedEulerChar ℤ (fun e i : ℤ =>
        hatHomology Grid.Diagram.trefoilFive S ⟨fun _ => 0, by decide⟩ (e : ℚ) i) =
      Module.gradedEulerChar ℤ (fun e i : ℤ => hatHomology Grid.Diagram.trefoilFive S
        ⟨fun _ => 0, by decide⟩ ((e : ℚ) - (((1 : ℕ) : ℚ) - 1) / 2) i) :=
    Module.GradedEulerCharSanity.gradedEulerChar_congr _ _ fun e i =>
      Classical.choice (hq _ _ i (by norm_num))
  refine Eq.trans key (eq_of_mul_pow 4 (h.trans ?_))
  have e1 : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have e2 : (T (-2) : ℤ[T;T⁻¹]) = T (-1) ^ 2 := by rw [T_pow]; norm_num
  have e3 : (T (-3) : ℤ[T;T⁻¹]) = T (-1) ^ 3 := by rw [T_pow]; norm_num
  have e4 : (T (-4) : ℤ[T;T⁻¹]) = T (-1) ^ 4 := by rw [T_pow]; norm_num
  have e5 : (T (-5) : ℤ[T;T⁻¹]) = T (-1) ^ 5 := by rw [T_pow]; norm_num
  have e : (∑ k : Fin 7, (![1, -5, 11, -14, 11, -5, 1] k : ℤ) • T ((k : ℤ) + (-5)) : ℤ[T;T⁻¹]) =
      T (-5) - 5 * T (-4) + 11 * T (-3) - 14 * T (-2) + 11 * T (-1) - 5 + T 1 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [e, e2, e3, e4, e5]
  linear_combination (4 - 6 * T (-1) + 4 * T (-1) ^ 2 - T (-1) ^ 3) * e1

/-- The unlink of two components: the graded Euler characteristic is zero, as is the
Alexander–Conway polynomial of a split link. -/
theorem gradedEulerChar_unlink (S : Grid.SignAssignment 4)
    (u : {u : (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).Component →
      Fin 4 // ∀ c, (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4).comp (u c) = c}) :
    Module.gradedEulerChar ℤ (fun e i : ℤ =>
      hatHomology (Grid.Diagram.mk Fin.revPerm 1 (by decide) : Grid.Diagram 4) S u
        ((e : ℚ) - 1 / 2) i) = (0 : ℤ[T;T⁻¹]) := by
  have h := (gradedEulerChar_hatHomology_mul_stateSum Grid.Diagram.unlinkFour S u
    (by norm_num)).2.2
  have hs : (Grid.Diagram.unlinkFour).stateSum =
      ∑ k : Fin 5, (![0, 0, 0, 0, 0] k : ℤ) • T ((k : ℤ) + (-3)) :=
    stateSum_eq_sum _ 5 (-3) _ (by decide +kernel) (by decide +kernel)
  rw [hs, Grid.Diagram.unlinkFour_card_component] at h
  have h2 : (((2 : ℕ) : ℚ) - 1) / 2 = 1 / 2 := by norm_num
  rw [h2] at h
  refine eq_of_mul_pow 2 (h.trans ?_)
  simp [Fin.sum_univ_succ]

end EulerCharacteristic

section Invariance

open scoped Manifold

/-- The choices are harmless for the hat link Floer groups: let `G` and `G'` be grid diagrams
presenting one link `L` with `l` numbered components, with marked columns `start` and `start'`,
and let `e` and `e'` number the components of the two diagrams as those of `L`.  Then, for all
sign assignments and all choices of one column on each component, the groups of `G` and of `G'`
in the same Maslov grading `d` and the same Alexander multi-grading `s`, indexed by the
components of `L`, are isomorphic. -/
theorem nonempty_hatLinkHomology_addEquiv_of_presentsAt {l n n' : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Grid.Diagram n) (G' : Grid.Diagram n') (start : Fin l → Fin n)
    (start' : Fin l → Fin n') (hG : G.PresentsAt start L) (hG' : G'.PresentsAt start' L)
    (e : G.Component ≃ Fin l) (he : ∀ k, e (G.comp (start k)) = k)
    (e' : G'.Component ≃ Fin l) (he' : ∀ k, e' (G'.comp (start' k)) = k)
    (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n')
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : G'.Component → Fin n' // ∀ c, G'.comp (u c) = c}) (d : ℤ) (s : Fin l → ℚ) :
    Nonempty (hatLinkHomology G S u d (fun c => s (e c)) ≃+
      hatLinkHomology G' S' u' d (fun c => s (e' c))) :=
  KnotFloer.nonempty_hatLinkHomology_addEquiv_of_presentsAt L G G' start start' hG hG' e he e' he'
    S S' u u' d s

/-- The choices are harmless: the group `HFK-hat_d(L, i)` depends only on the link.  Two grid
diagrams presenting one link `L` give isomorphic groups in every Maslov grading `d` and every
Alexander grading `i`, for all sign assignments and all choices of one column on each
component. -/
theorem nonempty_hatHomology_addEquiv_of_presents {l n n' : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Grid.Diagram n) (G' : Grid.Diagram n') (hG : G.Presents L) (hG' : G'.Presents L)
    (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n')
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : G'.Component → Fin n' // ∀ c, G'.comp (u c) = c}) (d : ℚ) (i : ℤ) :
    Nonempty (hatHomology G S u d i ≃+ hatHomology G' S' u' d i) :=
  KnotFloer.nonempty_hatHomology_addEquiv_of_presents L G G' hG hG' S S' u u' d i

/-- The unknot, from every grid diagram: if a grid diagram of any grid number presents the
unknot, then for every sign assignment and every choice of a column the group
`HFK-hat_0(U, 0)` is infinite cyclic and the groups `HFK-hat_d(U, i)` with `(d, i) ≠ (0, 0)`
vanish. -/
theorem unknot_of_presents {n : ℕ} (G : Grid.Diagram n)
    (hG : G.Presents Knot.unknot.toSphere) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) :
    Nonempty (hatHomology G S u 0 0 ≃+ ℤ) ∧
      ∀ (d : ℚ) (i : ℤ), (d, i) ≠ (0, 0) → Subsingleton (hatHomology G S u d i) := by
  obtain ⟨S₂⟩ := Grid.nonempty_signAssignment 2
  have h₂ : (Grid.Diagram.mk 1 (Equiv.swap 0 1) (by decide) : Grid.Diagram 2).Presents
      Knot.unknot.toSphere :=
    ((Grid.Diagram.presentsAt_toSphere Grid.Diagram.unknotTwo_bijective
      (Grid.Diagram.isGridCurve_gridLink _ _ Grid.Diagram.unknotTwo_injective)).of_isotopic
      Grid.Diagram.isotopic_gridLink_unknotTwo.toSphere).presents
  have key := fun (d : ℚ) (i : ℤ) => KnotFloer.nonempty_hatHomology_addEquiv_of_presents
    Knot.unknot.toSphere G _ hG h₂ S S₂ u ⟨fun _ => 0, by decide⟩ d i
  refine ⟨?_, fun d i h => ?_⟩
  · obtain ⟨φ⟩ := key 0 0
    obtain ⟨ψ⟩ := unknot_zero S₂
    exact ⟨φ.trans ψ.toAddEquiv⟩
  · obtain ⟨φ⟩ := key d i
    have := unknot_subsingleton S₂ d i h
    exact φ.toEquiv.subsingleton

/-- The left-handed trefoil, from every grid diagram: if a grid diagram of any grid number
presents the left-handed trefoil, then for every sign assignment and every choice of a column
the group `HFK-hat_2(T, 1)` is infinite cyclic, the groups `HFK-hat_d(T, 1)` with `d ≠ 2`
vanish, and so do all groups in Alexander gradings above `1`, the genus of the trefoil. -/
theorem leftTrefoil_of_presents {n : ℕ} (G : Grid.Diagram n)
    (hG : G.Presents Knot.leftTrefoil.toSphere) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) :
    Nonempty (hatHomology G S u 2 1 ≃+ ℤ) ∧
      (∀ d : ℚ, d ≠ 2 → Subsingleton (hatHomology G S u d 1)) ∧
      ∀ (d : ℚ) (i : ℤ), 1 < i → Subsingleton (hatHomology G S u d i) := by
  obtain ⟨S₅⟩ := Grid.nonempty_signAssignment 5
  have key := fun (d : ℚ) (i : ℤ) => KnotFloer.nonempty_hatHomology_addEquiv_of_presents
    Knot.leftTrefoil.toSphere G _ hG Grid.Diagram.presents_leftTrefoil S S₅ u
    ⟨fun _ => 0, by decide⟩ d i
  refine ⟨?_, fun d hd => ?_, fun d i hi => ?_⟩
  · obtain ⟨φ⟩ := key 2 1
    obtain ⟨ψ⟩ := trefoil_top S₅
    exact ⟨φ.trans ψ.toAddEquiv⟩
  · obtain ⟨φ⟩ := key d 1
    exact (Equiv.subsingleton_congr φ.toEquiv).2 (trefoil_one_subsingleton S₅ d hd)
  · obtain ⟨φ⟩ := key d i
    exact (Equiv.subsingleton_congr φ.toEquiv).2 (trefoil_subsingleton_of_one_lt S₅ d i hi)

/-- The Hopf link, from every grid diagram: if a grid diagram of any grid number presents the
Hopf link, then for every sign assignment and every choice of one column on each component the
group `HFK-hat_{3/2}(H, 1)` is infinite cyclic and all other groups in Alexander gradings
`i ≥ 1` vanish. -/
theorem hopfLink_of_presents {n : ℕ} (G : Grid.Diagram n)
    (hG : G.Presents Knot.hopfLink.toSphere) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) :
    Nonempty (hatHomology G S u (3 / 2) 1 ≃+ ℤ) ∧
      ∀ (d : ℚ) (i : ℤ), 1 ≤ i → (d, i) ≠ (3 / 2, 1) →
        Subsingleton (hatHomology G S u d i) := by
  obtain ⟨S₄⟩ := Grid.nonempty_signAssignment 4
  have h₄ : (Grid.Diagram.hopfFour).Presents Knot.hopfLink.toSphere :=
    ((Grid.Diagram.presentsAt_toSphere Grid.Diagram.hopfFour_bijective
      (Grid.Diagram.isGridCurve_gridLink _ _ Grid.Diagram.hopfFour_injective)).of_isotopic
      Grid.Diagram.isotopic_gridLink_hopfFour.toSphere).presents
  have key := fun (d : ℚ) (i : ℤ) => KnotFloer.nonempty_hatHomology_addEquiv_of_presents
    Knot.hopfLink.toSphere G _ hG h₄ S S₄ u
    ⟨fun c => if c = Grid.Diagram.comp _ 0 then 0 else 1, by decide⟩ d i
  refine ⟨?_, fun d i hi h => ?_⟩
  · obtain ⟨φ⟩ := key (3 / 2) 1
    obtain ⟨ψ⟩ := hopf_top S₄ ⟨fun c => if c = Grid.Diagram.comp _ 0 then 0 else 1, by decide⟩
    exact ⟨φ.trans ψ.toAddEquiv⟩
  · obtain ⟨φ⟩ := key d i
    exact (Equiv.subsingleton_congr φ.toEquiv).2 (hopf_subsingleton_of_one_le S₄
      ⟨fun c => if c = Grid.Diagram.comp _ 0 then 0 else 1, by decide⟩ d i hi h)

end Invariance

end HatHomologySanity

end KnotFloer

namespace Supplements.HatHomologySanity

open _root_.KnotFloer LaurentPolynomial

open scoped Manifold TensorProduct

section SourceFormulas

variable {l n n' : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
  {G : Grid.Diagram n} {G' : Grid.Diagram n'}

/-- Formula (1) of the source, the Euler characteristic, for every oriented link `L` with `l ≥ 1`
components and every grid diagram of it.  The group `HFK-hat_d(L, i)` with `d = e - (l - 1) / 2`
counts with the sign `(-1) ^ e = (-1) ^ (d + (l - 1) / 2)`.  The sum of these signed ranks times
`T ^ i` is `(T^(-1/2) - T^(1/2)) ^ (l - 1)` times the Alexander–Conway polynomial of `L`.  The
equation is written in the variable `T^(1/2)`, so the exponents of the left side are doubled. -/
theorem gradedEulerChar_of_presents (hl : 1 ≤ l) (hG : G.Presents L) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) {D : Diagram.PD} {o : D.Orientation}
    (hD : D.IsDiagramOfSphere o L) :
    AddMonoidAlgebra.mapDomain (fun i : ℤ => 2 * i) (Module.gradedEulerChar ℤ fun e i : ℤ =>
        hatHomology G S u ((e : ℚ) - ((l : ℚ) - 1) / 2) i) =
      (T (-1) - T 1 : ℤ[T;T⁻¹]) ^ (l - 1) * LinkPoly.symmetrizedAlexander D o :=
  KnotFloer.mapDomain_gradedEulerChar_hatHomology hl hG S u hD

/-- Formula (2) of the source, the mirror image, with rational coefficients: for a link `L` with at
least one component the group of the mirror image in Maslov grading `d` and Alexander grading `i` is
isomorphic to that of `L` in the gradings `-d` and `-i`.  This fixes the normalisation of the Maslov
grading. -/
theorem nonempty_linearEquiv_sphereMirror (hl : 0 < l) (hG : G.Presents L)
    (hG' : G'.Presents L.sphereMirror) (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n')
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : G'.Component → Fin n' // ∀ c, G'.comp (u c) = c}) (d : ℚ) (i : ℤ) :
    Nonempty (ℚ ⊗[ℤ] hatHomology G' S' u' d i ≃ₗ[ℚ] ℚ ⊗[ℤ] hatHomology G S u (-d) (-i)) := by
  have := finite_hatHomology G S u (-d) (-i)
  have := finite_hatHomology G' S' u' d i
  have : ∀ A : ModuleCat.{0} ℤ, Module.Free ℚ (ℚ ⊗[ℤ] A) := fun A =>
    Module.Free.of_divisionRing ℚ _
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  rw [(TensorProduct.isBaseChange ℤ _ ℚ).finrank_eq, (TensorProduct.isBaseChange ℤ _ ℚ).finrank_eq]
  exact KnotFloer.finrank_hatHomology_sphereMirror hl hG hG' S S' u u' d i

/-- Formula (3) of the source, the conjugation symmetry, with integer coefficients: the groups of a
link in the gradings `(d, i)` and `(d - 2 * i, -i)` are isomorphic. -/
theorem nonempty_addEquiv_conjugate (hG : G.Presents L) (hG' : G'.Presents L)
    (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n')
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : G'.Component → Fin n' // ∀ c, G'.comp (u c) = c}) (d : ℚ) (i : ℤ) :
    Nonempty (hatHomology G S u d i ≃+ hatHomology G' S' u' (d - 2 * i) (-i)) := by
  obtain ⟨φ⟩ := Checks.LinkFloer.nonempty_hatHomology_addEquiv_neg G S S u u d i
  obtain ⟨ψ⟩ := nonempty_hatHomology_addEquiv_of_presents L G G' hG hG' S S' u u' (d - 2 * i) (-i)
  exact ⟨φ.trans ψ⟩

/-- Formula (4) of the source, with integer coefficients: reversing the orientation of all
components of a link keeps its groups. -/
theorem nonempty_addEquiv_reverse (hG : G.Presents L) (hG' : G'.Presents L.reverse)
    (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n')
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : G'.Component → Fin n' // ∀ c, G'.comp (u c) = c}) (d : ℚ) (i : ℤ) :
    Nonempty (hatHomology G S u d i ≃+ hatHomology G' S' u' d i) := by
  let v : {v : G.transpose.Component → Fin n // ∀ c, G.transpose.comp (v c) = c} :=
    ⟨fun c => c.out, fun c => c.out_eq⟩
  obtain ⟨φ⟩ := HatHomologySanity.nonempty_hatHomology_linearEquiv_transpose G S S u v d i
  obtain ⟨ψ⟩ := nonempty_hatHomology_addEquiv_of_presents L.reverse G.transpose G'
    (GridConcordance.presents_transpose hG) hG' S S' v u' d i
  exact ⟨φ.toAddEquiv.trans ψ⟩

/-- The groups `HL-hat_d(L, s)` with an integer Maslov grading and an Alexander multi-grading are
another family: they do not satisfy formula (2).  There is a link of two components, the unlink,
whose group in Maslov grading `-1` and Alexander multi-grading `(0, 0)` is infinite cyclic, while the
group of its mirror image in Maslov grading `1` and multi-grading `(0, 0)` is zero. -/
theorem exists_hatLinkHomology_sphereMirror_subsingleton :
    ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (G G' : Grid.Diagram 4), G.Presents L ∧ G'.Presents L.sphereMirror ∧
      ∀ (S S' : Grid.SignAssignment 4) (u : {u : G.Component → Fin 4 // ∀ c, G.comp (u c) = c})
        (u' : {u : G'.Component → Fin 4 // ∀ c, G'.comp (u c) = c}),
        Nonempty (hatLinkHomology G S u (-1) 0 ≃ₗ[ℤ] ℤ) ∧
          Subsingleton (hatLinkHomology G' S' u' 1 0) := by
  obtain ⟨L, hL⟩ := Grid.Diagram.exists_presentsAt Grid.Diagram.unlinkFour (start := ![0, 1])
    (by decide +kernel)
  have h : GridConcordance.reflectCols Grid.Diagram.unlinkFour =
      GridConcordance.swapMarks Grid.Diagram.unlinkFour :=
    (Grid.Diagram.mk.injEq ..).mpr ⟨by decide, by decide⟩
  refine ⟨L, Grid.Diagram.unlinkFour, GridConcordance.swapMarks Grid.Diagram.unlinkFour,
    hL.presents, h ▸ GridConcordance.presents_reflectCols hL.presents,
    fun S S' u u' => ⟨(HatHomologySanity.unlink_link_zero S u).2, ?_⟩⟩
  obtain ⟨φ⟩ := Checks.LinkFloer.nonempty_addEquiv_reverse Grid.Diagram.unlinkFour S S' u u' 1 0
  have : Subsingleton (hatLinkHomology Grid.Diagram.unlinkFour S u 1 0) :=
    HatHomologySanity.unlink_link_subsingleton S u 1 0 (by simp) (by simp) (by simp)
  exact φ.symm.toEquiv.subsingleton

end SourceFormulas

end Supplements.HatHomologySanity
