/-
Tests for the Khovanov bracket as a cochain complex.
-/
import Canon.Khovanov.BracketComplex
import Canon.Khovanov.CircleTensor.Sanity
import Canon.Khovanov.Homology.Sanity
import Canon.Lemmas.Khovanov.PieceComplex
import Canon.Lemmas.Khovanov.ResolveCone

/-!
# Tests for the Khovanov bracket as a cochain complex

The groups of `KhovanovB.bracketComplex` are the groups of the chains of each height and degree,
free on the enhanced states; its differential is the Khovanov differential, and its homology is
`KhovanovB.bracketHomology`.  The tests compute the ranks of the
groups for the empty diagram, the round circle, the Hopf link and Bar-Natan's trefoil, where they
are the coefficients of `(q + q⁻¹)²`, `3q(q + q⁻¹)`, `3q²(q + q⁻¹)²` and `q³(q + q⁻¹)³`, and
homology groups of the trefoil and of the diagram of the unknot with one crossing; and they
verify the rule of the source for a disjoint circle on homology and on chains, where the bracket
of the diagram with a circle added is the bracket of the diagram tensor `V`, by the
identification `KhovanovB.circleTensor`.  The differential is computed
on generators of the Hopf link diagram, with the signs of the two edges that end at the smoothing
`11`, and the rule of the source for a crossing is proved at the last crossing: the bracket is
the flattening of a map from the bracket of the 0-smoothing to that of the 1-smoothing.
-/

namespace KhovanovB

namespace BracketComplexSanity

open Diagram Diagram.Example BasicSanity HomologySanity CircleTensorSanity TensorProduct

/-! ### Groups, differential and homology -/

/-- Link. The group of `bracketComplex D j` in height `r` is identified with the group
`KhovanovB.bracketPiece ℤ D r j` of the chains of height `r` and degree `j`; under these
identifications the differential is the Khovanov differential `KhovanovB.differential`; and the
homology in height `r` is `KhovanovB.bracketHomology ℤ D r j`. -/
theorem exists_bracketComplex_equiv (D : PD) (j : ℤ) :
    ∃ e : ∀ r, (bracketComplex D j).X r ≃ₗ[ℤ] ↥(bracketPiece ℤ D r j),
      (∀ (r : ℤ) (x : (bracketComplex D j).X r),
        ((e (r + 1) (((bracketComplex D j).d r (r + 1)).hom x) : ↥(bracketPiece ℤ D (r + 1) j)) :
            EnhancedState D → ℤ) = differential ℤ D (e r x : ↥(bracketPiece ℤ D r j))) ∧
      ∀ r, Nonempty ((bracketComplex D j).homology r ≃ₗ[ℤ] bracketHomology ℤ D r j) :=
  exists_ofPieces_bracketPiece_equiv_zero ℤ j _ _

/-- Property (the explicit description of the source). The group in height `r` and degree `j` is
free on the enhanced states of height `r` and degree `j`: the smoothings with `r` crossings
smoothed the second way, with a label on each circle. -/
theorem bracketComplex_X_linearEquiv (D : PD) (r j : ℤ) :
    Nonempty ((bracketComplex D j).X r ≃ₗ[ℤ]
      ({x : EnhancedState D // x.height = r ∧ x.qDegree = j} → ℤ)) := by
  obtain ⟨e, -, -⟩ := exists_bracketComplex_equiv D j
  exact ⟨(e r).trans (bracketPieceEquiv ℤ D r j)⟩

/-- Property. The rank of the group in height `r` and degree `j` is the number of enhanced states
of this height and degree. -/
theorem finrank_bracketComplex_X (D : PD) (r j : ℤ) :
    Module.finrank ℤ ((bracketComplex D j).X r) =
      ((Finset.univ : Finset (EnhancedState D)).val.map
        fun x => (x.height, x.qDegree)).count (r, j) := by
  obtain ⟨e, -, -⟩ := exists_bracketComplex_equiv D j
  rw [(e r).finrank_eq, finrank_bracketPiece]

/-- Property. The differential, on a chain `f` of height `r` and degree `j` seen in the
complex: the coefficient of the enhanced state `y` in the image is the sum over the
enhanced states `x` of the coefficient of `x` in `f` times `differentialCoeff D y x`, the signed
entry of the maps `m` and `Δ` of the edges of the cube. -/
theorem exists_bracketComplex_d_apply (D : PD) (j : ℤ) :
    ∃ e : ∀ r, (bracketComplex D j).X r ≃ₗ[ℤ] ↥(bracketPiece ℤ D r j),
      ∀ (r : ℤ) (x : (bracketComplex D j).X r) (y : EnhancedState D),
        ((e (r + 1) (((bracketComplex D j).d r (r + 1)).hom x) : ↥(bracketPiece ℤ D (r + 1) j)) :
            EnhancedState D → ℤ) y =
          ∑ z, ((e r x : ↥(bracketPiece ℤ D r j)) : EnhancedState D → ℤ) z *
            differentialCoeff D y z := by
  obtain ⟨e, he, -⟩ := exists_bracketComplex_equiv D j
  refine ⟨e, fun r x y => ?_⟩
  rw [he r x, differential_apply]
  rfl

/-! ### The rules of the source -/

/-- Value (the rule for the empty diagram). The bracket of the empty diagram is `ℤ` in height `0`
and degree `0`, and zero in every other height and degree. -/
theorem bracketComplex_empty :
    Module.finrank ℤ ((bracketComplex (unlink 0) 0).X 0) = 1 ∧
      Nonempty ((bracketComplex (unlink 0) 0).X 0 ≃ₗ[ℤ] ℤ) ∧
      ∀ r j : ℤ, (r, j) ≠ (0, 0) → Subsingleton ((bracketComplex (unlink 0) j).X r) := by
  have h1 := finrank_bracketComplex_X (unlink 0) 0 0
  rw [degrees_empty] at h1
  refine ⟨h1.trans (by decide), ?_, fun r j hrj => ?_⟩
  · obtain ⟨e⟩ := bracketComplex_X_linearEquiv (unlink 0) 0 0
    have : Unique {x : EnhancedState (unlink 0) // x.height = 0 ∧ x.qDegree = 0} := by
      have hc := card_bidegree_eq_count (D := unlink 0) 0 0
      rw [degrees_empty] at hc
      exact (Fintype.card_eq_one_iff_nonempty_unique.1 (hc.trans (by decide))).some
    exact ⟨e.trans (LinearEquiv.funUnique _ ℤ ℤ)⟩
  · obtain ⟨e⟩ := bracketComplex_X_linearEquiv (unlink 0) r j
    have : IsEmpty {x : EnhancedState (unlink 0) // x.height = r ∧ x.qDegree = j} := by
      refine ⟨fun x => hrj ?_⟩
      have hmem := degree_mem degrees_empty x.1
      rw [x.2.1, x.2.2] at hmem
      simpa using hmem
    exact e.toEquiv.subsingleton

/-- Value. The bracket of the round circle is the graded group `V`: `ℤ` in height `0` and in
each of the degrees `1` and `-1`, and zero in every other height and degree. -/
theorem bracketComplex_unknot :
    Module.finrank ℤ ((bracketComplex unknot 1).X 0) = 1 ∧
      Module.finrank ℤ ((bracketComplex unknot (-1)).X 0) = 1 ∧
      ∀ r j : ℤ, (r, j) ≠ (0, 1) ∧ (r, j) ≠ (0, -1) →
        Subsingleton ((bracketComplex unknot j).X r) := by
  have h (r j : ℤ) := finrank_bracketComplex_X unknot r j
  simp only [degrees_unknot] at h
  refine ⟨(h 0 1).trans (by decide), (h 0 (-1)).trans (by decide), fun r j hrj => ?_⟩
  obtain ⟨e⟩ := bracketComplex_X_linearEquiv unknot r j
  have : IsEmpty {x : EnhancedState unknot // x.height = r ∧ x.qDegree = j} := by
    refine ⟨fun x => ?_⟩
    have hmem := degree_mem degrees_unknot x.1
    rw [x.2.1, x.2.2] at hmem
    simp only [ne_eq, Prod.mk.injEq, not_and] at hrj
    simp at hmem
    omega
  exact e.toEquiv.subsingleton

/-- Value (the rule for a disjoint circle, on homology). The homology of the bracket of `D` with
a disjoint circle added is the sum of two copies of the homology of the bracket of `D`, with the
degree raised by one and lowered by one: the homology of `V ⊗ ⟦D⟧`. -/
theorem homology_bracketComplex_addLoop (D : PD) (r j : ℤ) :
    Nonempty ((bracketComplex D.addLoop j).homology r ≃+
      (bracketComplex D (j - 1)).homology r × (bracketComplex D (j + 1)).homology r) := by
  obtain ⟨-, -, h0⟩ := exists_bracketComplex_equiv D.addLoop j
  obtain ⟨-, -, h1⟩ := exists_bracketComplex_equiv D (j - 1)
  obtain ⟨-, -, h2⟩ := exists_bracketComplex_equiv D (j + 1)
  obtain ⟨a⟩ := h0 r
  obtain ⟨b⟩ := h1 r
  obtain ⟨c⟩ := h2 r
  obtain ⟨e⟩ := bracketHomology_addLoop ℤ D r j
  exact ⟨a.toAddEquiv.trans (e.toAddEquiv.trans
    (b.symm.toAddEquiv.prodCongr c.symm.toAddEquiv))⟩

/-! ### Ranks of the chain groups -/

/-- Value. The bracket of the diagram of the Hopf link: in the heights `0`, `1`, `2` the groups
have the graded ranks `(q + q⁻¹)²`, `2q(q + q⁻¹)` and `q²(q + q⁻¹)²`. -/
theorem finrank_bracketComplex_hopf :
    Module.finrank ℤ ((bracketComplex hopf (-2)).X 0) = 1 ∧
      Module.finrank ℤ ((bracketComplex hopf 0).X 0) = 2 ∧
      Module.finrank ℤ ((bracketComplex hopf 2).X 0) = 1 ∧
      Module.finrank ℤ ((bracketComplex hopf 0).X 1) = 2 ∧
      Module.finrank ℤ ((bracketComplex hopf 2).X 1) = 2 ∧
      Module.finrank ℤ ((bracketComplex hopf 0).X 2) = 1 ∧
      Module.finrank ℤ ((bracketComplex hopf 2).X 2) = 2 ∧
      Module.finrank ℤ ((bracketComplex hopf 4).X 2) = 1 := by
  have h (r j : ℤ) := finrank_bracketComplex_X hopf r j
  simp only [degrees_hopf] at h
  exact ⟨(h 0 (-2)).trans (by decide), (h 0 0).trans (by decide), (h 0 2).trans (by decide),
    (h 1 0).trans (by decide), (h 1 2).trans (by decide), (h 2 0).trans (by decide),
    (h 2 2).trans (by decide), (h 2 4).trans (by decide)⟩

/-- Value. The group of the Hopf link diagram in height `0` and degree `2` is `ℤ`, spanned by the
two circles of the smoothing `00` both labelled `v₊`. -/
theorem finrank_bracketComplex_hopf_zero_two :
    Module.finrank ℤ ((bracketComplex hopf 2).X 0) = 1 :=
  finrank_bracketComplex_hopf.2.2.1

/-- Value (the chain groups of Bar-Natan's trefoil). In the heights `0`, `1`, `2`, `3` the groups
of the bracket of the trefoil `X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]` have the graded ranks
`(q + q⁻¹)²`, `3q(q + q⁻¹)`, `3q²(q + q⁻¹)²` and `q³(q + q⁻¹)³`. -/
theorem finrank_bracketComplex_trefoil :
    Module.finrank ℤ ((bracketComplex trefoil (-2)).X 0) = 1 ∧
      Module.finrank ℤ ((bracketComplex trefoil 0).X 0) = 2 ∧
      Module.finrank ℤ ((bracketComplex trefoil 2).X 0) = 1 ∧
      Module.finrank ℤ ((bracketComplex trefoil 0).X 1) = 3 ∧
      Module.finrank ℤ ((bracketComplex trefoil 2).X 1) = 3 ∧
      Module.finrank ℤ ((bracketComplex trefoil 0).X 2) = 3 ∧
      Module.finrank ℤ ((bracketComplex trefoil 2).X 2) = 6 ∧
      Module.finrank ℤ ((bracketComplex trefoil 4).X 2) = 3 ∧
      Module.finrank ℤ ((bracketComplex trefoil 0).X 3) = 1 ∧
      Module.finrank ℤ ((bracketComplex trefoil 2).X 3) = 3 ∧
      Module.finrank ℤ ((bracketComplex trefoil 4).X 3) = 3 ∧
      Module.finrank ℤ ((bracketComplex trefoil 6).X 3) = 1 := by
  have h (r j : ℤ) := finrank_bracketComplex_X trefoil r j
  simp only [degrees_trefoil] at h
  exact ⟨(h 0 (-2)).trans (by decide), (h 0 0).trans (by decide), (h 0 2).trans (by decide),
    (h 1 0).trans (by decide), (h 1 2).trans (by decide), (h 2 0).trans (by decide),
    (h 2 2).trans (by decide), (h 2 4).trans (by decide), (h 3 0).trans (by decide),
    (h 3 2).trans (by decide), (h 3 4).trans (by decide), (h 3 6).trans (by decide)⟩

/-! ### Homology -/

/-- Value. The bracket of the diagram of the unknot with one positive crossing is the complex
`V ⊗ V → V{1}` given by the multiplication, which is onto: its homology in height `1` and degree
`0` is zero. -/
theorem subsingleton_homology_bracketComplex_kink :
    Subsingleton ((bracketComplex kink 0).homology 1) := by
  obtain ⟨-, -, h⟩ := exists_bracketComplex_equiv kink 0
  obtain ⟨a⟩ := h 1
  have := bracketHomology_kink_1_0 ℤ
  exact a.toEquiv.subsingleton

/-- Value. The homology of the bracket of the diagram of the unknot with one positive crossing:
`ℤ` in height `0` and the degrees `-2` and `0`, the kernel of the multiplication, and zero in
height `0` and degree `2` and in height `1`. -/
theorem homology_bracketComplex_kink :
    Nonempty ((bracketComplex kink (-2)).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((bracketComplex kink 0).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Subsingleton ((bracketComplex kink 2).homology 0) ∧
      Subsingleton ((bracketComplex kink 2).homology 1) := by
  have key (r j : ℤ) : Nonempty ((bracketComplex kink j).homology r ≃ₗ[ℤ]
      bracketHomology ℤ kink r j) := by
    obtain ⟨-, -, h⟩ := exists_bracketComplex_equiv kink j
    exact h r
  obtain ⟨a1⟩ := key 0 (-2)
  obtain ⟨a2⟩ := key 0 0
  obtain ⟨a3⟩ := key 0 2
  obtain ⟨a4⟩ := key 1 2
  obtain ⟨e1⟩ := bracketHomology_kink_0_neg2 ℤ
  obtain ⟨e2⟩ := bracketHomology_kink_0_0 ℤ
  have h3 := bracketHomology_kink_0_2 ℤ
  have h4 := bracketHomology_kink_1_2 ℤ
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩, a3.toEquiv.subsingleton, a4.toEquiv.subsingleton⟩

/-- Value. The homology of the bracket of Bar-Natan's trefoil: `ℤ` in height `0` and degree
`-2` and in height `3` and degree `6`, the group `ℤ/2` in height `3` and degree `4`, and zero in
height `1` and degree `0`. -/
theorem homology_bracketComplex_trefoil :
    Nonempty ((bracketComplex trefoil (-2)).homology 0 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((bracketComplex trefoil 6).homology 3 ≃ₗ[ℤ] ℤ) ∧
      Nonempty ((bracketComplex trefoil 4).homology 3 ≃+ ZMod 2) ∧
      Subsingleton ((bracketComplex trefoil 0).homology 1) := by
  have key (r j : ℤ) : Nonempty ((bracketComplex trefoil j).homology r ≃ₗ[ℤ]
      bracketHomology ℤ trefoil r j) := by
    obtain ⟨-, -, h⟩ := exists_bracketComplex_equiv trefoil j
    exact h r
  obtain ⟨a1⟩ := key 0 (-2)
  obtain ⟨a2⟩ := key 3 6
  obtain ⟨a3⟩ := key 3 4
  obtain ⟨a4⟩ := key 1 0
  obtain ⟨e1⟩ := bracketHomology_trefoil_0_neg2 ℤ
  obtain ⟨e2⟩ := bracketHomology_trefoil_3_6 ℤ
  obtain ⟨e3⟩ := bracketHomology_trefoil_3_4 ℤ
  have h4 := bracketHomology_trefoil_1_0 ℤ
  exact ⟨⟨a1.trans e1⟩, ⟨a2.trans e2⟩,
    ⟨a3.toAddEquiv.trans (e3.toAddEquiv.trans (Int.quotientSpanNatEquivZMod 2).toAddEquiv)⟩,
    a4.toEquiv.subsingleton⟩

/-! ### Chains, generators and the signs of the edges -/

/-- The chain of `D` that an element of the group of `bracketComplex D j` in height `r` is: a
function on the enhanced states of `D`, which vanishes away from the enhanced states of height
`r` and degree `j`. -/
def chain {D : PD} {j r : ℤ} (x : (bracketComplex D j).X r) : EnhancedState D → ℤ :=
  (x : ↥(bracketPiece ℤ D r j)).1

/-- The generator of the enhanced state `x` of height `r` and degree `j` in the group of
`bracketComplex D j` in height `r`: the chain with the coefficient `1` at `x` and `0` at every
other enhanced state. -/
def gen (D : PD) (r j : ℤ) (x : EnhancedState D) (hx : x.height = r ∧ x.qDegree = j) :
    (bracketComplex D j).X r :=
  (⟨Pi.single x 1, fun z hz => by
    have hzx : z = x := by
      by_contra hne
      exact hz (Pi.single_eq_of_ne hne _)
    rw [hzx]
    exact hx⟩ : ↥(bracketPiece ℤ D r j))

/-- Link. On chains, the differential of `bracketComplex D j` is the Khovanov differential
`KhovanovB.differential`. -/
theorem chain_d (D : PD) (j : ℤ) {r r' : ℤ} (h : r + 1 = r') (x : (bracketComplex D j).X r) :
    chain (((bracketComplex D j).d r r').hom x) = differential ℤ D (chain x) :=
  ModuleComplex.ofPieces_d_apply (differential ℤ D) (fun r => bracketPiece ℤ D r j)
    (fun _ _ hx => differential_mem_bracketPiece ℤ D.isPlanar hx)
    (fun _ x _ => LinearMap.congr_fun (differential_comp_differential ℤ D.isPlanar) x) h x

/-- Value (the signs of the edges). In the bracket of the Hopf link diagram the differential sends
the generator `v₊` of the smoothing `10` to `-(v₊ ⊗ v₋ + v₋ ⊗ v₊)`: the edge `1⋆` changes the
second crossing, and the one crossing before it carries the 1-smoothing, so its sign is `-1`.  It
sends the generator `v₊` of the smoothing `01` to `v₊ ⊗ v₋ + v₋ ⊗ v₊`: the edge `⋆1` changes the
first crossing, no crossing comes before it, and its sign is `1`. -/
theorem bracketComplex_d_hopf :
    ((bracketComplex hopf 2).d 1 2).hom
          (gen hopf 1 2 (mk hopf (hst true false) [] []) (by decide)) =
        -(gen hopf 2 2 (mk hopf (hst true true) [hd 1 0] []) (by decide) +
          gen hopf 2 2 (mk hopf (hst true true) [hd 1 2] []) (by decide)) ∧
      ((bracketComplex hopf 2).d 1 2).hom
          (gen hopf 1 2 (mk hopf (hst false true) [] []) (by decide)) =
        gen hopf 2 2 (mk hopf (hst true true) [hd 0 0] []) (by decide) +
          gen hopf 2 2 (mk hopf (hst true true) [hd 0 2] []) (by decide) := by
  obtain ⟨-, h2, h3⟩ := boundary_hopf
  constructor
  · refine (Subtype.val_injective :
      Function.Injective (chain : (bracketComplex hopf 2).X 2 → EnhancedState hopf → ℤ)) ?_
    show chain _ = chain _
    rw [chain_d hopf 2 (by norm_num)]
    show differential ℤ hopf (Pi.single _ 1) = -(Pi.single _ 1 + Pi.single _ 1)
    rw [differential_single_eq_sum ℤ hopf _ _ h2]
    simp
    abel
  · refine (Subtype.val_injective :
      Function.Injective (chain : (bracketComplex hopf 2).X 2 → EnhancedState hopf → ℤ)) ?_
    show chain _ = chain _
    rw [chain_d hopf 2 (by norm_num)]
    show differential ℤ hopf (Pi.single _ 1) = Pi.single _ 1 + Pi.single _ 1
    rw [differential_single_eq_sum ℤ hopf _ _ h3]
    simp

/-- Value (the multiplication on the edges). In the bracket of the Hopf link diagram the
differential sends the generator `v₊ ⊗ v₊` of the smoothing `00` to the sum of the generators
`v₊` of the smoothings `10` and `01`: each of the two edges merges the two circles, with
`m(v₊ ⊗ v₊) = v₊`, and its sign is `1`, since no crossing carries the 1-smoothing. -/
theorem bracketComplex_d_hopf_merge :
    ((bracketComplex hopf 2).d 0 1).hom
          (gen hopf 0 2 (mk hopf (hst false false) [] []) (by decide)) =
        gen hopf 1 2 (mk hopf (hst true false) [] []) (by decide) +
          gen hopf 1 2 (mk hopf (hst false true) [] []) (by decide) := by
  obtain ⟨h1, -, -⟩ := boundary_hopf
  refine (Subtype.val_injective :
    Function.Injective (chain : (bracketComplex hopf 2).X 1 → EnhancedState hopf → ℤ)) ?_
  show chain _ = chain _
  rw [chain_d hopf 2 (by norm_num)]
  show differential ℤ hopf (Pi.single _ 1) = Pi.single _ 1 + Pi.single _ 1
  rw [differential_single_eq_sum ℤ hopf _ _ h1]
  simp

/-- Value. The bracket of the diagram of the unknot with one positive crossing: the 0-smoothing
has two circles and the 1-smoothing one, so the groups are those of `V ⊗ V` in height `0`, of
ranks `1`, `2`, `1` in the degrees `-2`, `0`, `2`, and those of `V{1}` in height `1`, of rank `1`
in each of the degrees `0` and `2`. -/
theorem finrank_bracketComplex_kink :
    Module.finrank ℤ ((bracketComplex kink (-2)).X 0) = 1 ∧
      Module.finrank ℤ ((bracketComplex kink 0).X 0) = 2 ∧
      Module.finrank ℤ ((bracketComplex kink 2).X 0) = 1 ∧
      Module.finrank ℤ ((bracketComplex kink 0).X 1) = 1 ∧
      Module.finrank ℤ ((bracketComplex kink 2).X 1) = 1 := by
  have h (r j : ℤ) := finrank_bracketComplex_X kink r j
  simp only [degrees_kink] at h
  exact ⟨(h 0 (-2)).trans (by decide), (h 0 0).trans (by decide), (h 0 2).trans (by decide),
    (h 1 0).trans (by decide), (h 1 2).trans (by decide)⟩

/-! ### The rule for a crossing -/

/-- Property (the groups in the rule for a crossing). Let `c` be a crossing of `D`, and let
`D.resolve c false` and `D.resolve c true` be the diagrams with the 0-smoothing and with the
1-smoothing at `c`.  The group of the bracket of `D` in height `r + 1` and degree `j` is the
direct sum of the group of the first diagram in height `r + 1` and degree `j` and of the group
of the second diagram in height `r` and degree `j - 1`, which is its group in height `r` with the
degree raised by one: every chain of `D` is, in exactly one way, the sum of a chain of each,
seen as chains of `D` by `KhovanovB.resolveIncl`. -/
theorem existsUnique_bracketComplex_resolve (D : PD) (c : D.Crossing) (j r : ℤ)
    (x : (bracketComplex D j).X (r + 1)) :
    ∃! p : (bracketComplex (D.resolve c false) j).X (r + 1) ×
        (bracketComplex (D.resolve c true) (j - 1)).X r,
      chain x = resolveIncl ℤ D c false (chain p.1) + resolveIncl ℤ D c true (chain p.2) := by
  refine ⟨(resolveSumEquiv ℤ c r j).symm x, ?_, fun q hq => ?_⟩
  · exact congrArg Subtype.val ((resolveSumEquiv ℤ c r j).apply_symm_apply x).symm
  · have hx : resolveSumEquiv ℤ c r j q = x := Subtype.ext hq.symm
    rw [← hx]
    exact ((resolveSumEquiv ℤ c r j).symm_apply_apply q).symm

/-- Property (the rule for a crossing). Let `c` be the last crossing of `D`.  The bracket of `D`
is the flattening of a map `f` from the bracket of the diagram with the 0-smoothing at `c` to the
bracket of the diagram with the 1-smoothing at `c` with the degree raised by one, the second
placed one height higher: if the chain of `x` is the sum of the chains of `a` and `b`, seen as
chains of `D` by `KhovanovB.resolveIncl`, then the chain of the differential of `x` is the sum of
the chains of the differential of `a` and of `f a` plus the differential of `b`. -/
theorem exists_bracketComplex_d_resolve (D : PD) (c : D.Crossing) (hc : ∀ k, k ≤ c) (j : ℤ) :
    ∃ f : (EnhancedState (D.resolve c false) → ℤ) →ₗ[ℤ] (EnhancedState (D.resolve c true) → ℤ),
      ∀ (r : ℤ) (a : (bracketComplex (D.resolve c false) j).X r)
        (b : (bracketComplex (D.resolve c true) (j - 1)).X (r - 1)) (x : (bracketComplex D j).X r),
        chain x = resolveIncl ℤ D c false (chain a) + resolveIncl ℤ D c true (chain b) →
          chain (((bracketComplex D j).d r (r + 1)).hom x) =
            resolveIncl ℤ D c false
                (chain (((bracketComplex (D.resolve c false) j).d r (r + 1)).hom a)) +
              resolveIncl ℤ D c true (f (chain a) +
                chain (((bracketComplex (D.resolve c true) (j - 1)).d (r - 1) (r - 1 + 1)).hom
                  b)) := by
  refine ⟨resolveConnecting ℤ c, fun r a b x hx => ?_⟩
  rw [chain_d D j rfl, hx, chain_d (D.resolve c false) j rfl,
    chain_d (D.resolve c true) (j - 1) rfl]
  exact differential_resolveIncl_add ℤ c D.isPlanar hc _ _

/-! ### The rule for a disjoint circle, on chains -/

/-- Value (the rule for a disjoint circle, on chains). The bracket of `D` with a disjoint circle
added is the bracket of `D` tensor `V`, where `V` has the basis `1` of degree `1` and `x` of
degree `-1` and is carried by the dual numbers with `x = ε`.  Under the identification
`KhovanovB.circleTensor` of the chains, every chain of `D.addLoop` of height `r` and degree `j`
is, in exactly one way, `a ⊗ 1 + b ⊗ ε` for a chain `a` of `D` of degree `j - 1` and a chain `b`
of `D` of degree `j + 1`, both of height `r`; and every such pair gives a chain of `D.addLoop`
of height `r` and degree `j`. -/
theorem existsUnique_bracketComplex_addLoop (D : PD) (j r : ℤ) :
    (∀ x : (bracketComplex D.addLoop j).X r,
      ∃! p : (bracketComplex D (j - 1)).X r × (bracketComplex D (j + 1)).X r,
        chain x = circleTensor ℤ D (chain p.1 ⊗ₜ[ℤ] 1 + chain p.2 ⊗ₜ[ℤ] DualNumber.eps)) ∧
      ∀ (a : (bracketComplex D (j - 1)).X r) (b : (bracketComplex D (j + 1)).X r),
        ∃ x : (bracketComplex D.addLoop j).X r,
          chain x = circleTensor ℤ D (chain a ⊗ₜ[ℤ] 1 + chain b ⊗ₜ[ℤ] DualNumber.eps) := by
  have key : ∀ (y z : EnhancedState D → ℤ) (s : EnhancedState D) (ℓ : Bool),
      circleTensor ℤ D (y ⊗ₜ[ℤ] 1 + z ⊗ₜ[ℤ] DualNumber.eps) (s.addLoop ℓ) =
        if ℓ = true then z s else y s := by
    intro y z s ℓ
    rw [circleTensor_add_apply, EnhancedState.removeLoop_addLoop]
    exact if_congr (iff_of_eq (congrArg (· = true) (EnhancedState.loopLabel_addLoop s ℓ))) rfl rfl
  refine ⟨fun x => ?_, fun a b => ?_⟩
  · obtain ⟨y, hy, z, hz, hx⟩ := (mem_bracketPiece_addLoop_iff D (chain x) r j).1
      (x : ↥(bracketPiece ℤ D.addLoop r j)).2
    refine ⟨((⟨y, hy⟩ : ↥(bracketPiece ℤ D r (j - 1))), (⟨z, hz⟩ : ↥(bracketPiece ℤ D r (j + 1)))),
      hx, fun q hq => ?_⟩
    refine Prod.ext (Subtype.ext (funext fun s => ?_)) (Subtype.ext (funext fun s => ?_))
    · have h1 := congrFun hq (s.addLoop false)
      have h2 := congrFun hx (s.addLoop false)
      rw [key, if_neg Bool.false_ne_true] at h1 h2
      exact h1.symm.trans h2
    · have h1 := congrFun hq (s.addLoop true)
      have h2 := congrFun hx (s.addLoop true)
      rw [key, if_pos rfl] at h1 h2
      exact h1.symm.trans h2
  · exact ⟨(⟨circleTensor ℤ D (chain a ⊗ₜ[ℤ] 1 + chain b ⊗ₜ[ℤ] DualNumber.eps),
      (mem_bracketPiece_addLoop_iff D _ r j).2
        ⟨chain a, (a : ↥(bracketPiece ℤ D r (j - 1))).2, chain b,
          (b : ↥(bracketPiece ℤ D r (j + 1))).2, rfl⟩⟩ : ↥(bracketPiece ℤ D.addLoop r j)), rfl⟩

/-- Property (the rule for a disjoint circle, the differential). The differential of the bracket
of `D.addLoop` is the differential of the bracket of `D` tensor the identity of `V`: if the
chain of `x` is `a ⊗ 1 + b ⊗ ε`, then the chain of the differential of `x` is
`da ⊗ 1 + db ⊗ ε`. -/
theorem bracketComplex_d_addLoop (D : PD) (j r : ℤ) (a : (bracketComplex D (j - 1)).X r)
    (b : (bracketComplex D (j + 1)).X r) (x : (bracketComplex D.addLoop j).X r)
    (hx : chain x = circleTensor ℤ D (chain a ⊗ₜ[ℤ] 1 + chain b ⊗ₜ[ℤ] DualNumber.eps)) :
    chain (((bracketComplex D.addLoop j).d r (r + 1)).hom x) =
      circleTensor ℤ D
        (chain (((bracketComplex D (j - 1)).d r (r + 1)).hom a) ⊗ₜ[ℤ] 1 +
          chain (((bracketComplex D (j + 1)).d r (r + 1)).hom b) ⊗ₜ[ℤ] DualNumber.eps) := by
  rw [chain_d D.addLoop j rfl, hx, chain_d D (j - 1) rfl, chain_d D (j + 1) rfl]
  have h := LinearMap.congr_fun (differential_comp_circleTensor ℤ D)
    (chain a ⊗ₜ[ℤ] 1 + chain b ⊗ₜ[ℤ] DualNumber.eps)
  simpa only [LinearMap.comp_apply, map_add, LinearMap.rTensor_tmul] using h

end BracketComplexSanity

end KhovanovB
